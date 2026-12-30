import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Tiles.ModulesNearPencil

noncomputable section

namespace FormsAsCovers.Summit.Far.Cone

open FormsAsCovers.Bound.Flat Words Tiles Finset

variable {G ι : Type} {V : Values} {P Q : Mod ℤ V} {ε m r : ℝ}

set_option maxHeartbeats 800000

theorem exists_least {α : Type*} (f : α → ℝ) (a : α) (l : ∀ a, r ≤ f a) (p : 0 < ε) : ∃ a, ∀ b, f a ≤ f b + ε :=
  have : Nonempty α := ⟨a⟩
  (exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ a, f a) p)).imp fun _ h b => h.le.trans (add_le_add (ciInf_le ⟨r, Set.forall_mem_range.2 l⟩ b) le_rfl)

theorem dim_sup (U W : Submodule V.R P.M) : P.dim (U ⊔ W) + P.dim (U ⊓ W) = P.dim U + P.dim W := by
  simp only [Tiles.dim_eq, QuaternionForms.Gauge.real, ← ENNReal.toReal_add (length_ne _ _) (length_ne _ _), (length V).sup_add_inf (X := U) (Y := W) bot_le]

def loss (a : Module.End V.R P.M) (U W : Submodule V.R P.M) : ℝ := P.dim U - P.dim (U ⊓ W.comap a)

theorem loss_eq (a : Module.End V.R P.M) (U W) : loss a U W = P.dim (U.map a ⊔ W) - P.dim W := by
  have := dim_map_add a (U ⊓ W.comap a)
  rw [← Submodule.map_inf_eq_map_inf_comap, inf_assoc, inf_of_le_right (LinearMap.ker_le_comap _)] at this
  unfold loss; linarith [dim_map_add a U, dim_sup (U.map a) W]

theorem exists_pencil (a b : Module.End V.R P.M) (U) (p : 0 < ε) : ∃ n : ℕ, loss a U U + loss b (U ⊓ U.comap a) (U.map a ⊔ U) ≤ loss (n • a + b) U U + ε := by
  let K (n : ℕ) := U ⊓ U.comap (n • a + b)
  obtain ⟨n, h⟩ := exists_least (fun n => -P.dim ((range n).sup K)) 0 (fun _ => neg_le_neg (P.dim_le _)) p
  replace h := h (n + 1); rw [range_add_one, sup_insert] at h
  set S := (range n).sup K
  have le : S ≤ U := Finset.sup_le fun _ _ => inf_le_left
  have first : S.map a ⊔ U ≤ S.map (n • a + b) ⊔ U := sup_le (Submodule.map_le_iff_le_comap.2 <| Finset.sup_le fun i m v k => by
    have u : IsUnit ((n : V.R) - i) := by simpa using (IsUnit.mk0 ((n : ℚ) - i) (sub_ne_zero.2 (mod_cast (mem_range.1 m).ne'))).map (algebraMap ℚ V.R)
    rw [Submodule.mem_comap, ← Submodule.smul_mem_iff_of_isUnit _ u]
    simpa [sub_smul, Nat.cast_smul_eq_nsmul] using Submodule.sub_mem_sup (Submodule.mem_map_of_mem (f := n • a + b) (le_sup (f := K) m k)) (Submodule.mem_comap.1 k.2)) le_sup_right
  have second : S ≤ (U.map a ⊔ U).comap b := Finset.sup_le fun i _ v k =>
    Submodule.mem_sup.2 ⟨_, neg_mem (nsmul_mem (Submodule.mem_map_of_mem k.1) i), _, Submodule.mem_comap.1 k.2, by simp⟩
  have := sub_le_sub_right (P.dim_mono first) (P.dim U)
  rw [← loss_eq, ← loss_eq] at this
  refine ⟨n, ?_⟩; unfold loss at *
  linarith [dim_sup (K n) S, P.dim_mono (show K n ⊓ S ≤ S ⊓ U.comap (n • a + b) from fun _ m => ⟨m.2, m.1.2⟩),
    P.dim_mono (show S ⊓ U.comap a ≤ U ⊓ U.comap a ⊓ (U.map a ⊔ U).comap b from fun _ m => ⟨⟨le m.1, m.2⟩, second m.1⟩)]

variable {X : Ops G V} {𝔞 : AddSubmonoid (Module.End V.R X.M)} {ξ : Module.End V.R X.M} {U U' W : Submodule V.R X.M}

variable (X) in
def submodules : Sublattice (Submodule V.R X.M) :=
  ⟨{U | ∀ g, U ≤ U.comap (X.op g)}, fun _ a _ b g => sup_le ((a g).trans (Submodule.comap_mono le_sup_left)) ((b g).trans (Submodule.comap_mono le_sup_right)),
    fun _ a _ b g => inf_le_inf (a g) (b g)⟩

theorem map_mem {a} (c : X.IsHom X .univ a) (m : U ∈ submodules X) : U.map a ∈ submodules X := fun g _ ⟨v, k, e⟩ => ⟨_, m g k, e ▸ c g trivial v⟩

variable (X 𝔞 ξ) in
structure AreShifts : Prop where
  hom : ∀ a ∈ 𝔞, X.IsHom X .univ a
  nil : ∀ a ∈ 𝔞, IsNilpotent a
  mem (n : ℕ) : ξ ^ (n + 1) ∈ 𝔞

theorem AreShifts.exists_near (h : AreShifts X 𝔞 ξ) (mem : U ∈ submodules X) (l : ∀ a ∈ 𝔞, loss a U U ≤ r) (p : 0 < r) :
    ∃ W ∈ submodules X, W ≤ W.comap ξ ∧ X.space.dim U ≤ X.space.dim W + r ∧ X.space.dim (W ⊔ U) ≤ X.space.dim U + 2 * r := by
  obtain ⟨n, zero⟩ := h.nil ξ (by simpa using h.mem 0)
  have q : 0 < r / (n + 1) / 2 := by positivity
  obtain ⟨⟨a, m⟩, best⟩ := exists_least (fun a : 𝔞 => -loss a.1 U U) 0 (fun a => neg_le_neg (l _ a.2)) q
  let S (n : ℕ) := (range (n + 1)).sup fun i => (U ⊓ U.comap a).map (ξ ^ i)
  have key (i : ℕ) : S i ∈ submodules X ∧ X.space.dim (S i ⊔ (U.map a ⊔ U)) ≤ X.space.dim (U.map a ⊔ U) + i * (r / (n + 1)) := by
    induction i with
    | zero =>
      rw [show S 0 = U ⊓ U.comap a by simp [S, Module.End.one_eq_id], sup_of_le_right (inf_le_left.trans le_sup_right)]
      exact ⟨fun g v k => ⟨mem g k.1, (congrArg (· ∈ U) (h.hom a m g trivial v)).mpr (mem g k.2)⟩, by simp⟩
    | succ i k =>
      rw [show S (i + 1) = (U ⊓ U.comap a).map (ξ ^ (i + 1)) ⊔ S i by simp only [S, range_add_one (n := i + 1), sup_insert]]
      refine ⟨Sublattice.sup_mem (map_mem (h.hom _ (h.mem i)) fun g v k => ⟨mem g k.1, (congrArg (· ∈ U) (h.hom a m g trivial v)).mpr (mem g k.2)⟩) k.1, ?_⟩
      obtain ⟨j, e⟩ := exists_pencil a (ξ ^ (i + 1)) U q
      have := best ⟨_, add_mem (nsmul_mem m j) (h.mem i)⟩
      have less : loss (ξ ^ (i + 1)) (U ⊓ U.comap a) (S i ⊔ (U.map a ⊔ U)) ≤ loss (ξ ^ (i + 1)) (U ⊓ U.comap a) (U.map a ⊔ U) :=
        sub_le_sub_left (X.space.dim_mono (inf_le_inf_left _ (Submodule.comap_mono le_sup_right))) _
      rw [loss_eq, ← sup_assoc] at less; push_cast; linarith [k.2]
  have sub {i} (l : i ≤ n + 1) : (U ⊓ U.comap a).map (ξ ^ i) ≤ S (n + 1) := le_sup (f := fun i => (U ⊓ U.comap a).map (ξ ^ i)) (mem_range_succ_iff.2 l)
  refine ⟨_, (key (n + 1)).1, Finset.sup_le ?_, ?_, ?_⟩
  · rintro i - _ ⟨v, k, rfl⟩
    obtain l | l := le_total i n
    exacts [sub (Nat.succ_le_succ l) ⟨v, k, by simp [pow_succ']⟩, by simp [pow_eq_zero_of_le l zero]]
  · linarith [l a m, loss.eq_1 a U U, X.space.dim_mono (show U ⊓ U.comap a ≤ _ from fun v k => sub (Nat.zero_le _) ⟨v, k, rfl⟩)]
  have := (key (n + 1)).2
  rw [Nat.cast_succ, mul_div_cancel₀ _ (by positivity)] at this
  linarith [l a m, loss_eq a U U, X.space.dim_mono (sup_le_sup_left (le_sup_right (a := U.map a) (b := U)) (S (n + 1)))]

variable (X 𝔞 ε m) in
structure IsEven (F : Submodule V.R X.M → ℝ) : Prop where
  modular : ∀ U ∈ submodules X, ∀ W ∈ submodules X, |F (U ⊔ W) + F (U ⊓ W) - F U - F W| ≤ ε ^ 3 * m
  near : ∀ U ∈ submodules X, ∀ W ∈ submodules X, U ≤ W → |F U - F W| ≤ X.space.dim W - X.space.dim U + ε * m
  same : ∀ a ∈ 𝔞, ∀ U ∈ submodules X, F (U.map (1 + a)) = F U

variable (X) in
def pairs (ξ : Module.End V.R X.M) : Set (Submodule V.R X.M × Submodule V.R X.M) :=
  {p | p.1 ≤ p.2 ∧ (p.1 ∈ submodules X ∧ p.1 ≤ p.1.comap ξ) ∧ p.2 ∈ submodules X ∧ p.2 ≤ p.2.comap ξ}

variable (h : AreShifts X 𝔞 ξ) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (m0 : 0 < m) (len : X.space.len ≤ m) (u : U ∈ submodules X) (u' : U' ∈ submodules X) (le : U ≤ U')
include h ε0 ε1 m0 len u u' le

theorem AreShifts.exists_le {F} (k : IsEven ε m X 𝔞 F) : ∃ p ∈ pairs X ξ, F p.1 - F p.2 ≤ F U - F U' + 60 * (ε * m) := by
  have e0 := mul_pos ε0 m0
  let d := X.space.dim
  have size (A B) : ε / m * (d A + d B) ^ 2 ∈ Set.Icc 0 (4 * (ε * m)) := ⟨by positivity, by
    grw [pow_le_pow_left₀ (add_nonneg (X.space.dim_nonneg A) (X.space.dim_nonneg B)) (add_le_add ((X.space.dim_le A).trans len) ((X.space.dim_le B).trans len))]
    apply le_of_eq; field_simp; ring⟩
  obtain ⟨⟨⟨A, B⟩, a, b, l⟩, best⟩ := exists_least (r := -m - 5 * (ε * m)) (fun p : {p : Submodule V.R X.M × _ // p.1 ∈ submodules X ∧ p.2 ∈ submodules X ∧ p.1 ≤ p.2} =>
    F p.1.1 - F p.1.2 - ε / m * (d p.1.1 + d p.1.2) ^ 2) ⟨(U, U'), u, u', le⟩ (fun ⟨(A, B), a, b, l⟩ => by
      linarith [(abs_le.1 (k.near A a B b l)).1, (size A B).2, X.space.dim_nonneg A, X.space.dim_le B]) (by positivity : 0 < ε ^ 3 * m)
  replace best {C D} (c d l) := best ⟨(C, D), c, d, l⟩
  dsimp only at best a b l
  have rigid (x) (i : x ∈ 𝔞) : loss x A A + loss x B B ≤ 2 * (ε * m) := by
    have dim (A : Submodule V.R X.M) : d (A.map (1 + x)) = d A := by
      have := dim_map_add (1 + x) A
      rwa [(LinearMap.ker_eq_bot (f := 1 + x)).2 ((Module.End.isUnit_iff _).1 (h.nil x i).isUnit_one_add).1, inf_bot_eq, X.space.dim_bot, add_zero] at this
    have eq (A : Submodule V.R X.M) : d (A.map (1 + x) ⊔ A) = d A + loss x A A ∧ d (A.map (1 + x) ⊓ A) = d A - loss x A A := by
      have : loss (1 + x) A A = loss x A A := by unfold loss; congr 2; ext v; exact and_congr_right A.add_mem_iff_right
      constructor <;> linarith [loss_eq (1 + x) A A, dim_sup (A.map (1 + x)) A, dim A]
    have hom : X.IsHom X .univ (1 + x) := fun g _ v => by simp [h.hom x i g trivial]
    have a' := map_mem hom a; have b' := map_mem hom b
    have up := best (Sublattice.sup_mem a' a) (Sublattice.sup_mem b' b) (by gcongr); have down := best (Sublattice.inf_mem a' a) (Sublattice.inf_mem b' b) (by gcongr)
    simp only [eq] at up down
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq (le_of_mul_le_mul_left ?_ (div_pos ε0 m0)) (by positivity))
    linarith [(abs_le.1 (k.modular _ a' _ a)).2, (abs_le.1 (k.modular _ b' _ b)).1, k.same x i A a, k.same x i B b, show ε / m * (2 * (ε * m)) ^ 2 = 4 * (ε ^ 3 * m) by field_simp; ring,
      (by positivity : 0 < ε ^ 3 * m)]
  have pos (x) (A : Submodule V.R X.M) : 0 ≤ loss x A A := sub_nonneg.2 (X.space.dim_mono inf_le_left)
  obtain ⟨C, c, sc, c₁, c₂⟩ := h.exists_near (r := 2 * (ε * m)) a (fun x i => by linarith [rigid x i, pos x B]) (by positivity)
  obtain ⟨D, e, sd, d₁, d₂⟩ := h.exists_near (r := 2 * (ε * m)) b (fun x i => by linarith [rigid x i, pos x A]) (by positivity)
  have cd := Sublattice.sup_mem c e
  refine ⟨(C, C ⊔ D), ⟨le_sup_left, ⟨c, sc⟩, cd, sup_le (sc.trans (Submodule.comap_mono le_sup_left)) (sd.trans (Submodule.comap_mono le_sup_right))⟩, ?_⟩
  have near {U W} (u w) := And.intro (abs_le.1 (k.near U u _ (Sublattice.sup_mem u w) le_sup_left)) (abs_le.1 (k.near W w _ (Sublattice.sup_mem u w) le_sup_right))
  linarith [mul_le_mul_of_nonneg_right (pow_le_of_le_one ε0.le ε1 three_ne_zero) m0.le, near c a, near cd b, best u u' le, (size U U').1, (size A B).2, dim_sup (C ⊔ A) (D ⊔ B), X.space.dim_mono (le_sup_right (a := C) (b := D)),
    X.space.dim_mono (show A ≤ (C ⊔ A) ⊓ (D ⊔ B) by order), X.space.dim_mono (show C ⊔ D ⊔ B ≤ C ⊔ A ⊔ (D ⊔ B) by order)]

theorem AreShifts.exists_mean [Fintype ι] [Nonempty ι] {F : ι → _} (k : ∀ i, IsEven ε m X 𝔞 (F i)) : ∃ n > 0, ∃ p : Fin n → pairs X ξ,
    ∀ i, |∑ j, (F i (p j).1.1 - F i (p j).1.2 - (F i U - F i U'))| ≤ n * (180 * Fintype.card ι * (ε * m)) := by
  have e0 := mul_pos ε0 m0
  let v (p : pairs X ξ) (i) := F i p.1.1 - F i p.1.2 - (F i U - F i U')
  have bound (p i) : |v p i| ≤ 2 * (m + ε * m) := (abs_sub ..).trans <| by
    linarith [(k i).near _ p.2.2.1.1 _ p.2.2.2.1 p.2.1, (k i).near _ u _ u' le, X.space.dim_nonneg U, X.space.dim_le U', X.space.dim_nonneg p.1.1, X.space.dim_le p.1.2]
  obtain ⟨s, s0, hs⟩ : ∃ s > (0 : ℝ), Fintype.card ι = s := ⟨_, by positivity, rfl⟩
  have step {S : ι → ℝ} {x} (x0 : 0 < x) (l : ∀ i, |S i| ≤ x) : ∃ p, ∑ i, S i * v p i ≤ 60 * (ε * m) * (s * x) := by
    have mean {f : ι → ℝ} {e} (h : ∀ i, |f i| ≤ e) : |(∑ i, S i * f i) / (s * x)| ≤ e := by
      rw [abs_div, abs_of_pos (mul_pos s0 x0), div_le_iff₀' (mul_pos s0 x0)]
      exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => (abs_mul ..).trans_le (mul_le_mul (l i) (h i) (abs_nonneg _) x0.le)).trans (by simp [hs, mul_assoc]))
    obtain ⟨p, mem, l⟩ := h.exists_le ε0 ε1 m0 len u u' le (F := fun U => (∑ i, S i * F i U) / (s * x))
      ⟨fun U u W w => by simpa [mul_sub, mul_add, sum_add_distrib, sub_div, add_div] using mean fun i => (k i).modular U u W w,
        fun U u W w l => by simpa [mul_sub, sub_div] using mean fun i => (k i).near U u W w l, fun a i U u => by simp only [(k _).same a i U u]⟩
    refine ⟨⟨p, mem⟩, (div_le_iff₀ (mul_pos s0 x0)).1 ?_⟩
    simp only [v, mul_sub, sum_sub_distrib, sub_div]; linarith
  obtain ⟨c, c0, hc⟩ : ∃ c > 0, ε * m * c = (2 * (m + ε * m)) ^ 2 := ⟨_, by positivity, mul_div_cancel₀ _ e0.ne'⟩
  have each {S : ι → ℝ} {x} (x0 : 0 < x) (l : ∑ i, S i ^ 2 ≤ x ^ 2) (i) : |S i| ≤ x := abs_le_of_sq_le_sq ((single_le_sum (fun i _ => sq_nonneg (S i)) (mem_univ i)).trans l) x0.le
  have all (n : ℕ) : ∃ p : Fin n → pairs X ξ, ∑ i, (∑ j, v (p j) i) ^ 2 ≤ (c + n * (120 * s * (ε * m))) ^ 2 := by
    induction n with
    | zero => exact ⟨![], by simp [sq_nonneg]⟩
    | succ n k =>
      obtain ⟨p, l⟩ := k; obtain ⟨q, k⟩ := step (by positivity) (each (by positivity) l)
      have := sum_le_card_nsmul univ _ _ fun i _ => sq_le_sq.2 ((bound q i).trans (le_abs_self _))
      refine ⟨Fin.snoc p q, ?_⟩
      simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, add_sq (Finset.sum ..), sum_add_distrib, mul_assoc (2 : ℝ), ← mul_sum, card_univ, nsmul_eq_mul, hs, ← hc] at this ⊢
      push_cast; linarith [(by positivity : 0 ≤ s * (ε * m * c)), (by positivity : 0 ≤ n * (s * (ε * m)) ^ 2), sq_nonneg (s * (ε * m))]
  obtain ⟨n, big⟩ := exists_nat_gt (c / (60 * s * (ε * m))); obtain ⟨p, l⟩ := all n
  refine ⟨n, Nat.cast_pos.1 (big.trans' (by positivity)), p, fun i => (each (by positivity) l i).trans ?_⟩
  rw [div_lt_iff₀ (by positivity)] at big; rw [hs]; linarith

end FormsAsCovers.Summit.Far.Cone
