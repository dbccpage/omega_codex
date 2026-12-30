import Gln.GaussianModel.AllRanks.Weight.LetterTraps
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Defs

noncomputable section

namespace Grand.Weight

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms FunField Filter Finset Topology
open scoped NNReal

variable {E : Type} [VField E] {G : Maass.HaarGroup} {F : FunField (lin E) G} {r s m D D' η τ : ℝ}

theorem exists_disjoint_copies {α γ : Type*} [MulAction 𝔖 α] [MulAction 𝔖 γ] [Nominal α] [Nominal γ] (x : α) (z : γ) :
    ∃ (R : Set Site) (g : ℕ → 𝔖), Lies R x ∧ Pairwise (fun a b => Disjoint (g a '' R) (g b '' R)) ∧ ∀ a, g a • x ⫫ z := by
  obtain ⟨f, l⟩ := exists_frame x
  obtain ⟨a, p, o⟩ := Frame.exists_family ℕ z
  choose g e using fun i => Frame.exists_smul_eq f (a i)
  have k i : g i '' Set.range f = Set.range (a i) := by rw [← e, ← Set.range_comp]; rfl
  refine ⟨_, g, l, fun i j n => ?_, fun i => ((k i ▸ l.image (g i)).of_frame (o i).symm).symm⟩
  simpa only [k, Set.disjoint_range_iff] using Frame.apart_frame.1 (p n)

theorem traps_pow {M : Letter F} {k : 𝒪 E} (z : HasZeros F.var ⊤ M.B (F.emb (ran (M.op * k : E))) m D) (p : 0 ≤ η)
    (h : η ≤ v ((M.op * (1 - k) : 𝒪 E) : E)) {n i : ℕ} (l : s < (i + 1) * η) (hr : r ≤ n * m - i * D) (hD : n * D ≤ D') :
    (M.word ^ n).Traps r D' (fun _ => s) 0 := by
  obtain ⟨R, g, o, d, -⟩ := exists_disjoint_copies (M, k) ()
  have ap {a b} (n : a ≠ b) : (g a • M, g a • k) ⫫ (g b • M, g b • k) := (o.image (g a)).apart (o.image (g b)) (d n)
  let Y a := perm (g a) (ran (M.op * k : E))
  have key n : ∃ P : Letter F, P.word = M.word ^ n ∧ P.B = (range n).sup (fun a => perm (g a) M.B) ∧ (∀ a ≥ n, P ⫫ (g a • M, g a • k)) ∧ ∀ t : ℕ, ∃ K : 𝒪 E,
      (∀ a ≥ n, K ⫫ (g a • M, g a • k)) ∧ ran ((P.op * K : 𝒪 E) : E) ≤ sorted Y n t ∧ ((n + 1 - t) * η : ℝ) ≤ v ((P.op * (1 - K) : 𝒪 E) : E) := by
    induction n with
    | zero =>
      refine ⟨_, Word.one_def.symm, rfl, fun _ _ => Letter.apart (by simp) (by simp), ?_⟩
      rintro (_ | t)
      · exact ⟨1, by simp⟩
      exact ⟨0, by simp, by simp, le_v_of_le (s := 0) (𝒪.v_nonneg _) (by push_cast; nlinarith [t.cast_nonneg (α := ℝ)])⟩
    | succ n ih =>
      obtain ⟨P, w, b, o, K⟩ := ih
      have ap a (l : n + 1 ≤ a) := prod_apart.1 (ap (Nat.ne_of_lt l))
      obtain ⟨oP, _⟩ := apart_prod.1 (o n le_rfl)
      refine ⟨P.mul (g n • M) oP, by simp [Word.word_mul, w, pow_succ], by simp [range_add_one, b, smul_eq_perm, sup_comm],
        fun a l => Letter.mul_apart (o a (by omega)) (ap a l).1, ?_⟩
      rintro (_ | t)
      · exact ⟨1, by simp⟩
      obtain ⟨A, oA, rA, vA⟩ := K t
      obtain ⟨B, oB, rB, vB⟩ := K (t + 1)
      obtain ⟨a, _⟩ := apart_prod.1 (oA n le_rfl)
      obtain ⟨b, -⟩ := apart_prod.1 (oB n le_rfl)
      have e (A B : 𝒪 E) (a : A ⫫ g n • M) (b : B ⫫ g n • M) : P.op * (g n • M).op * (A * g n • k + B * (1 - g n • k)) =
          P.op * A * g n • (M.op * k) + P.op * B * g n • (M.op * (1 - k)) := by
        rw [mul_add, (Letter.op_apart a.symm).comm.mul_mul_mul_comm, (Letter.op_apart b.symm).comm.mul_mul_mul_comm]; simp [smul_sub]
      refine ⟨A * g n • k + B * (1 - g n • k), fun a l => ?_, ?_, ?_⟩
      · have := oA a (by omega); have := oB a (by omega); have := (ap a l).2; apart
      · rw [Letter.mul_op, e A B a b, sorted_succ]
        refine ran_add_le (le_sup_of_le_right (le_inf ((ran_mul_le ..).trans rA) ?_)) (le_sup_of_le_left ((ran_mul_le ..).trans rB))
        have c : P.op * A ⫫ (g n • M).op * g n • k := by apart
        rw [smul_mul', ← Letter.smul_op, c.comm.eq]
        exact (ran_mul_le ..).trans (by simp only [Y, perm_ran, smul_mul']; rfl)
      · rw [show 1 - (A * g n • k + B * (1 - g n • k)) = (1 - A) * g n • k + (1 - B) * (1 - g n • k) by noncomm_ring, Letter.mul_op,
          e _ _ (sub_apart one_apart a) (sub_apart one_apart b)]
        exact le_v_add (le_v_mul_of_le (s' := 0) vA (𝒪.v_nonneg _) (by push_cast; linarith))
          (le_v_mul_of_le vB (h.trans (v_smul (g n) _).ge) (by push_cast; linarith))
  obtain ⟨P, w, b, -, K⟩ := key n
  obtain ⟨K, y, q⟩ : ∃ K : 𝒪 E, ran ((P.op * K : 𝒪 E) : E) ≤ sorted Y n (n - i) ∧ ((i + 1) * η : ℝ) ≤ v ((P.op * (1 - K) : 𝒪 E) : E) := by
    obtain u | u := le_total n i
    · exact ⟨1, by simp [u]⟩
    exact (K (n - i)).imp fun K h => ⟨h.2.1, le_v_of_le h.2.2 (by push_cast [u]; linarith)⟩
  have oY : On R (ran (M.op * k : E)) := on_ran (o.of (by simp +contextual [Letter.ext_iff, ← 𝒪.coe_smul]))
  rw [sorted_eq_atLeast fun a _ b _ n => On.indep (On.image oY (g a)) (On.image oY (g b)) (d n)] at y
  have z := z.pow M.bdl M.ne_top (FunField.on_iff_lies.2 (o.of (by simp +contextual [Letter.ext_iff]))) (F.emb.on oY) d n i
  rw [← w]
  rw [← b] at z
  replace y := F.emb.mono y
  simp only [Hom.map_atLeast, Y, F.emb.map_perm] at y
  refine ⟨K, z.mono P.bdl (Class.top _) P.ne_top.lt_top (F.const_emb _) y hr hD, fun x => ?_⟩
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  rw [cdf, y.rksQuot_space, rksQuot_eq_zero (q.trans (y.hom.v_map _).ge) l, zero_div]

theorem tracks_pow (Q : Word F) : Tracks (fun j => Q ^ ⌊j⌋₊) Q.exponent := by
  obtain ⟨r, b⟩ := Q.exists_bounded
  have u x : Q.exponent x ≤ r := by simpa using b.exponent_le (ε := 0) (s := r) (x := x) (by simp [b.cdf_eq_one]) one_pos
  have k {ε η : ℝ} (p : 0 < ε) (q : 0 < η) : ∀ᶠ j : ℝ in atTop, 0 < j ∧ r ≤ j * (ε / 2) ∧ ⌊j⌋₊ * r ^ 2 / (j * (ε / 2)) ^ 2 ≤ η := by
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (r / (ε / 2)), eventually_ge_atTop (r ^ 2 / (η * (ε / 2) ^ 2))] with j a b c
    rw [div_le_iff₀ (by positivity)] at b c ⊢
    exact ⟨a, b, by grw [Nat.floor_le a.le, c]; linarith⟩
  refine ⟨⟨r, (eventually_ge_atTop 0).mono fun j l => (b.pow _).mono (mul_le_mul_of_nonneg_right (Nat.floor_le l) b.nonneg)⟩,
    fun p q => ?_, fun p q => ?_⟩ <;> filter_upwards [k p q] with j ⟨a, c, d⟩ x <;> have := b.cdf_pow (mul_pos a (half_pos p)) ⌊j⌋₊ x <;>
    have n := Word.exponent_nonneg (Q := Q) (x := x)
  · exact (Word.cdf_mono (by nlinarith [u x, Nat.lt_floor_add_one j])).trans (this.1.trans d)
  · exact (sub_le_comm.1 (this.2.trans d)).trans (Word.cdf_mono (by nlinarith [Nat.floor_le a.le]))

theorem hasElementaryDivisorBound_pow {M : Letter F} {k : 𝒪 E} (z : HasZeros F.var ⊤ M.B (F.emb (ran (M.op * k : E))) m D) (p : 0 < η)
    (h : η ≤ v ((M.op * (1 - k) : 𝒪 E) : E)) (t : 0 < τ) (l : r < m - τ * D) : HasElementaryDivisorBound (fun j => M.word ^ ⌊j⌋₊) (fun _ => τ * η) r := by
  refine ⟨D, fun ε δ e q => ?_⟩
  filter_upwards [eventually_gt_atTop 0, (tendsto_nat_floor_div_atTop.mul_const m).eventually_const_lt (u := r + τ * D) (by linarith)] with j a b
  rw [div_mul_eq_mul_div, lt_div_iff₀ a] at b
  exact (traps_pow z p.le h (s := j * (τ * η - ε)) (i := ⌊j * τ⌋₊) (by nlinarith [Nat.lt_floor_add_one (j * τ)])
    (by nlinarith [Nat.floor_le (mul_pos a t).le, z.nonneg]) (mul_le_mul_of_nonneg_right (Nat.floor_le a.le) z.nonneg)).mono le_rfl (fun _ => le_rfl) q.le

section
variable (S : F.System)

def source : E := (exists_int_idem S.N).choose

theorem source_spec : 0 ≤ v (source S) ∧ source S * source S = source S ∧ ran (source S) = S.N := (exists_int_idem S.N).choose_spec

theorem isCompl_source : IsCompl (F.emb S.N) (F.emb (ran (1 - source S))) := by
  obtain ⟨-, i, e⟩ := source_spec S
  have t : ran (source S) ⊔ ran (1 - source S) = ⊤ := top_unique (ran_one (E := E) ▸ ran_le_sup.2 ⟨1, 1, by simp⟩)
  have b := rk_sup_add_inf (ran (source S)) (ran (1 - source S))
  simp [t, rank_one_sub i] at b
  exact .of_eq (by rw [← Hom.map_inf, ← e, b]; simp) (by rw [← Hom.map_sup, ← e, t]; simp)

theorem corank_source : 1 - rk (S.B ⊔ F.emb (ran (1 - source S))) = S.unit := by
  have := rk_sup_add_inf S.B (F.emb (ran (1 - source S)))
  obtain ⟨-, i, e⟩ := source_spec S
  simp [((isCompl_source S).disjoint.mono_left S.lt.le).eq_bot, rank_one_sub i] at this
  rw [this, System.unit, ← e, rk_ran]; ring

def letter : Letter F := .plain (S.B ⊔ F.emb (ran (1 - source S))) (Class.sup _ S.bdl (F.bundle_emb _)) (corank_pos.1 (corank_source S ▸ S.unit_pos))

@[simp] theorem deg_letter : (letter S).word.deg = S.deg := by
  obtain ⟨-, i, e⟩ := source_spec S
  refine congrArg₂ (· / ·) (le_antisymm ?_ ?_) (corank_source S)
  · exact (le_add_of_nonneg_right (F.var.ht_nonneg (Class.inf _ S.bdl (F.bundle_emb _)))).trans ((F.var.ht_sup_inf S.bdl (F.bundle_emb _)).trans (by simp))
  · simpa [letter, imageBy_sup, mul_sub, i, imageBy_of_le _ i (e ▸ S.lt.le)] using ht_imageBy_le (letter S).bdl (source S)

theorem rksQuot_letter {E' : Type} [VField E'] (y : F.VPoint E') {a : E} (l : ran a ≤ S.N) :
    rksQuot s (y.pt (letter S).B) (y.hom a) = rksQuot s (y.pt S.B) (y.hom a) := by
  obtain ⟨u, i, e⟩ := source_spec S
  obtain ⟨p, h⟩ := exists_projAlong (y.pt S.B)
  obtain ⟨q, k⟩ := exists_projAlong (y.pt (letter S).B)
  have := h.ran_le.1 (y.ran_mul_le (c := source S) (by simp [letter, imageBy_sup, mul_sub, i, imageBy_of_le _ i (e ▸ S.lt.le)]) k.ker.le)
  simp only [mul_sub, mul_one, sub_eq_zero] at this
  refine (rksQuot_anti (y.pt.mono le_sup_left) ..).antisymm ?_
  rw [h.rksQuot]; nth_rw 1 [← (ran_le_idem i).1 (l.trans e.ge)]; rw [map_mul, ← mul_assoc, this, mul_assoc, mul_assoc]
  exact (rks_int_mul_le h.int ..).trans ((rks_int_mul_le (by simpa) ..).trans (k.rksQuot ..).ge)

end

def power (j : ℝ) (σ : F.System →₀ ℝ≥0) : Word F := σ.prod fun S r => (letter S).word ^ ⌊j * r⌋₊

variable {σ σ' : F.System →₀ ℝ≥0} {j : ℝ}

@[simp] theorem sys_power : (power j σ).sys = power j σ := by simp only [power, map_finsuppProd, map_pow]; rfl

theorem power_add (p : 0 ≤ j) : power j σ * power j σ' ∣ power j (σ + σ') := by
  classical
  unfold power
  rw [σ.prod_of_support_subset (subset_union_left (s₂ := σ'.support)), σ'.prod_of_support_subset (subset_union_right (s₁ := σ.support)),
    Finsupp.prod_of_support_subset _ Finsupp.support_add, ← prod_mul_distrib]
  · refine prod_dvd_prod_of_dvd _ _ fun S _ => ?_
    rw [← pow_add, Finsupp.add_apply, NNReal.coe_add, mul_add]
    exact pow_dvd_pow _ (Nat.le_floor (by push_cast; gcongr <;> exact Nat.floor_le (by positivity)))
  all_goals simp

theorem power_mono (p : 0 ≤ j) (l : σ ≤ σ') : power j σ ∣ power j σ' := by
  obtain ⟨_, rfl⟩ := exists_add_of_le l
  exact dvd_of_mul_right_dvd (power_add p)

theorem tendsto_deg_power (σ : F.System →₀ ℝ≥0) : Tendsto (fun j => (power j σ).deg / j) atTop (𝓝 (F.cappedLattices.degree σ)) := by
  classical
  change Tendsto (fun j => (∏ S ∈ σ.support, _ : Word F).deg / j) atTop (𝓝 (∑ S ∈ σ.support, σ S * S.deg))
  induction σ.support using Finset.induction with
  | empty => simp
  | insert S s n k => simpa [n, add_div, mul_div_right_comm] using ((tendsto_nat_floor_mul_div_atTop (σ S).coe_nonneg).congr
      fun j => by rw [mul_comm]).mul_const S.deg |>.add k

structure Model (M : ℝ → Word F) (σ : F.System →₀ ℝ≥0) (f : C(F.Space, ℝ)) (t : Set F.Space → ℝ) : Prop where
  sys : ∀ᶠ j in atTop, (M j).sys ∣ power j σ
  tracks : Tracks M f
  existsElementaryDivisorBound {Z r} : r < t Z → ∃ φ : C(F.Space, ℝ), (∀ x ∉ Z, 0 < φ x) ∧ HasElementaryDivisorBound M (f + φ) r

namespace Model

variable {M N : ℝ → Word F} {f f' : C(F.Space, ℝ)} {t t' : Set F.Space → ℝ}

theorem plain (s : ∀ j, (M j).sys ∣ power j σ) (h : Tracks M f) : Model M σ f 0 :=
  ⟨.of_forall s, h, fun l => ⟨1, by simp, HasElementaryDivisorBound.zero.mono (fun _ => le_rfl) l.le⟩⟩

theorem pad (h : Model M σ f t) (l : σ ≤ σ') : ∃ N, Model N σ' f t ∧ ∀ j, (N j).sys = power j σ' := by
  have s : ∀ᶠ j in atTop, ∃ P, power j σ' = (M j).sys * P := by
    filter_upwards [h.sys, eventually_ge_atTop 0] with j a b using a.trans (power_mono b l)
  obtain ⟨P, e⟩ := s.choice
  have : ∀ j, ∃ N : Word F, N.sys = power j σ' ∧ (power j σ' = (M j).sys * P j → N = M j * (P j).sys) := fun j => by
    by_cases e : power j σ' = (M j).sys * P j
    exacts [⟨_, by simpa using congrArg Word.sys e.symm, fun _ => rfl⟩, ⟨_, sys_power, fun h => (e h).elim⟩]
  choose N s n using this
  replace e := e.mono n
  have a := h.tracks.mul (.plain P)
  refine ⟨N, ⟨by simp [s], ⟨a.bounded.imp fun _ k => ?_, fun p q => ?_, fun p q => ?_⟩, fun l => ?_⟩, s⟩
  · filter_upwards [e, k] with j e k using e ▸ k
  · filter_upwards [e, a.low p q] with j e k using by simpa [e] using k
  · filter_upwards [e, a.high p q] with j e k using by simpa [e] using k
  exact (h.existsElementaryDivisorBound l).imp fun φ k => ⟨k.1, (k.2.mul .zero h.tracks (.plain P)).imp fun D k ε η p q => by
    filter_upwards [e, k p q] with j e k using by simpa [e] using k⟩

theorem mul (h : Model M σ f t) (k : Model N σ' f' t') : Model (M * N) (σ + σ') (f + f') (t + t') := by
  refine ⟨?_, h.tracks.mul k.tracks, fun {Z r} l => ?_⟩
  · filter_upwards [h.sys, k.sys, eventually_ge_atTop 0] with j a b p using by simpa using (mul_dvd_mul a b).trans (power_add p)
  obtain ⟨s, a, b⟩ := exists_between (sub_lt_iff_lt_add.2 l)
  obtain ⟨φ, p, u⟩ := h.existsElementaryDivisorBound b
  obtain ⟨φ', q, w⟩ := k.existsElementaryDivisorBound (sub_lt_comm.1 a)
  exact ⟨φ ⊓ φ', fun x m => lt_min (p x m) (q x m), add_sub_cancel s r ▸
    HasElementaryDivisorBound.mul (χ := φ ⊓ φ') (u.mono (by simp) le_rfl) (w.mono (by simp) le_rfl) h.tracks k.tracks⟩

theorem smul (h : Model M σ f t) (c : ℝ≥0) : ∃ N, Model N (c • σ) (c • f) (c • t) := by
  obtain rfl | p := eq_zero_or_pos c
  · exact ⟨_, by simpa using plain (f := 0) (σ := 0) (by simp) (.plain (1 : ℝ → Word F))⟩
  replace p := NNReal.coe_pos.2 p
  refine ⟨_, ?_, h.tracks.scale p, fun {Z r} l => ?_⟩
  · filter_upwards [(tendsto_id.atTop_mul_const p).eventually h.sys] with j d
    rw [power, Finsupp.prod_of_support_subset _ Finsupp.support_smul _ (by simp)]
    simpa [power, Finsupp.prod, mul_assoc] using d
  obtain ⟨φ, q, u⟩ := h.existsElementaryDivisorBound ((div_lt_iff₀' p).2 l)
  exact ⟨c • φ, fun x m => mul_pos p (q x m), (u.scale p).mono (fun x => (mul_add ..).ge) (mul_div_cancel₀ _ p.ne').ge⟩

theorem inf (h : Model M σ f t) (k : Model N σ' f' t') : ∃ L, Model L (σ ⊔ σ') (f ⊓ f') (CappedLatticeSystems.minTrap f f' t ⊔ CappedLatticeSystems.minTrap f' f t') := by
  have key {M N L σ f f' t t' Z r} (h : Model (F := F) M σ f t) (k : Model N σ f' t') (e : ∀ j, (M j).Row (N j) (L j)) (l : r < CappedLatticeSystems.minTrap f f' t Z) :
      ∃ φ : C(F.Space, ℝ), (∀ x ∉ Z, 0 < φ x) ∧ HasElementaryDivisorBound L (⇑(f ⊓ f') + ⇑φ) r := by
    unfold CappedLatticeSystems.minTrap at l; split_ifs at l with s
    swap; exact ⟨1, by simp, HasElementaryDivisorBound.zero.mono (fun _ => le_rfl) l.le⟩
    obtain ⟨φ, p, u⟩ := h.existsElementaryDivisorBound l
    refine ⟨(f + φ) ⊓ f' - f ⊓ f', fun x m => ?_, (u.row k.tracks e).mono (by simp) le_rfl⟩
    simpa [p x m] using mt (@s x) m
  obtain ⟨M, h, a⟩ := h.pad (le_sup_left (b := σ'))
  obtain ⟨N, k, b⟩ := k.pad (le_sup_right (a := σ))
  choose L e using fun j => Word.exists_row ((b j).trans (a j).symm)
  exact ⟨L, by simp [(e _).sys_eq, a], h.tracks.row k.tracks e, fun l => (lt_max_iff.1 l).elim (key h k e) (inf_comm f f' ▸ key k h fun j => (e j).symm)⟩

variable [HasPure E]

theorem const (σ : F.System →₀ ℝ≥0) {c : ℝ} (p : 0 ≤ c) : ∃ M, Model M σ (.const _ c) 0 := by
  choose a w using fun j : ℝ => HasPure.out (F := E) (|j| * c)
  have u j := (w j).mono (r := 0) (by positivity) le_rfl
  exact ⟨fun j => Letter.word ⟨⊥, .mk (a j) (u j).le, Class.bot _, corank_pos.1 (by simp), _, u j⟩,
    plain (fun _ => one_dvd _) (.pure fun j l => ⟨_, rfl, show Within _ _ (a j) by simpa [abs_of_pos l] using w j⟩)⟩

theorem basic (b : F.Capped) : ∃ M, Model M (.single b.sys 1) (F.cappedLattices.fn b) (F.cappedLattices.trap b) := by
  obtain ⟨S, a, η, l, p⟩ := b
  obtain ⟨π, w⟩ := HasPure.out (F := E) η
  obtain ⟨d, h⟩ := exists_isRow (a : E) π
  have u : Within 0 η d := by simpa [p.le] using h.within (r := 0) (by simp) w
  let M : Letter F := ⟨(letter S).B, .mk d u.le, (letter S).bdl, (letter S).ne_top, _, u⟩
  refine ⟨_, .of_forall fun j => dvd_of_eq (by simp [power]; rfl), (tracks_pow M.word).congr fun x => ?_, fun {Z r} q => ?_⟩
  · obtain ⟨_, _, y, rfl⟩ := x.exists_point
    have : lenQuot η (y.pt M.B) (y.hom d) = lenQuot η (y.pt S.B) (y.hom a) := by
      simp only [lenQuot, MeasureTheory.integral_Ioc_eq_integral_Ioo, ← rksQuot_letter S y l]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s m => le_antisymm ?_ (rksQuot_le_of_divides (h.left.map _) ..)
      simpa [rksQuot_eq_zero (y.hom.within_map.2 w).le m.2] using rksQuot_le_of_isRow (h.map y.hom) s (y.pt M.B)
    rw [Word.exponent_word, show (M.op : E) = d from rfl, colen_eq (y.hom.within_map.2 u) p.le, this, y.pt.rk_eq,
      show 1 - rk M.B = _ from corank_source S]
    simp [System.exponent_apply, sub_div, S.unit_pos.ne']
  obtain ⟨_, rfl | ⟨Y, m, D, τ, z, y, t, s, rfl⟩, q⟩ := exists_lt_of_lt_csSup (Set.insert_nonempty ..) q
  · exact ⟨1, by simp, HasElementaryDivisorBound.zero.mono (fun _ => le_rfl) q.le⟩
  obtain ⟨c, vc, e⟩ := h.left
  obtain ⟨x, x', vx, vx', e'⟩ := h.span
  have e : d * (c * x) = a * x := by rw [e, mul_assoc]
  refine ⟨.const _ (τ * η) - S.exponent a η, fun x m => by simpa using mt (@s x) m,
    (hasElementaryDivisorBound_pow (M := M) (k := .mk (c * x) (v_mul_nonneg vc vx)) ?_ p ?_ t q).mono (by simp) le_rfl⟩
  · exact M.zeros_mono (HasZeros.compl z S.bdl (F.const_emb _) S.lt (F.const_emb _) (isCompl_source S))
      (le_sup_of_le_left (F.emb.mono ((congrArg ran e).trans_le ((ran_mul_le ..).trans y))))
  · change _ ≤ v (d * (1 - c * x))
    rw [mul_sub, e, mul_one, e', add_sub_cancel_left]; exact w.le.trans (v_le_mul_right vx' _)

end Model

theorem exists_model [HasPure E] {σ f t} (h : F.cappedLattices.Has σ f t) : ∃ c M, Model M σ (f + .const _ c) t := by
  have up {σ f t c M} (h : Model (F := F) M σ (f + .const _ c) t) {c'} (l : c ≤ c') : ∃ N, Model N σ (f + .const _ c') t := by
    obtain ⟨N, k⟩ := Model.const (F := F) 0 (sub_nonneg.2 l)
    exact ⟨M * N, by convert h.mul k using 1 <;> ext <;> simp⟩
  induction h with
  | plain σ c => exact ⟨-c, Model.const σ (add_neg_cancel c).ge⟩
  | basic b => exact ⟨0, by simpa using Model.basic b⟩
  | add _ _ h k =>
    obtain ⟨c, M, h⟩ := h
    obtain ⟨c', N, k⟩ := k
    exact ⟨c + c', M * N, by convert h.mul k using 1; ext; dsimp; ring⟩
  | smul a _ h =>
    obtain ⟨c, M, h⟩ := h
    exact ⟨a * c, (h.smul a).imp fun _ h => by rwa [smul_add] at h⟩
  | inf _ _ h k =>
    obtain ⟨c, M, h⟩ := h
    obtain ⟨c', N, k⟩ := k
    obtain ⟨M, h⟩ := up h (le_max_left c c')
    obtain ⟨N, k⟩ := up k (le_max_right c c')
    have e (f g : C(F.Space, ℝ)) c : CappedLatticeSystems.minTrap (f + .const _ c) (g + .const _ c) = CappedLatticeSystems.minTrap f g := by
      classical exact funext₂ fun _ _ => if_congr (by simp) rfl rfl
    exact ⟨max c c', (h.inf k).imp fun _ h => by rw [e, e] at h; convert h using 1; ext; simp [min_add_add_right]⟩

end Grand.Weight
