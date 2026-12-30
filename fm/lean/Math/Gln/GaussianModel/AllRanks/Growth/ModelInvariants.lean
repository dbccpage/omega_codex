import Gln.GaussianModel.AllRanks.AmbientModel.MixtureInvarianceVote
import Gln.GaussianModel.AllRanks.AmbientModel.ErrorTermRules

noncomputable section

namespace Grand.Growth

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Finset

variable {k Ω Ω' : Lin} [Tensor k] [Tensor Ω] [Tensor Ω'] [Complete Ω] [Complete Ω'] {B B' Λ Λ' ι κ : Type} [Finite ι] [Finite κ] {ε w h : ℝ}

variable (k B Λ ι) in
def Values : Type 1 := ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω], SitedFieldEmbedding k Ω → (B → Λ → Ω.Sub Unit) → Ω.Sub ι

structure Uses (s : Finset (B × Λ)) (w : ℝ) (P : Layout B Λ) : Prop where
  mem (x : P.Slots) : (P.kind (P.frame x), P.label x) ∈ s
  card_le : Fintype.card P.Slots ≤ w

theorem Uses.mono {s t : Finset (B × Λ)} {w' P} (u : Uses s w P) (l : s ⊆ t) (l' : w ≤ w') : Uses t w' P := ⟨fun x => l (u.mem x), u.card_le.trans l'⟩

theorem Uses.sum {s : Finset (B × Λ)} {w' P Q} (u : Uses s w P) (v : Uses s w' Q) : Uses s (w + w') (P.sum Q) :=
  ⟨fun | .inl x => u.mem x | .inr x => v.mem x, by simpa using add_le_add u.card_le v.card_le⟩

theorem Uses.nonneg {s : Finset (B × Λ)} {P} (u : Uses s w P) : 0 ≤ w := (Nat.cast_nonneg _).trans u.card_le

theorem Uses.sum_le {s : Finset (B × Λ)} {P} (u : Uses s w P) {f : P.Slots → ℝ} (z : 0 ≤ h) (l : ∀ x, f x ≤ h) : ∑ x, f x ≤ w * h :=
  (sum_le_sum fun x _ => l x).trans (by simpa using mul_le_mul_of_nonneg_right u.card_le z)

variable (k B Λ ι) in
structure Rule where
  val : Values k B Λ ι
  labels : Finset (B × Λ)
  sites : Set Site
  countable : sites.Countable
  on_val {Ω : Lin} [Tensor Ω] [Complete Ω] (j : SitedFieldEmbedding k Ω) (T) : On sites (val j T)
  near : ∃ C : ℝ, ∀ m ≥ (1 : ℝ), ∃ e : Formula k B Λ ι, Uses labels (C * m ^ 5) e.toLayout ∧
    ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] (j : SitedFieldEmbedding k Ω) (T), e.gap j T (val j T) ≤ m⁻¹

structure Approx (Y : Rule k B Λ ι) (ε w : ℝ) extends Formula k B Λ ι where
  uses : Uses Y.labels w toLayout
  gap_le {Ω : Lin} [Tensor Ω] [Complete Ω] (j : SitedFieldEmbedding k Ω) (T) : toFormula.gap j T (Y.val j T) ≤ ε

namespace Rule

variable (Y Y' : Rule k B Λ ι) (j : SitedFieldEmbedding k Ω) (T : B → Λ → Ω.Sub Unit)

theorem eventually_approx : ∀ᶠ m : ℝ in atTop, Nonempty (Approx Y m⁻¹ (m ^ 6)) := by
  obtain ⟨C, h⟩ := Y.near
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop C] with m o l
  obtain ⟨e, u, g⟩ := h m o
  exact ⟨e, u.mono le_rfl (by rw [pow_succ' m 5]; gcongr), g⟩

theorem exists_approx (p : 0 < ε) : ∃ w, Nonempty (Approx Y ε w) :=
  let ⟨_, ⟨A⟩, l⟩ := (Y.eventually_approx.and (tendsto_inv_atTop_zero.eventually_le_const p)).exists
  ⟨_, A.toFormula, A.uses, fun j T => (A.gap_le j T).trans l⟩

variable {Y j T} in
theorem eq_val {X} (h : ∀ ε w (A : Approx Y ε w), A.gap j T X ≤ ε) : X = Y.val j T := eq_of_forall_dist_le fun ε p => by
  obtain ⟨w, ⟨A⟩⟩ := Y.exists_approx (half_pos p)
  linarith [A.dist_le_gap j T X (Y.val j T), h _ _ A, A.gap_le j T]

theorem invariants_val : invariants j T (Y.val j T) := fun _ p =>
  let ⟨_, ⟨A⟩⟩ := Y.exists_approx (half_pos p); ⟨_, (A.gap_le j T).trans_lt (half_lt_self p)⟩

theorem val_map (i : SitedFieldEmbedding Ω Ω') : i (Y.val j T) = Y.val (i.comp j) fun b l => i (T b l) :=
  eq_val fun _ _ A => (A.gap_emb j T _ i).trans_le (A.gap_le j T)

variable {j T} in
theorem emb_val {j' : SitedFieldEmbedding k Ω'} {T'} (h : SameCounts j T j' T') : h.emb (Y.val j T) = Y.val j' T' :=
  eq_val fun _ _ A => (h.gap_emb (Y.invariants_val j T) _).trans_le (A.gap_le j T)

variable {T} in
theorem val_of_alike {T'} (h : ∀ b, Alike (T b) (T' b)) : Y.val j T = Y.val j T' :=
  eq_val fun _ _ A => A.gap_eq_of_alike j h _ ▸ A.gap_le j T

theorem ultralimit_val_eq_val_comp (𝒰 : Ultrafilter ℕ) (T : ℕ → B → Λ → Ω.Sub Unit) :
    (ulim 𝒰 fun i => Y.val j (T i)) = Y.val ((udiag 𝒰 Ω).comp j) fun b l => ulim 𝒰 (T · b l) :=
  eq_val fun _ _ A => le_of_tendsto' (A.tendsto_gap 𝒰 (fun _ => j) T _) fun _ => A.gap_le j _

@[simps] def const (X : k.Sub ι) : Rule k B Λ ι where
  val _ _ _ j _ := j X
  labels := ∅
  sites := (exists_on X).choose
  countable := (exists_on X).choose_spec.1
  on_val j _ := j.on (exists_on X).choose_spec.2
  near := ⟨0, fun m o => ⟨.const X, ⟨nofun, by simp⟩, fun _ _ => by simp; linarith⟩⟩

open Classical in
@[simps] protected def inf : Rule k B Λ ι where
  val _ _ _ j T := Y.val j T ⊓ Y'.val j T
  labels := Y.labels ∪ Y'.labels
  sites := Y.sites ∪ Y'.sites
  countable := Y.countable.union Y'.countable
  on_val j T := (On _).inf (On.inl (Y.on_val j T)) (On.inr (Y'.on_val j T))
  near := by
    obtain ⟨⟨C, h⟩, C', h'⟩ := And.intro Y.near Y'.near
    refine ⟨32 * (C + C'), fun m o => ?_⟩
    obtain ⟨e, u, a⟩ := h (2 * m) (by linarith)
    obtain ⟨e', u', b⟩ := h' (2 * m) (by linarith)
    exact ⟨e.inf e', ((u.mono subset_union_left le_rfl).sum (u'.mono subset_union_right le_rfl)).mono le_rfl (by linarith),
      fun j T => (e.gap_inf_le ..).trans ((add_le_add (a j T) (b j T)).trans_eq (by ring))⟩

@[simps] protected def map (f : Mat ι κ) : Rule k B Λ κ :=
  ⟨fun _ _ _ j T => (Y.val j T).map f, Y.labels, Y.sites, Y.countable, fun j T => (On _).map (Y.on_val j T),
    Y.near.imp fun _ h m o => let ⟨e, u, a⟩ := h m o; ⟨e.map f, u, fun j T => (e.gap_map_le ..).trans (a j T)⟩⟩

@[simps] protected def comap (f : Mat κ ι) : Rule k B Λ κ :=
  ⟨fun _ _ _ j T => (Y.val j T).comap f, Y.labels, Y.sites, Y.countable, fun j T => (On _).comap (Y.on_val j T),
    Y.near.imp fun _ h m o => let ⟨e, u, a⟩ := h m o; ⟨e.comap f, u, fun j T => (e.gap_comap_le ..).trans (a j T)⟩⟩

@[simps] def move (g : Equiv.Perm Site) : Rule k B Λ ι :=
  ⟨fun _ _ _ j T => perm g (Y.val j T), Y.labels, g '' Y.sites, Y.countable.image g, fun j T => On.image (Y.on_val j T) g,
    Y.near.imp fun _ h m o => let ⟨e, u, a⟩ := h m o; ⟨e.move g, u, fun j T => (e.gap_move ..).trans_le (a j T)⟩⟩

open Classical in
@[simps] def relabel (f : B → B') (h : Λ → Λ') : Rule k B' Λ' ι :=
  ⟨fun _ _ _ j T => Y.val j fun b l => T (f b) (h l), Y.labels.image (Prod.map f h), Y.sites, Y.countable, fun j _ => Y.on_val j _,
    Y.near.imp fun _ a m o => let ⟨e, u, a⟩ := a m o; ⟨e.relabel f fun _ => h, ⟨fun x => mem_image_of_mem (Prod.map f h) (u.mem x), u.card_le⟩,
      fun j T => by rw [e.gap_relabel]; exact a j _⟩⟩

end Rule

def Close (s : Finset (B × Λ)) (h : ℝ) (T T' : B → Λ → Ω.Sub Unit) : Prop :=
  ∀ b, Below h (fun l : {l // (b, l) ∈ s} => T b l) (T' b ·) ∧ Below h (fun l : {l // (b, l) ∈ s} => T' b l) (T b ·)

section
variable {Ω : Lin} [Tensor Ω] {s : Finset (B × Λ)} {T T' T'' : B → Λ → Ω.Sub Unit} {h' : ℝ}

theorem Close.symm (c : Close s h T T') : Close s h T' T := fun b => (c b).symm

theorem Close.mono (c : Close s h T T') (l : h ≤ h') : Close s h' T T' := fun b => ⟨(c b).1.mono l, (c b).2.mono l⟩

theorem Close.trans (c : Close s h T T') (d : Close s h' T' T'') : Close s (h + h') T T'' := fun b =>
  ⟨(c b).1.trans (d b).1, add_comm h' h ▸ (d b).2.trans (c b).2⟩

theorem Close.of_akin (a : ∀ b, Akin h (T b) (T' b)) : Close s h T T' := fun b =>
  ⟨Below.comp (a b).le (Subtype.val (p := fun l => (b, l) ∈ s)), Below.comp (a b).ge (Subtype.val (p := fun l => (b, l) ∈ s))⟩

theorem Close.of_alike (a : ∀ b, Alike (T b) (T' b)) : Close s 0 T T' := of_akin fun b => ⟨(a b).le, (a b).ge⟩

theorem Close.refl (z : 0 ≤ h) (T : B → Λ → Ω.Sub Unit) : Close s h T T := (of_alike fun _ => .refl _).mono z

theorem Close.of_dist (d : ∀ x ∈ s, dist (T x.1 x.2) (T' x.1 x.2) ≤ h) : Close s h T T' := fun b =>
  ⟨Below.of_excess_le (K := fun l : {l // (b, l) ∈ s} => T b l) (K' := (T' b ·)) fun l => (excess_le_dist₂ ..).trans (d (b, l) l.2),
    Below.of_excess_le (K := fun l : {l // (b, l) ∈ s} => T' b l) (K' := (T b ·)) fun l => (excess_le_dist₂ ..).trans (by rw [dist_comm]; exact d (b, l) l.2)⟩

theorem Close.solCount_le (c : Close s h T T') (z : 0 ≤ h) {P : Layout B Λ} (u : Uses s w P) (C) :
    solCount P.frame C (P.kernels T) ≤ solCount P.frame C (P.kernels T') + w * h := by
  refine (solCount_le_of_below (ε := h) P.frame C (K' := P.kernels T') fun a => ?_).trans ?_
  · have e (T : B → Λ → Ω.Sub Unit) : (fun x : {x // P.frame x = a} => P.kernels T x) = fun x => T (P.kind a) (P.label x.1) :=
      funext fun x => by rw [Layout.kernels, x.2]
    rw [e, e]
    exact (c (P.kind a)).1.comp fun x : {x // P.frame x = a} => ⟨P.label x, by have := u.mem x; rwa [x.2] at this⟩
  · rw [mul_comm]; gcongr; exact (u.sum_le zero_le_one fun _ => rk_le_one _).trans_eq (mul_one w)

end

namespace Approx

variable {Y : Rule k B Λ ι} (A : Approx Y ε w) (j : SitedFieldEmbedding k Ω) (T : B → Λ → Ω.Sub Unit)

def coeffs (b : Bool) : k.Sub A.Slots := if b then A.rel.map .fst else A.rel.comap .inl

def test : ℝ := ∑ b, solCount A.frame (j (A.coeffs b)) (A.kernels T)

omit [Complete Ω] in
theorem test_eq : A.test j T = A.domain.value j T + A.kernel.value j T := by simp [test, coeffs, RankTest.value]

omit [Complete Ω] in
theorem eventually_test : ∀ᶠ g in fresh A.Frames, ∑ b, rk (A.input T g ⊓ j (A.coeffs b)) = A.test j T :=
  (eventually_all.2 fun b => eventually_solCount A.frame (j (A.coeffs b)) (A.kernels T)).mono fun _ h => sum_congr rfl fun b _ => h b

omit [Complete Ω] [Complete Ω'] in
theorem test_map (i : SitedFieldEmbedding Ω Ω') : A.test (i.comp j) (fun b l => i (T b l)) = A.test j T := by simp only [test_eq, RankTest.value_map]

theorem abs_rk_sub_le : |rk (Y.val j T) - A.rank j T| ≤ ε := (A.abs_rank_sub_le ..).trans (A.gap_le j T)

variable {T} {T' : B → Λ → Ω.Sub Unit}

omit [Complete Ω] in
theorem test_le_of_close (c : Close Y.labels h T T') (z : 0 ≤ h) : A.test j T ≤ A.test j T' + 2 * (w * h) :=
  (sum_le_sum fun _ _ => c.solCount_le z A.uses _).trans (by simp [sum_add_distrib, test])

include A in
theorem dist_le_of_close (c : Close Y.labels h T T') (z : 0 ≤ h) : dist (Y.val j T) (Y.val j T') ≤ 2 * ε + 4 * (w * h) := by
  have near := A.gap_le j T
  generalize Y.val j T = X at *
  let R := j A.rel ⊓ X.comap .snd
  have key (T : B → Λ → Ω.Sub Unit) : A.gap j T X =
      rk X + rk ((j A.rel).comap .inr) - 2 * rk (R.comap .inr) + A.test j T - 2 * solCount A.frame (R.map .fst) (A.kernels T) := by
    obtain ⟨g, a, b, c⟩ := ((A.eventually_gap j T X).and ((A.eventually_test j T).and (eventually_solCount A.frame (R.map .fst) (A.kernels T)))).exists
    have e : X ⊓ A.eval j T g = R.relImage (A.input T g) := by ext; simp [Formula.eval, R, Lin.Sub.Rel]; aesop
    have f : R.comap .inl = (j A.rel).comap .inl := by ext; simp [R]
    have := rk_sup_add_inf X (A.eval j T g)
    rw [← a, ← b, ← c, dist_eq_rk]
    rw [e, rk_relImage, f] at this ⊢
    simp only [Formula.eval, rk_relImage, coeffs, Fintype.sum_bool] at this ⊢
    simp only [ite_true, Bool.false_eq_true, ite_false, Hom.map_map, Hom.map_comap]; linarith
  linarith [key T, key T', A.test_le_of_close j c.symm z, c.solCount_le z A.uses (R.map .fst), A.dist_le_gap j T' X (Y.val j T'), A.gap_le j T']

theorem dist_point {j' : SitedFieldEmbedding k Ω'} {y : Point Ω Ω'} (o : y.Over j j') (T) :
    dist (y (Y.val j T)) (Y.val j' fun b l => y (T b l)) ≤ 2 * ε + (A.test j' (fun b l => y (T b l)) - A.test j T) := by
  set T' := fun b l => y (T b l)
  obtain ⟨g, a, b, c, d⟩ := ((A.eventually_gap j T (Y.val j T)).and ((A.eventually_gap j' T' (Y.val j' T')).and
    ((A.eventually_test j T).and (A.eventually_test j' T')))).exists
  have e : y (A.input T g) = A.input T' g := by simp [spread, T', y.map_perm]
  have o' {ι : Type} [Finite ι] (X : k.Sub ι) : y (j X) = j' X := o.1 X
  have l := y.toSpec.relLoss_le (j A.rel) (A.input T g)
  simp only [Spec.relLoss, Spec.loss, Spec.mapLoss, ← Hom.map_map, ← Hom.map_comap, o', e, j.rk_eq, j'.rk_eq] at l
  simp only [coeffs, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at c d
  have t := dist_triangle4 (y (Y.val j T)) (y (A.eval j T g)) (A.eval j' T' g) (Y.val j' T')
  have s := y.toSpec.dist_le (Y.val j T) (A.eval j T g)
  rw [dist_comm] at b
  simp only [Formula.eval] at a b t s
  linarith [A.gap_le j T, A.gap_le j' T']

end Approx

theorem Rule.val_of_close (Y : Rule k B Λ ι) (j : SitedFieldEmbedding k Ω) {T T'} (c : Close Y.labels 0 T T') : Y.val j T = Y.val j T' := eq_of_forall_dist_le fun ε p => by
  obtain ⟨w, ⟨A⟩⟩ := Y.exists_approx (half_pos p)
  linarith [A.dist_le_of_close j c le_rfl]

end Grand.Growth
