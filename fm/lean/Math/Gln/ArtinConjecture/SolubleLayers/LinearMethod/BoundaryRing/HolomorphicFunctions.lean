import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Twists
open Filter Topology
noncomputable section
namespace ArtinSoluble.L
variable {X Y α G H C V W A : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H] [NormedField C]
  [NormedAddCommGroup V] [NormedSpace C V] [NormedAddCommGroup W] [NormedSpace C W] [NormedCommRing A] [NormedAlgebra C A]

inductive IsComb (M : Submonoid (X → C)) : (X → V) → Prop
  | single {m} (h : m ∈ M) (v : V) : IsComb M fun x => m x • v
  | add {f g} : IsComb M f → IsComb M g → IsComb M fun x => f x + g x

def UnifLim (M : Submonoid (X → C)) (U : Set X) (f : X → V) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g, IsComb M g ∧ ∀ x ∈ U, ‖f x - g x‖ ≤ ε

namespace UnifLim
variable {M : Submonoid (X → C)} {U : Set X} {f g : X → V}

def Bdd (M : Submonoid (X → C)) (U : Set X) : Prop := ∀ m ∈ M, ∃ B : ℝ, ∀ x ∈ U, ‖m x‖ ≤ B

theorem of_comb (h : IsComb M f) : UnifLim M U f := fun _ hε => ⟨f, h, fun _ _ => by simpa using hε.le⟩
theorem of_mem {m : X → C} (h : m ∈ M) : UnifLim M U m := by simpa using of_comb (U := U) (.single h (1 : C))
theorem const (v : V) : UnifLim M U fun _ => v := by simpa using of_comb (U := U) (.single M.one_mem v)
theorem congr (h : UnifLim M U f) (e : ∀ x ∈ U, f x = g x) : UnifLim M U g := fun ε hε =>
  (h ε hε).imp fun _ k => ⟨k.1, fun x hx => e x hx ▸ k.2 x hx⟩
theorem mono {U' : Set X} (h : UnifLim M U f) (e : U' ⊆ U) : UnifLim M U' f := fun ε hε =>
  (h ε hε).imp fun _ k => ⟨k.1, fun x hx => k.2 x (e hx)⟩

theorem of_approx (B : ℝ) (h : ∀ ε : ℝ, 0 < ε → ∃ g, UnifLim M U g ∧ ∀ x ∈ U, ‖f x - g x‖ ≤ B * ε) : UnifLim M U f := by
  intro ε hε
  obtain ⟨d, hd, hB⟩ := exists_pos_mul_lt (half_pos hε) B
  obtain ⟨g, hg, h⟩ := h d hd
  obtain ⟨k, hk, h'⟩ := hg _ (half_pos hε)
  exact ⟨k, hk, fun x hx => by linarith [norm_sub_le_norm_sub_add_norm_sub (f x) (g x) (k x), h x hx, h' x hx]⟩

theorem add (hf : UnifLim M U f) (hg : UnifLim M U g) : UnifLim M U fun x => f x + g x := by
  intro ε hε
  obtain ⟨a, ha, h⟩ := hf _ (half_pos hε)
  obtain ⟨b, hb, k⟩ := hg _ (half_pos hε)
  exact ⟨_, ha.add hb, fun x hx => by
    rw [add_sub_add_comm]; exact (norm_add_le_of_le (h x hx) (k x hx)).trans (add_halves ε).le⟩

theorem sum (s : Finset α) {f : α → X → V} (h : ∀ i ∈ s, UnifLim M U (f i)) : UnifLim M U fun x => ∑ i ∈ s, f i x := by
  rw [← Finset.sum_fn]; exact Finset.sum_induction f _ (fun _ _ => add) (const 0) h

theorem map (L : V →L[C] W) (h : UnifLim M U f) : UnifLim M U fun x => L (f x) := by
  intro ε hε
  obtain ⟨d, hd, hL⟩ := Metric.continuous_iff.1 L.continuous 0 ε hε
  obtain ⟨g, hg, h⟩ := h _ (half_pos hd)
  refine ⟨fun x => L (g x), ?_, fun x hx => ?_⟩
  · clear h
    induction hg with
    | single h v => simpa using IsComb.single h (L v)
    | add _ _ a b => simpa using a.add b
  · simpa using (hL (f x - g x) (by simpa using (h x hx).trans_lt (half_lt_self hd))).le

theorem neg (h : UnifLim M U f) : UnifLim M U fun x => -f x := h.map (-.id C V)
theorem sub (hf : UnifLim M U f) (hg : UnifLim M U g) : UnifLim M U fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem bdd (hM : Bdd M U) (h : UnifLim M U f) : ∃ B : ℝ, ∀ x ∈ U, ‖f x‖ ≤ B := by
  obtain ⟨g, hg, h⟩ := h 1 one_pos
  suffices ∃ B : ℝ, ∀ x ∈ U, ‖g x‖ ≤ B from
    this.elim fun B k => ⟨1 + B, fun x hx => by simpa using norm_add_le_of_le (h x hx) (k x hx)⟩
  clear h
  induction hg with
  | single h v =>
    obtain ⟨B, hB⟩ := hM _ h
    exact ⟨B * ‖v‖, fun x hx => by rw [norm_smul]; gcongr; exact hB x hx⟩
  | add _ _ a b =>
    obtain ⟨⟨_, a⟩, _, b⟩ := And.intro a b
    exact ⟨_, fun x hx => norm_add_le_of_le (a x hx) (b x hx)⟩

theorem bilin {V' : Type} [NormedAddCommGroup V'] [NormedSpace C V'] (hM : Bdd M U) (β : V' →ₗ[C] V →ₗ[C] W)
    (hβ : ∀ a b, ‖β a b‖ ≤ ‖a‖ * ‖b‖) {f : X → V'} (hf : UnifLim M U f) (hg : UnifLim M U g) :
    UnifLim M U fun x => β (f x) (g x) := by
  obtain ⟨B, hB⟩ := hg.bdd hM
  refine of_approx B fun ε hε => ?_
  obtain ⟨a, ha, h⟩ := hf ε hε
  refine ⟨fun x => β (a x) (g x), ?_, fun x hx => ?_⟩
  swap
  · rw [← LinearMap.sub_apply, ← map_sub, mul_comm]
    exact (hβ _ _).trans (mul_le_mul (h x hx) (hB x hx) (norm_nonneg _) hε.le)
  obtain ⟨B', hB'⟩ := (of_comb ha).bdd hM
  refine of_approx B' fun ε hε => ?_
  obtain ⟨b, hb, k⟩ := hg ε hε
  refine ⟨fun x => β (a x) (b x), of_comb ?_, fun x hx => ?_⟩
  swap
  · rw [← map_sub]
    exact (hβ _ _).trans (mul_le_mul (hB' x hx) (k x hx) (norm_nonneg _) ((norm_nonneg _).trans (hB' x hx)))
  clear h k hB'
  induction ha with
  | add _ _ a b => simpa using a.add b
  | single h v => induction hb with
    | add _ _ a b => simpa only [map_add] using a.add b
    | single k w => simpa [mul_smul] using IsComb.single (mul_mem k h) (β v w)

theorem smul (hM : Bdd M U) {f : X → C} (hf : UnifLim M U f) (hg : UnifLim M U g) : UnifLim M U fun x => f x • g x :=
  bilin hM (LinearMap.lsmul C V) norm_smul_le hf hg
theorem mul {A : Type} [NormedRing A] [NormedAlgebra C A] (hM : Bdd M U) {f g : X → A} (hf : UnifLim M U f)
    (hg : UnifLim M U g) : UnifLim M U fun x => f x * g x := bilin hM (LinearMap.mul C A) norm_mul_le hf hg
theorem prod (hM : Bdd M U) (s : Finset α) {f : α → X → A} (h : ∀ i ∈ s, UnifLim M U (f i)) :
    UnifLim M U fun x => ∏ i ∈ s, f i x := by
  rw [← Finset.prod_fn]; exact Finset.prod_induction f _ (fun _ _ => mul hM) (const 1) h
theorem pow (hM : Bdd M U) {f : X → A} (h : UnifLim M U f) (n : ℕ) : UnifLim M U fun x => f x ^ n := by
  simpa using prod hM (Finset.range n) fun _ _ => h

theorem of_tendsto {l : Filter α} [l.NeBot] {F : α → X → V} (h : ∀ᶠ i in l, UnifLim M U (F i))
    (k : TendstoUniformlyOn F f l U) : UnifLim M U f := of_approx 1 fun ε hε => by
  obtain ⟨i, h, k⟩ := (h.and (Metric.tendstoUniformlyOn_iff.1 k ε hε)).exists
  exact ⟨_, h, fun x hx => by simpa [dist_eq_norm] using (k x hx).le⟩

theorem tsum_of_summable [CompleteSpace V] {F : α → X → V} (h : ∀ i, UnifLim M U (F i)) {u : α → ℝ} (hu : Summable u)
    (k : ∀ i, ∀ x ∈ U, ‖F i x‖ ≤ u i) : UnifLim M U fun x => ∑' i, F i x :=
  of_tendsto (.of_forall fun s => sum s fun i _ => h i) (tendstoUniformlyOn_tsum hu k)

theorem tsum [CompleteSpace V] [IsUltrametricDist V] {F : α → X → V} (h : ∀ i, UnifLim M U (F i))
    (k : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ x ∈ U, ‖F i x‖ ≤ ε) : UnifLim M U fun x => ∑' i, F i x := by
  refine of_approx 1 fun ε hε => ?_
  have hs := eventually_cofinite.1 (k ε hε)
  refine ⟨_, sum hs.toFinset fun i _ => h i, fun x hx => ?_⟩
  have : Summable (F · x) := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <|
    Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => (k ε hε).mono fun i h => by simpa using h x hx
  rw [← this.sum_add_tsum_subtype_compl hs.toFinset, add_sub_cancel_left, one_mul]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hε.le fun i =>
    not_not.1 (mt hs.mem_toFinset.2 i.2) x hx

theorem inverse {A : Type} [NormedRing A] [NormedAlgebra C A] [CompleteSpace A] (hM : Bdd M U) {f : X → A}
    (h : UnifLim M U f) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (k : ∀ x ∈ U, ‖f x - 1‖ ≤ r) :
    UnifLim M U fun x => Ring.inverse (f x) := by
  simp_rw [norm_sub_rev _ (1 : A)] at k
  refine (tsum_of_summable (F := fun (n : ℕ) x => (1 - f x) ^ n) (fun n => ?_)
    ((summable_geometric_of_lt_one h0 h1).mul_left ‖(1 : A)‖) fun n x hx => ?_).congr fun x hx => ?_
  · induction n with
    | zero => simpa using const 1
    | succ n ih => simpa only [pow_succ] using ih.mul hM ((const 1).sub h)
  · induction n with
    | zero => simp
    | succ n ih => simpa only [pow_succ, mul_assoc] using norm_mul_le_of_le ih (k x hx)
  · simpa using geom_series_eq_inverse _ ((k x hx).trans_lt h1)

theorem pi [Fintype α] {f : X → α → V} (h : ∀ i, UnifLim M U fun x => f x i) : UnifLim M U f := by
  classical
  exact (sum Finset.univ fun i _ => (h i).map (.single C (fun _ => V) i)).congr fun x _ => Finset.univ_sum_single (f x)

theorem comp {M' : Submonoid (Y → C)} {U' : Set Y} (hM : Bdd M' U') (h : UnifLim M U f) (φ : Y → X)
    (hU : Set.MapsTo φ U' U) (hφ : ∀ m ∈ M, UnifLim M' U' fun y => m (φ y)) : UnifLim M' U' fun y => f (φ y) := by
  refine of_approx 1 fun ε hε => ?_
  obtain ⟨g, hg, h⟩ := h ε hε
  refine ⟨fun y => g (φ y), ?_, fun y hy => by simpa using h _ (hU hy)⟩
  clear h
  induction hg with
  | single h v => exact (hφ _ h).smul hM (const v)
  | add _ _ a b => exact a.add b

end UnifLim

namespace Chars
variable {U U' : Set (Chars G C)} {f g : Chars G C → V}

@[simp] theorem mul_apply (χ ψ : Chars G C) (g : G) : (χ * ψ) g = χ g * ψ g := rfl
@[simp] theorem inv_apply (χ : Chars G C) (g : G) : χ⁻¹ g = (χ g)⁻¹ := rfl
@[simp] theorem div_apply (χ ψ : Chars G C) (g : G) : (χ / ψ) g = χ g / ψ g := rfl
@[simps] def evalAt (g : G) : Chars G C →* Cˣ := ⟨⟨fun χ => χ g, rfl⟩, fun _ _ => rfl⟩
@[simp] theorem pow_apply (χ : Chars G C) (n : ℕ) (g : G) : (χ ^ n) g = χ g ^ n := map_pow (evalAt g) χ n
@[simp] theorem zpow_apply (χ : Chars G C) (n : ℤ) (g : G) : (χ ^ n) g = χ g ^ n := map_zpow (evalAt g) χ n
@[simp] theorem prod_apply (s : Finset α) (χ : α → Chars G C) (g : G) : (∏ i ∈ s, χ i) g = ∏ i ∈ s, χ i g :=
  map_prod (evalAt g) χ s
def pull (φ : G →ₜ* H) : Chars H C →* Chars G C := ⟨⟨fun χ => χ.comp φ, rfl⟩, fun _ _ => rfl⟩
@[simp] theorem pull_apply (φ : G →ₜ* H) (χ : Chars H C) : pull φ χ = χ.comp φ := rfl

@[simp] theorem poly_zero (χ : Chars G C) : poly (0 : G →₀ V) χ = 0 := by simp [poly]
@[simp] theorem poly_single (g : G) (v : V) (χ : Chars G C) : poly (.single g v) χ = (χ g : C) • v := by simp [poly]
@[simp] theorem poly_add (a b : G →₀ V) (χ : Chars G C) : poly (a + b) χ = poly a χ + poly b χ :=
  Finsupp.sum_add_index' (by simp) (by simp)

variable (G C) in
def monomials : Submonoid (Chars G C → C) where
  carrier := .range fun (g : G) χ => χ g
  one_mem' := ⟨1, by ext; simp⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, by ext; simp⟩

theorem isComb_iff : IsComb (monomials G C) f ↔ ∃ a, f = fun χ => poly a χ := by
  constructor
  · intro h
    induction h with
    | single h v => obtain ⟨g, rfl⟩ := h; exact ⟨.single g v, by simp⟩
    | add _ _ h k => obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := k; exact ⟨a + b, by simp⟩
  · rintro ⟨a, rfl⟩
    induction a using Finsupp.induction_linear with
    | zero => simpa using IsComb.single (monomials G C).one_mem (0 : V)
    | add _ _ a b => simpa using a.add b
    | single g v => simpa using IsComb.single (M := monomials G C) ⟨g, rfl⟩ v

theorem approx_iff : Approx U f ↔ UnifLim (monomials G C) U f := by simp [Approx, UnifLim, isComb_iff]
alias ⟨Approx.unif, _root_.ArtinSoluble.L.UnifLim.approx⟩ := approx_iff

namespace Affinoid
theorem unif (h : Affinoid U) : UnifLim.Bdd (monomials G C) U := by rintro _ ⟨g, rfl⟩; exact h.bdd g
theorem mono (h : Affinoid U) (e : U' ⊆ U) : Affinoid U' :=
  ⟨fun g => (h.bdd g).imp fun _ h χ k => h χ (e k), fun ε hε => (h.equi ε hε).mono fun _ h χ k => h χ (e k)⟩
theorem singleton (χ : Chars G C) : Affinoid {χ} := ⟨fun g => ⟨‖(χ g : C)‖, by simp⟩, fun ε hε => by
  simpa [dist_eq_norm] using Metric.nhds_basis_closedBall.tendsto_right_iff.1
    ((Units.continuous_val.comp (map_continuous χ)).tendsto 1) ε hε⟩
theorem union (h : Affinoid U) (k : Affinoid U') : Affinoid (U ∪ U') := by
  refine ⟨fun g => ?_, fun ε hε => ((h.equi ε hε).and (k.equi ε hε)).mono fun _ h χ k => k.elim (h.1 χ) (h.2 χ)⟩
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (h.bdd g) (k.bdd g)
  exact ⟨max a b, fun χ k => le_max_iff.2 (k.imp (ha χ) (hb χ))⟩
open scoped Pointwise in
theorem mul (h : Affinoid U) (k : Affinoid U') : Affinoid (U * U') := by
  refine ⟨fun g => ?_, fun ε hε => ?_⟩
  · obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (h.bdd g) (k.bdd g)
    exact ⟨a * b, by rintro _ ⟨χ, h, ψ, k, rfl⟩; exact norm_mul_le_of_le (ha χ h) (hb ψ k)⟩
  filter_upwards [h.equi (ε / 3) (by positivity), k.equi (ε / 3) (by positivity), k.equi 1 one_pos] with g a b c
  rintro _ ⟨χ, h, ψ, k, rfl⟩
  have := norm_add_le_of_le (norm_add_le_of_le (a χ h) (b ψ k)) (norm_mul_le_of_le (a χ h) (c ψ k))
  exact le_trans (le_of_eq (by congr 1; simp; ring)) (this.trans (by linarith))
theorem comp (h : Affinoid U) (φ : H →ₜ* G) : Affinoid ((·.comp φ) '' U) :=
  ⟨fun g => (h.bdd (φ g)).imp fun _ h => Set.forall_mem_image.2 h, fun ε hε =>
    (((map_continuous φ).tendsto' 1 1 (map_one φ)).eventually (h.equi ε hε)).mono fun _ h => Set.forall_mem_image.2 h⟩
theorem affine (h : Affinoid U) (χ₀ : Chars H C) (φ : H →ₜ* G) : Affinoid ((fun χ => χ₀ * χ.comp φ) '' U) :=
  ((singleton χ₀).mul (h.comp φ)).mono (by rintro _ ⟨χ, h, rfl⟩; exact ⟨χ₀, rfl, _, ⟨χ, h, rfl⟩, rfl⟩)
end Affinoid

namespace Approx
theorem const (v : V) : Approx U fun _ => v := (UnifLim.const v).approx
theorem apply (g : G) : Approx U fun χ => (χ g : C) := (UnifLim.of_mem (M := monomials G C) ⟨g, rfl⟩).approx
theorem congr (h : Approx U f) (e : ∀ χ ∈ U, f χ = g χ) : Approx U g := (h.unif.congr e).approx
theorem mono (h : Approx U f) (e : U' ⊆ U) : Approx U' f := (h.unif.mono e).approx
theorem add (h : Approx U f) (k : Approx U g) : Approx U fun χ => f χ + g χ := (h.unif.add k.unif).approx
theorem sub (h : Approx U f) (k : Approx U g) : Approx U fun χ => f χ - g χ := (h.unif.sub k.unif).approx
theorem smul (hU : Affinoid U) {f : Chars G C → C} (h : Approx U f) (k : Approx U g) : Approx U fun χ => f χ • g χ :=
  (h.unif.smul hU.unif k.unif).approx
theorem mul (hU : Affinoid U) {f g : Chars G C → A} (h : Approx U f) (k : Approx U g) : Approx U fun χ => f χ * g χ :=
  (h.unif.mul hU.unif k.unif).approx
theorem affine {U' : Set (Chars H C)} (h : Approx U f) (hU : Affinoid U') (χ₀ : Chars G C) (φ : G →ₜ* H)
    (k : ∀ χ ∈ U', χ₀ * χ.comp φ ∈ U) : Approx U' fun χ => f (χ₀ * χ.comp φ) :=
  (h.unif.comp hU.unif _ k (by rintro _ ⟨g, rfl⟩; exact ((const (χ₀ g : C)).mul hU (apply (φ g))).unif)).approx
end Approx

namespace Hol
theorem const (v : V) : Hol fun _ : Chars G C => v := fun _ _ => .const v
theorem apply (g : G) : Hol fun χ : Chars G C => (χ g : C) := fun _ _ => .apply g
theorem poly (a : G →₀ V) : Hol (poly (C := C) a) := fun _ _ _ hε => ⟨a, fun _ _ => by simpa using hε.le⟩
theorem add (h : Hol f) (k : Hol g) : Hol fun χ => f χ + g χ := fun U hU => (h U hU).add (k U hU)
theorem sub (h : Hol f) (k : Hol g) : Hol fun χ => f χ - g χ := fun U hU => (h U hU).sub (k U hU)
theorem neg (h : Hol f) : Hol fun χ => -f χ := fun U hU => (h U hU).unif.neg.approx
theorem smul {f : Chars G C → C} (h : Hol f) (k : Hol g) : Hol fun χ => f χ • g χ := fun U hU => (h U hU).smul hU (k U hU)
theorem mul {A : Type} [NormedRing A] [NormedAlgebra C A] {f g : Chars G C → A} (h : Hol f) (k : Hol g) :
    Hol fun χ => f χ * g χ := fun U hU => ((h U hU).unif.mul hU.unif (k U hU).unif).approx
theorem pow {f : Chars G C → A} (h : Hol f) (n : ℕ) : Hol fun χ => f χ ^ n := fun U hU => ((h U hU).unif.pow hU.unif n).approx
theorem map (L : V →L[C] W) (h : Hol f) : Hol fun χ => L (f χ) := fun U hU => ((h U hU).unif.map L).approx
theorem sum (s : Finset α) {f : α → Chars G C → V} (h : ∀ i ∈ s, Hol (f i)) : Hol fun χ => ∑ i ∈ s, f i χ :=
  fun U hU => (UnifLim.sum s fun i hi => (h i hi U hU).unif).approx
theorem prod (s : Finset α) {f : α → Chars G C → A} (h : ∀ i ∈ s, Hol (f i)) : Hol fun χ => ∏ i ∈ s, f i χ :=
  fun U hU => (UnifLim.prod hU.unif s fun i hi => (h i hi U hU).unif).approx
theorem pi [Fintype α] {f : Chars G C → α → V} (h : ∀ i, Hol fun χ => f χ i) : Hol f :=
  fun U hU => (UnifLim.pi fun i => (h i U hU).unif).approx
theorem det [Fintype α] [DecidableEq α] {f : Chars G C → Matrix α α A} (h : ∀ i j, Hol fun χ => f χ i j) :
    Hol fun χ => (f χ).det := by
  simp only [Matrix.det_apply']; exact sum _ fun _ _ => (const _).mul (prod _ fun _ _ => h _ _)
theorem bdd (h : Hol f) (hU : Affinoid U) : ∃ B : ℝ, ∀ χ ∈ U, ‖f χ‖ ≤ B := (h U hU).unif.bdd hU.unif
theorem tsum [CompleteSpace V] [IsUltrametricDist V] {F : α → Chars G C → V} (h : ∀ i, Hol (F i))
    (k : ∀ U, Affinoid U → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ χ ∈ U, ‖F i χ‖ ≤ ε) : Hol fun χ => ∑' i, F i χ :=
  fun U hU => (UnifLim.tsum (fun i => (h i U hU).unif) (k U hU)).approx
theorem affine (h : Hol f) (χ₀ : Chars G C) (φ : G →ₜ* H) : Hol fun χ : Chars H C => f (χ₀ * χ.comp φ) :=
  fun _ hU => (h _ (hU.affine χ₀ φ)).affine hU χ₀ φ fun χ h => ⟨χ, h, rfl⟩
theorem comp (h : Hol f) (φ : G →ₜ* H) : Hol fun χ : Chars H C => f (χ.comp φ) := by simpa using h.affine 1 φ
theorem translate (h : Hol f) (χ₀ : Chars G C) : Hol fun χ => f (χ₀ * χ) := h.affine χ₀ (.id G)
theorem holOn (h : Hol f) (X : Set (Chars G C)) : HolOn X f :=
  fun U hU _ _ => ⟨f, fun _ => 1, h U hU, .const 1, one_ne_zero, by simp⟩
end Hol

variable (G C A) in
def holAlg : Subalgebra A (Chars G C → A) where
  carrier := {f | Hol f}
  mul_mem' := Hol.mul
  add_mem' := Hol.add
  algebraMap_mem' a := Hol.const a

theorem Approx.tendsto (h : Approx U f) {l : Filter α} {χ : α → Chars G C} {ψ : Chars G C} (hχ : ∀ᶠ i in l, χ i ∈ U)
    (hψ : ψ ∈ U) (k : ∀ g, Tendsto (fun i => (χ i g : C)) l (𝓝 (ψ g))) : Tendsto (fun i => f (χ i)) l (𝓝 (f ψ)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨a, ha⟩ := h (ε / 3) (by positivity)
  have : Tendsto (fun i => poly a (χ i)) l (𝓝 (poly a ψ)) := tendsto_finsetSum _ fun g _ => (k g).smul_const _
  simp only [← dist_eq_norm] at ha
  filter_upwards [hχ, Metric.tendsto_nhds.1 this (ε / 3) (by positivity)] with i h1 h2
  linarith [dist_triangle4_right (f (χ i)) (f ψ) (poly a (χ i)) (poly a ψ), ha _ h1, ha _ hψ]

end Chars
end ArtinSoluble.L
