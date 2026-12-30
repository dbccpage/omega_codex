import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.EdgeFilters
open Filter Topology
noncomputable section
namespace ArtinSoluble.L
open ArtinSoluble.L.Pow ArtinSoluble.L.Chars
variable {p : ℕ} [hp : Fact p.Prime] {α G H C V V' W A R : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H]
  [TopologicalSpace H] [NormedField C] [NormedAddCommGroup V] [NormedSpace C V] [NormedAddCommGroup W] [NormedSpace C W]
  [NormedAddCommGroup V'] [NormedSpace C V'] [NormedCommRing A] [NormedAlgebra C A] [NormedRing R] [NormedAlgebra C R]
  {r : ℝ} {f g : Chars G C → V}

theorem UnifLim.inv {X : Type} {M : Submonoid (X → C)} {U : Set X} (hM : UnifLim.Bdd M U) {f : X → C} (h : UnifLim M U f)
    (h0 : 0 ≤ r) (h1 : r < 1) (k : ∀ x ∈ U, ‖f x - 1‖ ≤ r) : UnifLim M U fun x => (f x)⁻¹ := by
  refine .of_approx (1 - r)⁻¹ fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε h1
  refine ⟨_, .sum (.range n) fun i _ => ((UnifLim.const 1).sub h).pow hM i, fun x hx => ?_⟩
  have a := (norm_sub_rev _ _).trans_le (k x hx)
  have b : 1 - r ≤ ‖f x‖ := by linarith [norm_sub_norm_le 1 (f x), norm_one (α := C)]
  have f0 : f x ≠ 0 := norm_pos_iff.1 (by linarith)
  rw [show (f x)⁻¹ - ∑ i ∈ .range n, (1 - f x) ^ i = (f x)⁻¹ * (1 - f x) ^ n by
    field_simp; linear_combination mul_geom_sum (1 - f x) n]
  exact norm_mul_le_of_le (by rw [norm_inv]; exact inv_anti₀ (by linarith) b) (by grw [norm_pow, a]; exact hn.le)

namespace Chars
variable {D Dp : Set G} {X Y : Set (Chars G C)}
theorem seesOnly_iff {f : Chars G C → α} : SeesOnly D f ↔ ∀ χ ψ : Chars G C, (∀ d ∈ D, χ d = ψ d) → f χ = f ψ :=
  ⟨fun h χ ψ k => by simpa using h ψ (χ / ψ) fun d hd => by simp [k d hd], fun h χ ν k => h _ _ fun d hd => by simp [k d hd]⟩

namespace LocalScalar
variable {s t : Chars G C → C}
theorem seesOnly (h : LocalScalar D Dp s) (hD : D ⊆ Dp) : SeesOnly Dp s := fun χ ν k => by
  simpa using h.pow_eq χ ν 1 (fun d hd => k d (hD hd)) (by simpa)
theorem of_seesOnly (h : SeesOnly D s) (k : ∀ χ, s χ ≠ 0) : LocalScalar D Dp s := ⟨k, fun χ ν _ a _ => by rw [h χ ν a]⟩
theorem const {a : C} (h : a ≠ 0) : LocalScalar D Dp fun _ => a := of_seesOnly (fun _ _ _ => rfl) fun _ => h
theorem apply {g : G} (h : g ∈ Dp) : LocalScalar D Dp fun χ => (χ g : C) :=
  ⟨by simp, fun χ ν m _ k => by simp [mul_pow, ← Units.val_pow_eq_pow_val (ν g), k g h]⟩
theorem mul (h : LocalScalar D Dp s) (k : LocalScalar D Dp t) : LocalScalar D Dp fun χ => s χ * t χ :=
  ⟨fun χ => mul_ne_zero (h.1 χ) (k.1 χ), fun χ ν m a b => by rw [mul_pow, mul_pow, h.2 χ ν m a b, k.2 χ ν m a b]⟩
theorem zpow (h : LocalScalar D Dp s) {n : Chars G C → ℤ} (k : SeesOnly D n) : LocalScalar D Dp fun χ => s χ ^ n χ :=
  ⟨fun χ => zpow_ne_zero _ (h.1 χ), fun χ ν m a b => by
    have := h.2 χ ν m a b
    simp only [← zpow_natCast] at this ⊢
    rw [zpow_comm, this, k χ ν a, zpow_comm]⟩
theorem inv (h : LocalScalar D Dp s) : LocalScalar D Dp fun χ => (s χ)⁻¹ := by simpa using h.zpow (n := fun _ => -1) fun _ _ _ => rfl
theorem div (h : LocalScalar D Dp s) (k : LocalScalar D Dp t) : LocalScalar D Dp fun χ => s χ / t χ := by
  simpa only [div_eq_mul_inv] using h.mul k.inv
theorem prod (I : Finset α) {s : α → Chars G C → C} (h : ∀ i ∈ I, LocalScalar D Dp (s i)) :
    LocalScalar D Dp fun χ => ∏ i ∈ I, s i χ := by
  rw [← Finset.prod_fn]; exact Finset.prod_induction s _ (fun _ _ => mul) (const one_ne_zero) h
theorem select {s : α → Chars G C → C} (h : ∀ i, LocalScalar D Dp (s i)) {n : Chars G C → α} (k : SeesOnly D n) :
    LocalScalar D Dp fun χ => s (n χ) χ := ⟨fun χ => (h _).1 χ, fun χ ν m a b => by rw [k χ ν a, (h _).2 χ ν m a b]⟩
theorem affine (h : LocalScalar D Dp s) (χ₀ : Chars G C) {φ : G →ₜ* H} {D' Dp' : Set H} (k : ∀ d ∈ D, φ d ∈ D')
    (kp : ∀ d ∈ Dp, φ d ∈ Dp') : LocalScalar D' Dp' fun χ => s (χ₀ * χ.comp φ) :=
  ⟨fun _ => h.1 _, fun χ ν m a b => by
    rw [← h.2 (χ₀ * χ.comp φ) (ν.comp φ) m (fun d hd => a _ (k d hd)) fun d hd => b _ (kp d hd), mul_assoc]
    simp only [← pull_apply, map_mul]⟩
end LocalScalar

namespace HolOn
theorem mono (h : HolOn X f) (k : Y ⊆ X) : HolOn Y f := fun U hU χ hχ =>
  let ⟨a, b, ha, hb, n, e⟩ := h U hU χ (hχ.imp_left (k ·)); ⟨a, b, ha, hb, n, fun ψ h => e ψ (h.imp_left (k ·))⟩
theorem congr (h : HolOn X f) (k : ∀ χ ∈ X, f χ = g χ) : HolOn X g := fun U hU χ hχ =>
  let ⟨a, b, ha, hb, n, e⟩ := h U hU χ hχ; ⟨a, b, ha, hb, n, fun ψ h => k ψ h.1 ▸ e ψ h⟩
theorem const (v : V) : HolOn X fun _ : Chars G C => v := (Hol.const v).holOn X
theorem add (h : HolOn X f) (k : HolOn X g) : HolOn X fun χ => f χ + g χ := fun U hU χ hχ => by
  obtain ⟨⟨a, b, ha, hb, n, e⟩, a', b', ha', hb', n', e'⟩ := And.intro (h U hU χ hχ) (k U hU χ hχ)
  exact ⟨_, _, (hb'.smul hU ha).add (hb.smul hU ha'), hb.mul hU hb', mul_ne_zero n n', fun ψ h => by
    simp only [← e ψ h, ← e' ψ h]; module⟩
theorem bilin (β : V' →ₗ[C] V →ₗ[C] W) (hβ : ∀ a b, ‖β a b‖ ≤ ‖a‖ * ‖b‖) {f : Chars G C → V'} (h : HolOn X f) (k : HolOn X g) :
    HolOn X fun χ => β (f χ) (g χ) := fun U hU χ hχ => by
  obtain ⟨⟨a, b, ha, hb, n, e⟩, a', b', ha', hb', n', e'⟩ := And.intro (h U hU χ hχ) (k U hU χ hχ)
  exact ⟨_, _, (ha.unif.bilin hU.unif β hβ ha'.unif).approx, hb'.mul hU hb, mul_ne_zero n' n, fun ψ h => by
    simp [← e ψ h, ← e' ψ h, mul_smul]⟩
theorem map (L : V →L[C] W) (h : HolOn X f) : HolOn X fun χ => L (f χ) := fun U hU χ hχ =>
  let ⟨a, b, ha, hb, n, e⟩ := h U hU χ hχ; ⟨_, b, (ha.unif.map L).approx, hb, n, fun ψ h => by simp [← e ψ h]⟩
theorem smul {f : Chars G C → C} (h : HolOn X f) (k : HolOn X g) : HolOn X fun χ => f χ • g χ :=
  bilin (LinearMap.lsmul C V) norm_smul_le h k
theorem mul {f g : Chars G C → R} (h : HolOn X f) (k : HolOn X g) : HolOn X fun χ => f χ * g χ :=
  bilin (LinearMap.mul C R) norm_mul_le h k
theorem neg (h : HolOn X f) : HolOn X fun χ => -f χ := by simpa using (const (-1 : C)).smul h
theorem sub (h : HolOn X f) (k : HolOn X g) : HolOn X fun χ => f χ - g χ := by simpa only [sub_eq_add_neg] using h.add k.neg
theorem sum (s : Finset α) {f : α → Chars G C → V} (h : ∀ i ∈ s, HolOn X (f i)) : HolOn X fun χ => ∑ i ∈ s, f i χ := by
  rw [← Finset.sum_fn]; exact Finset.sum_induction f _ (fun _ _ => add) (const 0) h
theorem prod (s : Finset α) {f : α → Chars G C → A} (h : ∀ i ∈ s, HolOn X (f i)) : HolOn X fun χ => ∏ i ∈ s, f i χ := by
  rw [← Finset.prod_fn]; exact Finset.prod_induction f _ (fun _ _ => mul) (const 1) h
theorem pow {f : Chars G C → A} (h : HolOn X f) (n : ℕ) : HolOn X fun χ => f χ ^ n := by simpa using prod (Finset.range n) fun _ _ => h
theorem det [Fintype α] [DecidableEq α] {f : Chars G C → Matrix α α A} (h : ∀ i j, HolOn X fun χ => f χ i j) :
    HolOn X fun χ => (f χ).det := by
  simp only [Matrix.det_apply']; exact sum _ fun _ _ => (const _).mul (prod _ fun _ _ => h _ _)
theorem pi [Fintype α] {f : Chars G C → α → V} (h : ∀ i, HolOn X fun χ => f χ i) : HolOn X f := by
  classical simpa [Finset.univ_sum_single] using sum Finset.univ fun i _ => (h i).map (.single C (fun _ => V) i)
theorem inv {f : Chars G C → C} (h : HolOn X f) (k : ∀ χ ∈ X, f χ ≠ 0) : HolOn X fun χ => (f χ)⁻¹ := fun U hU χ hχ =>
  let ⟨a, b, ha, hb, n, e⟩ := h U hU χ hχ
  ⟨b, a, hb, ha, e χ hχ ▸ mul_ne_zero n (k χ hχ.1), fun ψ h => by simp [← e ψ h, k ψ h.1]⟩
theorem affine (h : HolOn X f) (χ₀ : Chars G C) (φ : G →ₜ* H) : HolOn {χ | χ₀ * χ.comp φ ∈ X} fun χ => f (χ₀ * χ.comp φ) :=
  fun U hU χ hχ => by
  obtain ⟨a, b, ha, hb, n, e⟩ := h _ (hU.affine χ₀ φ) _ ⟨hχ.1, χ, hχ.2, rfl⟩
  exact ⟨_, _, ha.affine hU χ₀ φ fun ψ h => ⟨ψ, h, rfl⟩, hb.affine hU χ₀ φ fun ψ h => ⟨ψ, h, rfl⟩, n, fun ψ h => e _ ⟨h.1, ψ, h.2, rfl⟩⟩
end HolOn

namespace BddOver
theorem mono (h : BddOver D f) (k : D ⊆ Dp) : BddOver Dp f := fun r hr => (h r hr).imp fun _ h χ hχ => h χ (ball_anti k hχ)
theorem const (v : V) : BddOver D fun _ : Chars G C => v := fun _ _ => ⟨‖v‖, fun _ _ => le_rfl⟩
theorem add (h : BddOver D f) (k : BddOver D g) : BddOver D fun χ => f χ + g χ := fun r hr =>
  let ⟨_, h⟩ := h r hr; let ⟨_, k⟩ := k r hr; ⟨_, fun χ hχ => norm_add_le_of_le (h χ hχ) (k χ hχ)⟩
theorem bilin (β : V' →ₗ[C] V →ₗ[C] W) (hβ : ∀ a b, ‖β a b‖ ≤ ‖a‖ * ‖b‖) {f : Chars G C → V'} (h : BddOver D f) (k : BddOver D g) :
    BddOver D fun χ => β (f χ) (g χ) := fun r hr =>
  let ⟨a, h⟩ := h r hr; let ⟨b, k⟩ := k r hr
  ⟨a * b, fun χ hχ => (hβ _ _).trans (mul_le_mul (h χ hχ) (k χ hχ) (norm_nonneg _) ((norm_nonneg _).trans (h χ hχ)))⟩
variable (p) in
theorem clm_bound [NormedAlgebra ℚ_[p] C] (L : V →L[C] W) (a : ℝ) : ∃ b : ℝ, ∀ v, ‖v‖ ≤ a → ‖L v‖ ≤ b :=
  let _ : NontriviallyNormedField C := ⟨(p : C)⁻¹, by simpa [norm_p] using hp.out.one_lt⟩
  ⟨_, fun _ => L.le_opNorm_of_le⟩
variable (p) in
theorem map [NormedAlgebra ℚ_[p] C] (L : V →L[C] W) (h : BddOver D f) : BddOver D fun χ => L (f χ) := fun r hr =>
  let ⟨a, h⟩ := h r hr; (clm_bound p L a).imp fun _ k χ hχ => k _ (h χ hχ)
theorem smul {f : Chars G C → C} (h : BddOver D f) (k : BddOver D g) : BddOver D fun χ => f χ • g χ :=
  bilin (LinearMap.lsmul C V) norm_smul_le h k
theorem mul {f g : Chars G C → R} (h : BddOver D f) (k : BddOver D g) : BddOver D fun χ => f χ * g χ :=
  bilin (LinearMap.mul C R) norm_mul_le h k
theorem neg (h : BddOver D f) : BddOver D fun χ => -f χ := by simpa using (const (-1 : C)).smul h
theorem sub (h : BddOver D f) (k : BddOver D g) : BddOver D fun χ => f χ - g χ := by simpa only [sub_eq_add_neg] using h.add k.neg
theorem sum (s : Finset α) {f : α → Chars G C → V} (h : ∀ i ∈ s, BddOver D (f i)) : BddOver D fun χ => ∑ i ∈ s, f i χ := by
  rw [← Finset.sum_fn]; exact Finset.sum_induction f _ (fun _ _ => add) (const 0) h
theorem prod (s : Finset α) {f : α → Chars G C → A} (h : ∀ i ∈ s, BddOver D (f i)) : BddOver D fun χ => ∏ i ∈ s, f i χ := by
  rw [← Finset.prod_fn]; exact Finset.prod_induction f _ (fun _ _ => mul) (const 1) h
theorem pow {f : Chars G C → A} (h : BddOver D f) (n : ℕ) : BddOver D fun χ => f χ ^ n := by simpa using prod (Finset.range n) fun _ _ => h
theorem det [Fintype α] [DecidableEq α] {f : Chars G C → Matrix α α A} (h : ∀ i j, BddOver D fun χ => f χ i j) :
    BddOver D fun χ => (f χ).det := by
  simp only [Matrix.det_apply']; exact sum _ fun _ _ => (const _).mul (prod _ fun _ _ => h _ _)
theorem apply [CompactSpace G] (g : G) : BddOver D fun χ : Chars G C => (χ g : C) := fun _ _ => ⟨1, fun χ _ => (norm_eq_one χ g).le⟩
theorem affine [IsUltrametricDist C] {D : Subgroup G} [IsFiniteZpModule p D] [NormedAlgebra ℚ_[p] C] (h : BddOver (D : Set G) f)
    (χ₀ : Chars G C) {φ : G →ₜ* H} {D' : Set H} (k : ∀ d ∈ D, φ d ∈ D') : BddOver D' fun χ => f (χ₀ * χ.comp φ) := fun r hr =>
  let ⟨s, _, a, b⟩ := exists_ball_on χ₀ D
  (h _ (max_lt hr a)).imp fun _ h _ hχ =>
    h _ (mul_mem_ball (max_lt hr a) (ball_mono (le_max_right r s) b) (ball_mono (le_max_left r s) (comp_mem_ball k hχ)))
end BddOver
theorem Hol.bddOver [IsUltrametricDist C] [CompactSpace H] (h : Hol f) {D : Subgroup G} [IsFiniteZpModule p D] [NormedAlgebra ℚ_[p] C]
    (hD : IsOpen (D : Set G)) {φ : G →ₜ* H} {D' : Set H} (k : ∀ d ∈ D, φ d ∈ D') : BddOver D' fun χ => f (χ.comp φ) := by
  intro r hr
  have : Affinoid ((·.comp φ) '' ball C D' r) := by
    refine ⟨fun g => ⟨1, Set.forall_mem_image.2 fun χ _ => (norm_eq_one χ (φ g)).le⟩, fun ε hε => ?_⟩
    exact hD.isOpenMap_subtype_val.nhds_le (1 : D) (((affinoid_ball (G := D) (C := C) hr).equi ε hε).mono fun d h =>
      Set.forall_mem_image.2 fun χ hχ => h (χ.comp (φ.comp ⟨D.subtype, continuous_subtype_val⟩)) fun d _ => hχ _ (k d d.2))
  exact (h.bdd this).imp fun _ h χ hχ => h _ ⟨χ, hχ, rfl⟩
end Chars

namespace Edge
variable (E : Edge p G) {E' : Edge p H} {φ : G →ₜ* H} {c c' : ℕ} {U : Set (Chars G C)}
variable (C) in
def laurent : Submonoid (Chars G C → C) where
  carrier := {m | ∃ (g : G) (k : ℕ), m = fun χ : Chars G C => (E.t χ ^ k)⁻¹ * (χ g : C)}
  one_mem' := ⟨1, 0, by ext; simp⟩
  mul_mem' := by rintro _ _ ⟨a, k, rfl⟩ ⟨b, l, rfl⟩; exact ⟨a * b, k + l, by ext; simp; ring⟩
theorem holAt_iff [NeZero c] : E.HolAt c f ↔ ∀ U, Affinoid U → UnifLim (E.laurent C) (U ∩ E.nearSet C c) f := by
  refine forall₄_congr fun U _ ε _ => ⟨?_, ?_⟩
  · rintro ⟨a, k, h⟩
    refine ⟨_, ?_, h⟩
    clear h
    induction a using Finsupp.induction_linear with
    | zero => simpa using IsComb.single (E.laurent C).one_mem (0 : V)
    | add _ _ a b => simpa using a.add b
    | single g v => simpa [mul_smul] using IsComb.single (M := E.laurent C) ⟨g, k, rfl⟩ v
  rintro ⟨g, hg, h⟩
  suffices ∀ᶠ k in atTop, ∃ a, ∀ χ, E.t χ ≠ 0 → (E.t χ ^ k)⁻¹ • poly a χ = g χ from
    let ⟨k, a, e⟩ := this.exists; ⟨a, k, fun χ hχ => by rw [e χ (E.t_ne_zero hχ.2)]; exact h χ hχ⟩
  clear h
  induction hg with
  | add _ _ a b => exact (a.and b).mono fun k ⟨⟨a, ha⟩, b, hb⟩ => ⟨a + b, fun χ h => by simp [ha χ h, hb χ h]⟩
  | single h v =>
    obtain ⟨g, k, rfl⟩ := h
    have (j : ℕ) (g : G) : ∃ a, ∀ χ : Chars G C, poly a χ = (E.t χ ^ j * χ g) • v := by
      induction j generalizing g v with
      | zero => exact ⟨.single g v, by simp⟩
      | succ j ih =>
        choose a ha using ih
        exact ⟨a v (E.γ * g) + a (-v) g, fun χ => by simp only [poly_add, ha, t, map_mul, Units.val_mul]; module⟩
    refine (eventually_ge_atTop k).mono fun j hj => (this (j - k) g).imp fun a ha χ h => ?_
    rw [ha, smul_smul, pow_sub₀ _ h hj, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ h)]
theorem _root_.ArtinSoluble.L.Chars.Hol.holAt (h : Hol f) (c : ℕ) : E.HolAt c f := fun U hU ε hε =>
  (h U hU ε hε).imp fun a h => ⟨0, fun χ hχ => by simpa using h χ hχ.1⟩
theorem _root_.ArtinSoluble.L.Chars.Hol.holNear (h : Hol f) : E.HolNear f := by exact ⟨0, h.holAt E _⟩
variable [IsUltrametricDist C] [NormedAlgebra ℚ_[p] C]
theorem laurent_bdd [NeZero c] (hU : Affinoid U) : UnifLim.Bdd (E.laurent C) (U ∩ E.nearSet C c) := by
  rintro _ ⟨g, k, rfl⟩
  obtain ⟨M, hM⟩ := hU.bdd g
  refine ⟨p ^ k * M, fun χ h => norm_mul_le_of_le ?_ (hM χ h.1)⟩
  grw [← inv_pow, norm_pow, norm_inv, inv_le_of_inv_le₀ (mod_cast hp.out.pos) (E.le_norm_t h.2)]
variable {E}

namespace HolAt
theorem mono (h : E.HolAt c f) (k : c ≤ c') : E.HolAt c' f := fun U hU ε hε =>
  let ⟨a, j, h⟩ := h U hU ε hε; ⟨a, j, fun χ hχ => h χ ⟨hχ.1, E.nearSet_anti k hχ.2⟩⟩
theorem congr (h : E.HolAt c f) (k : ∀ χ ∈ E.nearSet C c, f χ = g χ) : E.HolAt c g := fun U hU ε hε =>
  let ⟨a, j, h⟩ := h U hU ε hε; ⟨a, j, fun χ hχ => k χ hχ.2 ▸ h χ hχ⟩
theorem t_inv : E.HolAt c fun χ : Chars G C => (E.t χ)⁻¹ := fun _ _ _ h => ⟨.single 1 1, 1, by simp [h.le]⟩
variable [NeZero c]
theorem unif (h : E.HolAt c f) (hU : Affinoid U) : UnifLim (E.laurent C) (U ∩ E.nearSet C c) f := by exact E.holAt_iff.1 h U hU
theorem const (v : V) : E.HolAt c fun _ : Chars G C => v := (Hol.const v).holAt E c
theorem add (h : E.HolAt c f) (k : E.HolAt c g) : E.HolAt c fun χ => f χ + g χ := E.holAt_iff.2 fun _ hU => (h.unif hU).add (k.unif hU)
theorem bilin (β : V' →ₗ[C] V →ₗ[C] W) (hβ : ∀ a b, ‖β a b‖ ≤ ‖a‖ * ‖b‖) {f : Chars G C → V'} (h : E.HolAt c f) (k : E.HolAt c g) :
    E.HolAt c fun χ => β (f χ) (g χ) := E.holAt_iff.2 fun _ hU => (h.unif hU).bilin (E.laurent_bdd hU) β hβ (k.unif hU)
theorem map (L : V →L[C] W) (h : E.HolAt c f) : E.HolAt c fun χ => L (f χ) := E.holAt_iff.2 fun _ hU => (h.unif hU).map L
theorem smul {f : Chars G C → C} (h : E.HolAt c f) (k : E.HolAt c g) : E.HolAt c fun χ => f χ • g χ :=
  bilin (LinearMap.lsmul C V) norm_smul_le h k
theorem mul {f g : Chars G C → R} (h : E.HolAt c f) (k : E.HolAt c g) : E.HolAt c fun χ => f χ * g χ :=
  bilin (LinearMap.mul C R) norm_mul_le h k
theorem neg (h : E.HolAt c f) : E.HolAt c fun χ => -f χ := by simpa using (const (-1 : C)).smul h
theorem sub (h : E.HolAt c f) (k : E.HolAt c g) : E.HolAt c fun χ => f χ - g χ := by simpa only [sub_eq_add_neg] using h.add k.neg
theorem sum (s : Finset α) {f : α → Chars G C → V} (h : ∀ i ∈ s, E.HolAt c (f i)) : E.HolAt c fun χ => ∑ i ∈ s, f i χ := by
  rw [← Finset.sum_fn]; exact Finset.sum_induction f _ (fun _ _ => add) (const 0) h
theorem prod (s : Finset α) {f : α → Chars G C → A} (h : ∀ i ∈ s, E.HolAt c (f i)) : E.HolAt c fun χ => ∏ i ∈ s, f i χ := by
  rw [← Finset.prod_fn]; exact Finset.prod_induction f _ (fun _ _ => mul) (const 1) h
theorem pow {f : Chars G C → A} (h : E.HolAt c f) (n : ℕ) : E.HolAt c fun χ => f χ ^ n := by simpa using prod (Finset.range n) fun _ _ => h
theorem det [Fintype α] [DecidableEq α] {f : Chars G C → Matrix α α A} (h : ∀ i j, E.HolAt c fun χ => f χ i j) :
    E.HolAt c fun χ => (f χ).det := by
  simp only [Matrix.det_apply']; exact sum _ fun _ _ => (const _).mul (prod _ fun _ _ => h _ _)
theorem pi [Fintype α] {f : Chars G C → α → V} (h : ∀ i, E.HolAt c fun χ => f χ i) : E.HolAt c f := by
  classical simpa [Finset.univ_sum_single] using sum Finset.univ fun i _ => (h i).map (.single C (fun _ => V) i)
theorem of_tendsto {l : Filter α} [l.NeBot] {F : α → Chars G C → V} (h : ∀ᶠ i in l, E.HolAt c (F i))
    (k : ∀ U, Affinoid U → TendstoUniformlyOn F f l (U ∩ E.nearSet C c)) : E.HolAt c f :=
  E.holAt_iff.2 fun U hU => .of_tendsto (h.mono fun _ h => h.unif hU) (k U hU)
theorem tsum [CompleteSpace V] [IsUltrametricDist V] {F : α → Chars G C → V} (h : ∀ i, E.HolAt c (F i))
    (k : ∀ U, Affinoid U → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ χ ∈ U ∩ E.nearSet C c, ‖F i χ‖ ≤ ε) :
    E.HolAt c fun χ => ∑' i, F i χ := E.holAt_iff.2 fun U hU => .tsum (fun i => (h i).unif hU) (k U hU)
theorem of_pow (M : ℝ) (h : ∀ k : ℕ, ∃ g, E.HolAt c g ∧ ∀ χ ∈ E.nearSet C c, ‖f χ - g χ‖ ≤ M * ‖E.t χ‖ ^ k) : E.HolAt c f := by
  refine E.holAt_iff.2 fun U hU => .of_approx |M| fun ε hε => ?_
  obtain ⟨r, -, h1, hr⟩ := hU.subset_ball_on E.D
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε h1
  refine (h k).imp fun g h => ⟨h.1.unif hU, fun χ hχ => (h.2 χ hχ.2).trans ?_⟩
  exact mul_le_mul (le_abs_self M) ((pow_le_pow_left₀ (norm_nonneg _) (hr hχ.1 _ E.γ_mem) k).trans hk.le) (by positivity) (abs_nonneg M)
theorem inv {f : Chars G C → C} (h : E.HolAt c f) (k : ∀ χ ∈ E.nearSet C c, ‖f χ - 1‖ ≤ ‖E.t χ‖) : E.HolAt c fun χ => (f χ)⁻¹ :=
  E.holAt_iff.2 fun _ hU => let ⟨_, h0, h1, hr⟩ := hU.subset_ball_on E.D
    (h.unif hU).inv (E.laurent_bdd hU) h0.le h1 fun χ hχ => (k χ hχ.2).trans (hr hχ.1 _ E.γ_mem)
end HolAt

namespace HolNear
theorem eventually (h : E.HolNear f) : ∀ᶠ c in atTop, E.HolAt (c + 1) f :=
  h.elim fun c h => (eventually_ge_atTop c).mono fun _ _ => h.mono (by omega)
theorem congr (h : E.HolNear f) (k : ∀ᶠ χ in E.near C, f χ = g χ) : E.HolNear g :=
  (h.eventually.and (E.eventually_near'.1 k)).exists.imp fun _ h => h.1.congr h.2
theorem t_inv : E.HolNear fun χ : Chars G C => (E.t χ)⁻¹ := by exact ⟨0, .t_inv⟩
theorem const (v : V) : E.HolNear fun _ : Chars G C => v := ⟨0, .const v⟩
theorem add (h : E.HolNear f) (k : E.HolNear g) : E.HolNear fun χ => f χ + g χ :=
  (h.eventually.and k.eventually).exists.imp fun _ h => h.1.add h.2
theorem bilin (β : V' →ₗ[C] V →ₗ[C] W) (hβ : ∀ a b, ‖β a b‖ ≤ ‖a‖ * ‖b‖) {f : Chars G C → V'} (h : E.HolNear f) (k : E.HolNear g) :
    E.HolNear fun χ => β (f χ) (g χ) := (h.eventually.and k.eventually).exists.imp fun _ h => h.1.bilin β hβ h.2
theorem map (L : V →L[C] W) (h : E.HolNear f) : E.HolNear fun χ => L (f χ) := Exists.imp (fun _ => .map L) h
theorem smul {f : Chars G C → C} (h : E.HolNear f) (k : E.HolNear g) : E.HolNear fun χ => f χ • g χ :=
  bilin (LinearMap.lsmul C V) norm_smul_le h k
theorem mul {f g : Chars G C → R} (h : E.HolNear f) (k : E.HolNear g) : E.HolNear fun χ => f χ * g χ :=
  bilin (LinearMap.mul C R) norm_mul_le h k
theorem neg (h : E.HolNear f) : E.HolNear fun χ => -f χ := by simpa using (const (-1 : C)).smul h
theorem sub (h : E.HolNear f) (k : E.HolNear g) : E.HolNear fun χ => f χ - g χ := by simpa only [sub_eq_add_neg] using h.add k.neg
theorem sum (s : Finset α) {f : α → Chars G C → V} (h : ∀ i ∈ s, E.HolNear (f i)) : E.HolNear fun χ => ∑ i ∈ s, f i χ := by
  rw [← Finset.sum_fn]; exact Finset.sum_induction f _ (fun _ _ => add) (const 0) h
theorem prod (s : Finset α) {f : α → Chars G C → A} (h : ∀ i ∈ s, E.HolNear (f i)) : E.HolNear fun χ => ∏ i ∈ s, f i χ := by
  rw [← Finset.prod_fn]; exact Finset.prod_induction f _ (fun _ _ => mul) (const 1) h
theorem pow {f : Chars G C → A} (h : E.HolNear f) (n : ℕ) : E.HolNear fun χ => f χ ^ n := by simpa using prod (Finset.range n) fun _ _ => h
theorem det [Fintype α] [DecidableEq α] {f : Chars G C → Matrix α α A} (h : ∀ i j, E.HolNear fun χ => f χ i j) :
    E.HolNear fun χ => (f χ).det := by
  simp only [Matrix.det_apply']; exact sum _ fun _ _ => (const _).mul (prod _ fun _ _ => h _ _)
theorem pi [Fintype α] {f : Chars G C → α → V} (h : ∀ i, E.HolNear fun χ => f χ i) : E.HolNear f := by
  classical simpa [Finset.univ_sum_single] using sum Finset.univ fun i _ => (h i).map (.single C (fun _ => V) i)
theorem inv {f g : Chars G C → C} (h : E.HolNear f) (hg : E.HolNear g) (k : ∀ᶠ χ in E.near C, ‖f χ * g χ - 1‖ ≤ ‖E.t χ‖) :
    E.HolNear fun χ => (f χ)⁻¹ := by
  refine (hg.mul (((h.mul hg).eventually.and (E.eventually_near'.1 k)).exists.imp fun _ h => h.1.inv h.2)).congr (k.mono fun χ k => ?_)
  have : g χ ≠ 0 := fun e => by simpa [e] using k.trans_lt (E.norm_t_lt χ)
  field_simp
theorem inv_sub_one {d : G} (hd : d ∈ E.D) (h : E.ℓ d ≠ 1) {b : C} (hb : ‖b - 1‖ < 1) : E.HolNear fun χ : Chars G C => (b * χ d - 1)⁻¹ := by
  obtain ⟨a, m, k⟩ := E.exists_pow_near C hd h
  have z : E.HolNear fun χ : Chars G C => b * (χ d : C) := ((Hol.const (G := G) (C := C) b).mul (.apply d)).holNear E
  refine (z.sub (const 1)).inv ((sum (.range a) fun i _ => z.pow i).mul ((t_inv (C := C) (E := E)).pow m)) ?_
  filter_upwards [E.eventually_nearSet C (m + 1), E.eventually_le_pow C hb (m + 1)] with χ hχ l
  have t0 := pow_ne_zero m (E.t_ne_zero hχ)
  rw [← mul_assoc, mul_geom_sum, inv_pow, ← div_eq_mul_inv, div_sub_one t0, norm_div, div_le_iff₀ (norm_pos_iff.2 t0), norm_pow, ← pow_succ']
  exact add_le (k χ hχ) (unit_mul_le (pow_sub_one_le le_rfl (E.norm_lt_of_mem χ hd).le a)
    (pow_sub_one_le (E.pow_t_lt χ _).le l a)) (by ring)
theorem affine (h : E.HolNear f) (χ₀ : Chars G C) (k : E.IsHom E' φ) : E'.HolNear fun χ => f (χ₀ * χ.comp φ) := by
  obtain ⟨c, h⟩ := h
  refine ((inv_sub_one (k.mem _ E.γ_mem) (mt (k.ker _ E.γ_mem).1 E.ℓ_γ) (E.norm_t_lt χ₀)).eventually.and (E'.eventually_near'.1
    ((k.tendsto_affine χ₀).eventually (E.eventually_nearSet C (c + 1))))).exists.imp fun c' k => E'.holAt_iff.2 fun U hU => ?_
  refine (h.unif (hU.affine χ₀ φ)).comp (E'.laurent_bdd hU) (fun χ => χ₀ * χ.comp φ) (fun χ h => ⟨⟨χ, h.1, rfl⟩, k.2 χ h.2⟩) ?_
  rintro _ ⟨g, j, rfl⟩
  exact (((k.1.pow j).mul (((Hol.apply g).affine χ₀ φ).holAt E' _)).unif hU).congr fun χ _ => by simp [t]
theorem comp (h : E.HolNear f) (k : E.IsHom E' φ) : E'.HolNear fun χ => f (χ.comp φ) := by simpa using h.affine 1 k
theorem translate (h : E.HolNear f) (χ₀ : Chars G C) : E.HolNear fun χ => f (χ₀ * χ) := by
  simpa only [show ∀ χ : Chars G C, χ.comp (.id G) = χ from fun _ => rfl] using h.affine χ₀ E.isHom_id
theorem approx (h : E.HolNear f) (hU : Affinoid U) : ∀ᶠ χ in E.near C, Approx U fun δ => f (χ * δ) := by
  obtain ⟨c, h⟩ := h
  obtain ⟨r, h0, h1, hr⟩ := hU.subset_ball_on E.D
  filter_upwards [E.eventually_mul_ball (E.eventually_nearSet C (c + 1)) h1, (E.tendsto_norm_t C).eventually_const_lt h1] with χ a b
  refine ((h.unif ((Affinoid.singleton χ).mul hU)).comp hU.unif (χ * ·) (fun δ h => ⟨⟨χ, rfl, δ, h, rfl⟩, a δ (hr h)⟩) ?_).approx
  rintro _ ⟨g, j, rfl⟩
  have t0 := norm_pos_iff.1 (h0.trans b)
  have m (g : G) := ((Hol.apply g).translate χ U hU).unif
  have := UnifLim.inv (f := fun δ => E.t (χ * δ) * (E.t χ)⁻¹) hU.unif (((m E.γ).sub (.const 1)).mul hU.unif (.const _))
    (by positivity) ((div_lt_one (h0.trans b)).2 b) fun δ h => by
      rw [← div_eq_mul_inv, div_sub_one t0, norm_div, E.norm_t_mul_sub]; gcongr; exact hr h _ E.γ_mem
  exact ((((UnifLim.const (E.t χ)⁻¹).mul hU.unif this).pow hU.unif j).mul hU.unif (m g)).congr fun δ _ => by simp [t0]
end HolNear

namespace OverFun
theorem congr (h : E.OverFun f) (k : ∀ᶠ χ in E.near C, f χ = g χ) : E.OverFun g :=
  ⟨h.1.congr k, h.2.imp fun _ h => (h.and k).mono fun _ h => h.2 ▸ h.1⟩
theorem t_inv : E.OverFun fun χ : Chars G C => (E.t χ)⁻¹ :=
  ⟨.t_inv, p, (E.eventually_nearSet C 1).mono fun _ h => (norm_inv _).trans_le (inv_le_of_inv_le₀ (mod_cast hp.out.pos) (E.le_norm_t h))⟩
theorem apply [CompactSpace G] (g : G) : E.OverFun fun χ : Chars G C => (χ g : C) :=
  ⟨(Hol.apply g).holNear E, 1, .of_forall fun χ => (norm_eq_one χ g).le⟩
theorem const (v : V) : E.OverFun fun _ : Chars G C => v := ⟨.const v, ‖v‖, by simp⟩
theorem add (h : E.OverFun f) (k : E.OverFun g) : E.OverFun fun χ => f χ + g χ :=
  ⟨h.1.add k.1, let ⟨a, h⟩ := h.2; let ⟨b, k⟩ := k.2; ⟨a + b, (h.and k).mono fun _ h => norm_add_le_of_le h.1 h.2⟩⟩
theorem bilin (β : V' →ₗ[C] V →ₗ[C] W) (hβ : ∀ a b, ‖β a b‖ ≤ ‖a‖ * ‖b‖) {f : Chars G C → V'} (h : E.OverFun f) (k : E.OverFun g) :
    E.OverFun fun χ => β (f χ) (g χ) :=
  ⟨h.1.bilin β hβ k.1, let ⟨a, h⟩ := h.2; let ⟨b, k⟩ := k.2
    ⟨a * b, (h.and k).mono fun _ h => (hβ _ _).trans (mul_le_mul h.1 h.2 (norm_nonneg _) ((norm_nonneg _).trans h.1))⟩⟩
theorem map (L : V →L[C] W) (h : E.OverFun f) : E.OverFun fun χ => L (f χ) :=
  ⟨h.1.map L, let ⟨a, h⟩ := h.2; (BddOver.clm_bound p L a).imp fun _ k => h.mono fun _ => k _⟩
theorem smul {f : Chars G C → C} (h : E.OverFun f) (k : E.OverFun g) : E.OverFun fun χ => f χ • g χ :=
  bilin (LinearMap.lsmul C V) norm_smul_le h k
theorem mul {f g : Chars G C → R} (h : E.OverFun f) (k : E.OverFun g) : E.OverFun fun χ => f χ * g χ :=
  bilin (LinearMap.mul C R) norm_mul_le h k
theorem neg (h : E.OverFun f) : E.OverFun fun χ => -f χ := by simpa using (const (-1 : C)).smul h
theorem sub (h : E.OverFun f) (k : E.OverFun g) : E.OverFun fun χ => f χ - g χ := by simpa only [sub_eq_add_neg] using h.add k.neg
theorem sum (s : Finset α) {f : α → Chars G C → V} (h : ∀ i ∈ s, E.OverFun (f i)) : E.OverFun fun χ => ∑ i ∈ s, f i χ := by
  rw [← Finset.sum_fn]; exact Finset.sum_induction f _ (fun _ _ => add) (const 0) h
theorem prod (s : Finset α) {f : α → Chars G C → A} (h : ∀ i ∈ s, E.OverFun (f i)) : E.OverFun fun χ => ∏ i ∈ s, f i χ := by
  rw [← Finset.prod_fn]; exact Finset.prod_induction f _ (fun _ _ => mul) (const 1) h
theorem pow {f : Chars G C → A} (h : E.OverFun f) (n : ℕ) : E.OverFun fun χ => f χ ^ n := by simpa using prod (Finset.range n) fun _ _ => h
theorem det [Fintype α] [DecidableEq α] {f : Chars G C → Matrix α α A} (h : ∀ i j, E.OverFun fun χ => f χ i j) :
    E.OverFun fun χ => (f χ).det := by
  simp only [Matrix.det_apply']; exact sum _ fun _ _ => (const _).mul (prod _ fun _ _ => h _ _)
theorem pi [Fintype α] {f : Chars G C → α → V} (h : ∀ i, E.OverFun fun χ => f χ i) : E.OverFun f := by
  classical simpa [Finset.univ_sum_single] using sum Finset.univ fun i _ => (h i).map (.single C (fun _ => V) i)
theorem affine (h : E.OverFun f) (χ₀ : Chars G C) (k : E.IsHom E' φ) : E'.OverFun fun χ => f (χ₀ * χ.comp φ) :=
  ⟨h.1.affine χ₀ k, h.2.imp fun _ h => (k.tendsto_affine χ₀).eventually h⟩
theorem comp (h : E.OverFun f) (k : E.IsHom E' φ) : E'.OverFun fun χ => f (χ.comp φ) := by simpa using h.affine 1 k
theorem translate (h : E.OverFun f) (χ₀ : Chars G C) : E.OverFun fun χ => f (χ₀ * χ) := by
  simpa only [show ∀ χ : Chars G C, χ.comp (.id G) = χ from fun _ => rfl] using h.affine χ₀ E.isHom_id
end OverFun
end Edge
end ArtinSoluble.L
