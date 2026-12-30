import Gln.Functoriality.TensorProducts.ExactParameter.Defs
open NumberField Filter Complex
open scoped Classical Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Q
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ GF)
open AutomorphicRepComparison (Fa Fin' Pre Mod)
open RamanujanSelberg (GK GLFin capelli SmoothAt)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem ht_one (h : ArchimedeanGL₃ K n) : 1 ≤ ArchimedeanWhittakerTheory.ht h := by
  unfold ArchimedeanWhittakerTheory.ht; linarith [norm_nonneg (RankinSelbergTheory.rI h), norm_nonneg (RankinSelbergTheory.rI h⁻¹)]
theorem mod_add {φ ψ : Fa K n} (a : Mod φ) (b : Mod ψ) : Mod (φ + ψ) := fun g => by
  obtain ⟨C, N, h⟩ := a g
  obtain ⟨C', N', h'⟩ := b g
  refine ⟨|C| + |C'|, N + N', fun x => ?_⟩
  have o := ht_one x
  have p1 : ArchimedeanWhittakerTheory.ht x ^ N ≤ ArchimedeanWhittakerTheory.ht x ^ (N + N') := pow_le_pow_right₀ o (by omega)
  have p2 : ArchimedeanWhittakerTheory.ht x ^ N' ≤ ArchimedeanWhittakerTheory.ht x ^ (N + N') := pow_le_pow_right₀ o (by omega)
  have q := pow_nonneg (zero_le_one.trans o) N
  have q' := pow_nonneg (zero_le_one.trans o) N'
  calc ‖(φ + ψ) (g * (x, 1))‖ ≤ ‖φ (g * (x, 1))‖ + ‖ψ (g * (x, 1))‖ := norm_add_le _ _
    _ ≤ C * ArchimedeanWhittakerTheory.ht x ^ N + C' * ArchimedeanWhittakerTheory.ht x ^ N' := add_le_add (h x) (h' x)
    _ ≤ |C| * ArchimedeanWhittakerTheory.ht x ^ (N + N') + |C'| * ArchimedeanWhittakerTheory.ht x ^ (N + N') := by
        have a1 : C * ArchimedeanWhittakerTheory.ht x ^ N ≤ |C| * ArchimedeanWhittakerTheory.ht x ^ (N + N') :=
          (mul_le_mul_of_nonneg_right (le_abs_self C) q).trans (mul_le_mul_of_nonneg_left p1 (abs_nonneg C))
        have a2 : C' * ArchimedeanWhittakerTheory.ht x ^ N' ≤ |C'| * ArchimedeanWhittakerTheory.ht x ^ (N + N') :=
          (mul_le_mul_of_nonneg_right (le_abs_self C') q').trans (mul_le_mul_of_nonneg_left p2 (abs_nonneg C'))
        linarith
    _ = (|C| + |C'|) * ArchimedeanWhittakerTheory.ht x ^ (N + N') := by ring
theorem mod_smul (c : ℂ) {φ : Fa K n} (a : Mod φ) : Mod (c • φ) := fun g => by
  obtain ⟨C, N, h⟩ := a g
  refine ⟨‖c‖ * C, N, fun x => ?_⟩
  rw [Pi.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) (norm_nonneg c)
theorem mod_rightTranslate_finite (h : GF K n) {φ : Fa K n} (a : Mod φ) : Mod (rt ((1, h) : GK K n) φ) := fun g => by
  obtain ⟨C, N, e⟩ := a (g * (1, h))
  refine ⟨C, N, fun x => ?_⟩
  have : g * ((x, 1) : GK K n) * ((1, h) : GK K n) = g * ((1, h) : GK K n) * (x, 1) := by
    simp only [mul_assoc]; congr 1; exact Prod.ext (by simp) (by simp)
  show ‖φ (g * (x, 1) * (1, h))‖ ≤ _
  rw [this]; exact e x
theorem pre_add {φ ψ : Fa K n} (a : Pre φ) (b : Pre ψ) : Pre (φ + ψ) :=
  { ((InducedModule.finC K n).1 φ ψ a.toFin' b.toFin').1 with
    inv := fun γ g => by simp only [Pi.add_apply, a.inv γ g, b.inv γ g]
    mod := mod_add a.mod b.mod }
theorem pre_smul (c : ℂ) {φ : Fa K n} (a : Pre φ) : Pre (c • φ) :=
  { ((InducedModule.finC K n).1 _ φ ((InducedModule.finC K n).2.1 c) a.toFin').2 with
    inv := fun γ g => by simp only [Pi.smul_apply, a.inv γ g]
    mod := mod_smul c a.mod }
theorem pre_zero : Pre (0 : Fa K n) := by
  have := pre_smul (0 : ℂ) (φ := (0 : Fa K n)) ?_
  · simpa using this
  exact { ((InducedModule.finC K n).2.1 0) with inv := fun _ _ => rfl, mod := fun g => ⟨0, 0, fun x => by simp⟩ }
theorem pre_rightTranslate_finite (h : GF K n) {φ : Fa K n} (a : Pre φ) : Pre (rt ((1, h) : GK K n) φ) :=
  { ((InducedModule.finC K n).2.2.1 φ a.toFin').2.2.2.2.1 h with
    inv := fun γ g => by show φ (_ * g * _) = φ (g * _); rw [mul_assoc, a.inv]
    mod := mod_rightTranslate_finite h a.mod }
theorem pre_span {s : Set (Fa K n)} (h : ∀ φ ∈ s, Pre φ) : ∀ φ ∈ Submodule.span ℂ s, Pre φ := fun φ hφ => by
  induction hφ using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact pre_zero
  | add x y _ _ a b => exact pre_add a b
  | smul c x _ a => exact pre_smul c a
section cap
variable {𝕜 : Type} [RCLike 𝕜] {H : Type} [Group H] (j : GLFin n 𝕜 →* H)
def IsCapelliEigenfunction (c : ℂ → ℂ) (φ : H → ℂ) : Prop := SmoothAt j φ ∧ ∀ z, capelli j z φ = c z • φ
variable {j}
theorem isCapelliEigenfunction_add {c : ℂ → ℂ} {φ ψ : H → ℂ} (a : IsCapelliEigenfunction j c φ) (b : IsCapelliEigenfunction j c ψ) : IsCapelliEigenfunction j c (φ + ψ) := by
  refine ⟨RamanujanSelberg.CapelliAlongHomomorphism.sa_add a.1 b.1, fun z => funext fun g => ?_⟩
  have e : (fun x => (φ + ψ) (g * j x)) = (fun x => φ (g * j x)) + fun x => ψ (g * j x) := rfl
  rw [RamanujanSelberg.CapelliAlongHomomorphism.cap_one, e, RamanujanSelberg.CapelliAlongHomomorphism.cap_add RamanujanSelberg.capCalc (RamanujanSelberg.CapelliAlongHomomorphism.smooth_translate_of_smoothAt a.1 g) (RamanujanSelberg.CapelliAlongHomomorphism.smooth_translate_of_smoothAt b.1 g), Pi.add_apply,
    ← RamanujanSelberg.CapelliAlongHomomorphism.cap_one, ← RamanujanSelberg.CapelliAlongHomomorphism.cap_one, a.2, b.2]
  simp [mul_add]
theorem isCapelliEigenfunction_smul {c : ℂ → ℂ} {φ : H → ℂ} (a : IsCapelliEigenfunction j c φ) (d : ℂ) : IsCapelliEigenfunction j c (d • φ) := by
  refine ⟨RamanujanSelberg.CapelliAlongHomomorphism.sa_smul a.1 d, fun z => funext fun g => ?_⟩
  have e : (fun x => (d • φ) (g * j x)) = d • fun x => φ (g * j x) := rfl
  rw [RamanujanSelberg.CapelliAlongHomomorphism.cap_one, e, RamanujanSelberg.CapelliAlongHomomorphism.cap_smul RamanujanSelberg.capCalc (RamanujanSelberg.CapelliAlongHomomorphism.smooth_translate_of_smoothAt a.1 g), Pi.smul_apply, ← RamanujanSelberg.CapelliAlongHomomorphism.cap_one, a.2]
  simp only [Pi.smul_apply, smul_eq_mul]; ring
theorem isCapelliEigenfunction_zero (c : ℂ → ℂ) : IsCapelliEigenfunction j c (0 : H → ℂ) := by
  have := isCapelliEigenfunction_smul (j := j) (c := c) (φ := 0) ⟨RamanujanSelberg.CapelliAlongHomomorphism.sa_zero j, fun z => ?_⟩ 0
  · simpa using this
  funext g
  rw [RamanujanSelberg.CapelliAlongHomomorphism.cap_one]
  have e : (fun x => (0 : H → ℂ) (g * j x)) = (0 : ℂ) • fun x => (0 : H → ℂ) (g * j x) := funext fun x => by simp
  rw [e, RamanujanSelberg.CapelliAlongHomomorphism.cap_smul RamanujanSelberg.capCalc (RamanujanSelberg.CapelliAlongHomomorphism.smooth_translate_of_smoothAt (RamanujanSelberg.CapelliAlongHomomorphism.sa_zero j) g)]; simp
theorem isCapelliEigenfunction_of_mem_span {c : ℂ → ℂ} {s : Set (H → ℂ)} (h : ∀ φ ∈ s, IsCapelliEigenfunction j c φ) : ∀ φ ∈ Submodule.span ℂ s, IsCapelliEigenfunction j c φ := fun φ hφ => by
  induction hφ using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact isCapelliEigenfunction_zero c
  | add x y _ _ a b => exact isCapelliEigenfunction_add a b
  | smul d x _ a => exact isCapelliEigenfunction_smul a d
theorem capelli_rightTranslate₃ {x : H} (hx : ∀ a, j a * x = x * j a) (z : ℂ) (φ : H → ℂ) : capelli j z (rt x φ) = rt x (capelli j z φ) :=
  funext fun g => by
    rw [RamanujanSelberg.CapelliAlongHomomorphism.cap_one]
    have e : (fun y => rt x φ (g * j y)) = fun y => φ (g * x * j y) := funext fun y => by
      show φ (g * j y * x) = _; rw [mul_assoc, hx, ← mul_assoc]
    rw [e, ← RamanujanSelberg.CapelliAlongHomomorphism.cap_one]; rfl
theorem CE_rt_of_commute {c : ℂ → ℂ} {φ : H → ℂ} (a : IsCapelliEigenfunction j c φ) {x : H} (hx : ∀ y, j y * x = x * j y) : IsCapelliEigenfunction j c (rt x φ) := by
  refine ⟨fun g => ?_, fun z => by rw [capelli_rightTranslate₃ hx, a.2]; rfl⟩
  obtain ⟨Φ, h1, h2⟩ := a.1 (g * x)
  exact ⟨Φ, h1, fun y => by rw [← h2]; show φ (g * j y * x) = _; rw [mul_assoc, hx, ← mul_assoc]⟩
end cap
theorem slot_ind {ι : Type} [DecidableEq ι] {Y : ι → Type} (A G : ∀ i, Set (Y i)) (Pr : (∀ i, Y i) → Prop) (hG : ∀ i, G i ⊆ A i)
    (base : ∀ f, (∀ i, f i ∈ G i) → Pr f)
    (step : ∀ f, (∀ i, f i ∈ A i) → {i | f i ∉ G i}.Finite → ∀ i, (∀ y ∈ G i, Pr (Function.update f i y)) → Pr f) :
    ∀ f, (∀ i, f i ∈ A i) → {i | f i ∉ G i}.Finite → Pr f := by
  have key : ∀ T : Finset ι, ∀ f, (∀ i, f i ∈ A i) → (∀ i ∉ T, f i ∈ G i) → Pr f := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun f _ h => base f fun i => h i (Finset.notMem_empty i)
    | insert i T hi ih =>
      intro f ha hg
      refine step f ha ((T.finite_toSet.insert i).subset fun j hj => ?_) i fun y hy => ih _ (fun j => ?_) fun j hj => ?_
      · by_contra c
        simp only [Set.mem_insert_iff, Finset.mem_coe] at c
        exact hj (hg j (by simpa [Finset.mem_insert] using c))
      · by_cases e : j = i
        · subst e; simpa using hG j hy
        · rw [Function.update_of_ne e]; exact ha j
      · by_cases e : j = i
        · subst e; simpa using hy
        · rw [Function.update_of_ne e]; exact hg j (by simp [Finset.mem_insert, e, hj])
  intro f ha hf
  exact key hf.toFinset f ha fun i hi => by simpa using hi
theorem finite_pi_of_subsingleton_off_finite {ι : Type} {Y : ι → Type} (G : ∀ i, Set (Y i)) (hG : ∀ i, (G i).Finite) (F : Set ι) (hF : F.Finite)
    (hs : ∀ i ∉ F, (G i).Subsingleton) : {f : ∀ i, Y i | ∀ i, f i ∈ G i}.Finite := by
  have := hF.to_subtype
  refine Set.Finite.of_finite_image (f := fun f (i : F) => f i.1) ((Set.Finite.pi (t := fun i : F => G i.1)
    fun i => hG i.1).subset ?_) fun f hf f' hf' e => funext fun i => ?_
  · rintro _ ⟨f, hf, rfl⟩; exact fun i _ => hf i.1
  · by_cases h : i ∈ F
    · exact congrFun e ⟨i, h⟩
    · exact hs i h (hf i) (hf' i)
end FontaineMazurTheory.Q
