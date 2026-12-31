import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
section
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.Pack

theorem det_restrict_range {S : Type} [AddCommGroup S] [Module ℂ S] {d : ℕ} (s : (Fin d → ℂ) →ₗ[ℂ] S)
    (hs : Function.Injective s) (F : Module.End ℂ S) (B : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
    (hF : ∀ w, F (s w) = s (B w)) : ∃ h : ∀ x ∈ LinearMap.range s, F x ∈ LinearMap.range s,
      LinearMap.det (F.restrict h) = LinearMap.det B := by
  have h : ∀ x ∈ LinearMap.range s, F x ∈ LinearMap.range s := by
    rintro x ⟨w, rfl⟩
    exact ⟨B w, (hF w).symm⟩
  refine ⟨h, ?_⟩
  set q := LinearEquiv.ofInjective s hs
  have key : F.restrict h = (q : (Fin d → ℂ) →ₗ[ℂ] LinearMap.range s) ∘ₗ B ∘ₗ (q.symm : LinearMap.range s →ₗ[ℂ] _) := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := q.surjective x
    apply Subtype.ext
    simp only [LinearMap.restrict_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply]
    simp [q, LinearEquiv.ofInjective_apply, hF]
  rw [key, LinearMap.det_conj]

theorem det_symm_eq {d : ℕ} (X : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) :
    LinearMap.det (X.symm : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) = (LinearMap.det (X : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)))⁻¹ := by
  have h1 : LinearMap.det (X.symm : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) * LinearMap.det (X : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) = 1 := by
    rw [← LinearMap.det_comp]
    have : (X.symm : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) ∘ₗ (X : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) = LinearMap.id := by
      ext w : 1
      simp
    rw [this, LinearMap.det_id]
  exact eq_inv_of_mul_eq_one_left h1

theorem det_comp_symm {d : ℕ} (B B' : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) (X X' : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
    (hB : LinearMap.det B = LinearMap.det B')
    (hX : LinearMap.det (X : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) = LinearMap.det (X' : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))) :
    LinearMap.det (B ∘ₗ (X.symm : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))) =
      LinearMap.det (B' ∘ₗ (X'.symm : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))) := by
  rw [LinearMap.det_comp, LinearMap.det_comp, det_symm_eq, det_symm_eq, hB, hX]

theorem det_part {S : Type} [AddCommGroup S] [Module ℂ S] {d : ℕ} (F : Module.End ℂ S)
    (s s' : (Fin d → ℂ) →ₗ[ℂ] S) (hs : Function.Injective s) (hs' : Function.Injective s')
    (B B' : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) (X X' : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
    (hB : LinearMap.det B = LinearMap.det B')
    (hX : LinearMap.det (X : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) = LinearMap.det (X' : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)))
    (h1 : ∀ w, F (s w) = s (B (X.symm w))) (h2 : ∀ w, F (s' w) = s' (B' (X'.symm w))) :
    ∃ (h : ∀ x ∈ LinearMap.range s, F x ∈ LinearMap.range s) (h' : ∀ x ∈ LinearMap.range s', F x ∈ LinearMap.range s'),
      LinearMap.det (F.restrict h) = LinearMap.det (F.restrict h') := by
  obtain ⟨h, hd⟩ := det_restrict_range s hs F (B ∘ₗ (X.symm : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))) (fun w => h1 w)
  obtain ⟨h', hd'⟩ := det_restrict_range s' hs' F (B' ∘ₗ (X'.symm : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))) (fun w => h2 w)
  exact ⟨h, h', by rw [hd, hd', det_comp_symm B B' X X' hB hX]⟩

end IsobaricSumTheory.Pack
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open AutomorphicRepComparison (Fin' Mod)
namespace Pack
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def Grow (φ : Fa K n) : Prop := ∃ (C : ℝ) (r : ℕ), ∀ g, ‖φ g‖ ≤ C * Hgt g ^ r

theorem growth_zero : Grow (0 : Fa K n) := ⟨0, 0, fun g => by simp⟩

theorem growth_smul₂ (c : ℂ) {φ : Fa K n} (hφ : Grow φ) : Grow (c • φ) := by
  obtain ⟨C, r, h⟩ := hφ
  refine ⟨‖c‖ * C, r, fun g => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h g) (norm_nonneg _)

theorem growth_add (hH : ∀ g : G K n, 1 ≤ Hgt g) {φ ψ : Fa K n} (hφ : Grow φ) (hψ : Grow ψ) : Grow (φ + ψ) := by
  obtain ⟨C₁, r₁, h₁⟩ := hφ
  obtain ⟨C₂, r₂, h₂⟩ := hψ
  refine ⟨|C₁| + |C₂|, r₁ + r₂, fun g => ?_⟩
  have a₁ : Hgt g ^ r₁ ≤ Hgt g ^ (r₁ + r₂) := pow_le_pow_right₀ (hH g) (by omega)
  have a₂ : Hgt g ^ r₂ ≤ Hgt g ^ (r₁ + r₂) := pow_le_pow_right₀ (hH g) (by omega)
  have p₁ : 0 ≤ Hgt g ^ r₁ := pow_nonneg (by linarith [hH g]) _
  have p₂ : 0 ≤ Hgt g ^ r₂ := pow_nonneg (by linarith [hH g]) _
  have b₁ : C₁ * Hgt g ^ r₁ ≤ |C₁| * Hgt g ^ (r₁ + r₂) :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) p₁) (mul_le_mul_of_nonneg_left a₁ (abs_nonneg _))
  have b₂ : C₂ * Hgt g ^ r₂ ≤ |C₂| * Hgt g ^ (r₁ + r₂) :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) p₂) (mul_le_mul_of_nonneg_left a₂ (abs_nonneg _))
  calc ‖(φ + ψ) g‖ ≤ ‖φ g‖ + ‖ψ g‖ := by rw [Pi.add_apply]; exact norm_add_le _ _
    _ ≤ |C₁| * Hgt g ^ (r₁ + r₂) + |C₂| * Hgt g ^ (r₁ + r₂) := add_le_add ((h₁ g).trans b₁) ((h₂ g).trans b₂)
    _ = (|C₁| + |C₂|) * Hgt g ^ (r₁ + r₂) := by ring

theorem moderate_of_growth (hH : ∀ g : G K n, 1 ≤ Hgt g)
    (hL : ∀ g : G K n, ∃ (C : ℝ) (N : ℕ), ∀ h : ArchimedeanGL₃ K n, Hgt (g * (h, 1)) ≤ C * ArchimedeanWhittakerTheory.ht h ^ N)
    {φ : Fa K n} (hφ : Grow φ) : Mod φ := by
  obtain ⟨C, r, h⟩ := hφ
  intro g
  obtain ⟨C', N, hC'⟩ := hL g
  have hC : 0 ≤ C := by
    have p : 0 < Hgt g ^ r := pow_pos (by linarith [hH g]) _
    have := (norm_nonneg _).trans (h g)
    exact nonneg_of_mul_nonneg_left this p
  refine ⟨C * C' ^ r, N * r, fun y => ?_⟩
  have hy := hC' y
  have q : Hgt (g * (y, 1)) ^ r ≤ (C' * ArchimedeanWhittakerTheory.ht y ^ N) ^ r := pow_le_pow_left₀ (by linarith [hH (g * (y, 1))]) hy r
  calc ‖φ (g * (y, 1))‖ ≤ C * Hgt (g * (y, 1)) ^ r := h _
    _ ≤ C * (C' * ArchimedeanWhittakerTheory.ht y ^ N) ^ r := mul_le_mul_of_nonneg_left q hC
    _ = C * C' ^ r * ArchimedeanWhittakerTheory.ht y ^ (N * r) := by rw [mul_pow, ← pow_mul]; ring

theorem cont_fin (hS1 : ∀ φ : Fa K n, φ ∈ SmoothKFiniteSpan K n ↔ Fin' φ)
    (hS2 : ∀ φ : Fa K n, RankinSelbergTheory.Sm φ → (∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ RankinSelbergTheory.Fix U φ) →
      Continuous φ ∧ (Fin' φ ↔ IsRightTranslationFinite (StandardMaximalCompactAdelic K n : Set (G K n)) φ)) (f : SmoothKFiniteSpan K n) :
    Continuous f.1 ∧ IsRightTranslationFinite (StandardMaximalCompactAdelic K n : Set (G K n)) f.1 := by
  have hf := (hS1 f.1).1 f.2
  have h2 := hS2 f.1 hf.sm hf.lev
  exact ⟨h2.1, h2.2.1 hf⟩

theorem exists_alg (e : Oper (G K n)) (hS1 : ∀ φ : Fa K n, φ ∈ SmoothKFiniteSpan K n ↔ Fin' φ)
    (hS2 : ∀ φ : Fa K n, RankinSelbergTheory.Sm φ → (∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ RankinSelbergTheory.Fix U φ) →
      Continuous φ ∧ (Fin' φ ↔ IsRightTranslationFinite (StandardMaximalCompactAdelic K n : Set (G K n)) φ))
    (hS6 : ∀ k ∈ StandardMaximalCompactAdelic K n, ∃ d ∈ SmoothKFiniteActionAlgebra K n, ∀ φ, (d φ).1 = rt k φ.1)
    (hP3 : ∀ (k : ℕ) (φ : Fin k → Fa K n), (∀ i, Continuous (φ i) ∧ IsRightTranslationFinite (StandardMaximalCompactAdelic K n : Set (G K n)) (φ i)) →
      ∃ c : StandardMaximalCompactAdelic K n →₀ ℂ, ∀ i, e.act (φ i) = c.sum fun x z => z • rt x.1 (φ i))
    (k : ℕ) (x : Fin k → SmoothKFiniteSpan K n) : ∃ b ∈ SmoothKFiniteActionAlgebra K n, ∀ i, (b (x i)).1 = e.act (x i).1 := by
  obtain ⟨c, hc⟩ := hP3 k (fun i => (x i).1) (fun i => cont_fin hS1 hS2 (x i))
  choose d hdA hdφ using hS6
  refine ⟨c.sum fun κ z => z • d κ.1 κ.2, ?_, fun i => ?_⟩
  · unfold Finsupp.sum
    exact Subalgebra.sum_mem _ fun κ _ => Subalgebra.smul_mem _ (hdA _ _) _
  · rw [hc i]
    rw [Finsupp.sum, Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [LinearMap.smul_apply, Submodule.coe_smul, hdφ]

def operatorEndomorphism (e : Oper (G K n)) (hmem : ∀ f : SmoothKFiniteSpan K n, e.act f.1 ∈ SmoothKFiniteSpan K n)
    (hadd : ∀ f g : SmoothKFiniteSpan K n, e.act (f.1 + g.1) = e.act f.1 + e.act g.1)
    (hsmul : ∀ (c : ℂ) (f : SmoothKFiniteSpan K n), e.act (c • f.1) = c • e.act f.1) : Module.End ℂ (SmoothKFiniteSpan K n) where
  toFun f := ⟨e.act f.1, hmem f⟩
  map_add' f g := Subtype.ext (by simpa using hadd f g)
  map_smul' c f := Subtype.ext (by simpa using hsmul c f)

theorem operatorEndomorphism_val (e : Oper (G K n)) (hmem : ∀ f : SmoothKFiniteSpan K n, e.act f.1 ∈ SmoothKFiniteSpan K n)
    (hadd : ∀ f g : SmoothKFiniteSpan K n, e.act (f.1 + g.1) = e.act f.1 + e.act g.1)
    (hsmul : ∀ (c : ℂ) (f : SmoothKFiniteSpan K n), e.act (c • f.1) = c • e.act f.1) (f : SmoothKFiniteSpan K n) :
    (operatorEndomorphism e hmem hadd hsmul f).1 = e.act f.1 := rfl

end Pack
end IsobaricSumTheory
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open AutomorphicRepComparison (Fin' Mod)
namespace Pack
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem pack_core (hBas : Bas) (hOp : OpAlg) (hSmS : SmS) (hCvK : CvK) (hWords : Words) (hKop : Kop)
    (hExistsKTypeSpace : ExistsKTypeSpace) {T : Submodule ℂ (StandardMaximalCompactAdelic K n → ℂ)} (hT : GoodT T) (e : Oper (G K n)) (he : IsKTypeProjector T e)
    {d : ℕ} (sec : ℂ → Vec d →ₗ[ℂ] Fa K n) (hsec : ∀ t w, Continuous (sec t w) ∧ HasKTypesIn T (sec t w))
    (hinj : ∀ t, Function.Injective (sec t)) (hpres : ∀ o, PreservesKTypes T o → ∃ A, Pres sec o A)
    {η : Fa K n} {o : Oper (G K n)} {A : ℂ → Vec d →L[ℂ] Vec d} (hη : Kern η) (hηo : IsConvolutionOperator η o)
    (hoA : Pres sec o A) (hA0 : Function.Bijective (A 0)) (hLim : Lim sec) (Q : Fa K n → Prop)
    (hQ : ∀ f, Q f → HasKTypesIn T f → ∃ w, sec 0 w = f) :
    ∃ (E : Module.End ℂ (SmoothKFiniteSpan K n)) (M M' : Submodule ℂ (SmoothKFiniteSpan K n)), GoursatData (SmoothKFiniteActionAlgebra K n) E M M' ∧
      (∀ f, HasKTypesIn T (E f).1 ∧ (HasKTypesIn T f.1 → E f = f) ∧ (Q f.1 → HasKTypesIn T f.1 → f ∈ M)) ∧
      ∀ φ ∈ hull (SmoothKFiniteActionAlgebra K n) M', IsLeftRationalInvariant φ.1 ∧ Mod φ.1 := by
  obtain ⟨ψ, hψinj, hψ1, hψ2⟩ := hLim
  obtain ⟨he1, he2, he3⟩ := he
  obtain ⟨hO1, hO2, hO3, hO4, hO5, hO6⟩ := hOp K n
  obtain ⟨hS1, hS2, -, -, -, hS6⟩ := hSmS K n
  have hCv := (hCvK hOp hSmS K n).2
  obtain ⟨-, hTf2, -⟩ := hExistsKTypeSpace hBas K n
  have hKo := hKop hBas hOp hSmS K n
  have hW := hWords K n
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH1, -, -, hHL⟩ := hBas K n
  have hH : ∀ g : G K n, 1 ≤ Hgt g := fun g => (hH1 g).1
  set X := LinearEquiv.ofBijective (A 0 : Vec d →ₗ[ℂ] Vec d) (by exact hA0) with hXdef
  have hXc : (X : Vec d →ₗ[ℂ] Vec d) = (A 0 : Vec d →ₗ[ℂ] Vec d) := LinearMap.ext fun w => rfl
  have hXw : ∀ w, A 0 (X.symm w) = w := fun w => by
    have h := LinearMap.congr_fun hXc (X.symm w)
    rw [LinearEquiv.coe_coe, X.apply_symm_apply, ContinuousLinearMap.coe_coe] at h
    exact h.symm
  obtain ⟨A', hA'1, hA'2, -⟩ := hψ2 o A hoA
  have hdet : IsUnit (LinearMap.det A') := by
    rw [hA'2, ← hXc]
    exact X.isUnit_det'
  set X' := LinearMap.equivOfIsUnitDet hdet with hX'def
  have hX'c : (X' : Vec d →ₗ[ℂ] Vec d) = A' := LinearMap.coe_equivOfIsUnitDet hdet
  have hX'w : ∀ w, A' (X'.symm w) = w := fun w => by
    have h := LinearMap.congr_fun hX'c (X'.symm w)
    rw [LinearEquiv.coe_coe, X'.apply_symm_apply] at h
    exact h.symm
  have hdetX : LinearMap.det (X : Vec d →ₗ[ℂ] Vec d) = LinearMap.det (X' : Vec d →ₗ[ℂ] Vec d) := by
    rw [hXc, hX'c, hA'2]
  have heT : PreservesKTypes T e := fun φ hc ht => by rw [he2 φ hc ht]; exact ht
  obtain ⟨Ae, hAe⟩ := hpres e heT
  have hAe1 : ∀ t w, Ae t w = (fun _ : ℂ => (1 : ℂ)) t • w := fun t w => by
    apply hinj t
    rw [← hAe.2 t w, he2 _ (hsec t w).1 (hsec t w).2]
    simp
  obtain ⟨Ae', hAe'1, -, hAe'3⟩ := hψ2 e Ae hAe
  have heψ : ∀ w, e.act (ψ w) = ψ w := fun w => by
    rw [hAe'1, hAe'3 _ hAe1]
    simp
  have hψT : ∀ w, HasKTypesIn T (ψ w) := fun w => by rw [← heψ w]; exact he1 _ (hψ1 w).1
  have hfin : ∀ η' φ, Kern η' → IsBorelLocallyBounded φ → HasKTypesIn T (cvK η' φ) → Fin' (cvK η' φ) := fun η' φ hη' hφ ht => by
    obtain ⟨hsm, hlev⟩ := (hCv η' hη').2 φ hφ
    exact ((hS2 _ hsm hlev).2).2 (hTf2 T _ hT.fd ht).1
  have hsecη : ∀ w, sec 0 w = cvK η (sec 0 (X.symm w)) := fun w => by
    rw [← hηo _ (hO1 _ (hsec 0 _).1), hoA.2 0, hXw]
  have hψη : ∀ w, ψ w = cvK η (ψ (X'.symm w)) := fun w => by
    rw [← hηo _ (hψ1 _).1, hA'1, hX'w]
  have hsecF : ∀ w, sec 0 w ∈ SmoothKFiniteSpan K n := fun w => by
    rw [hS1, hsecη w]
    exact hfin _ _ hη (hO1 _ (hsec 0 _).1) (by rw [← hsecη w]; exact (hsec 0 w).2)
  have hψF : ∀ w, ψ w ∈ SmoothKFiniteSpan K n := fun w => by
    rw [hS1, hψη w]
    exact hfin _ _ hη (hψ1 _).1 (by rw [← hψη w]; exact hψT w)
  set s := LinearMap.codRestrict (SmoothKFiniteSpan K n) (sec 0) hsecF with hsdef
  set s' := LinearMap.codRestrict (SmoothKFiniteSpan K n) ψ hψF with hs'def
  have hs : Function.Injective s := fun a b h => hinj 0 (congrArg Subtype.val h)
  have hs' : Function.Injective s' := fun a b h => hψinj (congrArg Subtype.val h)
  have hLB : ∀ f : SmoothKFiniteSpan K n, IsBorelLocallyBounded f.1 := fun f => hO1 _ (cont_fin hS1 hS2 f).1
  have hmem : ∀ f : SmoothKFiniteSpan K n, e.act f.1 ∈ SmoothKFiniteSpan K n := fun f => by
    obtain ⟨b, -, hb⟩ := exists_alg e hS1 hS2 hS6 he3 1 (fun _ => f)
    rw [← hb 0]
    exact (b f).2
  have hadd : ∀ f g : SmoothKFiniteSpan K n, e.act (f.1 + g.1) = e.act f.1 + e.act g.1 := fun f g =>
    (hO3 e f.1).2.2.2.1 g.1 (hLB f) (hLB g)
  have hsmul : ∀ (c : ℂ) (f : SmoothKFiniteSpan K n), e.act (c • f.1) = c • e.act f.1 := fun c f => (hO3 e f.1).2.2.1 c
  set E := operatorEndomorphism e hmem hadd hsmul with hEdef
  refine ⟨E, LinearMap.range s, LinearMap.range s', ⟨?_, ?_, inferInstance, inferInstance, ?_, ?_, ?_⟩,
    fun f => ⟨?_, ?_, ?_⟩, ?_⟩
  · apply LinearMap.ext
    intro f
    apply Subtype.ext
    show e.act (e.act f.1) = e.act f.1
    exact he2 _ ((hO3 e f.1).2.1 (cont_fin hS1 hS2 f).1) (he1 _ (hLB f))
  · intro k x
    obtain ⟨b, hb, hbx⟩ := exists_alg e hS1 hS2 hS6 he3 k x
    exact ⟨b, hb, fun i => Subtype.ext (hbx i)⟩
  · rintro x ⟨w, rfl⟩
    apply Subtype.ext
    show e.act (sec 0 w) = sec 0 w
    exact he2 _ (hsec 0 w).1 (hsec 0 w).2
  · rintro x ⟨w, rfl⟩
    apply Subtype.ext
    show e.act (ψ w) = ψ w
    exact heψ w
  · intro b hb
    obtain ⟨ηb, hηb, hWb⟩ := hW b hb η hη
    obtain ⟨ob, hob, -, -, hobL⟩ := hKo ηb hηb
    obtain ⟨p, hp⟩ := (hO6 e ob 1).1
    have hpT : PreservesKTypes T p := fun φ hc ht => by
      rw [hp φ (hO1 φ hc)]
      exact he1 _ ((hO3 ob φ).1 (hO1 φ hc))
    obtain ⟨Ab, hAb⟩ := hpres p hpT
    obtain ⟨Ab', hAb'1, hAb'2, -⟩ := hψ2 p Ab hAb
    refine det_part (E * b) s s' hs hs' (Ab 0 : Vec d →ₗ[ℂ] Vec d) Ab' X X' hAb'2.symm hdetX ?_ ?_
    · intro w
      apply Subtype.ext
      show e.act (b (s w)).1 = sec 0 (Ab 0 (X.symm w))
      have hφ := hO1 _ (hsec 0 (X.symm w)).1
      rw [hWb _ (s w) hφ (hsecη w), ← hob _ hφ, ← hp _ hφ, hAb.2 0]
    · intro w
      apply Subtype.ext
      show e.act (b (s' w)).1 = ψ (Ab' (X'.symm w))
      have hφ := (hψ1 (X'.symm w)).1
      rw [hWb _ (s' w) hφ (hψη w), ← hob _ hφ, ← hp _ hφ, hAb'1]
  · exact he1 _ (hLB f)
  · intro h
    apply Subtype.ext
    exact he2 _ (cont_fin hS1 hS2 f).1 h
  · intro hq ht
    obtain ⟨w, hw⟩ := hQ _ hq ht
    exact ⟨w, Subtype.ext hw⟩
  · intro φ hφ
    have key : IsLeftRationalInvariant φ.1 ∧ Grow φ.1 := by
      induction hφ using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b, hb, x, ⟨w, rfl⟩, rfl⟩ := hy
        obtain ⟨ηb, hηb, hWb⟩ := hW b hb η hη
        obtain ⟨ob, -, -, -, hobL⟩ := hKo ηb hηb
        have hφ := (hψ1 (X'.symm w)).1
        rw [hWb _ (s' w) hφ (hψη w)]
        obtain ⟨C, r, hC⟩ := (hψ1 (X'.symm w)).2.2
        obtain ⟨C', hC'⟩ := (hobL _ hφ).2 C r hC
        exact ⟨(hobL _ hφ).1 (hψ1 _).2.1, C', r, hC'⟩
      | zero =>
        show IsLeftRationalInvariant (0 : Fa K n) ∧ Grow (0 : Fa K n)
        exact ⟨fun γ g => rfl, growth_zero⟩
      | add x y _ _ hx hy =>
        show IsLeftRationalInvariant (x.1 + y.1) ∧ Grow (x.1 + y.1)
        exact ⟨fun γ g => by simp only [Pi.add_apply, hx.1 γ g, hy.1 γ g], growth_add hH hx.2 hy.2⟩
      | smul c x _ hx =>
        show IsLeftRationalInvariant (c • x.1) ∧ Grow (c • x.1)
        exact ⟨fun γ g => by simp only [Pi.smul_apply, hx.1 γ g], growth_smul₂ c hx.2⟩
    exact ⟨key.1, moderate_of_growth hH hHL key.2⟩

end Pack
end IsobaricSumTheory
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)

theorem pack_main : Pack' := by
  intro hBas hOp hLev hHex hCore hSmS hCvK hWords hKop hCharacterProjectionTrace hExistsKTypeSpace hFlatSectionsExistence hSecB hFlatSectionsOperators K _ _ r m π hm hN T v hT hv
  obtain ⟨Hf, hHf⟩ := hHex hBas hLev K r m hm
  obtain ⟨⟨d, sec, hsec⟩, hSecD⟩ := hFlatSectionsExistence K r m π hm T Hf hT hHf
  obtain ⟨c, x, hcx⟩ := hSecD d sec hsec
  obtain ⟨hsB1, hsB2, hsB3⟩ := hSecB K r m π hm T Hf d sec hT hHf hsec
  obtain ⟨hsS1, hsS2⟩ := hFlatSectionsOperators K r m π hm T Hf d sec hT hHf hsec
  have hSmD : HasSmoothingBijectiveOperator sec := fun t₀ => by
    obtain ⟨η, o, A, -, -, ho, hP, hA⟩ := hsS1 t₀
    exact ⟨o, A, hP, hA, ho⟩
  have hLim := hCore K r m hm hN d sec c x v hcx (hsS2 v hv) hSmD
  obtain ⟨e, he⟩ := hCharacterProjectionTrace hBas hOp K _ T hT
  obtain ⟨η, o, A, hη, hηo, -, hoA, hA0⟩ := hsS1 0
  exact Pack.pack_core hBas hOp hSmS hCvK hWords hKop hExistsKTypeSpace hT e he sec hsB1 hsB2 hsB3 hη hηo hoA hA0 hLim
    (IsContinuousInducedSection π 0) (fun f hf ht => (hsec.2.2 f).2 ⟨hf, ht⟩)

end IsobaricSumTheory
end
end
