import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.Integrability
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaDerivativeDecay
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OmegaIntegrability
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGaloisProofs.StabilizerFiniteness ArtinGaloisProofs.ThetaIntegralHolomorphy
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def thetaFormPairedTerm (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (x x' : X.H) (v' : X.δ → ℂ)
    (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (l : GL (Fin N) K) (w : X.ι ⊕ Fin X.q → X.H × X.H) : ℂ :=
  φ (a⁻¹ * iK K N l * a').val * cexp (-∑ σ : X.Φ, (X.u x x' l σ * l.val.map σ.1).trace) *
    (Matrix.of fun i j : X.ι => X.du x x' l (w (.inl i)) j.1 j.2.1 j.2.2).det *
    (v' ⬝ᵥ X.Q x x' l *ᵥ β (fun i => (w (.inr i)).2))

theorem omegaDensity_mv2 (φ : Setup.Test (K := K) (N := N)) (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) (g : GL (Fin N) K)
    {u0 : FiniteAdelicGeneralLinear₂ K N} (hu0 : u0 ∈ X.U) {x x' : X.H} (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (v' : X.δ → ℂ)
    {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η) (l : GL (Fin N) K) (w : X.ι ⊕ Fin X.q → X.H × X.H) :
    thetaFormPairedTerm X φ a (iK K N g * a' * u0) x (X.act g x') v' (η (X.act g x') (iK K N g * a' * u0)) (l * g⁻¹)
      (fun j => ((w j).1, X.act g (w j).2)) = thetaFormPairedTerm X φ a a' x x' v' (η x' a') l w := by
  have hgx := act_cone X g hx'
  have hβ : ∀ v : Fin X.q → X.H, η (X.act g x') (iK K N g * a' * u0) (fun i => X.act g (v i)) =
      X.tensorRepMatrix (fun σ => g.val.map σ) *ᵥ η x' a' v := fun v => by
    rw [hη.lev u0 hu0 _ hgx, hη.eqv g x' hx' a' v]; simp [Setup.ρ]
  have hφ' : φ (a⁻¹ * iK K N (l * g⁻¹) * (iK K N g * a' * u0)).val = φ (a⁻¹ * iK K N l * a').val := by
    have e : a⁻¹ * iK K N (l * g⁻¹) * (iK K N g * a' * u0) = a⁻¹ * iK K N l * a' * u0 := by
      simp only [map_mul, map_inv]; group
    rw [e, Units.val_mul]; exact (hφ.2.2 u0 hu0 _).1
  have htr : ∀ σ : X.Φ, (X.u x (X.act g x') (l * g⁻¹) σ * (l * g⁻¹).val.map σ.1).trace =
      (X.u x x' l σ * l.val.map σ.1).trace := fun σ => by
    rw [u_mv2, map_mul', show g.val.map σ.1 * X.u x x' l σ * (l.val.map σ.1 * (g⁻¹).val.map σ.1) =
      (g.val.map σ.1 * (X.u x x' l σ * l.val.map σ.1)) * (g⁻¹).val.map σ.1 by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, map_inv_mul_map_eq_one₂, Matrix.one_mul]
  have hdet := det_left X (fun i σ => X.du x x' l (w (.inl i)) σ) (fun σ => g.val.map σ.1)
  have hps : (∏ σ : X.Φ, (g.val.map σ.1).det ^ N) * ∏ σ : X.Φ, (g.val.map σ.1).det ^ (-(N : ℤ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun σ _ => ?_
    rw [_root_.zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ (det_map_ne g σ.1))]
  simp only [thetaFormPairedTerm, hφ', htr, du_act_right, hdet, Q_mv2 X hx hx', hβ]
  rw [Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _
    (X.tensorRepMatrix fun σ => (g⁻¹).val.map σ), ten_map_inv_mul_ten_map, Matrix.one_mulVec, smul_eq_mul]
  linear_combination (φ (a⁻¹ * iK K N l * a').val *
    cexp (-∑ σ : X.Φ, (X.u x x' l σ * l.val.map σ.1).trace) *
    (Matrix.of fun i j : X.ι => X.du x x' l (w (.inl i)) j.1 j.2.1 j.2.2).det *
    (v' ⬝ᵥ X.Q x x' l *ᵥ η x' a' (fun i => (w (.inr i)).2))) * hps

def omegaDensityMultilinear (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (x x' : X.H) (v' : X.δ → ℂ)
    (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (l : GL (Fin N) K) :
    MultilinearMap ℝ (fun _ : X.ι ⊕ Fin X.q => X.H × X.H) ℂ :=
  (φ (a⁻¹ * iK K N l * a').val * cexp (-∑ σ : X.Φ, (X.u x x' l σ * l.val.map σ.1).trace)) •
  multilinearProd (LinearMap.mul ℝ ℂ) (((Matrix.detRowAlternating (R := ℂ) (n := X.ι)).toMultilinearMap.restrictScalars ℝ).compLinearMap
      fun _ => duRowLinearMap X x x' l)
    ((matrixBilinearPairing X (X.Q x x' l) v').compMultilinearMap
      (β.toAlternatingMap.toMultilinearMap.compLinearMap fun _ => LinearMap.snd ℝ X.H X.H))

lemma omegaDensityMultilinear_apply (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (x x' : X.H) (v' : X.δ → ℂ)
    (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (l : GL (Fin N) K) (w : X.ι ⊕ Fin X.q → X.H × X.H) :
    omegaDensityMultilinear X φ a a' x x' v' β l w = thetaFormPairedTerm X φ a a' x x' v' β l w := by
  simp only [omegaDensityMultilinear, _root_.smul_apply, multilinearProd_apply, LinearMap.comp_apply, LinearMap.mul_apply',
    MultilinearMap.compLinearMap_apply, LinearMap.snd_apply, MultilinearMap.coe_restrictScalars,
    LinearMap.compMultilinearMap_apply, thetaFormPairedTerm, duRowLinearMap, matrixBilinearPairing, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
    smul_eq_mul]
  show _ * ((Matrix.of fun i j : X.ι => X.du x x' l (w (.inl i)) j.1 j.2.1 j.2.2).det *
    (v' ⬝ᵥ X.Q x x' l *ᵥ β fun i => (w (.inr i)).2)) = _
  ring

lemma summable_omd (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) {x x' : X.H}
    (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (v' : X.δ → ℂ) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ))
    (w : X.ι ⊕ Fin X.q → X.H × X.H) : Summable fun l => thetaFormPairedTerm X φ a a' x x' v' β l w :=
  ((((hP K N X).2 P φ a a' v' (β fun i => (w (.inr i)).2) hPol hφ).2 x hx x' hx').2 fun i => w (.inl i)).summable

def omA (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) {x x' : X.H}
    (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (v' : X.δ → ℂ) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    (X.H × X.H) [⋀^(X.ι ⊕ Fin X.q)]→ₗ[ℝ] ℂ :=
  MultilinearMap.alternatization (tsumML (fun l => omegaDensityMultilinear X φ a a' x x' v' β l)
    fun w => by simpa only [omegaDensityMultilinear_apply] using summable_omd X hP hPol hφ a a' hx hx' v' β w)

lemma omA_apply (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) {x x' : X.H}
    (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (v' : X.δ → ℂ) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ))
    (w : X.ι ⊕ Fin X.q → X.H × X.H) : omA X hP hPol hφ a a' hx hx' v' β w =
      ∑ τ : Equiv.Perm (X.ι ⊕ Fin X.q), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∑' l, thetaFormPairedTerm X φ a a' x x' v' β l (fun j => w (τ j)) := by
  simp only [omA, MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply, tsumML_apply,
    omegaDensityMultilinear_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]

def topA (Ω : (X.H × X.H) [⋀^(X.ι ⊕ Fin X.q)]→ₗ[ℝ] ℂ) (v : Fin X.q → X.H) : X.H [⋀^X.ι]→ₗ[ℝ] ℂ where
  toFun y := Ω (Sum.elim (fun i => ((0 : X.H), y i)) (fun i => (v i, (0 : X.H))))
  map_update_add' y i p q := by
    have e : ∀ c : X.H, Sum.elim (fun k => ((0 : X.H), Function.update y i c k)) (fun k => (v k, (0 : X.H))) =
        Function.update (Sum.elim (fun k => ((0 : X.H), y k)) (fun k => (v k, (0 : X.H)))) (.inl i) (0, c) := by
      intro c; funext k; rcases k with k | k
      · by_cases h : k = i
        · subst h; simp
        · simp [Function.update_of_ne h, h]
      · simp
    rw [e, e, e, show ((0 : X.H), p + q) = ((0 : X.H), p) + (0, q) by simp]
    exact Ω.map_update_add _ _ _ _
  map_update_smul' y i c p := by
    have e : ∀ c : X.H, Sum.elim (fun k => ((0 : X.H), Function.update y i c k)) (fun k => (v k, (0 : X.H))) =
        Function.update (Sum.elim (fun k => ((0 : X.H), y k)) (fun k => (v k, (0 : X.H)))) (.inl i) (0, c) := by
      intro c; funext k; rcases k with k | k
      · by_cases h : k = i
        · subst h; simp
        · simp [Function.update_of_ne h, h]
      · simp
    rw [e, e, show ((0 : X.H), c • p) = c • ((0 : X.H), p) by simp]
    exact Ω.map_update_smul _ _ _ _
  map_eq_zero_of_eq' y i j hij hne :=
    Ω.map_eq_zero_of_eq _ (i := .inl i) (j := .inl j) (by simp [hij]) (by simpa using hne)

lemma topA_apply (Ω : (X.H × X.H) [⋀^(X.ι ⊕ Fin X.q)]→ₗ[ℝ] ℂ) (v : Fin X.q → X.H) (y : X.ι → X.H) :
    topA X Ω v y = Ω (Sum.elim (fun i => ((0 : X.H), y i)) (fun i => (v i, (0 : X.H)))) := rfl

def ThetaFormArgumentVectors (v : Fin X.q → X.H) : X.ι ⊕ Fin X.q → X.H × X.H := Sum.elim (fun i => ((0 : X.H), X.e i)) (fun i => (v i, (0 : X.H)))

end ArtinGaloisProofs.OmegaIntegrability
