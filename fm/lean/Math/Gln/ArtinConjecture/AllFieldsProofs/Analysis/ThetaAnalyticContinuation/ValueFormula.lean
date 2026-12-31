import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Zeros
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.MatrixCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.Rules
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Dirac.DistributionRules
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.ZetaMeasure
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.UniformDominance
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.CriticalModuleCoefficient
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.WeakSums
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.TwistCentralValue
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ThetaMeasures.MeasureCoefficientBound.cval
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} {l : E.𝔸 Λ} {c : Vec.Pt K → A} {b : ℤ} [HasQuad K]
  [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C]
  {B : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B] {P : Par N} {ρ : GL (Fin N) K → B} {Z : (G → Pole p (F.Idx N) → B) →ₗ[(NormalClosureIntegers K)[X]] Λ}
  {θ : E.𝔸 Λ} {z : Kˣ} {ω : Λ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000 in
theorem cont_value_aux (hρ : P.IsSub ρ) (hι : IsPointWithWeightVariable K ι) (hz : (z : K) = p) (hω : Eig F P ρ S Z (P.ctr ρ z) 1 ω)
    (hw : HasAdicSumModPowers (fun α => mu F P.s S Λ (fun x => algebraMap _ _ (poleMeasure Z α (P.hk ρ 1 x))) α) θ)
    (hdiv : ∀ (n : ℕ) (x : E.𝔸 Λ), n ≠ 0 → (n * x).IsOver → x.IsOver)
    (sc : IsScal C F S P.s b ι l c (P.hiIn Λ)) (hb : P.big ≤ b) :
    ∀ᶠ y in farOn C 𝔈 S P.s b, thetaU (C := C) S ι P ρ Z y.2 =
      ev ι (ω • Iwasawa.of Λ (S.π z ^ N)) y.2 ^ (y.1.n / 2) * c y.1 * E.val ι (l * θ) y.2 := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  obtain ⟨c0, hco⟩ := isCoef_poleMeasure (Z := Z) hρ
  let ψ : Pole p (F.Idx N) → GL (Fin N) K → Iwasawa Λ G := fun α x => (p : Iwasawa Λ G) ^ c0 * poleMeasure Z α (P.hk ρ 1 x)
  let q : E.𝔸 Λ := algebraMap (Iwasawa Λ G) (E.𝔸 Λ) ((p : Iwasawa Λ G) ^ c0)
  let μ : Pole p (F.Idx N) → E.𝔸 Λ := fun α => mu F P.s S Λ (fun x => algebraMap _ _ (poleMeasure Z α (P.hk ρ 1 x))) α
  obtain ⟨r, hr⟩ := sc.coef_over
  have ho : ∀ α, (l * mu F P.s S Λ (algebraMap _ _ ∘ ψ α) α).Over r r := fun α => hr _ (hco α) α
  have hmu : ∀ α, mu F P.s S Λ (algebraMap _ _ ∘ ψ α) α = q * μ α := by
    intro α
    have e : (algebraMap (Iwasawa Λ G) (E.𝔸 Λ) ∘ ψ α) =
        q • fun x => algebraMap (Iwasawa Λ G) (E.𝔸 Λ) (poleMeasure Z α (P.hk ρ 1 x)) := by
      funext x; simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, ψ, q, map_mul]
    rw [e, mu_smul (ThetaMeasures.MeasureCoefficientBound.poleMeasure_cont hρ α)]
    rfl
  have hW : ArtinAllFields.EF.An.IsWeakAdicLimit atTop (fun s : Finset (Pole p (F.Idx N)) => ∑ α ∈ s, l * mu F P.s S Λ (algebraMap _ _ ∘ ψ α) α)
      (l * q * θ) := by
    have := weakLimit_mul_partial_sums hw (l * q)
    simpa only [hmu, mul_assoc] using this
  have hS := hasSum_val (C := C) hι.point ho hW
  have hOq : (l * q * θ).Over r r := hW.isOver (.of_forall fun s => over_sum ho s)
  have hq : q = ((p ^ c0 : ℕ) : E.𝔸 Λ) := by simp [q]
  have hlθ : (l * θ).IsOver := hdiv (p ^ c0) (l * θ) (pow_ne_zero _ (NeZero.ne p)) ⟨r, r, by
    rw [← hq, ← mul_assoc, mul_comm q l]; exact hOq⟩
  have hval : ∀ᶠ χ in E.near C, E.val ι (l * q * θ) χ = (p : A) ^ c0 * E.val ι (l * θ) χ := by
    filter_upwards [E.val_mul (C := C) hι.point (x := q) (y := l * θ) ⟨0, 0, Bdry.over_algebraMap _⟩ hlθ,
      E.val_algebraMap (C := C) hι.point] with χ e1 e2
    rw [mul_comm l q, mul_assoc, e1, e2, show ((p : Iwasawa Λ G) ^ c0) = algebraMap Λ (Iwasawa Λ G) ((p : Λ) ^ c0) by simp,
      ev_algebraMap, map_pow, map_natCast]
  filter_upwards [sc.coef_value hι hb, hyp_far (C := C) (S := S) (b := b) hb, MeasureScalarRules.of_near hS, MeasureScalarRules.of_near hval]
    with y hcv ⟨hl, norms_le_uniformBound, hhyp⟩ hs hv
  rw [Eig.dilate hρ hι hz hω norms_le_uniformBound hhyp (y.1.n / 2), ev_center, mul_assoc]
  congr 1
  obtain ⟨hh, cU, -, hU⟩ := ThetaMeasures.MeasureCoefficientBound.PoleMeasureCoefficients.under_fs (Z := Z) hρ hι norms_le_uniformBound (U := {y.2}) (by simpa using hhyp) (affinoid_single y.2)
  have key : ∀ α, ((p : ℂ_[p]) ^ c0) • dilate (y.1.n / 2 : ℕ)
      (tt F P.s fun x => (y.2 (S.π (Matrix.GeneralLinearGroup.det x)) : C)⁻¹ • ev ι (poleMeasure Z α (P.hk ρ 1 x)) y.2) α =
      c y.1 * E.val ι (l * mu F P.s S Λ (algebraMap _ _ ∘ ψ α) α) y.2 := by
    intro α
    rw [← hcv (ψ α) (hco α) α, tn]
    have e1 : (fun g : GL (Fin N) K => ((y.1.χ g.det : ℂ_[p]))⁻¹ • ev ι (ψ α g) y.2) =
        ((p : ℂ_[p]) ^ c0) • fun x => (y.2 (S.π (Matrix.GeneralLinearGroup.det x)) : C)⁻¹ • ev ι (poleMeasure Z α (P.hk ρ 1 x)) y.2 := by
      rw [fs_eq hι.point hl α]
      funext g
      simp only [Pi.smul_apply, ψ]
      rw [hι.point.ev_mul, show ((p : Iwasawa Λ G) ^ c0) = algebraMap Λ (Iwasawa Λ G) ((p : Λ) ^ c0) by simp, ev_algebraMap,
        map_pow, map_natCast, ← map_natCast (algebraMap ℂ_[p] A), ← map_pow, ← Algebra.smul_def, smul_comm]
    have hU' : Under (doms N K P.s hh) cU fun x => (y.2 (S.π (Matrix.GeneralLinearGroup.det x)) : C)⁻¹ • ev ι (poleMeasure Z α (P.hk ρ 1 x)) y.2 :=
      hU α y.2 rfl
    rw [e1, tt_smul F hU']
    rfl
  have hp0 : ((p : ℂ_[p]) ^ c0) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p))
  have hT : HasSum (fun α => dilate (y.1.n / 2 : ℕ)
      (tt F P.s fun x => (y.2 (S.π (Matrix.GeneralLinearGroup.det x)) : C)⁻¹ • ev ι (poleMeasure Z α (P.hk ρ 1 x)) y.2) α)
      (((p : ℂ_[p]) ^ c0)⁻¹ • (c y.1 * E.val ι (l * q * θ) y.2)) := by
    have := (hs.mul_left (c y.1)).const_smul ((p : ℂ_[p]) ^ c0)⁻¹
    have hfun : (fun α => dilate (y.1.n / 2 : ℕ)
        (tt F P.s fun x => (y.2 (S.π (Matrix.GeneralLinearGroup.det x)) : C)⁻¹ • ev ι (poleMeasure Z α (P.hk ρ 1 x)) y.2) α) =
        fun α => ((p : ℂ_[p]) ^ c0)⁻¹ • (c y.1 * E.val ι (l * mu F P.s S Λ (algebraMap _ _ ∘ ψ α) α) y.2) := by
      funext α
      rw [← key α, inv_smul_smul₀ hp0]
    rw [hfun]
    exact this
  rw [hT.tsum_eq, hv, ← map_natCast (algebraMap ℂ_[p] A), ← map_pow, ← Algebra.smul_def, mul_smul_comm, inv_smul_smul₀ hp0]

end ThetaMeasures.MeasureCoefficientBound.cval
