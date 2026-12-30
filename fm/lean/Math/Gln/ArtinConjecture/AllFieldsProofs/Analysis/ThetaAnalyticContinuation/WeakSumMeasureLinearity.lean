import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Measures
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.Rules
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.MeasureCoefficientBound
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.ZetaMeasure
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.WeakSumCoefficients
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.WeakSumPadicIntegral
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ThetaMeasures.MeasureCoefficientBound.WeakSum
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology ArtinAllFields.Cx.Lc
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
open Vec.CoefficientExtension₂
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K}
  {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [HasQuad K] [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ]
  {B : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B] {P : Par N} {ρ : GL (Fin N) K → B} {Z : (G → Pole p (F.Idx N) → B) →ₗ[(NormalClosureIntegers K)[X]] Λ}
set_option linter.unusedSectionVars false

theorem IsCc.isSch_univ_of_isCc {X W : Type} [TopologicalSpace X] [AddCommGroup W] {g : X → W} (hg : IsCc g) : IsSch (Set.univ : Set X) g :=
  ⟨hg.smooth, hg.compact, Set.subset_univ _⟩

variable (Z) in
theorem coeff_proj_poleMeasure (α : Pole p (F.Idx N)) (v : B) (U : OpenSubgroup G) (q : G ⧸ U.toSubgroup) :
    (Iwasawa.proj U (poleMeasure Z α v)).coeff q = Z (PoleMeasureCoefficients.ind (F := F) (K := K) U q.out α v) := by
  have := PoleMeasureCoefficients.poleMeasure_spec Z α v U q.out
  rwa [QuotientGroup.out_eq'] at this

variable (Z) in
theorem poleMeasure_add (α : Pole p (F.Idx N)) (v w : B) : poleMeasure Z α (v + w) = poleMeasure Z α v + poleMeasure Z α w := by
  refine Iwasawa.ext fun U => MonoidAlgebra.ext (Finsupp.ext fun q => ?_)
  rw [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_proj_poleMeasure, coeff_proj_poleMeasure, coeff_proj_poleMeasure, map_add, map_add]

variable (Z) in
theorem poleMeasure_smul (α : Pole p (F.Idx N)) (a : (NormalClosureIntegers K)[X]) (v : B) :
    poleMeasure Z α (a • v) = algebraMap (NormalClosureIntegers K)[X] Λ a • poleMeasure Z α v := by
  refine Iwasawa.ext fun U => MonoidAlgebra.ext (Finsupp.ext fun q => ?_)
  rw [map_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_proj_poleMeasure, coeff_proj_poleMeasure, map_smul, map_smul, smul_eq_mul,
    Algebra.smul_def]

variable (Z) in
def zmeasAddHom (α : Pole p (F.Idx N)) : B →+ Iwasawa Λ G := AddMonoidHom.mk' (poleMeasure Z α) (poleMeasure_add Z α)

variable (Z) in
theorem poleMeasure_zero (α : Pole p (F.Idx N)) : poleMeasure Z α (0 : B) = 0 := (zmeasAddHom Z α).map_zero

variable (Z) in
theorem poleMeasure_sub (α : Pole p (F.Idx N)) (v w : B) : poleMeasure Z α (v - w) = poleMeasure Z α v - poleMeasure Z α w := (zmeasAddHom Z α).map_sub v w

variable (Z) in
theorem poleMeasure_prime_pow_mul (α : Pole p (F.Idx N)) (k : ℕ) (w : B) :
    poleMeasure Z α ((p : B) ^ k * w) = (p : Iwasawa Λ G) ^ k * poleMeasure Z α w := by
  have e : (p : B) ^ k * w = ((p : (NormalClosureIntegers K)[X]) ^ k) • w := by
    rw [Algebra.smul_def, map_pow, map_natCast]
  rw [e, poleMeasure_smul, map_pow, map_natCast, Algebra.smul_def, map_pow, map_natCast]

theorem isHom_self : E.IsHom E (ContinuousMonoidHom.id G) := ⟨fun _ h => h, fun _ _ => Iff.rfl⟩

variable (F S) in
theorem spec_meas (s : Bool) (α : Pole p (F.Idx N)) (U : Set (GL (Fin N) K)) :
    E.spec (algebraMap (Z2 p) Λ) (EF.Op.meas F s S (Z2 p) α U) = EF.Op.meas F s S Λ α U :=
  EF.Op.meas_map F s S (Z2 p) S isHom_self (algebraMap (Z2 p) Λ) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) α

variable (F S) in
theorem mu_eq_integ_of_schwartz (s : Bool) {f : GL (Fin N) K → E.𝔸 Λ} (h : IsSch Set.univ f) (α : Pole p (F.Idx N)) :
    mu F s S Λ f α = ArtinAllFields.Cx.integ (EF.Op.meas F s S Λ α) f := by
  refine EF.Op.LocalMeasure.eq_of_mk (E.𝕀 Λ) fun e => ?_
  rw [EF.Op.mk_mu F s S Λ (EF.Op.IsCont.of_isSchwartz h) e α]
  exact integ_map ((EF.Op.isMeas F s N S Λ).dist α) h (Submodule.mkQ (E.𝕀 Λ ^ e))

theorem mu_approx (hρ : P.IsSub ρ) (α : Pole p (F.Idx N)) {k : ℕ} {g : GL (Fin N) K → B} (hg : IsCc g)
    (hd : ∀ x, (p : B) ^ k ∣ P.hk ρ 1 x - g x) :
    mu F P.s S Λ (fun x => algebraMap _ (E.𝔸 Λ) (poleMeasure Z α (P.hk ρ 1 x))) α -
      ∑ v ∈ (IsCc.isSch_univ_of_isCc hg).finite.toFinset, EF.Op.meas F P.s S Λ α (g ⁻¹' {v}) * algebraMap _ (E.𝔸 Λ) (poleMeasure Z α v)
      ∈ E.𝕀 Λ ^ k := by
  set φ : B → E.𝔸 Λ := fun v => algebraMap _ (E.𝔸 Λ) (poleMeasure Z α v) with hφ
  have φ0 : φ 0 = 0 := by simp [φ, poleMeasure_zero]
  have sF : IsSch Set.univ fun x => φ (g x) := (IsCc.isSch_univ_of_isCc hg).comp φ φ0
  have cf : EF.Op.IsCont (E.𝕀 Λ) fun x => φ (P.hk ρ 1 x) := poleMeasure_cont hρ α
  have cF : EF.Op.IsCont (E.𝕀 Λ) fun x => φ (g x) := EF.Op.IsCont.of_isSchwartz sF
  have cD := cf.sub cF
  have split : (fun x => φ (P.hk ρ 1 x)) = (fun x => φ (P.hk ρ 1 x) - φ (g x)) + fun x => φ (g x) := by
    funext x; simp
  have hmu := mu_add (F := F) (s := P.s) (S := S) cD cF
  rw [← split] at hmu
  have hi : mu F P.s S Λ (fun x => φ (g x)) α = ∑ v ∈ (IsCc.isSch_univ_of_isCc hg).finite.toFinset,
      EF.Op.meas F P.s S Λ α (g ⁻¹' {v}) * φ v := by
    rw [mu_eq_integ_of_schwartz F S P.s sF α, integ_comp ((EF.Op.isMeas F P.s N S Λ).dist α) (IsCc.isSch_univ_of_isCc hg) φ φ0]
    rfl
  show mu F P.s S Λ (fun x => φ (P.hk ρ 1 x)) α - _ ∈ _
  rw [hmu, Pi.add_apply, ← hi, add_sub_cancel_right]
  refine mu_mem cD (fun x => ?_) α
  obtain ⟨w, hw⟩ := hd x
  have : φ (P.hk ρ 1 x) - φ (g x) = (p : E.𝔸 Λ) ^ k * algebraMap _ (E.𝔸 Λ) (poleMeasure Z α w) := by
    simp only [φ]
    rw [← map_sub, ← poleMeasure_sub, hw, poleMeasure_prime_pow_mul, map_mul, map_pow, map_natCast]
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (EF.Op.Weak.p_mem Λ E) k)

end ThetaMeasures.MeasureCoefficientBound.WeakSum
