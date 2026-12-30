import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.TranslationLogarithms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenTransport.Substitution

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ} (io : ℂ_[p] →+* CC)
  (β : (Fin h → ℤ_[p]) → CC)

theorem restrictionSigmaHom_C (a : ℂ_[p]) : restrictionSigmaHom io β (MvPowerSeries.C a) = PowerSeries.C (io a) := by
  show (MvPowerSeries.substAlgHom (hasSubst_exp_sub_one₃ β)) (MvPowerSeries.map io (MvPowerSeries.C a)) = _
  rw [MvPowerSeries.map_C]
  exact (MvPowerSeries.substAlgHom (R := CC) (hasSubst_exp_sub_one₃ β)).commutes (io a)

theorem onS_psh (hes : ∀ a, onZ io β (th p a) = es (β a)) (M : Fin h → Fin h → ℤ_[p])
    (hM : ∀ i, β (M i) = β (Pi.single i 1)) (f : padicComplexPowerSeries p h) : onS io β (twistedSubstitutionCp p 1 M f) = onS io β f := by
  have e1 : MvPowerSeries.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] 1) f = f := by
    ext I
    rw [MvPowerSeries.coeff_map]
    exact one_smul _ _
  have e2 : twistedSubstitutionCp p 1 M f = MvPowerSeries.subst (transportSubstSeries M) f := by
    rw [twistedSubstitutionCp, e1]; rfl
  rw [e2, onS, MvPowerSeries.map_subst (hasSubst_transportSubstSeries M),
    MvPowerSeries.subst_comp_subst_apply ((hasSubst_transportSubstSeries M).map io) (hasSubst_exp_sub_one₃ β), onS]
  congr 1
  funext i
  have e3 : transportSubstSeries M i = MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (M i)) - 1 := by
    rw [transportSubstSeries, map_sub, map_one]; rfl
  show onS io β (transportSubstSeries M i) = _
  rw [← restrictionSigmaHom_apply, e3, map_sub, map_one, restrictionSigmaHom_apply, ← hM, ← hes]
  rfl

variable (hS : TorsionTranslationRingHom p) {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ)
include hS hζ

theorem res_eq_restrictionSigmaHom_shift (f : padicComplexPowerSeries p h) : res p io β ζ f = restrictionSigmaHom io β (shift p ζ f) := (restrictionSigmaHom_apply io β _).symm
theorem translateRes_add {f g : padicComplexPowerSeries p h} (hf : f ∈ polydiscFunctionSubring p h) (hg : g ∈ polydiscFunctionSubring p h) :
    res p io β ζ (f + g) = res p io β ζ f + res p io β ζ g := by
  simp only [res_eq_restrictionSigmaHom_shift io β hS hζ, torsionShift_add₂ hS hζ hf hg, map_add]
theorem translateRes_mul {f g : padicComplexPowerSeries p h} (hf : f ∈ polydiscFunctionSubring p h) (hg : g ∈ polydiscFunctionSubring p h) :
    res p io β ζ (f * g) = res p io β ζ f * res p io β ζ g := by
  simp only [res_eq_restrictionSigmaHom_shift io β hS hζ, torsionShift_mul₂ hS hζ hf hg, map_mul]
theorem translateRes_sum {ι : Type} (t : Finset ι) {f : ι → padicComplexPowerSeries p h} (hf : ∀ i, f i ∈ polydiscFunctionSubring p h) :
    res p io β ζ (∑ i ∈ t, f i) = ∑ i ∈ t, res p io β ζ (f i) := by
  simp only [res_eq_restrictionSigmaHom_shift io β hS hζ, torsionShift_sum hS hζ t hf, map_sum]
theorem translateRes_sub {f g : padicComplexPowerSeries p h} (hf : f ∈ polydiscFunctionSubring p h) (hg : g ∈ polydiscFunctionSubring p h) :
    res p io β ζ (f - g) = res p io β ζ f - res p io β ζ g := by
  rw [eq_sub_iff_add_eq, ← translateRes_add io β hS hζ (sub_mem hf hg) hg, sub_add_cancel]
theorem translateRes_C (a : ℂ_[p]) : res p io β ζ (MvPowerSeries.C a) = PowerSeries.C (io a) := by
  rw [res_eq_restrictionSigmaHom_shift io β hS hζ, torsionShift_C₂ hS hζ, restrictionSigmaHom_C]
theorem r_mat {l m n : ℕ} {A : Matrix (Fin l) (Fin m) (padicComplexPowerSeries p h)} {B : Matrix (Fin m) (Fin n) (padicComplexPowerSeries p h)}
    (hA : ∀ i j, A i j ∈ polydiscFunctionSubring p h) (hB : ∀ i j, B i j ∈ polydiscFunctionSubring p h) :
    (A * B).map (res p io β ζ) = A.map (res p io β ζ) * B.map (res p io β ζ) := by
  ext1 i j
  rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply, translateRes_sum io β hS hζ _ fun k => mul_mem (hA i k) (hB k j)]
  exact Finset.sum_congr rfl fun k _ => translateRes_mul io β hS hζ (hA i k) (hB k j)

variable (ψ : AddChar (Fin h → ℤ_[p]) ℂ_[p]) (hψ : ∃ n : ℕ, ∀ a, ψ a ^ p ^ n = 1)
  (hz : ∀ i, ζ i = ψ (Pi.single i 1)) (hes : ∀ a, onZ io β (th p a) = es (β a))
include hψ hz hes

theorem translateRes_th_eq_C_mul_exp (a : Fin h → ℤ_[p]) : res p io β ζ (iA p (th p a)) = PowerSeries.C (io (ψ a)) * es (β a) := by
  rw [res_eq_restrictionSigmaHom_shift io β hS hζ, ((hS h).2.2.2.2.2 ζ hζ).2.2.2.1, ((hS h).2.2.2.2.2 ζ hζ).2.2.2.2.1 ψ hψ hz, map_mul,
    restrictionSigmaHom_C, restrictionSigmaHom_apply, ← hes]
  rfl

theorem r_psh (M : Fin h → Fin h → ℤ_[p]) (hM : ∀ i, β (M i) = β (Pi.single i 1))
    (hM' : ∀ i, ψ (M i) = ψ (Pi.single i 1)) {f : padicComplexPowerSeries p h} (hf : f ∈ polydiscFunctionSubring p h) :
    res p io β ζ (twistedSubstitutionCp p 1 M f) = res p io β ζ f := by
  have h1 := (((hS h).2.2.2.2.2 ζ hζ).2.2.2.2.2.2.2 h 1 M ζ fun i => by
    rw [((hS h).2.2.2.2.2 ζ hζ).2.2.2.2.1 ψ hψ hz, hM']
    exact (one_smul (padicAbsGaloisGroup p) (ζ i)).trans (hz i)).2 f hf
  rw [res, h1, onS_psh io β hes M hM, res]

end
end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
