import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.TorsionPointJets.JetFunctionals
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.TorsionPointJets.TranslatedVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.IntegralWeights.JetFunctionals

namespace AbsoluteGrothendieck.DepthThreeToAllJets.JetsAtTorsionPointAtEveryPrime
open AbsoluteGrothendieck.DepthThreeToAllJets.JetsAtTorsionPoint
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.JetFunctionals AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.DepthThreeToAllJets.VanishingOrder
  AbsoluteGrothendieck.DepthThreeToAllJets.IntegralWeights Matrix
open AbsoluteGrothendieck.L0 (shift)
open AbsoluteGrothendieck.SenOperatorOnFunctions (TotalDegreeBelow TotalAndWeightOneDegreeBelow)
open AbsoluteGrothendieck.ClosedSurfaceClasses (vectorAtPoint VanishesToOrderModuloSpan Thc)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p} {c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B} (M : OneCuspModulePairAtEveryPrime p c)

def IsJetFunctionalOnGroup (n : ℕ) (ζ : Fin (M.d + 1 + M.e) → ℂ_[p]) (k : ℕ) (φ : (Fin M.R → padicComplexPowerSeries p (M.d + 1 + M.e)) →ₗ[ℂ_[p]] ℂ_[p])
    (f : c.F → ℂ_[p]) : Prop :=
  (∀ v ∈ as_Z (M.D '' (ClosedSurfaceGroupGalois.Up.L0.Rad c.x : Set c.F)) ζ k, φ v = 0) ∧
    f ∈ QuotientBidegreeFunctionals p c.ρ (wp_C_atEveryPrime M n) (TotalAndWeightOneDegreeBelow (k + 1) (k + 1)) ∧ ∀ z ∈ M.V, f z = φ (vectorAtPoint p ζ (M.D z))
variable {M} {t : Fin (M.d + 1) → padicComplexPowerSeries p (M.d + 1 + M.e)} {n : ℕ} {ζ : Fin (M.d + 1 + M.e) → ℂ_[p]} {k m : ℕ}
  {π : padicIntMvPowerSeries p (M.d + 1 + M.e) →ₗ[ℤ_[p]] (Fin m → ℤ_[p])} {H : Subgroup (padicInertiaSubgroup p)}
  {A : padicInertiaSubgroup p → Matrix (Fin M.R × Fin m) (Fin M.R × Fin m) ℤ_[p]} {Θ0 : Fin M.R × Fin m → Fin M.R × Fin m → ℂ_[p]}
  {J : (Fin M.R × Fin m → ℂ_[p]) →ₗ[ℂ_[p]] (Fin M.R → padicComplexPowerSeries p (M.d + 1 + M.e))}
  (hM : Mat p M.act M.cc M.U M.T t n ζ k π H A Θ0 J) {φ : (Fin M.R → padicComplexPowerSeries p (M.d + 1 + M.e)) →ₗ[ℂ_[p]] ℂ_[p]}

theorem jetFunctional_eq_sum_single (φ : (Fin M.R → padicComplexPowerSeries p (M.d + 1 + M.e)) →ₗ[ℂ_[p]] ℂ_[p]) (x : Fin M.R × Fin m → ℂ_[p]) :
    φ (J x) = ∑ q, φ (J (Pi.single q 1)) * x q := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
include hM

theorem jetFunctional_jet_eq_truncation (hφ : ∀ v ∈ as_P p (M.d + 1 + M.e) M.R k, φ v = 0) (x : Fin M.R → padicIntMvPowerSeries p (M.d + 1 + M.e)) :
    φ (vectorAtPoint p ζ x) = φ (J (complexPadicCoordinates p π x)) :=
  sub_eq_zero.1 ((map_sub φ _ _).symm.trans (hφ _ (mem_highOrder_of_jet_vanishing_empty (hM.2.2.2.2.2.2.2.1 x))))

theorem isJetFunctionalOnGroup_of_vanishing (hφ : ∀ v ∈ as_Z (M.D '' (ClosedSurfaceGroupGalois.Up.L0.Rad c.x : Set c.F)) ζ k, φ v = 0) :
    IsJetFunctionalOnGroup M n ζ k φ (wp_f_atEveryPrime M π fun q => φ (J (Pi.single q 1))) := by
  have hv : ∀ z ∈ M.V, wp_f_atEveryPrime M π (fun q => φ (J (Pi.single q 1))) z = φ (vectorAtPoint p ζ (M.D z)) := fun z hz => by
    rw [wp_f_V_atEveryPrime M π _ hz, jetFunctional_jet_eq_truncation hM fun v hv => hφ v (mem_vanishing_of_mem_highOrder hv), jetFunctional_eq_sum_single]
  refine ⟨hφ, ⟨by rw [dg_self_eq_dj]; exact jetFunctional_mem_bidegreeFunctionals_atEveryPrime M π hM.1 _, fun y r hr => ?_⟩, hv⟩
  have hr' : y * r * y⁻¹ ∈ ClosedSurfaceGroupGalois.Up.L0.Rad c.x := (FirstOrderJetsCompleteCurves.ClosedNormalSubgroupData.nrm (F := c.F)).conj_mem r hr y
  have h1 := wp_f_mul_atEveryPrime M π (fun q => φ (J (Pi.single q 1))) (M.cap hr') y
  rw [inv_mul_cancel_right, hv _ (M.cap hr'), M.abEqZeroOfMemRadical _ hr', OpenGroupFoxCalculus.binomialMonomial_zero, one_smul,
    hφ _ (Submodule.mem_sup_left (Submodule.subset_span ⟨_, ⟨_, hr', rfl⟩, rfl⟩)), sub_zero] at h1
  exact h1

theorem eq_zero_of_isJetFunctionalOnGroup {f : c.F → ℂ_[p]} (hR : IsJetFunctionalOnGroup M n ζ k φ f) (h0 : ∀ z ∈ M.V, f z = 0) : φ = 0 := by
  have h1 := wp_inj_atEveryPrime M π hM.1 _ fun z hz => ((isJetFunctionalOnGroup_of_vanishing hM hR.1).2.2 z hz).trans ((hR.2.2 z hz).symm.trans (h0 z hz))
  refine LinearMap.ext fun v => ?_
  obtain ⟨x, hx⟩ := hM.2.2.2.2.2.2.2.2.1 v
  have h2 := hR.1 _ (mem_vanishing_of_mem_highOrder (mem_highOrder_of_jet_vanishing_empty hx))
  rw [map_sub, jetFunctional_eq_sum_single] at h2
  simpa [fun q => congrFun h1 q] using h2

theorem isJetFunctionalOnGroup_comp_operator {T : Module.End ℂ_[p] (c.F → ℂ_[p])} (hT : IsOneCuspSenDerivativeAtEveryPrime p c T) (tl : TlA p c.ρ T (wp_C_atEveryPrime M n))
    {u : Fin M.e → padicComplexPowerSeries p (M.d + 1 + M.e)} (hL : isLogHodgeTateDecomposition p M.d M.e M.cc M.up t u)
    (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) {Θ : Module.End ℂ_[p] (Fin M.R → padicComplexPowerSeries p (M.d + 1 + M.e))}
    (hΘ : ∀ v, Θ v = Thc p M.cc t (M.T.map (shift p ζ)) 0 v) {f : c.F → ℂ_[p]} (hR : IsJetFunctionalOnGroup M n ζ k φ f) :
    IsJetFunctionalOnGroup M n ζ k (φ ∘ₗ Θ) (T f) := by
  have hφ : ∀ v ∈ as_P p (M.d + 1 + M.e) M.R k, φ v = 0 := fun v hv => hR.1 v (mem_vanishing_of_mem_highOrder hv)
  have hψ : ∀ v ∈ as_P p (M.d + 1 + M.e) M.R k, (φ ∘ₗ Θ) v = 0 := fun v hv => by
    have h1 := as_Th M.bare.1 hL (M.T.map (shift p ζ)) (a := v) (b := 0) (by rwa [sub_zero])
    rw [← hΘ, ← hΘ, map_zero, sub_zero] at h1
    exact hφ _ h1
  have hE := isJetFunctionalOnGroup_of_vanishing hM hR.1
  obtain ⟨S, -, hS⟩ := tl.sub (k + 1) (k + 1)
  have hd : f - wp_f_atEveryPrime M π (fun q => φ (J (Pi.single q 1))) ∈ QuotientBidegreeFunctionals p c.ρ (wp_C_atEveryPrime M n) (TotalAndWeightOneDegreeBelow (k + 1) (k + 1)) := by
    rw [← hS]
    exact S.sub_mem (by rw [← SetLike.mem_coe, hS]; exact hR.2.1) (by rw [← SetLike.mem_coe, hS]; exact hE.2.1)
  have hv : ∀ z ∈ M.V, T f z = (φ ∘ₗ Θ) (vectorAtPoint p ζ (M.D z)) := fun z hz => by
    have h1 := (tl.loc _ _ (tl.st _ _ _ hd).2.1 M.V M.opn M.cap).1
      (fun z hz => by rw [Pi.sub_apply, hR.2.2 z hz, hE.2.2 z hz, sub_self]) z hz
    rw [map_sub, Pi.sub_apply, sub_eq_zero] at h1
    have h2 := hφ _ (mem_highOrder_of_jet_vanishing_empty (hM.2.2.2.2.2.2.2.2.2 (complexPadicCoordinates p π (M.D z))))
    rw [map_sub, sub_eq_zero, ← hΘ, jetFunctional_eq_sum_single] at h2
    rw [h1, wp_T_atEveryPrime M π hT.2 hM.1 hM.2.1 hM.2.2.1 hM.2.2.2.2.1 hM.2.2.2.2.2.1 hM.2.2.2.2.2.2.1 _ hz,
      wp_f_V_atEveryPrime M π _ hz, jetFunctional_jet_eq_truncation hM hψ, LinearMap.comp_apply, ← h2]
    exact (Matrix.dotProduct_mulVec _ (Matrix.of Θ0) _).symm
  have hK := (tl.st _ _ _ hR.2.1).1
  refine ⟨fun v hv' => ?_, hK, hv⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv'
  have h3 : ∀ g : padicComplexPowerSeries p (M.d + 1 + M.e), (φ ∘ₗ Θ) (g • a) = 0 := by
    clear hv'
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := ha
      refine functional_smul_eq_zero_of_characters hζ _ hψ _ fun a => ?_
      obtain ⟨w, hw, rfl⟩ := M.pair.2.2.2.1 a
      have h4 := congrArg (φ ∘ₗ Θ) (jet_foxDerivative_mul M hζ hw (M.cap hr))
      rw [map_add, ← hv _ (M.V.mul_mem hw (M.cap hr)), ← hv w hw, hK.2 w r hr] at h4
      exact (add_eq_left.1 h4.symm)
    | zero => intro g; rw [smul_zero, map_zero]
    | add x y _ _ hx hy => intro g; rw [smul_add, map_add, hx, hy, add_zero]
    | smul s x _ hx => intro g; rw [smul_smul, hx]
  rw [map_add, hψ b hb, add_zero, ← one_smul (padicComplexPowerSeries p (M.d + 1 + M.e)) a, h3]

end

end AbsoluteGrothendieck.DepthThreeToAllJets.JetsAtTorsionPointAtEveryPrime
