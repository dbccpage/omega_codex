import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.ConjugationQuotientMap
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.ConjugationForms

namespace AbsoluteGrothendieck.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem weightOne_form_comp_conj_mem_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (v : X.F) (hN : ∀ w, w ∈ M.V ↔ v * w * v⁻¹ ∈ M.V) (φ : M.V → ℂ_[p]) (hφ : φ ∈ HomsOfWeight₂ p X.ρ M.V 1) :
    (fun w : M.V => φ ⟨v * w * v⁻¹, (hN w).1 w.2⟩) ∈ HomsOfWeight₂ p X.ρ M.V 1 := by
  simp only [HomsOfWeight₂, isCyclotomicEigenHom, isContinuousHomToCp, Set.mem_setOf_eq] at hφ ⊢
  obtain ⟨H, hHo, hHle, ⟨hc, hadd⟩, hE⟩ := hφ
  refine ⟨H ⊓ coboundaryMemSubgroup₂AtEveryPrime p X M act hP v, ?_, inf_le_left.trans hHle, ⟨?_, fun a b => ?_⟩, fun σ hσ u hu => ?_⟩
  · rw [Subgroup.coe_inf]
    exact hHo.inter (isOpen_coboundaryMemSubgroup₂_atEveryPrime p X M act hP v)
  · exact hc.comp (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _)
  · rw [← hadd]
    refine congrArg φ (Subtype.ext ?_)
    show v * ((a : X.F) * b) * v⁻¹ = (v * a * v⁻¹) * (v * b * v⁻¹)
    group
  · obtain ⟨hσH, hσG, h0, hσV⟩ := Subgroup.mem_inf.1 hσ
    rw [Subtype.coe_eta] at hσV
    have hx : X.ρ σ (v * u * v⁻¹) ∈ M.V := (hP.2.1 σ hσG _).2 ((hN u).1 u.2)
    have hk : v * (v⁻¹ * X.ρ σ v) * v⁻¹ ∈ M.V := (hN _).1 hσV
    have e : v * X.ρ σ u * v⁻¹ = (v * (v⁻¹ * X.ρ σ v) * v⁻¹)⁻¹ * X.ρ σ (v * u * v⁻¹) *
        (v * (v⁻¹ * X.ρ σ v) * v⁻¹) := by
      rw [map_mul, map_mul, map_inv]; group
    have e' : (⟨v * X.ρ σ u * v⁻¹, (hN _).1 hu⟩ : M.V) =
        (⟨_, hk⟩ : M.V)⁻¹ * ⟨_, hx⟩ * ⟨_, hk⟩ := Subtype.ext e
    show φ ⟨v * X.ρ σ u * v⁻¹, (hN _).1 hu⟩ = _
    rw [e', additive_apply_inv_mul_mul p hadd]
    exact hE σ hσH ⟨v * u * v⁻¹, (hN u).1 u.2⟩ hx

theorem markedPair_ab_mul_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    {a b : X.F} (ha : a ∈ M.V) (hb : b ∈ M.V) : M.ab (a * b) = M.ab a + M.ab b := by
  funext i
  have h1 := (hP.2.2.1 i).2 _ ha _ hb
  try simp only at h1
  rw [Pi.add_apply, h1]

theorem markedPair_ab_inv_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    {a : X.F} (ha : a ∈ M.V) : M.ab a⁻¹ = -M.ab a := by
  funext i
  have h1 := isHom_map_inv₅ p (hP.2.2.1 i) ha
  try simp only at h1
  rw [Pi.neg_apply, h1]

theorem ab_conj_eq_zero_of_normalizes_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (hF : M.IsFull) (v : X.F) (hN : ∀ w, w ∈ M.V ↔ v * w * v⁻¹ ∈ M.V) {w : X.F} (hw : w ∈ M.V)
    (h0 : M.ab w = 0) : M.ab (v * w * v⁻¹) = 0 :=
  (hF ⟨_, (hN w).1 hw⟩).2 fun φ hφ => (hF ⟨w, hw⟩).1 h0 _ (weightOne_form_comp_conj_mem_atEveryPrime p X M act hP v hN φ hφ)

theorem ab_conj_eq_of_ab_eq_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (hF : M.IsFull) (v : X.F) (hN : ∀ w, w ∈ M.V ↔ v * w * v⁻¹ ∈ M.V) {w w' : X.F} (hw : w ∈ M.V)
    (hw' : w' ∈ M.V) (he : M.ab w = M.ab w') : M.ab (v * w * v⁻¹) = M.ab (v * w' * v⁻¹) := by
  have hm : w'⁻¹ * w ∈ M.V := M.V.mul_mem (M.V.inv_mem hw') hw
  have h0 : M.ab (w'⁻¹ * w) = 0 := by
    rw [markedPair_ab_mul_atEveryPrime p M act hP (M.V.inv_mem hw') hw, markedPair_ab_inv_atEveryPrime p M act hP hw', he, neg_add_cancel]
  have e : v * w * v⁻¹ = (v * w' * v⁻¹) * (v * (w'⁻¹ * w) * v⁻¹) := by group
  rw [e, markedPair_ab_mul_atEveryPrime p M act hP ((hN _).1 hw') ((hN _).1 hm), ab_conj_eq_zero_of_normalizes_atEveryPrime p X M act hP hF v hN hm h0,
    add_zero]

end

end AbsoluteGrothendieck.TransportRankOne.Pair
