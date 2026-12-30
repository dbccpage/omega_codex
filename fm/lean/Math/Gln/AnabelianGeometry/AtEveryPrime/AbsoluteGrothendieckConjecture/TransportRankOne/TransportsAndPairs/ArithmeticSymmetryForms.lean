import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.ArithmeticSymmetryForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.ArithmeticSymmetryTwist

namespace AbsoluteGrothendieck.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def arithTwistedConjAtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) (w : X.F) : X.F := v * A.ρ1 σ w * v⁻¹

theorem arithTwistedConj_mul_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (v a b : X.F) :
    arithTwistedConjAtEveryPrime A σ v (a * b) = arithTwistedConjAtEveryPrime A σ v a * arithTwistedConjAtEveryPrime A σ v b := by
  simp only [arithTwistedConjAtEveryPrime, map_mul]
  group

theorem arithTwistedConj_inv_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (v a : X.F) :
    arithTwistedConjAtEveryPrime A σ v a⁻¹ = (arithTwistedConjAtEveryPrime A σ v a)⁻¹ := by
  simp only [arithTwistedConjAtEveryPrime, map_inv]
  group

theorem continuous_arithTwistedConj_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) : Continuous (arithTwistedConjAtEveryPrime A σ v) :=
  (continuous_const.mul (A.cont.comp (continuous_const.prodMk continuous_id))).mul continuous_const

theorem weight_one_comp_arithTwistedConj_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) (hN : ∀ w, w ∈ M.V ↔ arithTwistedConjAtEveryPrime A σ v w ∈ M.V) (φ : M.V → ℂ_[p])
    (hφ : φ ∈ HomsOfWeight₂ p X.ρ M.V 1) :
    (fun w : M.V => (σ : padicAbsGaloisGroup p)⁻¹ • φ ⟨arithTwistedConjAtEveryPrime A σ v w, (hN w).1 w.2⟩) ∈ HomsOfWeight₂ p X.ρ M.V 1 := by
  simp only [HomsOfWeight₂, isCyclotomicEigenHom, isContinuousHomToCp, Set.mem_setOf_eq] at hφ ⊢
  obtain ⟨H, hHo, hHle, ⟨hc, hadd⟩, hE⟩ := hφ
  refine ⟨coboundaryMemSubgroup₂AtEveryPrime p X M act hP (A.ρ1 σ⁻¹ v) ⊓ H.comap (inertiaConjHom p (σ : padicAbsGaloisGroup p)), ?_,
    inf_le_left.trans (coboundaryMemSubgroup_le₂_atEveryPrime p X M act hP _), ⟨?_, fun a b => ?_⟩, fun τ hτ u hu => ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_comap]
    exact (isOpen_coboundaryMemSubgroup₂_atEveryPrime p X M act hP _).inter (hHo.preimage (continuous_kH p _))
  · exact (continuous_const_smul _).comp
      (hc.comp ((continuous_arithTwistedConj_atEveryPrime A σ v).comp continuous_subtype_val |>.subtype_mk _))
  · have hab : (⟨arithTwistedConjAtEveryPrime A σ v (a * b), (hN _).1 (a * b).2⟩ : M.V) =
        ⟨arithTwistedConjAtEveryPrime A σ v a, (hN _).1 a.2⟩ * ⟨arithTwistedConjAtEveryPrime A σ v b, (hN _).1 b.2⟩ :=
      Subtype.ext (arithTwistedConj_mul_atEveryPrime A σ v a b)
    show (σ : padicAbsGaloisGroup p)⁻¹ • φ ⟨arithTwistedConjAtEveryPrime A σ v (a * b), _⟩ =
      (σ : padicAbsGaloisGroup p)⁻¹ • φ ⟨arithTwistedConjAtEveryPrime A σ v a, _⟩ + (σ : padicAbsGaloisGroup p)⁻¹ • φ ⟨arithTwistedConjAtEveryPrime A σ v b, _⟩
    rw [hab, hadd]
    exact smul_add _ _ _
  · obtain ⟨⟨hG, h0, hV⟩, hk⟩ := Subgroup.mem_inf.1 hτ
    rw [Subtype.coe_eta] at hV
    rw [Subgroup.mem_comap] at hk
    set ut := conjugationCoboundaryAtEveryPrime p X (A.ρ1 σ⁻¹ v) τ with hut
    have hutV : ut ∈ M.V := by rw [hut, conjugationCoboundary_of_mem_atEveryPrime p X _ τ.2, Subtype.coe_eta]; exact hV
    have htw := rho_inertiaConjHom_twisted_conj_atEveryPrime A σ v τ u
    have hm1 : arithTwistedConjAtEveryPrime A σ v ut ∈ M.V := (hN _).1 hutV
    have hm2 : X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, inertiaConjHom_mem_atEveryPrime A σ τ⟩ (arithTwistedConjAtEveryPrime A σ v u) ∈ M.V := by
      show X.ρ _ (v * A.ρ1 σ u * v⁻¹) ∈ M.V
      rw [htw]
      exact (hN _).1 (M.V.mul_mem (M.V.mul_mem hutV hu) (M.V.inv_mem hutV))
    have e : arithTwistedConjAtEveryPrime A σ v (X.ρ τ u) = (arithTwistedConjAtEveryPrime A σ v ut)⁻¹ *
        X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, inertiaConjHom_mem_atEveryPrime A σ τ⟩ (arithTwistedConjAtEveryPrime A σ v u) * arithTwistedConjAtEveryPrime A σ v ut := by
      show _ = _ * X.ρ _ (v * A.ρ1 σ u * v⁻¹) * _
      rw [htw]
      show _ = _ * arithTwistedConjAtEveryPrime A σ v (ut * X.ρ τ u * ut⁻¹) * _
      rw [arithTwistedConj_mul_atEveryPrime, arithTwistedConj_mul_atEveryPrime, arithTwistedConj_inv_atEveryPrime]
      group
    have e' : (⟨arithTwistedConjAtEveryPrime A σ v (X.ρ τ u), (hN _).1 hu⟩ : M.V) =
        (⟨_, hm1⟩ : M.V)⁻¹ * ⟨_, hm2⟩ * ⟨_, hm1⟩ := Subtype.ext e
    show (σ : padicAbsGaloisGroup p)⁻¹ • φ ⟨arithTwistedConjAtEveryPrime A σ v (X.ρ τ u), (hN _).1 hu⟩ = _
    rw [e', additive_apply_inv_mul_mul p hadd, hE ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, inertiaConjHom_mem_atEveryPrime A σ τ⟩ hk ⟨_, (hN u).1 u.2⟩ hm2]
    have hch := inertiaCyclotomicChar_inertiaConjHom (σ : padicAbsGaloisGroup p) ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) (τ : padicInertiaSubgroup p).2
    simp only [Subtype.coe_eta] at hch
    rw [hch]
    exact smul_key (σ : padicAbsGaloisGroup p) ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) _ _

end

end AbsoluteGrothendieck.TransportRankOne.Pair
