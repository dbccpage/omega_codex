import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.ArithmeticSymmetry
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.ArithmeticSymmetryForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.ConjugationQuotientMap

namespace AbsoluteGrothendieck.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem latticeMap_arithTwistedConj_eq_zero_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (hF : M.IsFull) (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) (hN : ∀ w, w ∈ M.V ↔ arithTwistedConjAtEveryPrime A σ v w ∈ M.V)
    {w : X.F} (hw : w ∈ M.V) (h0 : M.ab w = 0) : M.ab (arithTwistedConjAtEveryPrime A σ v w) = 0 :=
  (hF ⟨_, (hN w).1 hw⟩).2 fun φ hφ => (smul_eq_zero_iff_eq ((σ : padicAbsGaloisGroup p)⁻¹)).1
    ((hF ⟨w, hw⟩).1 h0 _ (weight_one_comp_arithTwistedConj_atEveryPrime X M act hP A σ v hN φ hφ))

theorem latticeMap_arithTwistedConj_congr_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (hF : M.IsFull) (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) (hN : ∀ w, w ∈ M.V ↔ arithTwistedConjAtEveryPrime A σ v w ∈ M.V)
    {w w' : X.F} (hw : w ∈ M.V) (hw' : w' ∈ M.V) (he : M.ab w = M.ab w') :
    M.ab (arithTwistedConjAtEveryPrime A σ v w) = M.ab (arithTwistedConjAtEveryPrime A σ v w') := by
  have hm : w'⁻¹ * w ∈ M.V := M.V.mul_mem (M.V.inv_mem hw') hw
  have h0 : M.ab (w'⁻¹ * w) = 0 := by
    rw [markedPair_ab_mul_atEveryPrime p M act hP (M.V.inv_mem hw') hw, markedPair_ab_inv_atEveryPrime p M act hP hw', he, neg_add_cancel]
  calc M.ab (arithTwistedConjAtEveryPrime A σ v w) = M.ab (arithTwistedConjAtEveryPrime A σ v (w' * (w'⁻¹ * w))) := by rw [mul_inv_cancel_left]
    _ = M.ab (arithTwistedConjAtEveryPrime A σ v w') + M.ab (arithTwistedConjAtEveryPrime A σ v (w'⁻¹ * w)) := by
      rw [arithTwistedConj_mul_atEveryPrime, markedPair_ab_mul_atEveryPrime p M act hP ((hN _).1 hw') ((hN _).1 hm)]
    _ = M.ab (arithTwistedConjAtEveryPrime A σ v w') := by rw [latticeMap_arithTwistedConj_eq_zero_atEveryPrime X M act hP hF A σ v hN hm h0, add_zero]

theorem exists_linearMap_arithTwistedConj_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (hF : M.IsFull) (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) (hN : ∀ w, w ∈ M.V ↔ arithTwistedConjAtEveryPrime A σ v w ∈ M.V) :
    ∃ f : M.B →ₗ[ℤ_[p]] M.B, ∀ w ∈ M.V, f (M.ab w) = M.ab (arithTwistedConjAtEveryPrime A σ v w) := by
  have hs : ∀ a : M.B, ∃ w ∈ M.V, M.ab w = a := hP.2.2.2.1
  choose wa hwa hwa' using hs
  let f : M.B → M.B := fun a => M.ab (arithTwistedConjAtEveryPrime A σ v (wa a))
  have hf : ∀ w ∈ M.V, f (M.ab w) = M.ab (arithTwistedConjAtEveryPrime A σ v w) := fun w hw =>
    latticeMap_arithTwistedConj_congr_atEveryPrime X M act hP hF A σ v hN (hwa _) hw (hwa' _)
  have hadd : ∀ a b, f (a + b) = f a + f b := by
    intro a b
    have hab : M.ab (wa a * wa b) = a + b := by
      rw [markedPair_ab_mul_atEveryPrime p M act hP (hwa a) (hwa b), hwa', hwa']
    calc f (a + b) = f (M.ab (wa a * wa b)) := by rw [hab]
      _ = M.ab (arithTwistedConjAtEveryPrime A σ v (wa a * wa b)) := hf _ (M.V.mul_mem (hwa a) (hwa b))
      _ = M.ab (arithTwistedConjAtEveryPrime A σ v (wa a) * arithTwistedConjAtEveryPrime A σ v (wa b)) := by rw [arithTwistedConj_mul_atEveryPrime]
      _ = f a + f b := markedPair_ab_mul_atEveryPrime p M act hP ((hN _).1 (hwa a)) ((hN _).1 (hwa b))
  have : CompactSpace M.V :=
    isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen M.V M.ex.1).isCompact
  have hg : Continuous fun w : M.V => M.ab w :=
    continuous_pi fun i => continuousOn_iff_continuous_domRestrict.1 (hP.2.2.1 i).1
  have hq : IsQuotientMap (fun w : M.V => M.ab w) :=
    IsClosedMap.isQuotientMap hg.isClosedMap hg (fun a => ⟨⟨wa a, hwa a⟩, hwa' a⟩)
  have hfc : Continuous f := by
    rw [hq.continuous_iff]
    have e : f ∘ (fun w : M.V => M.ab w) = fun w : M.V => M.ab (arithTwistedConjAtEveryPrime A σ v w) :=
      funext fun w => hf w w.2
    rw [e]
    exact hg.comp (Continuous.subtype_mk ((continuous_arithTwistedConj_atEveryPrime A σ v).comp continuous_subtype_val)
      fun w => (hN w).1 w.2)
  have hsmul : ∀ (c : ℤ_[p]) (a : M.B), f (c • a) = c • f a := by
    intro c a
    have hz : ∀ n : ℤ, f ((n : ℤ_[p]) • a) = (n : ℤ_[p]) • f a := by
      intro n
      have h1 := map_zsmul (AddMonoidHom.mk' f hadd) n a
      simp only [AddMonoidHom.mk'_apply] at h1
      simp only [Int.cast_smul_eq_zsmul]
      exact h1
    have h1 : Continuous fun c : ℤ_[p] => f (c • a) := hfc.comp (continuous_id.smul continuous_const)
    have h2 : Continuous fun c : ℤ_[p] => c • f a := continuous_id.smul continuous_const
    exact congrFun (PadicInt.denseRange_intCast.equalizer h1 h2 (funext hz)) c
  exact ⟨{ toFun := f, map_add' := hadd, map_smul' := hsmul }, hf⟩

theorem exists_arithmetic_symmetry₃_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (A : ArithAtEveryPrime X) (v : X.F) (σ : A.G1) (hF : M.IsFull)
    (hN : ∀ w, w ∈ M.V ↔ v * A.ρ1 σ w * v⁻¹ ∈ M.V) :
    ∃ y : SymAtEveryPrime M M, y.σ = σ ∧ ∀ w ∈ M.V, y.φ w = v * A.ρ1 σ w * v⁻¹ := by
  obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := M.ex
  have hN1 : ∀ w, w ∈ M.V ↔ arithTwistedConjAtEveryPrime A σ v w ∈ M.V := hN
  have hb1 : ∀ w, arithTwistedConjAtEveryPrime A σ⁻¹ (A.ρ1 σ⁻¹ v⁻¹) (arithTwistedConjAtEveryPrime A σ v w) = w := twistedConj_left_inv₃_atEveryPrime A σ v
  have hb2 : ∀ w, arithTwistedConjAtEveryPrime A σ v (arithTwistedConjAtEveryPrime A σ⁻¹ (A.ρ1 σ⁻¹ v⁻¹) w) = w := twistedConj_right_inv₃_atEveryPrime A σ v
  have hN2 : ∀ w, w ∈ M.V ↔ arithTwistedConjAtEveryPrime A σ⁻¹ (A.ρ1 σ⁻¹ v⁻¹) w ∈ M.V := fun w => by
    rw [hN1 (arithTwistedConjAtEveryPrime A σ⁻¹ (A.ρ1 σ⁻¹ v⁻¹) w), hb2]
  obtain ⟨f, hf⟩ := exists_linearMap_arithTwistedConj_atEveryPrime X M act hP hF A σ v hN1
  obtain ⟨g, hg⟩ := exists_linearMap_arithTwistedConj_atEveryPrime X M act hP hF A σ⁻¹ (A.ρ1 σ⁻¹ v⁻¹) hN2
  have hs : ∀ a : M.B, ∃ w ∈ M.V, M.ab w = a := hP.2.2.2.1
  have hfg : f.comp g = LinearMap.id := by
    refine LinearMap.ext fun a => ?_
    obtain ⟨w, hw, rfl⟩ := hs a
    rw [LinearMap.comp_apply, hg w hw, hf _ ((hN2 w).1 hw), hb2, LinearMap.id_apply]
  have hgf : g.comp f = LinearMap.id := by
    refine LinearMap.ext fun a => ?_
    obtain ⟨w, hw, rfl⟩ := hs a
    rw [LinearMap.comp_apply, hf w hw, hg _ ((hN1 w).1 hw), hb1, LinearMap.id_apply]
  refine ⟨⟨arithTwistedConjAtEveryPrime A σ v, ⟨fun w hw => (hN1 w).1 hw, fun a _ b _ h => ?_,
      fun w hw => ⟨_, (hN2 w).1 hw, hb2 w⟩⟩,
    fun a _ b _ => arithTwistedConj_mul_atEveryPrime A σ v a b, (continuous_arithTwistedConj_atEveryPrime A σ v).continuousOn,
    σ, conjugationCoboundaryAtEveryPrime p X (A.ρ1 σ⁻¹ v), ⟨coboundaryMemSubgroup₂AtEveryPrime p X M act hP (A.ρ1 σ⁻¹ v), isOpen_coboundaryMemSubgroup₂_atEveryPrime p X M act hP _,
      coboundaryMemSubgroup_le₂_atEveryPrime p X M act hP _, (continuousOn_conjugationCoboundary_atEveryPrime p X _).mono (coboundaryMemSubgroup_le₂_atEveryPrime p X M act hP _), fun τ hτ => ?_⟩,
    LinearEquiv.ofLinear f g hfg hgf, fun w hw => (hf w hw).symm⟩, rfl, fun w _ => rfl⟩
  · have h2 := congrArg (arithTwistedConjAtEveryPrime A σ⁻¹ (A.ρ1 σ⁻¹ v⁻¹)) h
    rwa [hb1, hb1] at h2
  · obtain ⟨-, h0, hV⟩ := hτ
    rw [Subtype.coe_eta] at hV
    refine ⟨by rw [conjugationCoboundary_of_mem_atEveryPrime p X _ τ.2, Subtype.coe_eta]; exact hV,
      ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, inertiaConjHom_mem_atEveryPrime A σ τ⟩, rfl, fun w _ => rho_inertiaConjHom_twisted_conj_atEveryPrime A σ v τ w⟩

end

end AbsoluteGrothendieck.TransportRankOne.Pair
