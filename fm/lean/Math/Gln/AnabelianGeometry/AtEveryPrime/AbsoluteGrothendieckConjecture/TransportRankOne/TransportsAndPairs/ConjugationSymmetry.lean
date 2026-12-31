import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.ConjugationSymmetry
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.ConjugationQuotientMap

namespace AbsoluteGrothendieck.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_linearMap_ab_conj₃_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (hF : M.IsFull) (v : X.F) (hN : ∀ w, w ∈ M.V ↔ v * w * v⁻¹ ∈ M.V) :
    ∃ f : M.B →ₗ[ℤ_[p]] M.B, ∀ w ∈ M.V, f (M.ab w) = M.ab (v * w * v⁻¹) := by
  have hs : ∀ a : M.B, ∃ w ∈ M.V, M.ab w = a := hP.2.2.2.1
  choose wa hwa hwa' using hs
  let f : M.B → M.B := fun a => M.ab (v * wa a * v⁻¹)
  have hf : ∀ w ∈ M.V, f (M.ab w) = M.ab (v * w * v⁻¹) := fun w hw =>
    ab_conj_eq_of_ab_eq_atEveryPrime p X M act hP hF v hN (hwa _) hw (hwa' _)
  have hadd : ∀ a b, f (a + b) = f a + f b := by
    intro a b
    have hab : M.ab (wa a * wa b) = a + b := by
      rw [markedPair_ab_mul_atEveryPrime p M act hP (hwa a) (hwa b), hwa', hwa']
    calc f (a + b) = f (M.ab (wa a * wa b)) := by rw [hab]
      _ = M.ab (v * (wa a * wa b) * v⁻¹) := hf _ (M.V.mul_mem (hwa a) (hwa b))
      _ = M.ab ((v * wa a * v⁻¹) * (v * wa b * v⁻¹)) := by congr 1; group
      _ = f a + f b := markedPair_ab_mul_atEveryPrime p M act hP ((hN _).1 (hwa a)) ((hN _).1 (hwa b))
  have : CompactSpace M.V :=
    isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen M.V M.ex.1).isCompact
  have hg : Continuous fun w : M.V => M.ab w :=
    continuous_pi fun i => continuousOn_iff_continuous_domRestrict.1 (hP.2.2.1 i).1
  have hq : IsQuotientMap (fun w : M.V => M.ab w) :=
    IsClosedMap.isQuotientMap hg.isClosedMap hg (fun a => ⟨⟨wa a, hwa a⟩, hwa' a⟩)
  have hfc : Continuous f := by
    rw [hq.continuous_iff]
    have e : f ∘ (fun w : M.V => M.ab w) = fun w : M.V => M.ab (v * w * v⁻¹) :=
      funext fun w => hf w w.2
    rw [e]
    exact hg.comp (Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul
      continuous_const) fun w => (hN w).1 w.2)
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

theorem exists_symmetry_conj_of_normalizes_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (v : X.F) (hF : M.IsFull)
    (hN : ∀ w, w ∈ M.V ↔ v * w * v⁻¹ ∈ M.V) : ∃ y : SymAtEveryPrime M M, y.Conj v := by
  obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := M.ex
  have hN' : ∀ w, w ∈ M.V ↔ v⁻¹ * w * v⁻¹⁻¹ ∈ M.V := fun w => by
    rw [inv_inv, hN (v⁻¹ * w * v), show v * (v⁻¹ * w * v) * v⁻¹ = w by group]
  obtain ⟨f, hf⟩ := exists_linearMap_ab_conj₃_atEveryPrime p X M act hP hF v hN
  obtain ⟨g, hg⟩ := exists_linearMap_ab_conj₃_atEveryPrime p X M act hP hF v⁻¹ hN'
  have hs : ∀ a : M.B, ∃ w ∈ M.V, M.ab w = a := hP.2.2.2.1
  have hfg : f.comp g = LinearMap.id := by
    refine LinearMap.ext fun a => ?_
    obtain ⟨w, hw, rfl⟩ := hs a
    rw [LinearMap.comp_apply, hg w hw, hf _ ((hN' w).1 hw), LinearMap.id_apply]
    congr 1
    group
  have hgf : g.comp f = LinearMap.id := by
    refine LinearMap.ext fun a => ?_
    obtain ⟨w, hw, rfl⟩ := hs a
    rw [LinearMap.comp_apply, hf w hw, hg _ ((hN w).1 hw), LinearMap.id_apply]
    congr 1
    group
  refine ⟨⟨fun w => v * w * v⁻¹, ⟨fun w hw => (hN w).1 hw, fun w _ w' _ h => by simpa using h,
      fun w hw => ⟨v⁻¹ * w * v, by simpa using (hN' w).1 hw, by group⟩⟩,
    fun w _ w' _ => by group, ((continuous_const.mul continuous_id).mul continuous_const).continuousOn,
    1, conjugationCoboundaryAtEveryPrime p X v, ⟨coboundaryMemSubgroup₂AtEveryPrime p X M act hP v, isOpen_coboundaryMemSubgroup₂_atEveryPrime p X M act hP v, coboundaryMemSubgroup_le₂_atEveryPrime p X M act hP v,
      (continuousOn_conjugationCoboundary_atEveryPrime p X v).mono (coboundaryMemSubgroup_le₂_atEveryPrime p X M act hP v), fun τ hτ => ?_⟩,
    LinearEquiv.ofLinear f g hfg hgf, fun w hw => (hf w hw).symm⟩, rfl, fun w _ => rfl⟩
  obtain ⟨-, h0, hV⟩ := hτ
  rw [Subtype.coe_eta] at hV
  rw [conjugationCoboundary_of_mem_atEveryPrime p X v τ.2, Subtype.coe_eta]
  refine ⟨hV, τ, by simp, fun w _ => ?_⟩
  simp only [map_mul, map_inv]
  group

end

end AbsoluteGrothendieck.TransportRankOne.Pair
