import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupPair.ConjugationSymmetry
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupPair.GaloisConjugationTwist

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_linearMap_ab_conj_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (hF : M.IsFull) (v : X.F) (hN : ∀ w, w ∈ M.V ↔ v * w * v⁻¹ ∈ M.V) :
    ∃ f : M.B →ₗ[ℤ_[p]] M.B, ∀ w ∈ M.V, f (M.ab w) = M.ab (v * w * v⁻¹) := by
  have hs : ∀ a : M.B, ∃ w ∈ M.V, M.ab w = a := hP.2.2.2.1
  choose wa hwa hwa' using hs
  let f : M.B → M.B := fun a => M.ab (v * wa a * v⁻¹)
  have hf : ∀ w ∈ M.V, f (M.ab w) = M.ab (v * w * v⁻¹) := fun w hw =>
    ab_conj_congr_of_normaliser_atEveryPrime p X M act hP hF v hN (hwa _) hw (hwa' _)
  have hadd : ∀ a b, f (a + b) = f a + f b := by
    intro a b
    have hab : M.ab (wa a * wa b) = a + b := by
      rw [ab_mul_of_pair_atEveryPrime p M act hP (hwa a) (hwa b), hwa', hwa']
    calc f (a + b) = f (M.ab (wa a * wa b)) := by rw [hab]
      _ = M.ab (v * (wa a * wa b) * v⁻¹) := hf _ (M.V.mul_mem (hwa a) (hwa b))
      _ = M.ab ((v * wa a * v⁻¹) * (v * wa b * v⁻¹)) := by congr 1; group
      _ = f a + f b := ab_mul_of_pair_atEveryPrime p M act hP ((hN _).1 (hwa a)) ((hN _).1 (hwa b))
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

theorem exists_symmetry_conj_of_normalises_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (v : X.F) (hF : M.IsFull)
    (hN : ∀ w, w ∈ M.V ↔ v * w * v⁻¹ ∈ M.V) : ∃ y : SymAtEveryPrime M M, y.Conj v := by
  obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := M.ex
  have hN' : ∀ w, w ∈ M.V ↔ v⁻¹ * w * v⁻¹⁻¹ ∈ M.V := fun w => by
    rw [inv_inv, hN (v⁻¹ * w * v), show v * (v⁻¹ * w * v) * v⁻¹ = w by group]
  obtain ⟨f, hf⟩ := exists_linearMap_ab_conj_atEveryPrime p X M act hP hF v hN
  obtain ⟨g, hg⟩ := exists_linearMap_ab_conj_atEveryPrime p X M act hP hF v⁻¹ hN'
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
    1, conjugationCocycleAtEveryPrime p X v, ⟨cosetStabiliser₂AtEveryPrime p X M act hP v, isOpen_cosetStabiliser₂_atEveryPrime p X M act hP v, cosetStabiliser_le₂_atEveryPrime p X M act hP v,
      (continuousOn_conjugationCocycle_atEveryPrime p X v).mono (cosetStabiliser_le₂_atEveryPrime p X M act hP v), fun τ hτ => ?_⟩,
    LinearEquiv.ofLinear f g hfg hgf, fun w hw => (hf w hw).symm⟩, rfl, fun w _ => rfl⟩
  obtain ⟨-, h0, hV⟩ := hτ
  rw [Subtype.coe_eta] at hV
  rw [conjugationCocycle_of_mem_atEveryPrime p X v τ.2, Subtype.coe_eta]
  refine ⟨hV, τ, by simp, fun w _ => ?_⟩
  simp only [map_mul, map_inv]
  group

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.TransportRankOne.Pair

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ab_pow_eq_nsmul₂_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    {b : X.F} (hb : b ∈ M.V) (n : ℕ) : M.ab (b ^ n) = n • M.ab b := by
  induction n with
  | zero =>
    rw [pow_zero, zero_nsmul]
    exact abelianCoords_one hP.2.2.1
  | succ n ih => rw [pow_succ, ab_mul_of_pair_atEveryPrime p M act hP (M.V.pow_mem hb n) hb, ih, succ_nsmul]

theorem ab_eq_zero_of_centralises_open_subgroup_atEveryPrime {X : CtxAtEveryPrime p} (M M' : ModAtEveryPrime X) (k : ℕ) (hV : M.IsModPowerKernel k M'.V) (act : OpenInertiaAction p M.h)
    (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    {κ : X.F} (hκ : κ ∈ M.V) (hc : ∀ w ∈ M'.V, κ * w = w * κ) : M.ab κ = 0 :=
  Pr.ap_cen_atEveryPrime M act hP k hκ fun w hw => hc _ ((hV _).2 ⟨M.V.pow_mem hw _, fun i => Dvd.intro (M.ab w i) (by
    rw [ab_pow_eq_nsmul₂_atEveryPrime M act hP hw, Pi.smul_apply, nsmul_eq_mul]; push_cast; ring)⟩)

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.TransportRankOne.Pair

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ab_twistElement_cocycle_atEveryPrime {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} (y : SymAtEveryPrime M M1) (act : OpenInertiaAction p M.h)
    (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (H : Subgroup (padicInertiaSubgroup p))
    (hH' : ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → y.u τ ∈ M.V ∧ ∃ τ1 : X1.H0,
      ((τ1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = y.σ * ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * y.σ⁻¹ ∧
      ∀ v ∈ M.V, X1.ρ τ1 (y.φ v) = y.φ (y.u τ * X.ρ τ v * (y.u τ)⁻¹))
    (τ τ' : X.H0) (hτ : (τ : padicInertiaSubgroup p) ∈ H) (hτ' : (τ' : padicInertiaSubgroup p) ∈ H)
    (hτG : (τ : padicInertiaSubgroup p) ∈ act.G) (hτG' : (τ' : padicInertiaSubgroup p) ∈ act.G) :
    M.ab (y.u ((τ * τ' : X.H0) : padicInertiaSubgroup p)) = M.ab (y.u τ) + M.ab (X.ρ τ (y.u τ')) := by
  obtain ⟨hu, τ1, hτ1, hr⟩ := hH' τ hτ
  obtain ⟨hu', τ1', hτ1', hr'⟩ := hH' τ' hτ'
  obtain ⟨hu'', τ1'', hτ1'', hr''⟩ := hH' (τ * τ') (H.mul_mem hτ hτ')
  have hk : τ1'' = τ1 * τ1' := by
    refine Subtype.ext (Subtype.ext ?_)
    rw [hτ1'']
    show _ = ((τ1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((τ1' : padicInertiaSubgroup p) : padicAbsGaloisGroup p)
    rw [hτ1, hτ1']
    show y.σ * (((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((τ' : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * y.σ⁻¹ = _
    group
  have hK : ∀ v : X.F, X.ρ τ v ∈ M.V ↔ v ∈ M.V := hP.2.1 τ hτG
  have hK' : ∀ v : X.F, X.ρ τ' v ∈ M.V ↔ v ∈ M.V := hP.2.1 τ' hτG'
  set u := y.u τ
  set u' := y.u τ'
  set u'' := y.u ((τ * τ' : X.H0) : padicInertiaSubgroup p)
  have hg : u * X.ρ τ u' ∈ M.V := M.V.mul_mem hu ((hK _).2 hu')
  have hcomm : ∀ w ∈ M.V, (u * X.ρ τ u')⁻¹ * u'' * w = w * ((u * X.ρ τ u')⁻¹ * u'') := by
    intro w hw
    set v := (X.ρ τ')⁻¹ ((X.ρ τ)⁻¹ w) with hv
    have hρv : X.ρ τ (X.ρ τ' v) = w := by simp [hv]
    have hvV : v ∈ M.V := by
      have h1 : X.ρ τ (X.ρ τ' v) ∈ M.V := by rw [hρv]; exact hw
      exact (hK' _).1 ((hK _).1 h1)
    have e1 := hr'' v hvV
    rw [hk, map_mul, MulAut.mul_apply, hr' v hvV,
      hr _ (M.V.mul_mem (M.V.mul_mem hu' ((hK' _).2 hvV)) (M.V.inv_mem hu'))] at e1
    have hm1 : u'' * X.ρ (τ * τ') v * u''⁻¹ ∈ M.V :=
      M.V.mul_mem (M.V.mul_mem hu'' ((hP.2.1 (τ * τ') (act.G.mul_mem hτG hτG') v).2 hvV))
        (M.V.inv_mem hu'')
    have hm2 : u * X.ρ τ (u' * X.ρ τ' v * u'⁻¹) * u⁻¹ ∈ M.V :=
      M.V.mul_mem (M.V.mul_mem hu ((hK _).2 (M.V.mul_mem (M.V.mul_mem hu' ((hK' _).2 hvV))
        (M.V.inv_mem hu')))) (M.V.inv_mem hu)
    have e2 := y.bij.injOn hm1 hm2 e1.symm
    rw [map_mul, MulAut.mul_apply, hρv] at e2
    simp only [map_mul, map_inv, hρv] at e2
    have e3 : u'' * w = (u * X.ρ τ u') * w * (u * X.ρ τ u')⁻¹ * u'' := by
      calc u'' * w = u'' * w * u''⁻¹ * u'' := by group
        _ = _ := by rw [e2]; group
    calc (u * X.ρ τ u')⁻¹ * u'' * w = (u * X.ρ τ u')⁻¹ * (u'' * w) := by group
      _ = w * ((u * X.ρ τ u')⁻¹ * u'') := by rw [e3]; group
  have hκ : (u * X.ρ τ u')⁻¹ * u'' ∈ M.V := M.V.mul_mem (M.V.inv_mem hg) hu''
  have h0 := ab_eq_zero_of_central_atEveryPrime M act hP hκ hcomm
  rw [ab_mul_of_pair_atEveryPrime p M act hP (M.V.inv_mem hg) hu'', ab_inv_of_pair_atEveryPrime p M act hP hg] at h0
  rw [← ab_mul_of_pair_atEveryPrime p M act hP hu ((hK _).2 hu')]
  linear_combination (exp := 1) h0

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.TransportRankOne.Pair

end
