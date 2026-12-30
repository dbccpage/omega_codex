import Gln.ArtinConjecture.GaloisFields.Topology.ChainPullback.LabelledPullbackIntegral
import Gln.ArtinConjecture.GaloisFields.Lattices.MahlerCriterion.LatticeLengthInvariance
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoordinateChangeLabels
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinSoluble
open ArtinGalois.FundamentalChainPullback (lift pullbackChain pbL PullFund card_eq)
open ArtinGalois.OneLevelIndependence (Indep)

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem pullbackChain_eq (X Y : Setup K N) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) :
    pullbackChain X Y ch = ch.sum fun σ n =>
      ∑ x ∈ (fib_finite X Y (X.tag σ).out).toFinset, Finsupp.single (lift X Y σ x) n := by
  unfold pullbackChain
  refine Finsupp.sum_congr fun σ _ => ?_
  rw [finsum_eq_sum_of_support_subset _ (s := (fib_finite X Y (X.tag σ).out).toFinset) (by
    intro x hx
    rw [Function.mem_support] at hx
    rw [Set.Finite.coe_toFinset]
    by_contra h
    exact hx (if_neg h))]
  refine Finset.sum_congr rfl fun x hx => if_pos ?_
  rw [Set.Finite.mem_toFinset] at hx
  exact hx

theorem mem_support_pullbackChain (X Y : Setup K N) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ)
    {τ : Fin (Fintype.card Y.ι) → Y.Z} (h : τ ∈ (pullbackChain X Y ch).support) :
    ∃ σ ∈ ch.support, ∃ x : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U, (X.tag σ).out⁻¹ * x.out ∈ X.U ∧ τ = lift X Y σ x := by
  rw [pullbackChain_eq] at h
  obtain ⟨σ, hσ, h2⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum h)
  obtain ⟨x, hx, h3⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h2)
  rw [Set.Finite.mem_toFinset] at hx
  exact ⟨σ, hσ, x, hx, Finset.mem_singleton.1 (Finsupp.support_single_subset h3)⟩

theorem mk_comp (X Y : Setup K N) (σ : Fin (Fintype.card X.ι) → X.Z) (hσ : ∀ i j, (σ i).2 = (σ j).2)
    (x : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U) (hx : (X.tag σ).out⁻¹ * x.out ∈ X.U) (i : Fin (Fintype.card X.ι)) :
    (QuotientGroup.mk x.out : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = (σ i).2 := by
  have h1 : (QuotientGroup.mk x.out : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = X.tag σ := by
    rw [← QuotientGroup.out_eq' (X.tag σ)]
    exact (QuotientGroup.eq.mpr hx).symm
  rw [h1]
  unfold Setup.tag
  rw [dif_pos (card_pos X)]
  exact hσ _ _

theorem scaleFreeLength_pullback (X Y : Setup K N) (y : Y.H) (x : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U) (v : Fin N → K) :
    Y.scaleFreeLength (y, x) v = X.scaleFreeLength (ArtinGalois.FundamentalChainPullback.phi Y X y, (QuotientGroup.mk x.out : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) v := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U x.out
  simp only [Setup.scaleFreeLength, Setup.m, ArtinGaloisProofs.CoordinateChangeLabels.vectorLength_phi, ArtinGaloisProofs.CoordinateChangeLabels.detProduct_phi, ArtinGaloisProofs.z4phi.card_Φ Y X]
  rw [hu, ArtinGaloisProofs.z6quo.adelicDet_mul₄, ArtinGaloisProofs.z6quo.adet_eq_one_of_mem X u.2, mul_one]

theorem small_lift (X Y : Setup K N) (σ : Fin (Fintype.card X.ι) → X.Z) (hσ : ∀ i j, (σ i).2 = (σ j).2)
    (x : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U) (hx : (X.tag σ).out⁻¹ * x.out ∈ X.U) (hs : ArtinGalois.SmallTriangulationOrientation.Small X σ) :
    ArtinGalois.SmallTriangulationOrientation.Small Y (lift X Y σ x) := by
  intro i j v
  have e : ∀ k, Y.scaleFreeLength (lift X Y σ x k) v = X.scaleFreeLength (σ (Fin.cast (card_eq X Y) k)) v := fun k => by
    show Y.scaleFreeLength (ArtinGalois.FundamentalChainPullback.phi X Y (σ (Fin.cast (card_eq X Y) k)).1, x) v = _
    rw [scaleFreeLength_pullback, ArtinGaloisProofs.CoordinateChangeLabels.phi_phi, mk_comp X Y σ hσ x hx (Fin.cast (card_eq X Y) k)]
  rw [e, e]
  exact hs _ _ v

theorem labelling_pullback (X Y : Setup K N) (hXs : X.Std) (hle : Y.U ≤ X.U) (L : X.Z → GL (Fin N) K) (hL : IsLabelling₂ X L) :
    IsLabelling₂ Y (pbL X Y L) := by
  refine ⟨fun g z hz => ?_, fun z hz => ?_⟩
  · have hq : (QuotientGroup.mk (iK K N g • z.2).out : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) =
        iK K N g • (QuotientGroup.mk z.2.out : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := by
      show _ = (QuotientGroup.mk (iK K N g * z.2.out) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)
      refine QuotientGroup.eq.mpr (hle ?_)
      rw [← QuotientGroup.eq, QuotientGroup.out_eq']
      show iK K N g • z.2 = iK K N g • (QuotientGroup.mk z.2.out : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U)
      rw [QuotientGroup.out_eq']
    show L (ArtinGalois.FundamentalChainPullback.phi Y X (Y.act g z.1), (QuotientGroup.mk (iK K N g • z.2).out : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) =
      g * L (ArtinGalois.FundamentalChainPullback.phi Y X z.1, (QuotientGroup.mk z.2.out : FiniteAdelicGeneralLinear₂ K N ⧸ X.U))
    rw [ArtinGaloisProofs.CoordinateChangeLabels.phi_act, hq]
    have h := hL.1 g (ArtinGalois.FundamentalChainPullback.phi Y X z.1, (QuotientGroup.mk z.2.out : FiniteAdelicGeneralLinear₂ K N ⧸ X.U))
      ((ArtinGaloisProofs.CoordinateChangeLabels.phi_cone Y X z.1).2 hz)
    unfold Setup.vertexAction₂ at h
    exact h
  · obtain ⟨h0, hlat, hmin⟩ := hL.2 (ArtinGalois.FundamentalChainPullback.phi Y X z.1, (QuotientGroup.mk z.2.out : FiniteAdelicGeneralLinear₂ K N ⧸ X.U))
      ((ArtinGaloisProofs.CoordinateChangeLabels.phi_cone Y X z.1).2 hz)
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U z.2.out
    have lat : ∀ w, Setup.InLat z.2.out w ↔ Setup.InLat (QuotientGroup.mk z.2.out : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out w := fun w => by
      rw [hu]
      refine ⟨fun h => ArtinGaloisProofs.z4trunc.inLat_mul hXs u.2 h, fun h => ?_⟩
      have := ArtinGaloisProofs.z4trunc.inLat_mul hXs (X.U.inv_mem u.2) h
      simpa using this
    have nl : ∀ w, Y.scaleFreeLength z w =
        X.scaleFreeLength (ArtinGalois.FundamentalChainPullback.phi Y X z.1, (QuotientGroup.mk z.2.out : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) w := fun w =>
      scaleFreeLength_pullback X Y z.1 z.2 w
    refine ⟨h0, (lat _).2 hlat, fun v hv hvl => ?_⟩
    rw [nl, nl]
    exact hmin v hv ((lat v).1 hvl)

theorem labelCoveringCompat_of (hF : PullFund) (hI : Indep) : ArtinGalois.LabelFubiniReduction.LabelCoveringCompat := by
  unfold ArtinGalois.LabelFubiniReduction.LabelCoveringCompat
  intro K _ _ N X Y o p c e ch ch' L L' hΦ hpo hXs hYs hX hY hle A _ d hcob hsp hinv
  have h1 : Pkg Y p c (pullbackChain X Y ch) (pbL X Y L) := by
    refine ⟨hX.1, hX.2.1, hF K N X Y o p c ch L hΦ hpo hXs hYs hX hle, fun τ hτ => ?_,
      labelling_pullback X Y hXs hle L hX.2.2.2.2⟩
    obtain ⟨σ, hσ, x, hx, rfl⟩ := mem_support_pullbackChain X Y ch hτ
    exact small_lift X Y σ (hX.2.2.1.1 σ hσ).2 x hx (hX.2.2.2.1 σ hσ)
  rw [hI K N Y p c e (pullbackChain X Y ch) ch' (pbL X Y L) L' hYs h1 hY A d hcob hsp hinv]
  exact integ_labelled_pullbackChain X Y L ch (fun σ hσ => (hX.2.2.1.1 σ hσ).2) A d

end ArtinGaloisProofs.CoordinateChangeLabels
