import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.QuotientComparison.PlaceRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.QuotientComparison.GenusLowerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.QuotientComparison.RiemannHurwitz

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cm_cmp (hFa : FaithfulActionStatement p) (malnormal_quotientKernel : Mal_Cut p) (hNum : Num_Cut p) (hTy : OpenSubgroupProPQuotientType p) (hUpC : Up_Cut)
    (hFr : Fr_Cut) (hRk : Rank_Cut) (hOrb : Orb_Cut) (hGal : Gal_Cut) (hR : ProPCurveIsomorphisms.RiemannHurwitzWithPoints) (hGi : DeterminantFactorization.SurfaceSubgroupFirstProperty p)
    (hGG : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
      [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M], ClassGroupPTorsion.QuotientBoundByGenus p k M) :
    ComparisonStatement p := by
  intro hp k _ _ _ F _ _ _ _ _ _ g n α β x U F1 _ _ _ _ _ _ q g1 n1 α1 β1 y cb tb KK _ _ ac af h1 h3 hPA hU hUn
    hUp hL hI hMk hLin hac hGT
  classical
  obtain ⟨hToRemainingCoordinates, hfa, ⟨M1, _, _, _, _, _, j1, hF1, hg1⟩, ⟨O1, hP1⟩⟩ := hGT
  have hinj : ∀ f : F1, af f = 1 → f = 1 := fun f h => Subgroup.mem_bot.1 ((hfa f).1 h)
  have hN := cm_ker p hFa h1 h3 hPA hU hUn hUp hac hinj
  have hPP : ProP p F1 := ((hUpC p F U hU).2 F1 q hUp).1
  obtain ⟨hMal0, hM2, -⟩ := malnormal_quotientKernel hp F n x U F1 q g1 n1 α1 β1 y cb tb hU hUn hUp hL hI hMk
  have H : TowerActionHypotheses p k x U q α1 β1 y cb tb ac af O1 :=
    ⟨hp, hPP, hMk, hP1, hLin.1, hToRemainingCoordinates.1, hac, hUp.2.1, hN, hUn, hM2, hMal0, hL⟩
  have HF : FixedFieldActionHypotheses k U q ac af j1 := ⟨hLin.1, hac, hUp.2.1, hN, hUn, hF1, hToRemainingCoordinates.2⟩
  obtain ⟨hfr, hfd⟩ := cm_M0_finrank HF hU
  haveI := hfd
  obtain ⟨i1, i2, i3⟩ := cm_qr (cm_M0 HF)
  have hFix := cm_fix HF
  obtain ⟨-, o02, o03⟩ := hOrb k (cm_M0 HF) F KK ac (cm_j HF) hLin hFix
  obtain ⟨o11, o12, o13⟩ := hOrb k M1 F1 KK af j1 hToRemainingCoordinates hF1
  let r0 := cm_res (cm_j HF) o02
  let r1 := cm_res j1 o12
  have hr0 : ∀ P, (r0 P).1 = P.1.comap (cm_j HF : cm_M0 HF →+* KK) := cm_res_spec _ o02
  have hr1 : ∀ P, (r1 P).1 = P.1.comap (j1 : M1 →+* KK) := cm_res_spec _ o12
  have hr01 : ∀ P, (r1 P).1.comap (algebraMap (cm_M0 HF) M1) = (r0 P).1 := fun P => by
    rw [hr0, hr1]; ext m; exact Iff.rfl
  have hr0eq : ∀ P P', r0 P = r0 P' ↔ ∃ f, MapsPlaceTo ac f P P' := fun P P' => by
    constructor
    · intro h; exact (o03 P P').1 (by rw [← hr0, ← hr0, h])
    · intro h; exact Subtype.ext (by rw [hr0, hr0]; exact (o03 P P').2 h)
  have hr1eq : ∀ P P', r1 P = r1 P' ↔ ∃ f, MapsPlaceTo af f P P' := fun P P' => by
    constructor
    · intro h; exact (o13 P P').1 (by rw [← hr1, ← hr1, h])
    · intro h; exact Subtype.ext (by rw [hr1, hr1]; exact (o13 P P').2 h)
  let S : Finset (Place k (cm_M0 HF)) := Finset.univ.image fun c => r0 (cm_O H c)
  have hinjS : Function.Injective fun c => r0 (cm_O H c) := fun c c' hcc => by
    obtain ⟨f, hf⟩ := (hr0eq _ _).1 hcc
    refine (hMal0.2 c c' f fun z hz => ?_).1
    rw [← fixes_cuspPlace_iff_mem_sup_quotientKernel H c']
    rw [cm_Mv_iff H.hk] at hf
    rw [hf, cm_conj H.hk, show f⁻¹ * (f * z * f⁻¹) * f = z by group]
    exact (fixes_cuspPlace_iff_mem_sup_quotientKernel H c z).2 (Subgroup.mem_sup_left hz)
  have hSc : S.card = n := by
    rw [Finset.card_image_of_injective _ hinjS, Finset.card_univ, Fintype.card_fin]
  have hmemS : ∀ P, r0 P ∈ S ↔ ∃ c f, MapsPlaceTo ac f (cm_O H c) P := fun P => by
    constructor
    · intro h; obtain ⟨c, -, hc⟩ := Finset.mem_image.1 h; exact ⟨c, (hr0eq _ _).1 hc⟩
    · rintro ⟨c, f, hf⟩; exact Finset.mem_image.2 ⟨c, Finset.mem_univ _, (hr0eq _ _).2 ⟨f, hf⟩⟩
  have hram : ∀ (P : Place k KK) (V : Place k (cm_M0 HF)), P.1.comap (cm_j HF : cm_M0 HF →+* KK) = V.1 →
      V ∉ S → ∀ u : U, MapsPlaceTo ac (u : F) P P → (u : F) ∈ QuotientKernel q := fun P V hPV hV => by
    have hV' : V = r0 P := Subtype.ext (by rw [hr0]; exact hPV.symm)
    rw [hV'] at hV
    rcases conj_cuspPlace_or_stabiliser_le_quotientKernel H P with h | h
    · exact absurd ((hmemS P).2 h) hV
    · exact h
  have hlow := cm_low p hUpC hFr hRk hTy hGi hGal (hGG k (cm_M0 HF)) h1 h3 hPA hU hUn hUp hLin
    (fun f hf => (hN f).1 hf) (cm_j HF) hFix S hSc hram
  let S' : Finset (Place k M1) := Finset.univ.image fun b => r1 (O1 b)
  have hcov : ∀ (W : Place k M1) (V : Place k (cm_M0 HF)), V ∈ S →
      W.1.comap (algebraMap (cm_M0 HF) M1) = V.1 → W ∈ S' := by
    intro W V hV hW
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hV
    obtain ⟨P, hP⟩ := o11 W
    have hWP : W = r1 P := Subtype.ext (by rw [hr1]; exact hP.symm)
    subst hWP
    have e0 : r0 P = r0 (cm_O H c) := Subtype.ext (by rw [← hr01]; exact hW)
    obtain ⟨f, hf⟩ := (hr0eq _ _).1 e0.symm
    rw [cm_Mv_iff H.hk] at hf
    obtain ⟨b, u, -, hb⟩ := cm_over H c f
    refine Finset.mem_image.2 ⟨b, Finset.mem_univ _, (hr1eq _ _).2 ⟨q u, ?_⟩⟩
    rw [cm_Mv_iff H.hk1, hf, hb]; exact cm_mv_eq H.hk H.hk1 (H.hac u) _
  have hS'c : S'.card ≤ n1 := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin n1))) (f := fun b => r1 (O1 b))
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hcS : (S'.card : ℤ) ≤ n1 := by exact_mod_cast hS'c
  have hnum := hNum F g n α β x U F1 q g1 n1 α1 β1 y h1 h3 hPA hU hUp hMk
  have e1 : (2 * g1 + n1 : ℤ) = U.index * (2 * g - 2 + n) + 2 := by
    have h0 : (2 * g1 + n1 : ℤ) = U.index * ((2 * g + n - 2 : ℕ) : ℤ) + 2 := by exact_mod_cast hnum
    rw [h0, show ((2 * g + n - 2 : ℕ) : ℤ) = 2 * g - 2 + n by omega]
  have hi : 0 < U.index := Nat.pos_of_ne_zero (by
    have := Subgroup.quotient_finite_of_isOpen U hU; exact Subgroup.index_ne_zero_of_finite)
  have hrh := hR k (cm_M0 HF) M1 S S' hcov
  rw [hfr, hSc, hg1] at hrh
  have hup : FunctionFieldAdelesRiemannRoch.gen k (cm_M0 HF) ≤ g := by
    have h5 : (U.index : ℤ) * (2 * (FunctionFieldAdelesRiemannRoch.gen k (cm_M0 HF) : ℤ) - 2 + n) ≤ U.index * (2 * g - 2 + n) := by
      linarith
    have h6 := le_of_mul_le_mul_left h5 (by exact_mod_cast hi)
    omega
  have hgen : FunctionFieldAdelesRiemannRoch.gen k (cm_M0 HF) = g := le_antisymm hup hlow
  have hc := cm_card HF
  haveI : Fintype (cm_Phi HF).range :=
    @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by rw [hc]; omega))
  have hcard : Fintype.card (cm_Phi HF).range = U.index := by rw [← Nat.card_eq_fintype_card, hc]
  have htr : ∀ W W' : Place k M1, W.1.comap (algebraMap (cm_M0 HF) M1) = W'.1.comap (algebraMap (cm_M0 HF) M1) →
      ∃ h : (cm_Phi HF).range, W' = cm_mv (range_subtype_fixedFieldAction_fixes_algebraMap HF) h W := by
    intro W W' hWW
    obtain ⟨P, hP⟩ := o11 W
    obtain ⟨P', hP'⟩ := o11 W'
    have e : W = r1 P := Subtype.ext (by rw [hr1]; exact hP.symm)
    have e' : W' = r1 P' := Subtype.ext (by rw [hr1]; exact hP'.symm)
    subst e e'
    obtain ⟨f, hf⟩ := (hr0eq P P').1 (Subtype.ext (by rw [← hr01, ← hr01]; exact hWW))
    rw [cm_Mv_iff H.hk] at hf
    exact ⟨fixedFieldAutOfElement HF f, by rw [hf]; exact cm_r1_mv HF o12 f P⟩
  have hgen' : 2 * (FunctionFieldAdelesRiemannRoch.gen k M1 : ℤ) - 2 + S'.card ≤
      Fintype.card (cm_Phi HF).range * (2 * (FunctionFieldAdelesRiemannRoch.gen k (cm_M0 HF) : ℤ) - 2 + S.card) := by
    rw [hcard, hSc, hg1, hgen]; linarith
  have hun : ∀ P : Place k KK, r0 P ∉ S → ∀ f : F, MapsPlaceTo ac f P P → f ∈ QuotientKernel q := by
    intro P hPS f hf
    have hfix1 : cm_mv (range_subtype_fixedFieldAction_fixes_algebraMap HF) (fixedFieldAutOfElement HF f) (r1 P) = r1 P := by
      rw [← cm_r1_mv HF o12 f P, (cm_st H.hk f P).1 hf]
    have h1' := riemannHurwitz_of_places_over_finset hR (cm_M0 HF) (cm_Phi HF).range (range_subtype_fixedFieldAction_fixes_algebraMap HF) (hfr.trans hcard.symm) htr S S' hcov
      hgen' (r1 P) (r0 P) (hr01 P) hPS (fixedFieldAutOfElement HF f) hfix1
    have hfU : f ∈ U := Phi_faith HF f (congrArg Subtype.val h1')
    rcases conj_cuspPlace_or_stabiliser_le_quotientKernel H P with h | h
    · exact absurd ((hmemS P).2 h) hPS
    · exact h ⟨f, hfU⟩ hf
  have hPlc : HasCuspStabilisers ac (QuotientKernel q) x (cm_O H) := by
    refine ⟨fun c f => fixes_cuspPlace_iff_mem_sup_quotientKernel H c f, fun P => ?_⟩
    rcases conj_cuspPlace_or_stabiliser_le_quotientKernel H P with h | h
    · exact Or.inl h
    · by_cases hPS : r0 P ∈ S
      · exact Or.inl ((hmemS P).1 hPS)
      · exact Or.inr (hun P hPS)
  exact ⟨hLin, hN, ⟨cm_M0 HF, inferInstance, i1, i2, inferInstance, i3, cm_j HF, hFix, hgen⟩, ⟨cm_O H, hPlc⟩⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison
