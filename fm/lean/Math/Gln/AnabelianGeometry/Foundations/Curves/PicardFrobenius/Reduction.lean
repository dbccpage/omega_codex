import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.ExplicitDivisor
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ConstantExtension.DualBases
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main02
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.DivisorReduction02

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem baseChange_setting_of_isConstantFieldExtension (hX1 : X1) {l : ℕ} {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F]
    [Algebra κ K] [Algebra K L] [Algebra F L] (hXt : IsConstantFieldExtension₄ l κ F K L) : IsConstantFieldExtension₂ κ F K L := by
  obtain ⟨⟨φ, -, hW⟩, h2, -⟩ := hX1 l κ F K L hXt
  obtain ⟨-, -, hacκ, -, action_eq_on_level, hF, hL, hE, hc⟩ := hXt
  exact ⟨hacκ, action_eq_on_level, hF, hL, hE, hc, fun W => ⟨(hW W).1, fun W' h t ht => ((hW W).2 W' h).1 t ht⟩, h2⟩

theorem frobeniusCorrespondenceMap_reduction (hE2 : E2) (hE3 : E3) (hX1 : X1) {l : ℕ} {κ F K L : Type} [Field κ] [Field F] [Field K]
    [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L] (hXt : IsConstantFieldExtension₄ l κ F K L) (a : κ) (f n N : ℕ)
    (c : Polynomial ℤ) (u0 w0 : Fin n → PtL a F) (s : ConstantPreservingAut₃ K L) (s0 : ConstantPreservingAut₃ κ F)
    (Qs : HPlace κ F) (Qs' : HPlace K L) (ι : F →ₐ[κ] K) (Qι : HPlace K L) (ha : IsLegendreParameter a)
    (hs0 : ∀ z, s.σ (algebraMap F L z) = algebraMap F L (s0.σ z))
    (hsK : ∀ z : K, s.σ (algebraMap K L z) = algebraMap K L (z ^ l ^ (2 * f)))
    (hdat : ∀ i, IsNonconstantPoint a (u0 i) ∧ IsNonconstantPoint a (w0 i) ∧ vp a (w0 i) Qs = 0)
    (hQs' : Qs'.1.comap (algebraMap F L) = Qs.1) (hQι : ∀ z, Val Qι (algebraMap F L z) (ι z))
    (W : HPlace κ F) (hW : ∀ i, 2 • vp a (w0 i) W ≠ 0) (V : ValuationSubring K) (hV : IsRationalValuationSubring (k := κ) V)
    (hVW : V.comap ι.toRingHom = W.1) (D : HDiv K L) (D' : HDiv κ F)
    (hD : (QuotientAddGroup.mk D : Pic K L) = FrobeniusCorrespondenceMap _ N c s
      (fun i => (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (u0 i) :
        PtL (algebraMap κ K a) L))
      (fun i => (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (w0 i) :
        PtL (algebraMap κ K a) L)) (df Qι Qs'))
    (hRd : IsDivisorReduction₂ V D D') : (QuotientAddGroup.mk D' : Pic κ F) = FrobeniusCorrespondenceMap a N c s0 u0 w0 (df W Qs) := by
  obtain ⟨ψ, Wp, hWp, hsurj, hU, hψ⟩ := ConstantExtensionPoints.exists_placeMap_classMap hX1 hXt
  have hy : IsConstantFieldExtension₂ κ F K L := baseChange_setting_of_isConstantFieldExtension hX1 hXt
  obtain ⟨hl, hch, hacκ, hFb, action_eq_on_level, hF, hL, hE, hc⟩ := id hXt
  have := hacκ
  have := action_eq_on_level
  have : Fact l.Prime := ⟨hl⟩
  have hchK : CharP K l := charP_of_injective_algebraMap (algebraMap κ K).injective l
  have : ExpChar K l := ExpChar.prime hl
  obtain ⟨r, hr, hrd⟩ := exists_place_reduction_map hy constantReductionOfDivisors_holds hV
  have hb : IsLegendreParameter (algebraMap κ K a) := PadicSections.G.LtL_T0_A.admissible_parameter_algebraMap ha
  have hNcu : ∀ i, IsNonconstantPoint _ (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (u0 i) :
      PtL (algebraMap κ K a) L) := fun i => ConstantExtensionPoints.isNonconstantPoint_image hc hE a (u0 i) (hdat i).1
  have hexK : ∀ i P, ∃ E, IsPointPullback _ (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (u0 i) :
      PtL (algebraMap κ K a) L) P E := fun i P => ((hE3 K L _ hL hb _ (hNcu i)).1 P).exists
  have eq_zero_of_refineMap_eq_zero_of_cocycle : ∀ i P, ∃ E, IsPointPullback a (u0 i) P E := fun i P => ((hE3 κ F a hF ha _ (hdat i).1).1 P).exists
  choose EK hEK using hexK
  choose E0 hE0 using eq_zero_of_refineMap_eq_zero_of_cocycle
  let Ez0 : Fin n → HDiv κ F := fun i => E0 i 0
  let Ez : Fin n → HDiv K L := fun i => (Ez0 i).mapDomain Wp
  have hEz : ∀ i, IsPointPullback _ (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (u0 i) :
      PtL (algebraMap κ K a) L) 0 (Ez i) := fun i => by
    have := ConstantExtensionPoints.pullback_divisor_mapDomain hc hF a Wp hWp hsurj hU (u0 i) (hdat i).1 0 (Ez0 i) (hE0 i 0)
    rwa [ConstantExtensionPoints.constPoint_zero] at this
  have hrWp : ∀ W', r (Wp W') = W' := fun W' => (hr _ _).1 (LtL_Z2c_cm_o hy hV (hWp W'))
  have hzr : ∀ i, (Ez i).mapDomain r = Ez0 i := fun i => by
    show ((Ez0 i).mapDomain Wp).mapDomain r = Ez0 i
    rw [← Finsupp.mapDomain_comp]
    have : r ∘ Wp = id := funext hrWp
    rw [this, Finsupp.mapDomain_id]
  have hred : ∀ i, (EK i (vp _ (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (w0 i) :
      PtL (algebraMap κ K a) L) Qι)).mapDomain r = E0 i (vp a (w0 i) W) := by
    intro i
    rcases PadicSections.G.LtL_TR_A.co_cases (w0 i) with h0 | ⟨xw, yw, hco⟩
    · exact absurd ⟨0, by rw [h0, PadicSections.G.LtL_T0_A.constantPoint_zero₂]⟩ (hdat i).2.1
    have hP0 : vp a (w0 i) W ≠ 0 := fun h => hW i (by rw [h, smul_zero])
    obtain ⟨xb, yb, hxb, hyb, hPb⟩ := PadicSections.G.LtL_T0_A.exists_coords_valueAtPlace_of_ne_zero W hco hP0
    have hP := co_vp_im_at_embedding hc a (w0 i) hco ι Qι hQι
    have hmem : ∀ z : F, z ∈ W.1 → ι z ∈ V := fun z hz => by
      rw [← hVW] at hz; exact hz
    have hlt : ∀ (z : F) (cb : κ), Val W z cb → V.valuation (ι z - algebraMap κ K cb) < 1 := by
      intro z cb h
      have h' : (V.comap ι.toRingHom).valuation (z - algebraMap κ F cb) < 1 := by rw [hVW]; exact h
      rw [comap_valuation_lt_one_iff₁₃] at h'
      simpa using h'
    exact reduction_pullback_divisor hE3 constantReductionOfDivisors_holds hy hV r hr a ha (u0 i) (hdat i).1 (hNcu i) (Ez0 i) (hE0 i 0) (Ez i)
      (hEz i) (hzr i) _ _ (ι xw) (ι yw) xb yb hP hPb
      (hmem xw ((W.1.valuation_le_one_iff _).1 (PadicSections.G.LtL_T0_A.val_mem W hxb)))
      (hmem yw ((W.1.valuation_le_one_iff _).1 (PadicSections.G.LtL_T0_A.val_mem W hyb)))
      (hlt xw xb hxb) (hlt yw yb hyb) (hW i) _ (hEK i _) _ (hE0 i _)
  have hDx := mk_frobeniusCorrespondenceDivisor hE2 hE3 hL _ hb N c s _
    (fun i => (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (w0 i) :
      PtL (algebraMap κ K a) L)) hNcu Qι Qs' _ Ez (fun i => hEK i _) hEz
    (fun i => by rw [ConstantExtensionPoints.pointValue_image_eq_constPoint hc hF a hQs' (w0 i), (hdat i).2.2, PadicSections.G.LtL_T0_A.constantPoint_zero₂])
  have hD0x := mk_frobeniusCorrespondenceDivisor (K := κ) (L := F) hE2 hE3 hF a ha N c s0 u0 w0 (fun i => (hdat i).1) W Qs _ Ez0
    (fun i => hE0 i _) (fun i => hE0 i 0) (fun i => (hdat i).2.2)
  have h1 : ∀ k, r ((HPlace.push s)^[k] Qι) = (HPlace.push s0)^[k] W := fun k =>
    (hr _ _).1 (isCompositePlace_of_embedding (IteratedFrobeniusEmbedding (l := l) (2 * f) s0 ι.toRingHom k) _
      (val_iterate_push_iteratedFrobeniusEmbedding (2 * f) s s0 hsK hs0 ι.toRingHom Qι hQι k) _
      (comap_iteratedFrobeniusEmbedding hl.ne_zero (2 * f) s0 ι.toRingHom V W hVW k).symm)
  have h2 : ∀ k, r ((HPlace.push s)^[k] Qs') = (HPlace.push s0)^[k] Qs := fun k =>
    (hr _ _).1 (LtL_Z2c_cm_o hy hV (comap_iterate_push_of_comap_eq s s0 hs0 Qs' Qs hQs' k))
  have hmap := mapDomain_frobeniusCorrespondenceDivisor r N c s s0 Qι Qs' W Qs _ Ez _ Ez0 h1 h2 hred hzr
  have hDD : -D + FrobeniusCorrespondenceDivisor N c s Qι Qs' _ Ez ∈ Prin K L := QuotientAddGroup.eq.1 (hD.trans hDx.symm)
  obtain ⟨g, hg0, hgd⟩ := hDD
  obtain ⟨g', D'', hg', hRd''⟩ := divisor_reduction_holds κ F K L hy V hV g _ ⟨hg0, hgd⟩
  have e1 : D' = D.mapDomain r := (divisor_reduction_iff_eq_mapDomain V r hr D D').1 hRd
  have e2 : D'' = (-D + FrobeniusCorrespondenceDivisor N c s Qι Qs' _ Ez).mapDomain r := (divisor_reduction_iff_eq_mapDomain V r hr _ _).1 hRd''
  have hneg : (-D).mapDomain r = -(D.mapDomain r) := map_neg (Finsupp.mapDomain.addMonoidHom r) D
  rw [Finsupp.mapDomain_add, hneg, hmap, ← e1] at e2
  have hP0' : -D' + FrobeniusCorrespondenceDivisor N c s0 W Qs (fun i => E0 i (vp a (w0 i) W)) Ez0 ∈ Prin κ F := by
    rw [← e2]; exact ⟨g', hg'.1, hg'.2⟩
  rw [← hD0x]
  exact QuotientAddGroup.eq.2 hP0'

theorem eq_im_of_isBaseChangePoint {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
    [Algebra K L] [Algebra F L] (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
    {a : κ} (u0 : PtL a F) (u : PtL (algebraMap κ K a) L) (h : IsBaseChangePoint u0 u) :
    u = im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') u0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨x, y, hxy, hu⟩
  · exact (ConstantExtensionPoints.point_image_zero _ _).symm
  · obtain ⟨h, rfl⟩ := hxy
    obtain ⟨h', e'⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap F L) (hc a) h
    rw [e']
    exact PadicSections.G.LtL_TR_A.co_uniq hu ⟨h', rfl⟩

theorem correspondenceReduction_of_hypotheses (hE2 : E2) (hE3 : E3) (hX1 : X1) (hIz : H.PointMapFibreStatement) : CorrespondenceReduction := by
  intro l κ F K L _ _ _ _ _ _ _ _ hXt a f n N c u w u0 w0 s s0 Qs Qs' ι Qι ha hs0 hsK hsκ hdata hQs' hQι
  obtain ⟨hl, hch, hacκ, hFb, action_eq_on_level, hF, hL, hE, hc⟩ := id hXt
  have := hacκ
  have hu : u = fun i => (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (u0 i) :
      PtL (algebraMap κ K a) L) := funext fun i => eq_im_of_isBaseChangePoint hc (u0 i) (u i) (hdata i).1
  have hw : w = fun i => (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (w0 i) :
      PtL (algebraMap κ K a) L) := funext fun i => eq_im_of_isBaseChangePoint hc (w0 i) (w i) (hdata i).2.1
  subst hu hw
  have hdat : ∀ i, IsNonconstantPoint a (u0 i) ∧ IsNonconstantPoint a (w0 i) ∧ vp a (w0 i) Qs = 0 :=
    fun i => ⟨(hdata i).2.2.1, (hdata i).2.2.2.1, (hdata i).2.2.2.2⟩
  let B : Set (HPlace κ F) := ⋃ i, {W | vp a (2 • w0 i) W = 0}
  have hB : B.Finite := by
    apply Set.finite_iUnion
    intro i
    by_contra hinf
    exact two_nsmul_ne_zero_of_isNonconstantPoint a ha (w0 i) (hdat i).2.1 ((hIz κ F a hF ha (2 • w0 i)).1 hinf)
  refine Filter.eventually_cofinite.2 (hB.subset ?_)
  intro W hW
  by_contra hWB
  apply hW
  have hW2 : ∀ i, 2 • vp a (w0 i) W ≠ 0 := by
    intro i h
    apply hWB
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    obtain ⟨g, hg⟩ := PadicSections.G.LtL_TR_A.exists_addMonoidHom_valueAtPlace hE2 a hF ha W
    show vp a (2 • w0 i) W = 0
    rw [← hg, map_nsmul, hg]
    exact h
  intro V hV hVW D D' hD hRd
  exact frobeniusCorrespondenceMap_reduction hE2 hE3 hX1 hXt a f n N c u0 w0 s s0 Qs Qs' ι Qι ha hs0 hsK hdat hQs' hQι W hW2 V hV hVW
    D D' hD hRd

end PadicSections.G.LocalCurveModels
