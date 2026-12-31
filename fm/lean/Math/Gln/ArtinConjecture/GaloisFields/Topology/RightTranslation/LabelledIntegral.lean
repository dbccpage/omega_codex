import Gln.ArtinConjecture.GaloisFields.Topology.RightTranslation.TransportedChain
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LabelTranslationSplit
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinGalois.TwistedCoverLabel ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ}
variable {X Y : Setup K N} {b : FiniteAdelicGeneralLinear₂ K N} (hb : ∀ u, u ∈ (lev X Y).U ↔ b⁻¹ * u * b ∈ X.U) (hX : X.Std)
include hb hX

theorem fund_S (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ)
    (hf : X.IsFund o c ch) : IsFundT (lev X Y) b o c (chS X Y b ch) := by
  refine ⟨fun σ' hσ' => ?_, fun e f hfi hB => ?_, fun D hD f hfc hfi hfs => ?_⟩
  · rw [support_transportedChain hb] at hσ'
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hσ'
    obtain ⟨h1, h2⟩ := hf.1 σ hσ
    refine ⟨fun i => h1 i, fun i j => ?_⟩
    show qS X (lev X Y) b (σ i).2 = qS X (lev X Y) b (σ j).2
    rw [h2 i j]
  · rw [support_transportedChain hb, Finset.sum_image fun σ _ σ' _ h => F_inj hb h]
    simp only [transportedChain_apply hb]
    refine hf.2.1 e (fun t => f fun a => translatedVertex X Y b (t a)) (fun g t => ?_) (fun t ht => hB _ ?_)
    · show f (fun a => translatedVertex X Y b (X.vertexAction₂ g (t a))) = f fun a => translatedVertex X Y b (t a)
      simp only [zS_vact_comm hb]
      exact hfi g _
    · obtain ⟨a, ha, v, hv0, hvl, hvc⟩ := ht
      refine ⟨a * b⁻¹, fun z hz => ?_, v, hv0, by rw [inv_mul_cancel_right]; exact hvl, fun y hy => ?_⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
        show qS X (lev X Y) b (t i).2 = _
        rw [ha (t i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)), qS_mk_eq_mk_mul_inv hb]
      · have e1 : ((Finset.univ.image fun a => translatedVertex X Y b (t a)).image Prod.fst) = (Finset.univ.image t).image Prod.fst := by
          rw [Finset.image_image, Finset.image_image]
          rfl
        have hy' : y ∈ convexHull ℝ (((Finset.univ.image t).image Prod.fst : Finset X.H) : Set X.H) := by
          rw [← e1]; exact hy
        have e2 : ((y, QuotientGroup.mk (a * b⁻¹)) : (lev X Y).Z) = translatedVertex X Y b (y, QuotientGroup.mk a) := by
          show _ = (y, qS X (lev X Y) b (QuotientGroup.mk a))
          rw [qS_mk_eq_mk_mul_inv hb]
        rw [e2, twistedNormalizedLength_zS hb hX]
        exact hvc y hy'
  · have hS := hf.2.2 (translatedVertex X Y b ⁻¹' D) (isFundamentalDomain_preimage_inverseTranslate hb hD) (fun z => f (translatedVertex X Y b z)) (fun a => hfc (qS X (lev X Y) b a))
      (fun g z => by
        show f (translatedVertex X Y b (X.vertexAction₂ g z)) = f (translatedVertex X Y b z)
        rw [zS_vact_comm hb]
        exact hfi g _)
      (fun z hz => hfs (translatedVertex X Y b z) (by
        obtain ⟨v, hv0, hvl, hvn⟩ := hz
        exact ⟨v, hv0, (inLattice_out_inverseTranslate_iff hb hX z v).2 hvl, by rw [twistedNormalizedLength_zS hb hX]; exact hvn⟩))
    have eR : translatedVertex X Y b ⁻¹' twistedSlab (lev X Y) b D = X.slab (translatedVertex X Y b ⁻¹' D) := by
      ext z
      show (translatedVertex X Y b z ∈ D ∧ 1 ≤ X.detProduct₂ z.1 * Setup.adet ((qS X (lev X Y) b z.2).out * b) ∧
        X.detProduct₂ z.1 * Setup.adet ((qS X (lev X Y) b z.2).out * b) ≤ Real.exp 1) ↔
        (translatedVertex X Y b z ∈ D ∧ 1 ≤ X.detProduct₂ z.1 * Setup.adet z.2.out ∧ X.detProduct₂ z.1 * Setup.adet z.2.out ≤ Real.exp 1)
      rw [adet_out_qS_mul hb hX]
    rw [← int_S hb (twistedSlab (lev X Y) b D) (fun z => f z * ((lev X Y).detProduct₂ z.1 : ℂ) ^ (-(N : ℂ))), eR]
    rw [support_transportedChain hb, Finset.sum_image fun σ _ σ' _ h => F_inj hb h]
    refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) hS
    rw [transportedChain_apply hb, tag_S, adet_out_qS_mul hb hX]
    rfl

theorem pkg_S (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ)
    (L : X.Z → GL (Fin N) K) (hP : Pkg X o c ch L) :
    IsTwistedLabelledChain (lev X Y) b o c (chS X Y b ch) (fun z => L (zT X Y b z)) := by
  obtain ⟨hc0, hc1, hf, hsm, hL⟩ := hP
  refine ⟨hc0, hc1, fund_S hb hX o c ch hf, fun σ' hσ' => ?_, fun g z hz => ?_, fun z hz => ?_⟩
  · rw [support_transportedChain hb] at hσ'
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hσ'
    intro i j v
    show twistedNormalizedLength (lev X Y) b (translatedVertex X Y b (σ i)) v ≤ 2 * twistedNormalizedLength (lev X Y) b (translatedVertex X Y b (σ j)) v
    rw [twistedNormalizedLength_zS hb hX, twistedNormalizedLength_zS hb hX]
    exact hsm σ hσ i j v
  · show L (zT X Y b ((lev X Y).vertexAction₂ g z)) = g * L (zT X Y b z)
    rw [zT_vact_comm hb]
    exact hL.1 g _ hz
  · obtain ⟨h1, h2, h3⟩ := hL.2 (zT X Y b z) hz
    refine ⟨h1, (inLattice_out_quotientTranslate_iff hb hX z.2 _).1 h2, fun v hv0 hv => ?_⟩
    rw [← scaleFreeLength_zT hb hX, ← scaleFreeLength_zT hb hX]
    exact h3 v hv0 ((inLattice_out_quotientTranslate_iff hb hX z.2 v).2 hv)

omit hX in
theorem integ_S {A : Type} [AddCommGroup A] (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (L : X.Z → GL (Fin N) K)
    (d : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A) (hd : ∀ t a, ∀ u ∈ X.U, d t (a * u) = d t a) :
    ArtinSoluble.L.Op.integ (labelSimplexChain (lev X Y) (fun z => L (zT X Y b z)) (chS X Y b ch)) (fun t a => d t (a * b)) =
      ArtinSoluble.L.Op.integ (labelSimplexChain X L ch) d := by
  rw [integ_labelSimplexChain, integ_labelSimplexChain, chS, Finsupp.sum_mapDomain_index]
  rotate_left
  · intro _; exact zero_smul _ _
  · intro _ _ _; exact add_smul _ _ _
  refine Finsupp.sum_congr fun σ _ => ?_
  rw [tag_S]
  have eL : (List.ofFn fun i => L (zT X Y b (TransportedSimplex X Y b σ i))) = List.ofFn fun i => L (σ i) := by
    simp only [TransportedSimplex, zT_zS_cancel hb]
    rfl
  rw [eL]
  congr 1
  obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul (lev X Y).U ((X.tag σ).out * b⁻¹)
  show d _ ((qS X (lev X Y) b (X.tag σ)).out * b) = _
  rw [qS, hv, show (X.tag σ).out * b⁻¹ * (v : FiniteAdelicGeneralLinear₂ K N) * b = (X.tag σ).out * (b⁻¹ * v * b) by group]
  exact hd _ _ _ ((hb v).1 v.2)

end ArtinGaloisProofs.LabelTranslationSplit
