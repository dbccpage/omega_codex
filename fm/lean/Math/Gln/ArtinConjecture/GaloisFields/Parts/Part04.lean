import Gln.ArtinConjecture.GaloisFields.Families.GaloisInvariance.Places
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.DescentGaloisAction
open ArtinGalois.Fam
open DworkFamily.St (Fld Ql AbsGaloisRat Gal Zb)

theorem moved_over_of_mem_gal {B : Base} {D : Datum B} {K1 : Fld} [NumberField K1] {g : AbsGaloisRat} (hg : GalK D g) (hg1 : g ∈ Gal K1)
    {w : RamanujanSelberg.Pl D.K} {v : RamanujanSelberg.Pl K1} (hov : PlaceLiesAbove w v) : PlaceLiesAbove (mvF g w) v := by
  obtain ⟨P, hP, h1, h2⟩ := hov
  obtain ⟨w', P', hP', h1', h2'⟩ := ArtinGaloisProofs.f7_71.mv_of hg hP h1
  refine ⟨g • P, ?_, ?_, ?_⟩
  · rw [Ideal.pointwise_smul_eq_comap]
    exact Ideal.comap_isMaximal_of_equiv (MulSemiringAction.toRingEquiv AbsGaloisRat Zb g⁻¹)
  · have e : w' = mvF g w := ArtinGaloisProofs.f7_71.mv_eq hg ⟨P', hP', h1', h2'⟩
    rw [← e]
    refine Ideal.ext fun x => ?_
    rw [ArtinGaloisProofs.f7_71.mv_iff hg ⟨P', hP', h1', h2'⟩ x, ← h1, Ideal.mem_comap, Ideal.mem_comap]
    conv_lhs => rw [← (ArtinGaloisProofs.f7_71.gO hg).apply_symm_apply x, ArtinGaloisProofs.f7_71.algebraMap_gO]
    exact Ideal.smul_mem_pointwise_smul_iff
  · refine Ideal.ext fun x => ?_
    rw [← h2, Ideal.mem_comap, Ideal.mem_comap]
    have hx : g • algebraMap (𝓞 K1) Zb x = algebraMap (𝓞 K1) Zb x :=
      RingOfIntegers.ext ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg1 _ (x : K1).2)
    conv_lhs => rw [← hx]
    exact Ideal.smul_mem_pointwise_smul_iff

theorem ovDeg_move {B : Base} {D : Datum B} {K1 : Fld} [NumberField K1] {g : AbsGaloisRat} (hg : GalK D g) (hg1 : g ∈ Gal K1)
    {w : RamanujanSelberg.Pl D.K} {v : RamanujanSelberg.Pl K1} {e : ℕ} (h : LiesOverWithResidueDegree w v e) : LiesOverWithResidueDegree (mvF g w) v e := by
  refine ⟨moved_over_of_mem_gal hg hg1 h.1, ?_⟩
  have hq := ArtinGaloisProofs.f7_71.q_mvF hg w
  unfold RamanujanSelberg.q at hq
  have hq' : Ideal.absNorm (mvF g w).asIdeal = Ideal.absNorm w.asIdeal := by exact_mod_cast hq
  rw [hq']
  exact h.2

theorem invAt_of_isConstantSequenceLimitPoint (hIns : AutomorphicInputs) (hTow : BaseChangeTowerProperties) {B : Base} {D : Datum B} {c : Coef B} (A : F0 D) (hS0 : D.S0p)
    {K1 K2 : Fld} [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1) (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K) {l : ℕ}
    (hcyc : ArtinGalois.Data.CycExt l K1 K2) {φ1 : RamanujanSelberg.G K1 D.N → ℂ} {φ2 : RamanujanSelberg.G K2 D.N → ℂ} (hφ1 : A.IsDesc K1 φ1)
    (hbc : IsCuspidalBaseChange₃ φ1 φ2) {H : Type} (C : Cx (D.sub K2 (h1.trans h12) h2) c H) (hC : C.FamilyComplexHypotheses)
    {χ : Arith (D.sub K2 (h1.trans h12) h2)} (hμ : IsOfFinOrder χ.μ)
    {y : bT (D.sub K2 (h1.trans h12) h2) c →+* Ql B.p} (hy : IsOldFormLimitPoint χ y φ2) {g : AbsGaloisRat} (hg1 : g ∈ Gal K1) :
    InvAt g y := by
  have hg : GalK (D.sub K2 (h1.trans h12) h2) g := galK_sub_of_mem_gal D h1 h12 h2 hcyc hg1
  have hgE : g ∈ Gal B.E := gal_E D h1 hg1
  have hS0' : (D.sub K2 (h1.trans h12) h2).S0p := hS0
  have : NumberField.IsTotallyComplex K1 := ArtinGaloisProofs.F8T_form.tcK (D.sub K1 h1 (h12.trans h2))
  have hreach : Reach K1 K2 := Relation.ReflTransGen.single ⟨l, hcyc⟩
  have hpos : 0 < D.N := B.fp.out.pos
  have htow := (hTow B K1 K2 D.N hpos hreach φ1 φ2 hbc).1
  obtain ⟨-, f, hf, hlim⟩ := hy
  have hfix : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), (f n).comp (ArtinGaloisProofs.f7_71.heckeGaloisAction n hg) = f n := by
    filter_upwards [hf] with n hn
    obtain ⟨hF, hE⟩ := hn
    have hS := ArtinGaloisProofs.F8F_rec.sph_of_form hF
    refine ArtinGaloisProofs.f7_71.point_eq C hC hIns.js hμ hF hS hE (ArtinGaloisProofs.f7_71.g0_act (f n) hg) ?_ ?_
    · have := ArtinGaloisProofs.f7_71.occurs_comp_heckeGaloisAction C hC (f n) (ArtinGaloisProofs.f7_71.galK_inv hg) (hC.form n χ φ2 (f n) _ hμ hF hS hE rfl).2.1
      have e : ∀ a (ha : GalK (D.sub K2 (h1.trans h12) h2) a), a = g →
          ArtinGaloisProofs.f7_71.heckeGaloisAction (c := c) n ha = ArtinGaloisProofs.f7_71.heckeGaloisAction n hg := fun a ha e => by subst e; rfl
      rwa [e _ _ (inv_inv g)] at this
    · refine Filter.Eventually.of_forall fun w hw a ha i hi hN => ?_
      obtain ⟨e, he⟩ := ArtinGaloisProofs.F8T_form.exists_liesOverWithResidueDegree_below h12 w
      have hwp : (B.p : 𝓞 K2) ∉ w.asIdeal := natCast_p_notMem_asIdeal hS0' hw
      have hv : (B.p : 𝓞 K1) ∉ (AutomorphicTensorProduct.und h12 w).asIdeal := by
        intro hp'
        apply hwp
        let _ := ArtinGaloisProofs.F8B_loc.alg h12
        have hu := ArtinGaloisProofs.F8B_loc.under_of_liesOver h12 he.1
        rw [← hu, Ideal.mem_comap, map_natCast] at hp'
        exact hp'
      obtain ⟨-, ψ, hψ, hne, a1, hsat1⟩ := hφ1.2.1 _ hv
      have hw1 : SatAt w φ2 (a1.map (· ^ e)) := htow w _ e a1 he ⟨ψ, hψ, hne, hsat1⟩
      have hw2 : SatAt (mvF g w) φ2 (a1.map (· ^ e)) := htow (mvF g w) _ e a1 (ovDeg_move hg hg1 he) ⟨ψ, hψ, hne, hsat1⟩
      obtain ⟨-, hv'⟩ := ArtinGaloisProofs.f7_71.act_val hE hg ⟨w, hw⟩ hw2
      rw [if_pos hgE] at hv'
      exact (hv' i hi hN).trans ((hE.2 ⟨w, hw⟩ i _ hi hN hw1).symm.trans (hE.2 ⟨w, hw⟩ i a hi hN ha))
  intro t t' hr
  rw [ArtinGaloisProofs.EtaleComponentOfUnibranch.eq_levelwiseGaloisAction_of_actRel hg hr]
  refine tendsto_nhds_unique ((hlim (ArtinGaloisProofs.EtaleComponentOfUnibranch.levelwiseGaloisAction hg t)).congr' ?_) (hlim t)
  filter_upwards [hfix] with n hn
  exact RingHom.congr_fun hn (t n)

end ArtinGaloisProofs.DescentGaloisAction
