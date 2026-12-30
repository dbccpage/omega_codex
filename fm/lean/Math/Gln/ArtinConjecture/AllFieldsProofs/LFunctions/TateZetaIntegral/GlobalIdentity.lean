import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaIntegral.LocalFactors
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.Assembly
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.FiniteOrderTateZeta
open ArtinAllFieldsProofs.Z ArtinSoluble.Z.K

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {E : Type} [Field E] [NumberField E]
  {ιE : E →+* ℂ} [Algebra E K]

theorem P_nonempty : (ArtinAllFieldsProofs.Z.P ι E ιE K).Nonempty := by
  letI := ιE.toAlgebra
  let f : K →ₐ[E] ℂ := IsAlgClosed.lift
  obtain ⟨w, hw, -⟩ := Ad.existsUnique_induces ι (f : K →+* ℂ)
  exact ⟨w, _, Finset.mem_filter.2 ⟨Finset.mem_univ _, RingHom.ext f.commutes⟩, hw⟩

theorem P_p {w : ArtinAllFieldsProofs.Z.FinitePlaceType K} (h : w ∈ ArtinAllFieldsProofs.Z.P ι E ιE K) : (p : 𝓞 K) ∈ w.asIdeal :=
  let ⟨σ, _, hσ⟩ := h
  (exists_induces ι w).1 ⟨σ, hσ⟩

theorem global (hU : ArtinAllFieldsProofs.Z.X.HeadUnfold) (hFE : ArtinAllFieldsProofs.Z.X.HeadTateFE) (hTP : ArtinAllFieldsProofs.Z.X.HeadTateP) (hI : ArtinAllFieldsProofs.Z.X.HeadFourierInv)
    {S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)} (lev : ArtinAllFieldsProofs.Z.IsLevel ι E ιE K S)
    (Uw : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, Subgroup (GL (Fin 1) (w.adicCompletion K))) (U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1))
    (hUo : ArtinAllFieldsProofs.Z.X.IsOpenIn U) (hm : ∀ x, x ∈ U ↔ ∀ w, ArtinGalois.Z.cpt w x ∈ Uw w) (hout : ∀ w, w ∉ S → Uw w = RamanujanSelberg.KO w 1)
    (A : Finset (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)) (hA : ∀ a ∈ A, ∀ w ∈ S, loc w (dt a) = 1)
    (hbij : Set.BijOn (fun a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 => (QuotientGroup.mk a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 ⧸ ((ArtinGalois.Z.iK K 1).range ⊔ U))) A Set.univ)
    (Γ : Subgroup Kˣ) (hΓ : Γ = U.comap ((ArtinGalois.Z.iK K 1).comp ArtinAllFieldsProofs.Z.X.gl1))
    (χ : ArtinAllFieldsProofs.Z.Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ) (hc : ArtinAllFieldsProofs.Z.Cont χ) (hk : ArtinAllFieldsProofs.Z.IsCrit ι E ιE χ k) :
    ∀ᶠ s in ArtinAllFieldsProofs.Z.far, ∑ a ∈ A, (ArtinAllFieldsProofs.Z.X.absA a : ℂ) ^ (-s) *
      ∑' c : Kˣ ⧸ Γ, ArtinSoluble.X.Katz.ft (ArtinAllFieldsProofs.Z.P ι E ιE K) (ArtinAllFieldsProofs.Z.X.hA ι S (ArtinAllFieldsProofs.Z.P ι E ιE K) U a χ k) (ArtinGalois.Z.iK K 1 (ArtinAllFieldsProofs.Z.X.gl1 c.out)).val *
        (∏ σ, σ (c.out : K) ^ (-k σ)) * (((|Algebra.norm ℚ (c.out : K)| : ℚ) : ℂ) ^ (-s)) =
      ArtinAllFieldsProofs.Z.bracket ι E ιE S χ k s := by
  obtain ⟨hmaps, hinj, hsurj⟩ := hbij
  have hb : Set.BijOn (fun y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ => (QuotientGroup.mk y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ ⧸ ((ArtinAllFieldsProofs.Z.X.principalIdele K).range ⊔ IdelesWithComponentsIn (LocalDeterminantGroup Uw))))
      ((A.image dt : Finset (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) : Set (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) Set.univ := by
    refine ⟨Set.mapsTo_univ _ _, fun x hx y hy e => ?_, fun q _ => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine congrArg dt (hinj ha hb (QuotientGroup.eq.2 ((mem_sup hm _).2 ?_)))
      rw [map_mul, map_inv]; exact QuotientGroup.eq.1 e
    · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨a, ha, e⟩ := hsurj (Set.mem_univ (QuotientGroup.mk (scal y)))
      refine ⟨dt a, Finset.mem_coe.2 (Finset.mem_image_of_mem _ ha), QuotientGroup.eq.2 ?_⟩
      have := (mem_sup hm _).1 (QuotientGroup.eq.1 e)
      rwa [map_mul, map_inv, dt_scal_eq_self] at this
  have D : Dat ι χ k (LocalDeterminantGroup Uw) := by
    refine ⟨hk.1, hc, lev.finite, fun σ w h => ?_, isOpen_localDeterminantGroup hUo hm, valuation_eq_one_of_mem_Vl hUo hm, mem_Vl_of_valuation_eq_one hout, fun y => ?_⟩
    · by_cases hs : σ ∈ ArtinAllFieldsProofs.Z.Φ E ιE K
      · exact lev.P_sub ⟨σ, hs, h⟩
      · exact lev.ConjugatePlaces_subset ⟨σ, hs, h⟩
    · have : Finite ((ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ ⧸ ((ArtinAllFieldsProofs.Z.X.principalIdele K).range ⊔ IdelesWithComponentsIn (LocalDeterminantGroup Uw))) :=
        Finite.of_surjective (fun x : ((A.image dt : Finset (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) : Set (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) => QuotientGroup.mk x.1) fun q => by
          obtain ⟨x, hx, e⟩ := hb.surjOn (Set.mem_univ q)
          exact ⟨⟨x, hx⟩, e⟩
      obtain ⟨_, ⟨l, rfl⟩, u, hu, e⟩ :=
        Subgroup.mem_sup.1 (Subgroup.pow_index_mem ((ArtinAllFieldsProofs.Z.X.principalIdele K).range ⊔ IdelesWithComponentsIn (LocalDeterminantGroup Uw)) y)
      exact ⟨_, Nat.card_pos, l, u, hu, e.symm⟩
  obtain ⟨f, hf, hfe⟩ := hU K (IdelesWithComponentsIn (LocalDeterminantGroup Uw)) _ hb
  rw [gamma_comap hm] at hΓ
  subst hΓ
  set P := ArtinAllFieldsProofs.Z.P ι E ιE K
  have hPS : P ⊆ S := lev.P_sub
  have hp : ∀ w ∈ P, (p : 𝓞 K) ∈ w.asIdeal := fun w => P_p
  obtain ⟨r, hr⟩ := D.norm_C
  have hr' : ∀ w (x : (w.adicCompletion K)ˣ), ‖(D.cW w x : ℂ)‖ = la w x ^ r := fun w x => by rw [D.localComponent_coe_eq, hr, finiteIdeleNorm_localIdele₂]
  have hloc : ∀ᶠ s in ArtinAllFieldsProofs.Z.far, ∀ w ∈ P, HasSum (fun q : (w.adicCompletion K)ˣ ⧸ LocalDeterminantGroup Uw w =>
      phi (LocalDeterminantGroup Uw w) (D.cW w) q.out * ArtinAllFieldsProofs.Z.X.quasiCharacterFun (D.cW w) q.out * localAbsCpow w s q.out)
      (ArtinAllFieldsProofs.Z.gamma w (ArtinAllFieldsProofs.Z.X.quasiCharacterFun (D.cW w)) s)⁻¹ :=
    (eventually_all_finite (D.fin.subset hPS)).2 fun w hw =>
      local_P hI hTP hFE (D.isOpen w) (D.unit w) (D.isLocallyConstant_localComponent (hp w hw)) (hr' w)
  have hre : ∀ᶠ s in ArtinAllFieldsProofs.Z.far, 1 - r < s.re := tendsto_comap.eventually (eventually_gt_atTop (1 - r))
  filter_upwards [hloc, hre] with s hP hs
  choose ϖ hϖ using exists_unif (K := K)
  let t : ArtinAllFieldsProofs.Z.FinitePlaceType K → ℂ := fun w => (D.cW w (ϖ w) : ℂ) * (nrm K w : ℂ) ^ (-s)
  have hτ : 1 < r + s.re := by linarith
  have ht : ∀ w, w ∉ S → ‖t w‖ = ((nrm K w : ℝ) ^ (r + s.re))⁻¹ := fun w _ => by
    have hla : la w (ϖ w) = (nrm K w : ℝ)⁻¹ := by
      show (nrm K w : ℝ) ^ lv w (ϖ w) = _
      rw [hϖ, zpow_neg_one]
    show ‖_ * _‖ = _
    rw [norm_mul, hr', hla, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (nrm_pos w), Complex.neg_re,
      Real.rpow_neg (nrm_pos w).le, Real.inv_rpow (nrm_pos w).le, Real.rpow_add (nrm_pos w), mul_inv]
  have ht1 : ∀ w, w ∉ S → ‖t w‖ < 1 := fun w hw => by
    rw [ht w hw]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast one_lt_nrm w) (by linarith))
  let val : ArtinAllFieldsProofs.Z.FinitePlaceType K → ℂ := fun w =>
    if w ∈ S then (if w ∈ P then (ArtinAllFieldsProofs.Z.gamma w (ArtinAllFieldsProofs.Z.X.quasiCharacterFun (D.cW w)) s)⁻¹ else 1) else (1 - t w)⁻¹
  let nv : ArtinAllFieldsProofs.Z.FinitePlaceType K → ℝ := fun w =>
    if w ∈ S then ∑' q : (w.adicCompletion K)ˣ ⧸ LocalDeterminantGroup Uw w, ‖tateLocalFactor D P s w q.out‖ else (1 - ‖t w‖)⁻¹
  have hoff : ∀ w, w ∉ S → HasSum (fun q : (w.adicCompletion K)ˣ ⧸ LocalDeterminantGroup Uw w => tateLocalFactor D P s w q.out) (1 - t w)⁻¹ ∧
      HasSum (fun q : (w.adicCompletion K)ˣ ⧸ LocalDeterminantGroup Uw w => ‖tateLocalFactor D P s w q.out‖) (1 - ‖t w‖)⁻¹ := fun w hw =>
    local_out (fun u => ⟨D.unit w u, D.out w hw u⟩) (fun u hu => D.localComponent_eq_one_of_notMem hw (D.unit w u hu)) (hϖ w) (ht1 w hw)
      fun x => by rw [tateLocalFactor, if_neg hw]
  have hval : ∀ w, HasSum (fun q : (w.adicCompletion K)ˣ ⧸ LocalDeterminantGroup Uw w => tateLocalFactor D P s w q.out) (val w) := fun w => by
    by_cases hw : w ∈ S
    · simp only [val, if_pos hw, tateLocalFactor]
      by_cases hwP : w ∈ P
      · simp only [if_pos hwP]; exact hP w hwP
      · simp only [if_neg hwP]
        have hout1 : ∀ q : (w.adicCompletion K)ˣ ⧸ LocalDeterminantGroup Uw w, q.out ∈ LocalDeterminantGroup Uw w ↔ q = QuotientGroup.mk 1 := fun q => by
          conv_rhs => rw [← QuotientGroup.out_eq' q]
          rw [QuotientGroup.eq, mul_one, inv_mem_iff]
        simp only [hout1]
        exact hasSum_ite_eq _ _
    · simp only [val, if_neg hw]; exact (hoff w hw).1
  have hnv : ∀ w, HasSum (fun q : (w.adicCompletion K)ˣ ⧸ LocalDeterminantGroup Uw w => ‖tateLocalFactor D P s w q.out‖) (nv w) := fun w => by
    by_cases hw : w ∈ S
    · simp only [nv, if_pos hw]; exact (hval w).summable.norm.hasSum
    · simp only [nv, if_neg hw]; exact (hoff w hw).2
  obtain ⟨hs1, hs2⟩ := prod_split D.fin hτ t ht
  obtain ⟨L, hL, hprod⟩ := euler_global D.isOpen D.fin D.out (tateLocalFactor D P s) (fun w x u hu => tateLocalFactor_mul_of_mem D hp s w x u hu)
    (fun w hw => tateLocalFactor_eq_one_of_not_mem D s hw (by simp)) val nv hval hnv (hs1 nv fun w hw => if_neg hw)
  have hbr : L = ArtinAllFieldsProofs.Z.bracket ι E ιE S χ k s := by
    rw [hprod.unique (hs2 val fun w hw => if_neg hw)]
    unfold ArtinAllFieldsProofs.Z.bracket ArtinAllFieldsProofs.Z.PartialLFunction₂
    rw [mul_comm]
    congr 1
    · exact tprod_congr fun w => by rw [D.frob_eq w.2 (hϖ w.1)]
    · rw [finprod_mem_eq_finite_toFinset_prod _ (D.fin.subset hPS), ← Finset.prod_subset (s₁ := (D.fin.subset hPS).toFinset)
        (fun w hw => D.fin.mem_toFinset.2 (hPS ((D.fin.subset hPS).mem_toFinset.1 hw))) fun w hw hw' => ?_]
      · refine Finset.prod_congr rfl fun w hw => ?_
        have hwP := (D.fin.subset hPS).mem_toFinset.1 hw
        simp only [val, if_pos (hPS hwP), if_pos hwP]
        refine congrArg _ (gamma_congr w (fun x hx => ?_) s)
        rw [← Units.val_mk0 hx, D.smoothPartAt_eq_localCharacter, cfun_units_val]
      · simp only [val, if_pos (D.fin.mem_toFinset.1 hw), if_neg (mt (D.fin.subset hPS).mem_toFinset.2 hw')]
  have hcl : ∀ g : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ, (∏ᶠ w, tateLocalFactor D P s w (loc w (QuotientGroup.mk g : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ ⧸ IdelesWithComponentsIn (LocalDeterminantGroup Uw)).out)) =
      ∏ᶠ w, tateLocalFactor D P s w (loc w g) := fun g => by
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (IdelesWithComponentsIn (LocalDeterminantGroup Uw)) g
    refine finprod_congr fun w => ?_
    rw [e, map_mul, tateLocalFactor_mul_of_mem D hp s w _ _ (mem_idelesWithComponentsIn.1 u.2 w)]
  have hsig := (Equiv.ofBijective f hf).hasSum_iff.2 hL
  rw [← hbr, ← hsig.tsum_eq, hsig.summable.tsum_sigma, tsum_fintype]
  rw [← Finset.sum_bij' (s := A) (t := Finset.univ) (fun a ha => ⟨dt a, Finset.mem_coe.2 (Finset.mem_image_of_mem _ ha)⟩)
    (fun x _ => scal x.1) (fun _ _ => Finset.mem_univ _) (fun x _ => ?_) (fun a _ => scalar_ideleDet a)
    (fun x _ => Subtype.ext (dt_scal_eq_self x.1)) (fun a ha => ?_)]
  · obtain ⟨a, ha, e⟩ := Finset.mem_image.1 (Finset.mem_coe.1 x.2)
    rw [← e, scalar_ideleDet]; exact ha
  · rw [← tsum_mul_left]
    refine tsum_congr fun c => ?_
    rw [term_eq hI D hm hPS P_nonempty hp a (hA a ha) c.out s]
    simp only [Function.comp_apply, Equiv.ofBijective_apply]
    conv_rhs => rw [← QuotientGroup.out_eq' c, hfe, hcl]

end ArtinAllFieldsLemmas.FiniteOrderTateZeta
