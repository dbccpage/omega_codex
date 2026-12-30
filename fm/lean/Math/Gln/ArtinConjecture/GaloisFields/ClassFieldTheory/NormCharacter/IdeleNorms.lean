import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.NormLift
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.HeckeCharacterRestriction
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.NoLocalPole

open NumberField IsDedekindDomain Filter Topology AutomorphicRepresentationsGL BaseChangeAndInduction.QuadraticCharacterInduction
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace ArtinGaloisProofs.CharacterNormComposite

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

theorem hom_ext' {f g : IdeleGroup₃ L →* IdeleGroup₃ K} (cf : Continuous f) (cg : Continuous g)
    (hr : ∀ a, f (principalIdele₂ L a) = g (principalIdele₂ L a)) (hf : ∀ y, f (1, y) = g (1, y)) : f = g := by
  refine MonoidHom.ext fun x => ?_
  have h1 : ∀ y, f (y, 1) = g (y, 1) := LocalCoefficients.BaseChangeRankOne.inf_ind (p := fun x => f x = g x) (isClosed_eq cf cg) fun a => by
    have e : ((principalIdele₂ L a).1, (1 : (FiniteAdeles₄ L)ˣ)) = principalIdele₂ L a * (1, (principalIdele₂ L a).2⁻¹) := Prod.ext (mul_one _).symm (mul_inv_cancel _).symm
    show f ((principalIdele₂ L a).1, 1) = g ((principalIdele₂ L a).1, 1)
    rw [e, map_mul, map_mul, hr, hf]
  rw [show x = (x.1, 1) * (1, x.2) from Prod.ext (mul_one _).symm (one_mul _).symm, map_mul, map_mul, h1, hf]

theorem apply_finiteIdele_eq_of_components_eq {f g : IdeleGroup₃ L →* IdeleGroup₃ K} (y : (FiniteAdeles₄ L)ˣ)
    (hf : ∀ τ, embeddingComponent (f (1, y)) τ = 1) (hg : ∀ τ, embeddingComponent (g (1, y)) τ = 1)
    (h : ∀ v, ev v (f (1, y)).2.val = ev v (g (1, y)).2.val) : f (1, y) = g (1, y) :=
  idele_ext_embeddingComponent (fun τ => (hf τ).trans (hg τ).symm) (Units.ext (ext_ev h))

theorem ideleTransport_principal (σ : K ≃+* L) (a : Kˣ) :
    cjI σ (principalIdele₂ K a) = principalIdele₂ L (Units.map σ.toRingHom.toMonoidHom a) :=
  ideleConj_principal σ a

theorem ideleTransport_trans {M : Type} [Field M] [NumberField M] (σ : K ≃+* L) (σ' : L ≃+* M) (x : IdeleGroup₃ K) :
    cjI σ' (cjI σ x) = cjI (σ.trans σ') x := by
  refine DFunLike.congr_fun (hom_ext' (f := (ideleConjHom σ').comp (ideleConjHom σ)) (g := ideleConjHom (σ.trans σ'))
    ((continuous_ideleConj σ').comp (continuous_ideleConj σ)) (continuous_ideleConj _) (fun a => ?_) fun y => ?_) x
  · show cjI σ' (cjI σ (principalIdele₂ K a)) = cjI (σ.trans σ') (principalIdele₂ K a)
    rw [ideleTransport_principal, ideleTransport_principal, ideleTransport_principal]
    rfl
  · refine apply_finiteIdele_eq_of_components_eq y (fun τ => ?_) (fun τ => ?_) fun v => ?_
    · show embeddingComponent (cjI σ' (cjI σ (1, y))) τ = 1
      rw [LocalCoefficients.BaseChangeRankOne.ecp_cjI_eq_ecp_comp, LocalCoefficients.BaseChangeRankOne.ecp_cjI_eq_ecp_comp, embeddingComponent_eq_one_of_fst_eq_one rfl]
    · show embeddingComponent (cjI (σ.trans σ') (1, y)) τ = 1
      rw [LocalCoefficients.BaseChangeRankOne.ecp_cjI_eq_ecp_comp, embeddingComponent_eq_one_of_fst_eq_one rfl]
    · exact congrFun (ring_ext (f := fun x => ev v (afH σ' (afH σ x))) (f' := fun x => ev v (afH (σ.trans σ') x))
        ((ev_cont v).comp (continuous_finiteAdeleTransport.comp continuous_finiteAdeleTransport)) ((ev_cont v).comp continuous_finiteAdeleTransport)
        fun a => by simp only [finiteAdeleTransport_algebraMap]; rfl) y.val

theorem ideleTransport_refl (x : IdeleGroup₃ K) : cjI (RingEquiv.refl K) x = x := by
  refine DFunLike.congr_fun (hom_ext' (f := ideleConjHom (RingEquiv.refl K)) (g := MonoidHom.id _)
    (continuous_ideleConj _) continuous_id (fun a => ?_) fun y => ?_) x
  · show cjI _ (principalIdele₂ K a) = principalIdele₂ K a
    rw [ideleTransport_principal]
    rfl
  · refine apply_finiteIdele_eq_of_components_eq y (fun τ => ?_) (fun τ => embeddingComponent_eq_one_of_fst_eq_one rfl τ) fun v => ?_
    · show embeddingComponent (cjI _ (1, y)) τ = 1
      rw [LocalCoefficients.BaseChangeRankOne.ecp_cjI_eq_ecp_comp, embeddingComponent_eq_one_of_fst_eq_one rfl]
    · exact congrFun (ring_ext (f := fun x => ev v (afH (RingEquiv.refl K) x)) (f' := fun x => ev v x)
        ((ev_cont v).comp continuous_finiteAdeleTransport) (ev_cont v) fun a => by simp only [finiteAdeleTransport_algebraMap]; rfl) y.val

section iso

variable {K' L' : Type} [Field K'] [NumberField K'] [Field L'] [NumberField L'] [Algebra K L] [Algebra K' L']

theorem ideleNorm_ideleTransport (e : L ≃+* L') (ek : K ≃+* K') (h : ∀ a, e (algebraMap K L a) = algebraMap K' L' (ek a))
    (x : IdeleGroup₃ L) : nmI K' (cjI e x) = cjI ek (nmI K x) := by
  refine DFunLike.congr_fun (hom_ext' (f := (nmI K').comp (ideleConjHom e)) (g := (ideleConjHom ek).comp (nmI K))
    (continuous_relativeIdeleNorm.comp (continuous_ideleConj e)) ((continuous_ideleConj ek).comp continuous_relativeIdeleNorm) (fun a => ?_) fun y => ?_) x
  · show nmI K' (cjI e (principalIdele₂ L a)) = cjI ek (nmI K (principalIdele₂ L a))
    rw [ideleTransport_principal, relativeIdeleNorm_principal, relativeIdeleNorm_principal, ideleTransport_principal]
    refine congrArg (principalIdele₂ K') (Units.ext ?_)
    show Algebra.norm K' (e (a : L)) = ek (Algebra.norm K (a : L))
    rw [Algebra.norm_eq_of_equiv_equiv ek e (RingHom.ext fun b => (h b).symm) (a : L), RingEquiv.apply_symm_apply]
  · refine apply_finiteIdele_eq_of_components_eq y (fun τ => ?_) (fun τ => ?_) fun v => ?_
    · show embeddingComponent (nmI K' (cjI e (1, y))) τ = 1
      simp [embeddingComponent_nmI, LocalCoefficients.BaseChangeRankOne.ecp_cjI_eq_ecp_comp, embeddingComponent_eq_one_of_fst_eq_one (x := ((1, y) : IdeleGroup₃ L)) rfl]
    · show embeddingComponent (cjI ek (nmI K (1, y))) τ = 1
      simp [embeddingComponent_nmI, LocalCoefficients.BaseChangeRankOne.ecp_cjI_eq_ecp_comp, embeddingComponent_eq_one_of_fst_eq_one (x := ((1, y) : IdeleGroup₃ L)) rfl]
    · show ev v (nmI K' (cjI e (1, y))).2.val = ev v (afH ek ((nmI K (1, y)).2.val))
      rw [relativeIdeleNorm_finite, relativeIdeleNorm_finite]
      refine congrFun (ring_ext (f := fun x => ev v (finiteAdeleNorm₂ K' (afH e x))) (f' := fun x => ev v (afH ek (finiteAdeleNorm₂ K x)))
        ((LocalCoefficients.BaseChangeRankOne.continuous_ev_finiteAdeleNorm v).comp continuous_finiteAdeleTransport) ((continuous_completionTransportEquiv (σ := ek) v).comp (LocalCoefficients.BaseChangeRankOne.continuous_ev_finiteAdeleNorm _)) fun a => ?_) y.val
      simp only [finiteAdeleTransport_algebraMap, finiteAdeleNorm_algebraMap]
      rw [Algebra.norm_eq_of_equiv_equiv ek e (RingHom.ext fun b => (h b).symm) a, RingEquiv.apply_symm_apply]

end iso

section base

variable {F₀ F : Type} [Field F₀] [NumberField F₀] [Field F] [NumberField F]
variable [Algebra F₀ F] [Algebra F₀ K] [Algebra F L] [Algebra K L]

theorem ideleNorm_baseChange (hn : ∀ a : F, Algebra.norm K (algebraMap F L a) = algebraMap F₀ K (Algebra.norm F₀ a))
    (y : IdeleGroup₃ F) : nmI K (iI F L y) = iI F₀ K (nmI F₀ y) := by
  refine DFunLike.congr_fun (hom_ext' (f := (nmI K).comp (iI F L)) (g := (iI F₀ K).comp (nmI F₀))
    (continuous_relativeIdeleNorm.comp continuous_iI) (continuous_iI.comp continuous_relativeIdeleNorm) (fun a => ?_) fun z => ?_) y
  · show nmI K (iI F L (principalIdele₂ F a)) = iI F₀ K (nmI F₀ (principalIdele₂ F a))
    rw [iI_ratI_eq_ratI_map, relativeIdeleNorm_principal, relativeIdeleNorm_principal, iI_ratI_eq_ratI_map]
    exact congrArg (principalIdele₂ K) (Units.ext (hn a))
  · refine apply_finiteIdele_eq_of_components_eq z (fun τ => ?_) (fun τ => ?_) fun v => ?_
    · show embeddingComponent (nmI K (iI F L (1, z))) τ = 1
      simp [embeddingComponent_nmI, ecp_iI_eq_ecp_comp, embeddingComponent_eq_one_of_fst_eq_one (x := ((1, z) : IdeleGroup₃ F)) rfl]
    · show embeddingComponent (iI F₀ K (nmI F₀ (1, z))) τ = 1
      simp [embeddingComponent_nmI, ecp_iI_eq_ecp_comp, embeddingComponent_eq_one_of_fst_eq_one (x := ((1, z) : IdeleGroup₃ F)) rfl]
    · show ev v (nmI K (iI F L (1, z))).2.val = ev v (iI F₀ K (nmI F₀ (1, z))).2.val
      rw [relativeIdeleNorm_finite, iI_snd_eq_map_incF, iI_snd_eq_map_incF, relativeIdeleNorm_finite]
      refine congrFun (ring_ext (f := fun x => ev v (finiteAdeleNorm₂ K (finiteAdeleInclusion F L x))) (f' := fun x => ev v (finiteAdeleInclusion F₀ K (finiteAdeleNorm₂ F₀ x)))
        ?_ ((continuous_iL₃ v).comp (LocalCoefficients.BaseChangeRankOne.continuous_ev_finiteAdeleNorm _)) fun a => ?_) z.val
      · exact continuous_finsetProd _ fun w hw => (continuous_localNorm hw).comp ((continuous_iL₃ w).comp (ev_cont _))
      simp only [finiteAdeleInclusion_algebraMap, finiteAdeleNorm_algebraMap, hn]

end base

section abs

variable [Algebra K L]

theorem degree_eq_finrank_mul_degree : dK L = Module.finrank K L * dK K := by
  have a : ∀ (F : Type) [Field F] [NumberField F], dK F = Module.finrank ℚ F := fun F _ _ => by
    rw [← InfinitePlace.card_add_two_mul_card_eq_rank]
    unfold dK InfinitePlace.nrRealPlaces InfinitePlace.nrComplexPlaces
    congr!
  rw [a, a, ← Module.finrank_mul_finrank ℚ K L, mul_comm]

theorem ideleNorm_realIdele (t : ℝ) : nmI K (aI t : IdeleGroup₃ L) = aI (Module.finrank K L * t) := by
  refine idele_ext_embeddingComponent (fun τ => Units.ext ?_) (by rw [relativeIdeleNorm_finite]; show Units.map (finiteAdeleNorm₂ K) 1 = 1; exact map_one _)
  rw [embeddingComponent_nmI, CyclicBaseChange.TemperedSphericalNoPole.ecp_aI_eq_exp]
  simp only [CyclicBaseChange.TemperedSphericalNoPole.ecp_aI_eq_exp]
  rw [← Finset.prod_filter, Finset.prod_const, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0]
  push_cast
  rw [Complex.exp_nat_mul]
  congr 1
  let _ := τ.toAlgebra
  rw [← AlgHom.card K L ℂ, ← Finset.card_univ]
  symm
  exact Finset.card_bij (fun σ _ => σ.toRingHom)
    (fun σ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, σ.comp_algebraMap⟩)
    (fun _ _ _ _ e => AlgHom.coe_ringHom_injective e)
    fun σ h => ⟨⟨σ, fun r => DFunLike.congr_fun (Finset.mem_filter.1 h).2 r⟩, Finset.mem_univ _, rfl⟩

variable (K L) in
def qn : IdeleGroup₃ L →* ℝ where
  toFun x := abI (nmI K x) / abI x
  map_one' := by rw [map_one, ideleNorm_one₂, ideleNorm_one₂, div_one]
  map_mul' x y := by simp only [map_mul, ideleNorm_mul₃, mul_div_mul_comm]

theorem ideleAbs_ideleNorm (x : IdeleGroup₃ L) : abI (nmI K x) = abI x := by
  have qc : Continuous (qn K L) := (continuous_ideleNorm₃.comp continuous_relativeIdeleNorm).div continuous_ideleNorm₃ fun x => (ideleNorm_pos₂ _).ne'
  have qr : ∀ a, qn K L (principalIdele₂ L a) = 1 := fun a => by
    show abI (nmI K (principalIdele₂ L a)) / abI (principalIdele₂ L a) = 1
    rw [relativeIdeleNorm_principal, ideleNorm_principal_eq_one, ideleNorm_principal_eq_one, div_one]
  have qa : ∀ t : ℝ, qn K L (aI t) = 1 := fun t => by
    show abI (nmI K (aI t)) / abI (aI t : IdeleGroup₃ L) = 1
    rw [ideleNorm_realIdele, ideleNorm_archimedeanScalar, ideleNorm_archimedeanScalar, degree_eq_finrank_mul_degree (K := K) (L := L), div_eq_one_iff_eq (Real.exp_pos _).ne']
    congr 1; push_cast; ring
  obtain ⟨C, hC, -, h⟩ := idele1_cpt (K := L)
  obtain ⟨B, hB⟩ := hC.bddAbove_image qc.continuousOn
  have d : (dK L : ℝ) ≠ 0 := by exact_mod_cast (dK_pos (K := L)).ne'
  have bd : ∀ x, qn K L x ≤ B := fun x => by
    have e : abI (aI (-(Real.log (abI x) / dK L)) * x : IdeleGroup₃ L) = 1 := by
      rw [ideleNorm_mul₃, ideleNorm_archimedeanScalar, mul_neg, mul_div_cancel₀ _ d, Real.exp_neg, Real.exp_log (ideleNorm_pos₂ _),
        inv_mul_cancel₀ (ideleNorm_pos₂ _).ne']
    obtain ⟨q, hq⟩ := h _ e
    have := hB ⟨_, hq, rfl⟩
    rwa [map_mul, map_mul, qr, qa, one_mul, one_mul] at this
  have key : ∀ y, qn K L y ≤ 1 := fun y => by
    by_contra c
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt B (not_le.1 c)
    exact absurd (bd (y ^ j)) (by rw [map_pow]; exact not_le.2 hj)
  have p : qn K L x * qn K L x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have p0 : 0 ≤ qn K L x := (div_pos (ideleNorm_pos₂ _) (ideleNorm_pos₂ _)).le
  have : qn K L x = 1 := le_antisymm (key x) (by nlinarith [key x⁻¹])
  exact (div_eq_one_iff_eq (ideleNorm_pos₂ _).ne').1 this

end abs

end ArtinGaloisProofs.CharacterNormComposite
