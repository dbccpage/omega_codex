import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.CoverTopology
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G4
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {M : Mp n v ψ} {𝔣 : Fam n v} {l l' : 𝔣.Ch} {lam : Fin n → ℤ}
variable (M 𝔣) in
def Sec (l : 𝔣.Ch) (z : 𝔣.Z) (O : Set M.G) : Set (M.G → 𝔣.Y) := {f | IsGenuineInducedSection M 𝔣 l z f ∧ ∀ g, f g ≠ 0 → g ∈ O}
variable (M 𝔣) in
def NN (l l' : 𝔣.Ch) (z : 𝔣.Z) : Submodule ℂ (M.G → 𝔣.Y) :=
  Submodule.span ℂ {x | ∃ y ∈ LiftedRadical M (𝔣.up l'), ∃ h, IsGenuineInducedSection M 𝔣 l z h ∧ x = rt y h - h}
variable (M 𝔣) in
abbrev tM (l : 𝔣.Ch) : M.G := M.mt (tμ n v (𝔣.up l))
theorem liftedTorusElement_commute_levi (hl : 𝔣.Reg l) (l') {m} (h : M.pr m ∈ leviSp v (𝔣.up l)) : tM M 𝔣 l' * m = m * tM M 𝔣 l' :=
  comm_lift (M.proj_auxMap_eq _) (lev_eq hl h) (by rw [M.proj_auxMap_eq]; exact tt_comm (lev_lev hl l' h))
theorem tM_mem_PP (l) : tM M 𝔣 l ∈ PP M lam := by rw [Subgroup.mem_comap, M.proj_auxMap_eq]; exact tt_par _
theorem rightTranslation_pow_apply {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X] (t : H) (j : ℕ) (f : H → X) :
    (rtL t ^ j : Module.End ℂ (H → X)) f = rt (t ^ j) f := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ', rightTranslate_mul₂]; rfl
theorem blockCharacter_neg (hl : 𝔣.Reg l) {g} (hg : g ∈ parabolicSp v (𝔣.up l)) (z) : ch 𝔣 (-z) g = (ch 𝔣 z g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← blockCharacter_add hl hg, neg_add_cancel, blockCharacter_zero])
theorem levi_u {μ : Fin n → ℤ} {u : LL 𝔣} (h : ∀ i, u i ∈ unipotentRadicalGL (fun a => μ a.1) (Fv F v)) :
    mS (𝔣.β.levi u) ∈ localUnipotentRadicalSp v μ := by
  have key : ∀ u : LL 𝔣, (∀ i, u i ∈ unipotentRadicalGL (fun a => μ a.1) (Fv F v)) → Rad μ (𝔣.β.levi u).val := fun u h a b e => by
    by_cases c : 𝔣.β.blk a = 𝔣.β.blk b
    · refine ((𝔣.β.hasLeviComponent_levi u).2 _ ⟨a, c⟩ ⟨b, rfl⟩).trans ?_
      rw [mem_unipotentRadicalGL.1 (h _) _ _ e]; simp [one_apply]
    · rw [levi_off _ _ _ c, one_apply_ne fun d => c (by rw [d])]
  refine mem_uSp.2 ?_
  rintro (a | a) (b | b) e
  · simpa [siegelLevi_val, one_apply] using key u h a b e
  · simp [siegelLevi_val]
  · simp [siegelLevi_val]
  · have := key u⁻¹ (fun i => inv_mem (h i)) b a (by simpa [wtL] using e)
    rw [map_inv] at this
    simpa [siegelLevi_val, one_apply, eq_comm] using this
variable [TopologicalSpace M.G] [IsTopologicalGroup M.G] [T2Space M.G]
theorem Tp.compactInduction_eq_sections (T : Tp M) (hl : 𝔣.Reg l) (z) (O : Set M.G) :
    compactInductionSubmodule₂ (PP M (𝔣.up l)) (CoverInducingRepresentation M hl z) O = Sec M 𝔣 l z O := by
  ext f
  simp only [SymplecticTransfer.compactInductionSubmodule₂, Sec, Set.mem_ofPred_eq, gluedSection_iff hl, T.smooth, Subtype.forall]
  refine ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.2⟩, fun h => ⟨h.1.1, h.1.2, ⟨_, T.cpt isCompact_integralSp, fun g _ => ?_⟩, h.2⟩⟩
  obtain ⟨p, hp, k, hk, rfl⟩ := iwasawa_decomposition_cover (𝔣.up l) g
  exact Set.mul_mem_mul hp hk
theorem Tp.geo [SecondCountableTopology M.G] (T : Tp M) (hG : InGeo) (hc : CasselmanCriterionGL v) (hm : StMod n v)
    (hl : 𝔣.Reg l) (hl' : 𝔣.Reg l') {w : M.G} {π ε} (hw : IsSignedPermutationOf (M.pr w) π ε) {O : Set M.G} (hO : IsOpen O)
    (inv : ∀ p ∈ PP M (𝔣.up l), ∀ q ∈ PP M (𝔣.up l'), ∀ g ∈ O, p * g * q ∈ O) (wO : w ∉ O)
    (hO' : IsOpen (O ∪ (PP M (𝔣.up l) : Set M.G) * {w} * (PP M (𝔣.up l') : Set M.G))) :
    ∃ (p : Polynomial ℂ) (c : ℂ), p.Monic ∧ c ≠ 0 ∧ ∀ z,
      ∀ f ∈ Sec M 𝔣 l z (O ∪ (PP M (𝔣.up l) : Set M.G) * {w} * (PP M (𝔣.up l') : Set M.G)),
      Polynomial.aeval ((c * ch 𝔣 (-z) (tt v (pw π (𝔣.up l')))) • rtL (tM M 𝔣 l') :
        Module.End ℂ (M.G → 𝔣.Y)) p f ∈ Submodule.span ℂ (Sec M 𝔣 l z O) ⊔ NN M 𝔣 l l' z := by
  have := T.lc
  let _ : MeasurableSpace M.G := borel _
  have : BorelSpace M.G := ⟨rfl⟩
  set t := tM M 𝔣 l'
  set μ := pw π (𝔣.up l')
  have e1 : M.pr (w * t * w⁻¹) = tt v μ := by rw [map_mul, map_mul, map_inv, M.proj_auxMap_eq]; exact signedPerm_conj_torusElement hw _
  have ht : w * t * w⁻¹ ∈ PP M (𝔣.up l) := by rw [Subgroup.mem_comap, e1]; exact tt_par _
  have tV : ∀ x, x ∈ LiftedRadical M (𝔣.up l') ↔ t * x * t⁻¹ ∈ LiftedRadical M (𝔣.up l') := fun x =>
    ⟨conj_mem_VV_of_mem_PP (tM_mem_PP _), fun h => by simpa [mul_assoc, t] using conj_mem_VV_of_mem_PP (inv_mem (tM_mem_PP l')) h⟩
  have cw : Continuous fun x : M.G => w * x * w⁻¹ := by fun_prop
  obtain ⟨cV, cV0, hcV⟩ := exists_mod (T.isClosed_liftedRadical (𝔣.up l')) tV
  obtain ⟨cw', cw0, hcw⟩ := exists_mod (V := LiftedRadical M (𝔣.up l') ⊓ (PP M (𝔣.up l)).comap (MulAut.conj w).toMonoidHom)
    ((T.isClosed_liftedRadical _).inter ((T.isClosed_liftedParabolic _).preimage cw)) (t := t) fun x => and_congr (tV x) (by
      show w * x * w⁻¹ ∈ PP M _ ↔ w * (t * x * t⁻¹) * w⁻¹ ∈ PP M _
      rw [show w * (t * x * t⁻¹) * w⁻¹ = w * t * w⁻¹ * (w * x * w⁻¹) * (w * t * w⁻¹)⁻¹ by group,
        Subgroup.mul_mem_cancel_right _ (inv_mem ht), Subgroup.mul_mem_cancel_left _ ht])
  obtain ⟨p, pm, hp⟩ := exists_aeval_dl_tB_mem_span_radGL_sub 𝔣 hc hm μ
  have g0 : gam M (𝔣.up l) (w * t * w⁻¹) ≠ 0 := fun e => by simpa [e] using gam_norm M (gam_spec hl ht)
  have c0 : (((cV / cw' : ℝ≥0) : ℝ) : ℂ) ≠ 0 := by simp [cV0, cw0]
  have cn := fun z => (isCh_ch_of_reg hl z).ne (tt_par (v := v) μ)
  refine ⟨p, ((((cV / cw' : ℝ≥0) : ℝ) : ℂ) * gam M (𝔣.up l) (w * t * w⁻¹) * ch 𝔣 (𝔣.rhoL l) (tt v μ))⁻¹, pm,
    inv_ne_zero (mul_ne_zero (mul_ne_zero c0 g0) (cn _)), fun z f hf => ?_⟩
  set κ := gam M (𝔣.up l) (w * t * w⁻¹) * ch 𝔣 (z + 𝔣.rhoL l) (tt v μ) with hκ
  have κ0 : κ ≠ 0 := mul_ne_zero g0 (cn _)
  have key := hG M.G (fun s hs => let ⟨J, a, _, b⟩ := T.basis hs; ⟨J, a, b⟩) (PP M (𝔣.up l)) (PP M (𝔣.up l'))
    (LiftedRadical M (𝔣.up l')) w t O ht cV cw' (T.isClosed_liftedParabolic _) (T.isClosed_liftedParabolic _) (T.isClosed_liftedRadical _) liftedRadical_le_liftedParabolic
    (fun q a x b => conj_mem_VV_of_mem_PP a b) (T.exists_compact_subgroup_le_VV_superset _) ?cl (tM_mem_PP _) ?cen hO inv wO hO' hcV hcw 𝔣.Y (CoverInducingRepresentation M hl z)
    (T.E_smooth hl z) (p.natDegree + 1) (fun j => (p.coeff j * (κ ^ (j : ℕ))⁻¹) • 1) (fun j q => by simp) ?ann
    f (by rwa [T.compactInduction_eq_sections])
  case cl =>
    convert ((continuousOn_leviProjection (lam := 𝔣.up l')).preimage_isClosed_of_isClosed (parabolicSp_closed _)
      ((parabolicSp_closed (𝔣.up l)).preimage (f := fun g => M.pr w * g * (M.pr w)⁻¹) (by fun_prop))).preimage T.2 using 1
    ext x
    constructor
    · rintro ⟨q, ⟨a, b⟩, u, c, rfl⟩
      refine ⟨mul_mem a (liftedRadical_le_liftedParabolic c), mem_parabolicSp.2 fun i j e => ?_⟩
      have b' : M.pr w * M.pr q * (M.pr w)⁻¹ ∈ parabolicSp v (𝔣.up l) := by simpa using b
      have := mem_parabolicSp.1 b' i j e
      rw [hw.conj] at this
      rw [map_mul, leviProjection_mul a (liftedRadical_le_liftedParabolic c), pj_eq_one_of_mem_uSp c.1, mul_one, hw.conj, leviProjection_apply a]
      split_ifs <;> simp [this]
    · rintro ⟨a, b⟩
      obtain ⟨u, hu, e⟩ := mp_dec (x := x) a
      exact ⟨_, ⟨show M.pr _ ∈ parabolicSp v _ from proj_liftedLeviProjection a ▸ pj_mem_parabolicSp a, by simpa [proj_liftedLeviProjection a] using b⟩, u, hu, e.symm⟩
  case cen =>
    intro q hq
    obtain ⟨u, hu, e⟩ := mp_dec hq
    have : t * _ = _ * t := liftedTorusElement_commute_levi hl' l' (m := mp M _ q) (proj_liftedLeviProjection hq ▸ leviProjection_mem_leviSp hq)
    generalize mp M _ q = m at *
    have e2 : q⁻¹ * t⁻¹ * q * t = u⁻¹ * (t⁻¹ * u * t⁻¹⁻¹) := by
      calc _ = u⁻¹ * (t * m)⁻¹ * m * u * t := by rw [e]; group
        _ = _ := by rw [this]; group
    exact e2 ▸ mul_mem (inv_mem hu) (conj_mem_VV_of_mem_PP (inv_mem (tM_mem_PP _)) hu)
  case ann =>
    intro y
    have e3 : CoverInducingRepresentation M hl z ⟨_, ht⟩ = κ • dl 𝔣 (tB 𝔣 μ) := by
      show E M 𝔣 l z _ = _
      rw [E, e1, bl_tt_eq_tB]
    have := hp y
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range, LinearMap.sum_apply] at this
    convert Submodule.span_mono ?_ this using 2 with j
    · simp only [e3, smul_pow, smul_smul, LinearMap.smul_apply, map_smul, Module.End.one_apply]
      congr 1; field_simp
    · rintro _ ⟨u, hu, y', rfl⟩
      have a := levi_u hu
      have b := mS_mem_leviSp_of_blockDiagonal (levi_off u) l
      have c : can M (mS (𝔣.β.levi u)) ∈ PP M (𝔣.up l) := by
        rw [Subgroup.mem_comap, pr_can_eq_of_mem_uSp a]; exact leviSp_le _ b
      refine ⟨⟨_, c⟩, y', ⟨(signedPerm_conj_mem_unipotentRadical_iff hw).1 (by simpa [mul_assoc, pr_can_eq_of_mem_uSp a] using a),
        by simpa using can_conj M w⁻¹ (canonicalLift_mem_liftedRadical a).2⟩, ?_⟩
      have d : gam M (𝔣.up l) (can M (mS (𝔣.β.levi u))) = 1 := gam_eq (by
        rw [mp_lev (by rwa [pr_can_eq_of_mem_uSp a])]; exact gam_can M (canonicalLift_mem_liftedRadical a).2 (pr_can_eq_of_mem_uSp a))
      show _ = E M 𝔣 l z _ y' - y'
      rw [E, d, pr_can_eq_of_mem_uSp a, (isCh_ch_of_reg hl _).u (leviSp_le _ b) a, bl_mS_eq_of_inQ (𝔣.β.hasLeviComponent_levi u)]; simp
  rw [T.compactInduction_eq_sections, T.compactInduction_eq_sections] at key
  convert (show _ ≤ Submodule.span ℂ (Sec M 𝔣 l z O) ⊔ NN M 𝔣 l l' z from
    sup_le_sup_left (Submodule.span_mono ?_) _) key using 1
  · rw [Polynomial.aeval_eq_sum_range, Finset.sum_range, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => funext fun g => ?_
    simp only [LinearMap.smul_apply, smul_pow, rightTranslation_pow_apply, Pi.smul_apply, smul_smul, rt, Module.End.one_apply]
    congr 1
    rw [hκ, blockCharacter_add hl (tt_par _), blockCharacter_neg hl (tt_par _)]
    simp only [mul_pow, inv_pow, mul_inv]; ring
  · rintro _ ⟨y, a, h, b, rfl⟩; exact ⟨y, a, h, b.1, rfl⟩
end SymplecticTransfer.G4
