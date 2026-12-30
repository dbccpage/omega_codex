import Gln.Functoriality.SmallRank.PadicGroups.GenericIrreducibility.TensorProductSchurLemma
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.CoverTopology
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GenericIrreducibility
open AdelicSymplecticBasics G1 G4
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {M : Mp n v ψ} {𝔣 : Fam n v} {l : 𝔣.Ch} {lam : Fin n → ℤ}
theorem gluedSection_span (hl : 𝔣.Reg l) {z f} : f ∈ GSp M 𝔣 l z ↔ IsGenuineInducedSection M 𝔣 l z f := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  rw [gluedSection_iff hl]
  induction h using Submodule.span_induction with
  | mem f h => exact (gluedSection_iff hl).1 h
  | zero => simp
  | add f g _ _ a b =>
    refine ⟨LA.open_of_nhds M _ ?_, fun p hp x => by simp [a.2 p hp, b.2 p hp]⟩
    filter_upwards [LA.ev_f M a.1, LA.ev_f M b.1] with k c d x
    simp [c, d]
  | smul c f _ a =>
    refine ⟨LA.open_of_nhds M _ ?_, fun p hp x => by simp [a.2 p hp]⟩
    filter_upwards [LA.ev_f M a.1] with k c x
    simp [c]
theorem rinv (hl : 𝔣.Reg l) (z) : IsRightInvariantSpace (GSp M 𝔣 l z) := fun x _ hf =>
  (gluedSection_span hl).2 (gSec_rt_of_gSec hl ((gluedSection_span hl).1 hf) x)
theorem reg_neg (hl : 𝔣.Reg l) : 𝔣.Reg (-l) := fun i j =>
  ⟨fun h => (hl i j).1 (by simp only [Pi.neg_apply] at h; omega), fun h e => (hl i j).2 h (neg_injective e)⟩
theorem rho_neg : 𝔣.rhoL (-l) = -𝔣.rhoL l := funext fun i => by
  simp only [Fam.rhoL, Fam.up, Pi.neg_apply, ← neg_div, ← Int.cast_neg, ← neg_add, neg_sub_neg, Int.sign_neg]
  congr 2
  rw [neg_add, ← Finset.sum_neg_distrib, neg_mul]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [← neg_sub (l i), Int.sign_neg]; ring
theorem mod_eq {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {V K : Subgroup G} (hV : IsClosed (V : Set G)) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
    {τ m p : G} (hk : τ * (m⁻¹ * p) * τ⁻¹ ∈ K) {c c' : ℝ≥0} (h : IsMod V p c) (h' : IsMod V m c') : c = c' := by
  let s := K.comap (MulAut.conj τ).toMonoidHom
  have so : IsOpen (s : Set G) := ho.preimage (f := fun g => τ * g * τ⁻¹) (by fun_prop)
  have sc : IsCompact (s : Set G) := by
    convert hc.image (f := fun g => τ⁻¹ * g * τ) (by fun_prop) using 1
    ext g
    exact ⟨fun h => ⟨_, h, by simp [mul_assoc]⟩, by rintro ⟨x, hx, rfl⟩; simpa [s, mul_assoc] using hx⟩
  have us : m⁻¹ * p ∈ s := hk
  obtain ⟨μ, _, a⟩ := h
  obtain ⟨μ', _, a'⟩ := h'
  have : LocallyCompactSpace V := hV.isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨d, d0, rfl⟩ := haar_eq_smul μ μ'
  replace a := a s so.measurableSet
  replace a' := a' s so.measurableSet
  have e : {x : V | p⁻¹ * x.1 * p ∈ (s : Set _)} = {x | m⁻¹ * x.1 * m ∈ (s : Set _)} := by
    ext x
    show _ ∈ s ↔ _ ∈ s
    rw [show p⁻¹ * x.1 * p = (m⁻¹ * p)⁻¹ * (m⁻¹ * x.1 * m) * (m⁻¹ * p) by group, s.mul_mem_cancel_right us,
      s.mul_mem_cancel_left (inv_mem us)]
  rw [e, Measure.smul_apply, Measure.smul_apply, a'] at a
  have n0 : μ' {x | x.1 ∈ (s : Set _)} ≠ 0 :=
    (so.preimage continuous_subtype_val).measure_ne_zero _ ⟨1, one_mem s⟩
  have n1 : μ' {x | x.1 ∈ (s : Set _)} ≠ ⊤ :=
    (hV.isClosedEmbedding_subtypeVal.isCompact_preimage sc).measure_ne_top
  simp only [ENNReal.smul_def, smul_eq_mul, ← mul_assoc] at a
  have := (ENNReal.mul_left_inj n0 n1).1 a
  rw [mul_comm, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_inj] at this
  exact (mul_right_cancel₀ d0 this).symm
theorem mod_P (hm : StMod n v) (hl : 𝔣.Reg l) {p} (hp : p ∈ parabolicSp v (𝔣.up l)) {c : ℝ≥0}
    (h : IsMod (localUnipotentRadicalSp v (𝔣.up l)) p c) : ((c : ℝ) : ℂ) = ch 𝔣 (𝔣.rhoL l + 𝔣.rhoL l) p := by
  have hu := pj_inv_mul_mem_uSp hp
  obtain ⟨α, hα, c', h1, h2⟩ := mod_S hm (reg_neg hl) hl (lev_lev hl (-l) (leviProjection_mem_leviSp hp))
  have h3 : IsMod (𝔣.S (-l) l) (pj (𝔣.up l) p) c' := ⟨_, μS_haar, fun s hs => by
    have := congrArg (fun μ => μ {x | x.1 ∈ s}) h1
    rw [Measure.map_apply (f := α) (s := {x | x.1 ∈ s}) α.continuous.measurable (measurable_subtype_coe hs)] at this
    refine .trans (congrArg _ ?_) this
    ext u; simp [hα]⟩
  rw [show 𝔣.S (-l) l = localUnipotentRadicalSp v (𝔣.up l) by
    rw [Fam.S, show -𝔣.up (-l) = 𝔣.up l from neg_neg _, inf_idem]] at h3
  have h4 : ch 𝔣 (𝔣.rhoL l + 𝔣.rhoL l) p = ch 𝔣 (𝔣.rhoL l + 𝔣.rhoL l) (pj (𝔣.up l) p) := by
    rw [ch_eq_prod_norm_det_bl_cpow hl hp, ch_eq_prod_norm_det_bl_cpow hl (pj_mem_parabolicSp hp), bl_pj_eq_of_mem_parabolicSp hl hp]
  rw [h4, ← sub_neg_eq_add, ← rho_neg, ← h2]
  refine congrArg (fun x : ℝ≥0 => ((x : ℝ) : ℂ)) ?_
  obtain ⟨k, hk⟩ := cpt_conj (isCompact_singleton (x := (pj (𝔣.up l) p)⁻¹ * p)) (by simpa using hu)
  exact mod_eq (uSp_closed _) isOpen_Kv isCompact_integralSp (hk _ rfl) h h3
theorem conj_blockCharacter (z) (g : Sp n (Fv F v)) : starRingEnd ℂ (ch 𝔣 z g) = ch 𝔣 (fun i => starRingEnd ℂ (z i)) g := by
  rw [ch, ch, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg (norm_nonneg _)]; exact Real.pi_ne_zero.symm),
    Complex.conj_ofReal]
theorem HY_E_E_eq_ch_mul_of_re_eq_zero (hl : 𝔣.Reg l) {z : 𝔣.Z} (hz : ∀ i, (z i).re = 0) {p} (hp : p ∈ PP M (𝔣.up l)) (a b) :
    TensorInnerProduct₂ 𝔣 (E M 𝔣 l z p a) (E M 𝔣 l z p b) = ch 𝔣 (𝔣.rhoL l + 𝔣.rhoL l) (M.pr p) * TensorInnerProduct₂ 𝔣 a b := by
  have h1 : starRingEnd ℂ (gam M (𝔣.up l) p) * gam M (𝔣.up l) p = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, gam_norm M (gam_spec hl hp)]; simp
  have h2 : 𝔣.rhoL l + 𝔣.rhoL l = (fun i => starRingEnd ℂ ((z + 𝔣.rhoL l) i)) + (z + 𝔣.rhoL l) := funext fun i => by
    have : starRingEnd ℂ (𝔣.rhoL l i) = 𝔣.rhoL l i := by rw [Fam.rhoL, map_div₀, map_intCast, map_ofNat]
    have e := Complex.add_conj (z i)
    simp only [Pi.add_apply, map_add, this]
    rw [hz] at e
    linear_combination (norm := (push_cast; ring1)) -e
  rw [h2, blockCharacter_add hl hp, ← conj_blockCharacter]
  simp only [E, LinearMap.smul_apply, map_smulₛₗ, HY_dl_dl, smul_eq_mul, map_mul, RingHom.id_apply]
  linear_combination (ch 𝔣 (z + 𝔣.rhoL l) (M.pr p) * starRingEnd ℂ (ch 𝔣 (z + 𝔣.rhoL l) (M.pr p)) * TensorInnerProduct₂ 𝔣 a b) * h1
variable (M) in
def φH (f g : M.G → 𝔣.Y) (x : Sp n (Fv F v)) : ℂ := TensorInnerProduct₂ 𝔣 (f (M.lift x)) (g (M.lift x))
theorem descendedInner_proj {z f g} (hf : IsGenuineInducedSection M 𝔣 l z f) (hg : IsGenuineInducedSection M 𝔣 l z g) (y) : φH M f g (M.pr y) = TensorInnerProduct₂ 𝔣 (f y) (g y) := by
  rcases M.eq_or_eq_central_mul_of_proj_eq (M.proj_lift₂ (M.pr y)) with e | e <;> simp [φH, e, hf.1, hg.1]
theorem φH_lc {z f g} (hf : IsGenuineInducedSection M 𝔣 l z f) (hg : IsGenuineInducedSection M 𝔣 l z g) : IsLocallyConstant (φH M f g) := by
  refine (smooth_of_eventually_rightTranslate_eq ?_).isLocallyConstant
  filter_upwards [M.K'_open.isOpenMap_subtype_val.image_mem_nhds ((LA.ev_f M hf.2.2.2).and (LA.ev_f M hg.2.2.2))]
  rintro _ ⟨k, ⟨a, b⟩, rfl⟩
  funext x
  obtain ⟨y, rfl⟩ := M.surj x
  rw [rt, ← M.projSection, ← map_mul, descendedInner_proj hf hg, descendedInner_proj hf hg, a, b]
theorem φH_int {z f g} (hf : IsGenuineInducedSection M 𝔣 l z f) (hg : IsGenuineInducedSection M 𝔣 l z g) :
    Integrable (fun k : Kv n v => φH M f g k.1) (normalizedHaar (Kv n v) Set.univ) :=
  ((φH_lc hf hg).continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport (.of_compactSpace _)
theorem unit (I : InvariantIntegralParabolic v n) (hm : StMod n v) (hl : 𝔣.Reg l) {z : 𝔣.Z} (hz : ∀ i, (z i).re = 0) :
    ∃ B : GSp M 𝔣 l z →ₗ⋆[ℂ] GSp M 𝔣 l z →ₗ[ℂ] ℂ, (∀ x, x ≠ 0 → 0 < (B x x).re) ∧
      ∀ g x y, B ((rinv hl z).rep g x) ((rinv hl z).rep g y) = B x y := by
  have s : ∀ f : GSp M 𝔣 l z, IsGenuineInducedSection M 𝔣 l z f.1 := fun f => (gluedSection_span hl).1 f.2
  refine ⟨LinearMap.mk₂'ₛₗ _ _ (fun f g => ∫ k : Kv n v, φH M f.1 g.1 k.1 ∂normalizedHaar (Kv n v) Set.univ)
    (fun a b c => ?_) (fun a b c => ?_) (fun a b c => ?_) (fun a b c => ?_), fun f hf => ?_, fun g a b => ?_⟩
  · rw [← integral_add (φH_int (s _) (s _)) (φH_int (s _) (s _))]; simp [φH]
  · rw [← integral_smul]; simp [φH]
  · rw [← integral_add (φH_int (s _) (s _)) (φH_int (s _) (s _))]; simp [φH]
  · rw [← integral_smul]; simp [φH]
  · have h := integral_re (φH_int (s f) (s f))
    change 0 < RCLike.re (∫ k : Kv n v, φH M f.1 f.1 k.1 ∂normalizedHaar (Kv n v) Set.univ)
    rw [← h]
    obtain ⟨x, hx, h⟩ : ∃ x, M.pr x ∈ Kv n v ∧ f.1 x ≠ 0 := by
      by_contra! h
      exact hf (Subtype.ext (gluedSection_ext hl (s f) (s 0) h))
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := ⟨_, hx⟩)
      (RCLike.continuous_re.comp ((φH_lc (s f) (s f)).continuous.comp continuous_subtype_val)) (.of_compactSpace _)
      (fun k => ?_) ?_
    · by_cases c : f.1 (M.lift k.1) = 0
      · simp [φH, c]
      · exact (HY_self_re_pos _ c).le
    · rw [descendedInner_proj (s f) (s f)]; exact (HY_self_re_pos _ h).ne'
  · refine .trans (integral_congr_ae (.of_forall fun k => ?_)) (I (𝔣.up l) _ (φH_lc (s a) (s b))
      (fun p hp c hc x => ?_) (M.pr g))
    · show φH M (rt g a.1) (rt g b.1) k.1 = φH M a.1 b.1 (k.1 * M.pr g)
      rw [← M.proj_lift₂ k.1, ← map_mul, descendedInner_proj (s a) (s b), M.proj_lift₂]; rfl
    · obtain ⟨x, rfl⟩ := M.surj x
      obtain ⟨p, rfl⟩ := M.surj p
      rw [← map_mul, descendedInner_proj (s a) (s b), descendedInner_proj (s a) (s b), ((gluedSection_iff hl).1 (s a)).2 p hp,
        ((gluedSection_iff hl).1 (s b)).2 p hp, HY_E_E_eq_ch_mul_of_re_eq_zero hl hz hp, mod_P hm hl hp hc]
theorem levi_cont : Continuous (𝔣.β.levi : LL 𝔣 → _) := by
  have h : ∀ (f : LL 𝔣 → LL 𝔣), Continuous f → ∀ a b, Continuous fun x => (𝔣.β.levi (f x)).val a b := fun f hf a b => by
    simp only [Blocks.levi_val, Blocks.leviMatrix]
    split_ifs
    · exact (gl_entry_cont _ _).comp ((continuous_apply _).comp hf)
    · exact continuous_const
  exact cont_gl (h _ continuous_id) fun a b => by simpa using h _ continuous_inv a b
variable [TopologicalSpace M.G] [IsTopologicalGroup M.G] [T2Space M.G]
theorem exists_finiteDimensional_fixed_vectors (T : Tp M) (hA : InAdm 𝔣) (hl : 𝔣.Reg l) (z) {U : Set M.G} (hU : U ∈ 𝓝 1) :
    ∃ S : Submodule ℂ 𝔣.Y, FiniteDimensional ℂ S ∧
      ∀ y, (∀ p ∈ PP M (𝔣.up l), p ∈ U → E M 𝔣 l z p y = y) → y ∈ S := by
  rw [T.nhds] at hU
  have h0 := M.K'_open.isOpenMap_subtype_val.image_mem_nhds
    (((gam_ev M).and (LA.ev_K M (isOpen_Kv.mem_nhds (one_mem _)))).and hU)
  have h1 := ((continuous_siegelLevi₂.comp (levi_cont (𝔣 := 𝔣))).tendsto' 1 1 (by simp)).eventually h0
  rw [nhds_pi, Filter.Eventually, Filter.mem_pi'] at h1
  obtain ⟨I, t, ht, h1⟩ := h1
  choose m hm using fun i => exists_principalCongruenceSubgroupGL (ht i)
  obtain ⟨S, hS, h⟩ := LB.tens_adm (fun i => (𝔣.δ i).π) (fun i => (hA i).1) (fun i => PrincipalCongruenceSubgroupGL v _ (m i))
    (fun i => principalCongruenceSubgroupGL_compact _) fun i => LB.fd_adm (hA i) (principalCongruenceSubgroupGL_open _)
  refine ⟨S, hS, fun y hy => h y fun b hb => ?_⟩
  obtain ⟨k, ⟨⟨a, c⟩, d⟩, e⟩ := h1 (a := b) fun i _ => hm i _ (hb i)
  replace e : k.1 = mS (𝔣.β.levi b) := e
  have hk : M.pr (M.s k) ∈ leviSp v (𝔣.up l) := by rw [M.projSection, e]; exact mS_mem_leviSp_of_blockDiagonal (levi_off b) l
  have := hy _ (leviSp_le _ hk) d
  rw [E, gam_eq (c := 1) (by rw [mp_lev hk]; exact a _ e), (isCh_ch_of_reg hl _).2 _ (leviSp_le _ hk) (by rwa [M.projSection]),
    M.projSection, e, bl_mS_eq_of_inQ (𝔣.β.hasLeviComponent_levi b)] at this
  simpa [tensorRep_apply₂] using this
theorem adm (T : Tp M) (hA : InAdm 𝔣) (hl : 𝔣.Reg l) (z) {J : Subgroup M.G} (hJ : IsOpen (J : Set M.G)) :
    FiniteDimensional ℂ (LB.fx (rinv (M := M) hl z).rep J) := by
  obtain ⟨R, -, hR⟩ := cover_cosets hJ (T.cpt isCompact_integralSp)
  choose S hS h using fun t : M.G => exists_finiteDimensional_fixed_vectors T hA hl z (U := {p | t⁻¹ * p * t ∈ J})
    ((hJ.preimage (f := fun p => t⁻¹ * p * t) (by fun_prop)).mem_nhds (by simp))
  have inv : ∀ x : LB.fx (rinv (M := M) hl z).rep J, ∀ g, ∀ j ∈ J, x.1.1 (g * j) = x.1.1 g :=
    fun x g j hj => congrFun (congrArg Subtype.val (x.2 j hj)) g
  refine FiniteDimensional.of_injective (V₂ := ∀ t : R, S t) (LinearMap.pi fun t =>
    (LinearMap.proj t.1 ∘ₗ (GSp M 𝔣 l z).subtype ∘ₗ (LB.fx _ _).subtype).codRestrict (S t) fun x =>
      h _ _ fun p hp hp' => ?_) ?_
  · have := inv x t.1 _ hp'
    rwa [show t.1 * (t.1⁻¹ * p * t.1) = p * t.1 by group, ((gluedSection_iff hl).1 ((gluedSection_span hl).1 x.1.2)).2 p hp] at this
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine Subtype.ext (Subtype.ext (gluedSection_ext hl ((gluedSection_span hl).1 x.1.2) ((gluedSection_span hl).1 (zero_mem _)) fun k hk => ?_))
    obtain ⟨t, ht, e⟩ := hR k hk
    have h1 : x.1.1 t = 0 := congrArg Subtype.val (congrFun hx ⟨t, ht⟩)
    have h2 := inv x t _ e
    rwa [mul_inv_cancel_left, h1] at h2
end SymplecticTransfer.GenericIrreducibility
