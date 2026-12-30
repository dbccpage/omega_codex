import Gln.Functoriality.SmallRank.PadicGroups.Decompositions.DoubleCosetOrdering
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.BernsteinCentre
import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.ModulusCharacter
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
def G0 (n : ℕ) (v : Pl F) : Subgroup (GL (Fin n) (Fv F v)) where
  carrier := {g | ‖g.val.det‖ = 1}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, Units.val_mul, det_mul, norm_mul] at *; rw [ha, hb, mul_one]
  inv_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq, Matrix.coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv', norm_inv] at *
    rw [ha, inv_one]
theorem K_le_G0 : IntegralGLSubgroup v (Fin n) ≤ G0 n v := fun _ h => norm_det_integralGLSubgroup h
theorem G0_open : IsOpen (G0 n v : Set (GL (Fin n) (Fv F v))) := Subgroup.isOpen_mono K_le_G0 integralGLSubgroup_open
theorem unitriangular_of_mem_maximalRadical {j} {u : GL (Fin n) (Fv F v)} (h : u ∈ unipotentRadicalGL (om n j) (Fv F v)) : UniT u := fun a b c =>
  mem_unipotentRadicalGL.1 h a b (by have : (b : ℕ) ≤ a := c; simp only [om]; split_ifs <;> omega)
def HasCompactCoefficients (δ : SqInt v (Fin n)) : Prop := ∀ x y, ∃ K, IsCompact K ∧ ∀ g ∈ G0 n v, δ.ip x (δ.π g y) ≠ 0 → g ∈ K
theorem rec_zero {V : Type} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) (ℓ : V →ₗ[ℂ] ℂ) (p : Polynomial ℂ)
    (h0 : p.eval 0 ≠ 0) (hp : ∀ y, ℓ (Polynomial.aeval T p y) = 0) (y) (h : ∀ᶠ k in atTop, ℓ ((T ^ k) y) = 0) :
    ℓ y = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  induction N with
  | zero => simpa using hN 0 le_rfl
  | succ N ih =>
    refine ih fun k hk => hk.eq_or_lt.elim (fun e => ?_) (hN k)
    have := hp ((T ^ k) y)
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ', LinearMap.add_apply, LinearMap.sum_apply, map_add,
      map_sum, Finset.sum_eq_zero fun i _ => by
        rw [LinearMap.smul_apply, map_smul, ← Module.End.mul_apply, ← pow_add, hN _ (by omega), smul_zero]] at this
    simpa [Polynomial.coeff_zero_eq_eval_zero, h0] using this
theorem jac_zero (hc : CasselmanCriterionGL v) {δ : SqInt v (Fin n)} (h : HasCompactCoefficients δ) {j} (j0 : 1 ≤ j) (hj : j < n)
    (ν : Measure (unipotentRadicalGL (om n j) (Fv F v))) [ν.IsHaarMeasure] (a b) : ∫ u, δ.ip a (δ.π u.1 b) ∂ν = 0 := by
  have cl := isClosed_unipotentRadicalGL (A := Fv F v) (om n j)
  have := haar_right_uni cl (fun _ => unitriangular_of_mem_maximalRadical) ν
  have u0 : ∀ u : unipotentRadicalGL (om n j) (Fv F v), u.1 ∈ G0 n v := fun u => show ‖_‖ = 1 by
    rw [(unitriangular_of_mem_maximalRadical u.2).det, norm_one]
  have it : ∀ b, Integrable (fun u : unipotentRadicalGL (om n j) (Fv F v) => δ.ip a (δ.π u.1 b)) ν := fun b => by
    obtain ⟨K, hK, h⟩ := h a b
    exact ((lc_cont (smooth_lc δ.smooth b) (δ.ip a)).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (cl.isClosedEmbedding_subtypeVal.isCompact_preimage hK) fun u hu =>
        not_not.1 fun k => hu (h _ (u0 u) k))
  let ℓ : δ.V →ₗ[ℂ] ℂ :=
    { toFun := fun b => ∫ u, δ.ip a (δ.π u.1 b) ∂ν
      map_add' := fun x y => by rw [← integral_add (it x) (it y)]; simp
      map_smul' := fun c x => by simp [← integral_const_mul] }
  let μ : Fin n → ℤ := fun i => n * om n j i - j
  have e : unipotentRadicalGL μ (Fv F v) = unipotentRadicalGL (om n j) (Fv F v) := by
    ext u; simp only [mem_unipotentRadicalGL, Rad, μ, sub_le_sub_iff_right]
    refine forall₂_congr fun a b => imp_congr_left (Int.mul_le_mul_left (by omega))
  obtain ⟨c, mc, -⟩ := (G1.stMod n v).2 _ μ (tμ n v μ) rfl
  obtain ⟨p, -, r, hp⟩ := hc _ δ μ _ c rfl mc
  refine rec_zero (δ.π (tμ n v μ)) ℓ p (fun z => (r 0 z).1 rfl) (fun y => (Submodule.span_le (p := LinearMap.ker ℓ)).2
    ?_ (hp y)) b ?_
  · rintro _ ⟨u, hu, y, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    have := integral_mul_right_eq_self (μ := ν) (fun x => δ.ip a (δ.π x.1 y)) ⟨u, e ▸ hu⟩
    simpa [ℓ] using this
  · obtain ⟨K, hK, h⟩ := h a b
    let i : Fin n := ⟨j, hj⟩
    obtain ⟨B, hB⟩ := (hK.image (gl_entry_cont i i).norm).bddAbove
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (one_lt_residueCard₇ v)).eventually_gt_atTop B] with k hk
    refine integral_eq_zero_of_ae (.of_forall fun u => not_not.1 fun z => ?_)
    change δ.ip a (δ.π u.1 ((δ.π (tμ n v μ) ^ k) b)) ≠ 0 at z
    rw [← map_pow, ← tμ_nsmul, ← Module.End.mul_apply, ← map_mul] at z
    have := hB ⟨_, h _ (mul_mem (u0 u) (show ‖_‖ = 1 by
      have : ∑ x, om n j x = j := by simp [om, Fin.card_filter_val_lt, hj.le]
      simp [norm_det_tμ, μ, ← Finset.mul_sum, this]))  z, rfl⟩
    simp only [Units.val_mul, tμ, diagonalGL_val, mul_diagonal, unitriangular_of_mem_maximalRadical u.2 i i le_rfl, one_apply_eq, one_mul,
      norm_unif_zpow] at this
    have e : -(k • μ) i = (k * j : ℕ) := by simp [μ, om, i]
    rw [e, zpow_natCast] at this
    exact (hk.trans_le (pow_le_pow_right₀ (one_lt_residueCard₇ v).le (Nat.le_mul_of_pos_right k j0))).not_ge this
theorem int_coset {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] {U : Subgroup G} (hU : IsClosed (U : Set G)) (ν : Measure U) [IsFiniteMeasureOnCompacts ν]
    {c : G → ℂ} (h1 : Continuous c) (h2 : HasCompactSupport c) (x y : G) :
    Integrable (fun u : U => c (x * u.1 * y)) ν :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (h2.comp_isClosedEmbedding (((Homeomorph.mulLeft x).trans (Homeomorph.mulRight y)).isClosedEmbedding.comp
      hU.isClosedEmbedding_subtypeVal))
def CuspidalTestFunctions (U : Subgroup (GL (Fin n) (Fv F v))) (hU : IsClosed (U : Set (GL (Fin n) (Fv F v)))) (ν : Measure U)
    [ν.IsHaarMeasure] : Submodule ℂ (FnL n v) where
  carrier := {c | FSmooth c ∧ HasCompactSupport c ∧ ∀ x y, ∫ u, c (x * u.1 * y) ∂ν = 0}
  zero_mem' := ⟨FSmooth.zero, HasCompactSupport.zero, by simp⟩
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, ha.2.1.add hb.2.1, fun x y => by
    simp only [Pi.add_apply]
    rw [integral_add (int_coset hU ν ha.1.isLocallyConstant.continuous ha.2.1 x y)
      (int_coset hU ν hb.1.isLocallyConstant.continuous hb.2.1 x y), ha.2.2, hb.2.2, add_zero]⟩
  smul_mem' := fun c a ha => ⟨ha.1.smul c, ha.2.1.smul_left, fun x y => by
    simp [integral_const_mul, ha.2.2]⟩
theorem hasCompactSupport_coefficient {δ : SqInt v (Fin n)} (h : HasCompactCoefficients δ) (b a) : HasCompactSupport (cf δ.π δ.ip (G0 n v) b a) :=
  let ⟨_, hK, h⟩ := h b a
  HasCompactSupport.intro hK fun g hg => by
    unfold cf; split_ifs with k
    · rw [not_not.1 fun z => hg (h g k z), map_zero]
    · rfl
theorem coefficient_mem_cuspidal (hc : CasselmanCriterionGL v) {δ : SqInt v (Fin n)} (h : HasCompactCoefficients δ) {j} (j0 : 1 ≤ j) (hj : j < n)
    (ν : Measure (unipotentRadicalGL (om n j) (Fv F v))) [ν.IsHaarMeasure] (b a) :
    cf δ.π δ.ip (G0 n v) b a ∈ CuspidalTestFunctions _ (isClosed_unipotentRadicalGL _) ν := by
  refine ⟨fSmooth_coefficient δ.smooth G0_open b a, hasCompactSupport_coefficient h b a, fun x y => ?_⟩
  have e : ∀ u : unipotentRadicalGL (om n j) (Fv F v), x * u.1 * y ∈ G0 n v ↔ x * y ∈ G0 n v := fun u => by
    change ‖_‖ = 1 ↔ ‖_‖ = 1
    simp [(unitriangular_of_mem_maximalRadical u.2).det]
  by_cases k : x * y ∈ G0 n v
  · have := congrArg (starRingEnd ℂ) (jac_zero hc h j0 hj ν (δ.π x⁻¹ b) (δ.π y a))
    rw [map_zero, ← integral_conj] at this
    rw [← this]
    congr 1; ext u
    rw [cf, if_pos ((e u).2 k), ← δ.ip_inv x⁻¹, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    simp [mul_assoc]
  · simp [cf, e, k]
end WhittakerFunctionals
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} (𝔤 : Fam n v) [Subsingleton (Fin 𝔤.β.r)]
def eB (i : Fin 𝔤.β.r) : Fin n ≃ 𝔤.β.B i :=
  ⟨fun a => ⟨a, Subsingleton.elim _ _⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
def rB (i : Fin 𝔤.β.r) : GL (Fin n) (Fv F v) ≃* GL (𝔤.β.B i) (Fv F v) :=
  Units.mapEquiv (reindexAlgEquiv (Fv F v) (Fv F v) (eB 𝔤 i)).toMulEquiv
theorem continuous_rB (i) : Continuous (rB 𝔤 i) := Units.continuous_iff.2
  ⟨continuous_matrix fun a b => gl_entry_cont a.1 b.1, continuous_matrix fun a b => gl_inv_entry_cont a.1 b.1⟩
theorem continuous_rB_symm (i) : Continuous (rB 𝔤 i).symm := Units.continuous_iff.2
  ⟨continuous_matrix fun a b => gl_entry_cont (eB 𝔤 i a) (eB 𝔤 i b),
    continuous_matrix fun a b => gl_inv_entry_cont (eB 𝔤 i a) (eB 𝔤 i b)⟩
theorem det_rB_eq_det (i g) : (rB 𝔤 i g).val.det = g.val.det := det_reindex_self (eB 𝔤 i) g.val
theorem inQ_rB_self (g : GL (Fin n) (Fv F v)) : 𝔤.β.HasLeviComponent (fun i => rB 𝔤 i g) g :=
  ⟨fun _ _ h => (h.ne (Subsingleton.elim _ _)).elim, fun _ _ _ => rfl⟩
variable {𝔤}
theorem sc_tr (h : 𝔤.IsSupercuspidalFamily₂) (i x y) : ∃ K, IsCompact K ∧ ∀ g ∈ G0 n v,
    (𝔤.δ i).ip x ((𝔤.δ i).π (rB 𝔤 i g) y) ≠ 0 → g ∈ K :=
  let ⟨K, a, b⟩ := h i x y
  ⟨_, a.image (continuous_rB_symm 𝔤 i), fun g hg z => ⟨_, b _ (by rw [det_rB_eq_det]; exact hg) z, by simp⟩⟩
def dTr (h : 𝔤.IsSupercuspidalFamily₂) (i : Fin 𝔤.β.r) : SqInt v (Fin n) where
  V := (𝔤.δ i).V
  π := (𝔤.δ i).π.comp (rB 𝔤 i).toMonoidHom
  smooth ξ := ((𝔤.δ i).smooth ξ).preimage (continuous_rB 𝔤 i)
  irr := ⟨(𝔤.δ i).irr.1, fun W hW => (𝔤.δ i).irr.2 W fun g ξ hξ => by simpa using hW ((rB 𝔤 i).symm g) ξ hξ⟩
  ip := (𝔤.δ i).ip
  ip_pos := (𝔤.δ i).ip_pos
  ip_symm := (𝔤.δ i).ip_symm
  ip_inv _ := (𝔤.δ i).ip_inv _
  sq x y := by
    obtain ⟨K, a, b⟩ := sc_tr h i x y
    have c : Continuous fun g => (𝔤.δ i).ip x ((𝔤.δ i).π (rB 𝔤 i g) y) :=
      (lc_cont (smooth_lc (𝔤.δ i).smooth y) _).comp (continuous_rB 𝔤 i)
    obtain ⟨B, hB⟩ := (a.image c.nnnorm).bddAbove
    refine lt_of_le_of_lt (setLIntegral_mono' (g := K.indicator fun _ => (B : ENNReal) ^ 2)
      G0_open.measurableSet fun g hg => ?_) ((setLIntegral_le_lintegral _ _).trans_lt ?_)
    · by_cases k : g ∈ K
      · rw [Set.indicator_of_mem k]
        exact pow_le_pow_left' (ENNReal.coe_le_coe.2 (hB ⟨g, k, rfl⟩)) 2
      · have : (𝔤.δ i).ip x ((𝔤.δ i).π (rB 𝔤 i g) y) = 0 := not_not.1 fun z => k (b g hg z)
        simp [this]
    · rw [lintegral_indicator_const a.measurableSet]
      exact ENNReal.mul_lt_top (by simp) a.measure_lt_top
theorem pi_iso (h : 𝔤.IsSupercuspidalFamily₂) (i : Fin 𝔤.β.r) (z : 𝔤.Z) : ∃ S : (dTr h i).V →ₗ[ℂ] 𝔤.Fn, Function.Injective S ∧
    (∀ x ∈ G0 n v, ∀ y, S ((dTr h i).π x y) = rt x (S y)) ∧ ∀ ξ ∈ 𝔤.InducedFamilySpace z, ∃ y, S y = ξ := by
  let e := PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun i => (𝔤.δ i).V) i
  let c : GL (Fin n) (Fv F v) → ℂ := fun g => ∏ i, ((‖(rB 𝔤 i g).val.det‖ : ℝ) : ℂ) ^ (z i + 𝔤.β.rho i)
  have he : ∀ g y, e (PiTensorProduct.map (fun i => (𝔤.δ i).π (rB 𝔤 i g)) y) = (𝔤.δ i).π (rB 𝔤 i g) (e y) :=
    fun g y => by
      induction y using PiTensorProduct.induction_on with
      | add x y hx hy => simp only [map_add, hx, hy]
      | smul_tprod r x => simp [e, PiTensorProduct.subsingletonEquiv_apply_tprod]
  refine ⟨LinearMap.pi fun g => c g • (e.symm.toLinearMap ∘ₗ (dTr h i).π g), fun x y k => ?_, fun x hx y => ?_,
    fun ξ hξ => ⟨e (ξ 1), funext fun g => ?_⟩⟩
  · have := congrFun k 1
    simp [c] at this
    exact e.symm.injective this
  · ext g
    have hx : ‖x.val.det‖ = 1 := hx
    simp [c, rt, det_rB_eq_det, hx]
    rfl
  · have := (Fam.mem_Pi.1 hξ).2 _ g 1 (inQ_rB_self 𝔤 g)
    rw [mul_one] at this
    rw [this, ← e.symm_apply_apply (PiTensorProduct.map _ _), he]; rfl
omit [Subsingleton (Fin 𝔤.β.r)] in
theorem exists_invariant_lift_average {J : Subgroup (GL (Fin n) (Fv F v))} (ho : IsOpen (J : Set (GL (Fin n) (Fv F v))))
    (hK : J ≤ IntegralGLSubgroup v _) {A : Submodule ℂ 𝔤.Fn} (hA : IsRightInvariantSpace A) {ξ} (hξ : ξ ∈ A) (hs : FSmooth ξ) :
    ∃ ξ' ∈ A, (∀ j ∈ J, rt j ξ' = ξ') ∧ ∀ L : 𝔤.Fn →ₗ[ℂ] ℂ, L ξ' = ∫ j : J, L (rt j.1 ξ) ∂normalizedHaar J Set.univ := by
  have cl := Subgroup.isClosed_of_isOpen _ ho
  have : CompactSpace J := isCompact_iff_compactSpace.1 (integralGLSubgroup_compact.of_isClosed_subset cl hK)
  obtain ⟨s, r, c, -, e⟩ := quad (G := J) _ ((isLocallyConstant_rt_of_fSmooth hs).comp_continuous continuous_subtype_val)
    (normalizedHaar J Set.univ) _ isCompact_univ
  have k : ∀ L : 𝔤.Fn →ₗ[ℂ] ℂ, L (∑ m ∈ s, c m • rt (r m).1 ξ) = ∫ j : J, L (rt j.1 ξ) ∂normalizedHaar J Set.univ :=
    fun L => by simpa using (e L).symm
  refine ⟨_, A.sum_mem fun m _ => A.smul_mem _ (hA _ _ hξ), fun j hj => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun L => ?_), k⟩
  rw [map_sub, sub_eq_zero, k, ← integral_mul_left_eq_self _ ⟨j, hj⟩]
  exact (k (L ∘ₗ rtL j)).trans (congrArg _ (funext fun x => congrArg L (rightTranslate_rightTranslate j x.1 ξ)))
theorem bernUni : BernUni := by
  intro F _ _ n v sep adm cas B 𝔤 sc
  obtain ⟨N, π, c, J, ho, hK, a1, a2, a3, H⟩ := B 𝔤 sc
  refine ⟨N, π, c, J, ho, hK, a1, a2, a3, fun a ha ha' => ?_⟩
  obtain ⟨h, hl, hc, H⟩ := H a ha ha'
  refine ⟨h, hl, hc, H, fun r1 j j0 hj ν hν => ?_⟩
  have : Subsingleton (Fin 𝔤.β.r) := by rw [r1]; infer_instance
  let i : Fin 𝔤.β.r := ⟨0, by omega⟩
  have s1 : HasCompactCoefficients (dTr sc i) := sc_tr sc i
  have : (localHaarGL n v).IsHaarMeasure := haarGL_haar
  obtain ⟨W, fW, hW⟩ := (adm 𝔤 i).2 (J.comap (rB 𝔤 i).symm.toMonoidHom) (ho.preimage (continuous_rB_symm 𝔤 i))
  let W' : Submodule ℂ (dTr sc i).V := W
  have : FiniteDimensional ℂ W' := fW
  obtain ⟨ε, m, hε⟩ := exists_eps (localHaarGL n v) (dTr sc i).smooth G0_open (hK.trans K_le_G0) (dTr sc i).ip_pos
    (dTr sc i).ip_inv (hasCompactSupport_coefficient s1) W' fun x hx => hW x fun g hg => by
      have : (𝔤.δ i).π (rB 𝔤 i ((rB 𝔤 i).symm g)) x = x := hx _ hg
      rwa [MulEquiv.apply_symm_apply] at this
  have m0 : ∀ g ∉ G0 n v, ε g = 0 := fun g hg => (Submodule.span_le (p := LinearMap.ker (LinearMap.proj g))).2
    (by rintro _ ⟨b, a, rfl⟩; exact if_neg hg) m
  replace m : ε ∈ CuspidalTestFunctions _ (isClosed_unipotentRadicalGL _) ν := Submodule.span_le.2
    (by rintro _ ⟨b, a, rfl⟩; exact coefficient_mem_cuspidal cas s1 j0 hj ν b a) m
  obtain ⟨h', m', e'⟩ := conv_fin (localHaarGL n v) m.1 m.2.1 hl hc
  replace m' : h' ∈ CuspidalTestFunctions _ (isClosed_unipotentRadicalGL _) ν := Submodule.span_le.2 (by
    rintro _ ⟨y, rfl⟩
    exact ⟨m.1.rt y, hasCompactSupport_translate m.2.1 y, fun x y' => by simpa [rt, mul_assoc] using m.2.2 x (y' * y)⟩) m'
  have l' := m'.1.isLocallyConstant
  rw [sub_eq_zero.1 (sep (h - h') (hl.sub l') (hc.sub m'.2.1) fun 𝒱 hV f hf => funext fun g => ?_)]
  · exact m'.2.2
  have cf : Continuous fun x => f (g * x) := (hV.2.2.1 f hf).isLocallyConstant.continuous.comp (by fun_prop)
  simp only [rightConvolution₂, Pi.sub_apply, sub_mul, Pi.zero_apply]
  rw [integral_sub (int_cs _ hl.continuous hc cf) (int_cs _ l'.continuous m'.2.1 cf), e' _ cf, sub_eq_zero]
  simp only [← mul_assoc g]
  change rightConvolution₂ h f g = ∫ x, ε x * rightConvolution₂ h f (g * x) ∂localHaarGL n v
  by_cases k : ∃ z, 𝔤.SubQ z 𝒱
  · obtain ⟨z, hz⟩ := k
    rw [(H 𝒱 hV).1 z hz f hf]
    obtain ⟨A, hA, rA, T, rfl, hT⟩ := hz
    obtain ⟨ξ, hξ, rfl⟩ := hf
    obtain ⟨ξ', x1, x2, x3⟩ := exists_invariant_lift_average ho hK rA hξ (Fam.smooth_of_mem_inducedFamilySpace (hA hξ))
    have e : eJ J (T ξ) = T ξ' := funext fun g => by
      rw [show T ξ' g = _ from x3 (LinearMap.proj g ∘ₗ T)]
      simp [eJ, hT _ ξ hξ, rt]
    obtain ⟨S, iS, s2, s3⟩ := pi_iso sc i z
    obtain ⟨y, rfl⟩ := s3 ξ' (hA x1)
    have := hε y (fun j hj => iS (by rw [s2 j (K_le_G0 (hK hj)), x2 j hj])) (LinearMap.proj g ∘ₗ T ∘ₗ S)
    simp only [e, Pi.smul_apply, smul_eq_mul, mul_left_comm (ε _), integral_const_mul]
    congr 1
    refine this.symm.trans (congrArg _ (funext fun x => ?_))
    by_cases k : x ∈ G0 n v
    · simp [s2 x k, hT _ _ x1, rt]
    · simp [m0 x k]
  · push Not at k
    simp [(H 𝒱 hV).2 k f hf]
end WhittakerFunctionals
end
end
