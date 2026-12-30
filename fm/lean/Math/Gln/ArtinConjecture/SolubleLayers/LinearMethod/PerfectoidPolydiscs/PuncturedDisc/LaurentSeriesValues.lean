import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.PuncturedDisc.ReciprocityPoint
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.TwistedAction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.FrobeniusEquation
noncomputable section
open Filter Topology
open PadicHodge (Cfl Qp)
namespace ArtinSoluble.L.BerkovichSpaces.PuncturedDisc₂
open C.Rec hiding deg Emb
open Blk Blk.Tilt Loc
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Loc.Model 𝔈 K} (Λ : Legs F) {R S : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] [NormedAlgebra ℂ_[p] R] [IsScalarTower (PadicAlgCl p) ℂ_[p] R]
  [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S] [NormedAlgebra ℂ_[p] S] [IsScalarTower (PadicAlgCl p) ℂ_[p] S]
set_option linter.unusedSectionVars false
variable {J : Ivl} {ε : ℝ}

variable (p) in
def IntInvP : AddSubgroup ℚ where
  carrier := {q | ∃ a b : PInvertedNaturals p, a.1 - b.1 = q}
  zero_mem' := ⟨0, 0, sub_self _⟩
  add_mem' := by rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩; exact ⟨a + c, b + d, by push_cast; ring⟩
  neg_mem' := by rintro _ ⟨a, b, rfl⟩; exact ⟨b, a, by ring⟩

def df (a b : PInvertedNaturals p) : IntInvP p := ⟨_, a, b, rfl⟩
theorem exists_df (q : IntInvP p) : ∃ a b, df a b = q := q.2.imp fun _ h => h.imp fun _ e => Subtype.ext e

variable (p) in
theorem exists_btwn {a b : ℝ} (h : a < b) : ∃ q : IntInvP p, a < q.1 ∧ q.1 < b := by
  obtain ⟨_, ⟨q, m, rfl⟩, k⟩ := (((IntInvP p).map (Rat.castHom ℝ).toAddMonoidHom).dense_of_not_isolated_zero fun ε e0 => by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one e0 (prime_inv_lt_one (p := p))
    exact ⟨_, ⟨_, (df (ppow p (-n)) 0).2, by simp [df, ppow]⟩, pow_pos (prime_inv_pos (p := p)) n, hn⟩).exists_between h
  exact ⟨⟨q, m⟩, k⟩

section
variable {M : Type} [NormedField M] {t : AddChar (PInvertedNaturals p) M} {r : ℝ}
variable (t) in
def zx (q : IntInvP p) : M := t q.2.choose / t q.2.choose_spec.choose
theorem zx_mul_left (s q) : zx (s * t) q = zx s q * zx t q := mul_div_mul_comm ..
variable (r0 : 0 < r) (h : ∀ a, ‖t a‖ = r ^ (a.1 : ℝ))
include r0 h
theorem character_apply_ne_zero₂ (a) : t a ≠ 0 := norm_pos_iff.1 (by rw [h]; positivity)
theorem zx_df_eq_div (a b) : zx t (df a b) = t a / t b := by
  rw [zx, div_eq_div_iff (character_apply_ne_zero₂ r0 h _) (character_apply_ne_zero₂ r0 h _), ← t.map_add_eq_mul, ← t.map_add_eq_mul]
  exact congrArg t (Subtype.ext (sub_eq_sub_iff_add_eq_add.1 (df a b).2.choose_spec.choose_spec))
theorem norm_extendedCharacter (q) : ‖zx t q‖ = r ^ (q.1 : ℝ) := by
  obtain ⟨a, b, rfl⟩ := exists_df q
  rw [zx_df_eq_div r0 h]; simp [h, df, Real.rpow_sub r0]
theorem zx_add_eq_mul (q q') : zx t (q + q') = zx t q * zx t q' := by
  obtain ⟨a, b, rfl⟩ := exists_df q
  obtain ⟨c, d, rfl⟩ := exists_df q'
  rw [show df a b + df c d = df (a + c) (b + d) from Subtype.ext (sub_add_sub_comm ..)]
  simp only [zx_df_eq_div r0 h, t.map_add_eq_mul]; ring
end

def xm : IntInvP p → Cfl p := zx (xi Λ.B1.D (gen Λ))

variable {Λ}
def rd (y : Pts Λ) : ℝ := ‖Λ.B1.D.T y 0 1‖
def ym (y : Pts Λ) : IntInvP p → ℂ_[p] := zx (Λ.B1.D.T y 0)
variable {y : Pts Λ}
theorem radius_lt_one₃ (y : Pts Λ) : rd y < 1 := Λ.B1.D.lt _ _
theorem rd_point_pos (y : Pts Λ) : 0 < rd y := (norm_nonneg _).lt_of_ne' fun h => y.2 <| pt_ext (D := Λ.B1.D) fun a => by
  obtain rfl | a0 := eq_or_ne a 0
  · simp
  have (x) (h : ‖Λ.B1.D.T x 0 1‖ = 0) : Λ.B1.D.T x 0 a = 0 := norm_eq_zero.1 (by rw [norm_addChar, h, Real.zero_rpow (by simpa using a0)])
  rw [this _ h, this _ (rad_eq Λ 0 ▸ Λ.B1.rad_zero)]
theorem norm_xiMonomial (q) : ‖xm Λ q‖ = rd (gen Λ) ^ (q.1 : ℝ) := norm_extendedCharacter (rd_point_pos _) norm_xi q
theorem norm_xm_pos (q) : 0 < ‖xm Λ q‖ := by rw [norm_xiMonomial]; exact Real.rpow_pos_of_pos (rd_point_pos _) _
theorem xm_df_eq_div (a b) : xm Λ (df a b) = xi Λ.B1.D (gen Λ) a / xi Λ.B1.D (gen Λ) b := zx_df_eq_div (rd_point_pos (gen Λ)) norm_xi a b
theorem xiMonomial_add (a b) : xm Λ (a + b) = xm Λ a * xm Λ b := zx_add_eq_mul (rd_point_pos (gen Λ)) norm_xi a b
theorem ym_df_eq_div (a b) : ym y (df a b) = Λ.B1.D.T y 0 a / Λ.B1.D.T y 0 b := zx_df_eq_div (rd_point_pos y) (norm_addChar _) a b
theorem ym_add_eq_mul (a b) : ym y (a + b) = ym y a * ym y b := zx_add_eq_mul (rd_point_pos y) (norm_addChar _) a b
theorem reciprocityKer_smul_xiMonomial {g} (h : g ∈ reciprocityKer K) (q) : g • xm Λ q = xm Λ q := by
  obtain ⟨w, h : recip w = 1, rfl⟩ := h
  simp [xm, zx, div_eq_mul_inv, smul_inv'', ← xi_move, move_gen, h]

variable (Λ) in
def circ (s : ℝ) : ℝ := rd (gen Λ) ^ (p : ℝ) ^ s
variable (Λ) in
theorem circ_anti : StrictAnti (circ Λ) := fun _ _ h =>
  Real.rpow_lt_rpow_of_exponent_gt (rd_point_pos _) (radius_lt_one₃ _) (Real.rpow_lt_rpow_of_exponent_lt Tilt.one_lt_p h)
variable (Λ) in
theorem exists_circ {r : ℝ} (r0 : 0 < r) (r1 : r < 1) : ∃ s, circ Λ s = r := ⟨Real.logb p (Real.logb (rd (gen Λ)) r), by
  rw [circ, Real.rpow_logb Tilt.p_pos Tilt.one_lt_p.ne' (Real.logb_pos_of_base_lt_one (rd_point_pos _) (radius_lt_one₃ _) r0 r1), Real.rpow_logb (rd_point_pos _) (radius_lt_one₃ _).ne r0]⟩
def lr (y : Pts Λ) : ℝ := (exists_circ Λ (rd_point_pos y) (radius_lt_one₃ y)).choose
theorem circ_lr : circ Λ (lr y) = rd y := (exists_circ Λ (rd_point_pos y) (radius_lt_one₃ y)).choose_spec
theorem norm_pointMonomial (q) : ‖ym y q‖ = ‖xm Λ q‖ ^ (p : ℝ) ^ lr y := by
  rw [ym, norm_extendedCharacter (rd_point_pos y) (norm_addChar _), ← circ_lr, circ, norm_xiMonomial, ← Real.rpow_mul (rd_point_pos _).le, ← Real.rpow_mul (rd_point_pos _).le, mul_comm]

variable (Λ) in
theorem exists_lr (n : ℤ) : ∃ y : Pts Λ, lr y = n := by
  obtain ⟨w, rfl⟩ := deg_surjective (p := p) n
  refine ⟨⟨_, move_ne Λ w (gen Λ)⟩, (circ_anti Λ).injective (circ_lr.trans ?_)⟩
  simpa [← xi_move, norm_xi, rd, circ] using norm_weil_smul w (xi Λ.B1.D (gen Λ) 1)

variable (Λ J) in
theorem isAnn : IsAnn Λ {y | lr y ∈ J} :=
  ⟨circ Λ J.snd, Real.rpow_pos_of_pos (rd_point_pos _) _, circ Λ J.fst, Real.rpow_lt_one (rd_point_pos _).le (radius_lt_one₃ _) (rad_pos _), fun y h => by
    rw [rad_eq, ← rd, ← circ_lr]; exact ⟨(circ_anti Λ).antitone h.2, (circ_anti Λ).antitone h.1⟩⟩
theorem IsAnn.exists {U} : IsAnn Λ U → ∃ J : Ivl, ∀ y ∈ U, lr y ∈ J := fun ⟨a, a0, b, b1, h⟩ => by
  obtain rfl | ⟨z, hz⟩ := U.eq_empty_or_nonempty
  · simp
  replace h (y : Pts Λ) (hy : y ∈ U) : a ≤ rd y ∧ rd y ≤ b := by rw [rd, ← rad_eq]; exact h y hy
  obtain ⟨s, rfl⟩ := exists_circ Λ a0 ((h z hz).1.trans_lt (radius_lt_one₃ _))
  obtain ⟨t, rfl⟩ := exists_circ Λ ((rd_point_pos _).trans_le (h z hz).2) b1
  simp only [← circ_lr, (circ_anti Λ).le_iff_ge] at h
  exact ⟨⟨(t, s), (h z hz).2.trans (h z hz).1⟩, fun y hy => (h y hy).symm⟩

theorem term_le (s : Finset (IntInvP p)) {a} (ha : a ∉ s) (c : IntInvP p → R) (h : ∀ z : Pts Λ, lr z = lr y → ‖ym z a • c a + ∑ b ∈ s, ym z b • c b‖ ≤ ε) :
    ‖ym y a‖ * ‖c a‖ ≤ ε := by
  induction s using Finset.induction_on generalizing c with
  | empty => simpa [norm_smul] using h y rfl
  | insert b s hb ih =>
    rw [Finset.mem_insert, not_or] at ha
    obtain ⟨t, t1, ht⟩ : ∃ t : AddChar (PInvertedNaturals p) ℂ_[p], ‖t 1‖ = 1 ∧ ‖zx t a - zx t b‖ = 1 := by
      obtain ⟨a, a', rfl⟩ := exists_df a
      obtain ⟨b, b', rfl⟩ := exists_df b
      obtain ⟨t, t1, ht⟩ := Ser.exists_sep (a := a + b') (b := b + a') fun e => ha.1 (Subtype.ext (sub_eq_sub_iff_add_eq_add.2 (congrArg Subtype.val e)))
      have k (a) : ‖t a‖ = 1 ^ (a.1 : ℝ) := by simp [t1]
      refine ⟨t, t1 1, ?_⟩
      rw [zx_df_eq_div one_pos k, zx_df_eq_div one_pos k, div_sub_div _ _ (character_apply_ne_zero₂ one_pos k _) (character_apply_ne_zero₂ one_pos k _)]
      simpa [t1, t.map_add_eq_mul, mul_comm] using ht
    have := ih ha.2 (fun d => (zx t d - zx t b) • c d) fun x hx => by
      have e : ‖(t * Λ.B1.D.T x 0) 1‖ = rd x := by simp [t1, rd]
      obtain ⟨z, hz⟩ := Λ.B1.D.surj (fun _ => t * Λ.B1.D.T x 0) fun _ => e.trans_lt (radius_lt_one₃ x)
      obtain ⟨z, hz⟩ : ∃ z : Pts Λ, Λ.B1.D.T z 0 = t * Λ.B1.D.T x 0 :=
        ⟨⟨z, fun h => (rd_point_pos x).ne' (by rw [← e, ← congrFun hz 0, ← rad_eq, h, Λ.B1.rad_zero])⟩, congrFun hz 0⟩
      have m (d) : ym z d = zx t d * ym x d := by rw [ym, hz, zx_mul_left, ym]
      have k (d) : ym x d • (zx t d - zx t b) • c d = ym z d • c d - zx t b • ym x d • c d := by rw [m]; module
      have n : ‖-zx t b‖ = 1 := by rw [norm_neg, norm_extendedCharacter (t1 ▸ one_pos) (norm_addChar t), t1, Real.one_rpow]
      have h2 := h x hx
      rw [← one_mul ‖_‖, ← n, ← norm_smul] at h2
      refine ultrametric_norm_le_of_eq_add (h z (((circ_anti Λ).injective (by rw [circ_lr, circ_lr, rd, hz, e])).trans hx)) h2 ?_
      simp only [k, Finset.sum_insert hb, Finset.sum_sub_distrib, ← Finset.smul_sum, m b]; module
    rwa [norm_smul, ht, one_mul] at this

theorem tendsto_per {α : Type} {l : Filter α} {f : α → Blk.Per p R} {x} :
    Tendsto f l (𝓝 x) ↔ ∀ J, Tendsto (fun i => Per.res J (f i)) l (𝓝 (Per.res J x)) :=
  Per.isUniformEmbedding.isEmbedding.tendsto_nhds_iff.trans tendsto_pi_nhds

theorem norm_res_le {J'} (h : J ≤ J') (x : Blk.Per p R) : ‖Per.res J x‖ ≤ ‖Per.res J' x‖ := Ann.res_res h x ▸ Ann.norm_mor_le _ _ _

theorem scalarMap_eq_algebraMap (c : ℂ_[p]) : cp p R c = algebraMap _ _ c :=
  UniformSpace.Completion.induction_on c (isClosed_eq (isHom_scalarMap p _).cont (continuous_algebraMap ℂ_[p] R)) fun a =>
    (cp_coe_eq_algebraMap a).trans (IsScalarTower.algebraMap_apply _ ℂ_[p] R a)

theorem norm_map_le (x : Blk.Per p ℂ_[p]) : ‖Per.res J (Per.map (isHom_scalarMap p R) x)‖ ≤ ‖Per.res J x‖ := by
  obtain ⟨G, c, e⟩ := Ann.exists_map (J := J) (J' := J) (isHom_scalarMap p R) (M := 1) (e := 0) (by simp [scalarMap_eq_algebraMap]) (by simp)
  rw [← e, ← ((Ann.hasSum_coef _).map G c).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun y => le_trans ?_ (Ann.coef_le y _)
  rw [Function.comp, ← Per.period_res_teichmuller, ← map_smul, e, Per.map_smul, Per.map_teichmuller_of_isHom, map_smul, Per.period_res_teichmuller]
  exact (Ann.norm_smul_teichmuller_le_gw _ _).trans (by simp [scalarMap_eq_algebraMap])

variable (K R) in
def Inv : Subalgebra R (Blk.Per p R) where
  carrier := {x | ∀ g ∈ reciprocityKer K, g • x = x}
  add_mem' a b g h := by rw [smul_add, a g h, b g h]
  mul_mem' a b g h := by rw [smul_mul', a g h, b g h]
  algebraMap_mem' _ _ _ := smul_algebraMap ..
theorem mem_inv {x} : x ∈ Inv K R ↔ ∀ w : weil K, recip w = 1 → w.1 • x = x := ⟨fun h _ k => h _ (mem_reciprocityKer k), fun h _ ⟨w, k, e⟩ => e ▸ h w k⟩
theorem isClosed_inv : IsClosed (Inv K R : Set (Blk.Per p R)) := by
  show IsClosed {x : Blk.Per p R | ∀ g ∈ reciprocityKer K, g • x = x}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_eq (continuous_const_smul g) continuous_id

variable (Λ R) in
def pm (q : IntInvP p) : Blk.Per p R := Per.tch R (xm Λ q)
variable (Λ R) in
def LaurentPolynomials : Submodule R (Blk.Per p R) := .span R (Set.range (pm Λ R))
theorem periodMonomial_add (a b) : pm Λ R (a + b) = pm Λ R a * pm Λ R b := by simp [pm, xiMonomial_add]
theorem periodMonomial_mem_invariants (q) : pm Λ R q ∈ Inv K R := fun g h => by simp [pm, reciprocityKer_smul_xiMonomial h]
theorem mem_invariants_of_mem_laurent {x} (h : x ∈ LaurentPolynomials Λ R) : x ∈ Inv K R := (Submodule.span_le (p := (Inv K R).toSubmodule)).2 (Set.range_subset_iff.2 periodMonomial_mem_invariants) h

variable (Λ R) in
def io : Hol Λ.B1.D →+* Blk.Per p R := (Per.map (isHom_scalarMap p R)).comp (iota Λ.B1.D (gen Λ)).toRingHom
theorem periodEval_apply (f) : io Λ R f = Per.map (isHom_scalarMap p R) (iota Λ.B1.D (gen Λ) f) := rfl
theorem periodEval_smul (c : ℂ_[p]) (f) : io Λ R (c • f) = algebraMap _ R c • io Λ R f := by simp [periodEval_apply, scalarMap_eq_algebraMap]
theorem weil_smul_periodEval (w : weil K) (f) : w.1 • io Λ R f = io Λ R (dil Λ (recip w) f) := by rw [periodEval_apply, ← Per.map_act, smul_iota_gen, periodEval_apply]
theorem periodEval_mem_invariants (f) : io Λ R f ∈ Inv K R := mem_inv.2 fun w h => (weil_smul_periodEval w f).trans (congrArg _ (by ext; simp [h]))
variable (R) in
theorem hasSum_periodEval (f) : HasSum (fun a => algebraMap _ R (cf a f) • pm Λ R (df a 0)) (io Λ R f) := by
  have : HasSum (fun a => cf a f • pm Λ ℂ_[p] (df a 0)) (iota _ (gen Λ).1 f) := tendsto_per.2 fun J => by
    simpa [HasSum, pm, xm_df_eq_div] using hasSum_iota (gen Λ).1 J f
  simpa [Function.comp_def, pm, scalarMap_eq_algebraMap, periodEval_apply] using this.map _ (Per.continuous_map (isHom_scalarMap p R))

theorem annulusAction_res_of_mem_reciprocityKer {g} (h : g ∈ reciprocityKer K) (x : Blk.Per p R) : Ann.ia g (Per.res J x) = Per.res J (g • x) := by
  rw [Ann.annulusAction_eq_of_deg_zero (mem_inertia.1 (reciprocityKer_le_inertia h)).2, Ann.act_res]
theorem res_fixed {x} (h : x ∈ Inv K R) (J) : ∀ g ∈ reciprocityKer K, Ann.ia g (Per.res J x) = Per.res J x := fun g k => by rw [annulusAction_res_of_mem_reciprocityKer k, h g k]

variable (Λ) in
theorem mem_clSpan {x : Ann p R J} (h : ∀ g ∈ reciprocityKer K, Ann.ia g x = x) : x ∈ Tate.clSpan R fun q => Per.res J (pm Λ R q) := by
  obtain ⟨c, c1, pc, H⟩ := norm_iota_sub_teichmuller_le Λ.B1.D (gen Λ) J K
  have c0 := Ser.norm_p_pos.trans_le pc
  obtain ⟨θ, t0, t1⟩ := exists_between c1
  obtain ⟨k, k1, hk⟩ := exists_gaussWeight_le_mul p J ((one_lt_div c0).2 t0)
  have cl : IsClosed (Tate.clSpan R fun q => Per.res J (pm Λ R q) : Set (Ann p R J)) := isClosed_closure
  refine cl.closure_subset (Tate.mem_closure_of_fixed (reciprocityKer_le_cycKer K) _ (fun s hs g hg => ?_) t1 (fun y hy => ?_) h)
  · exact ContinuousLinearMap.eqOn_closure_span (f := Ann.annulusActionCLM g) (g := .id R _) (Set.forall_mem_range.2 fun q => res_fixed (periodMonomial_mem_invariants q) J g hg) hs
  obtain rfl | y0 := eq_zero_or_norm_pos y
  · exact ⟨0, by simp⟩
  have r0 := rd_point_pos (gen Λ); have r1 := radius_lt_one₃ (gen Λ)
  obtain ⟨q, q1, q2⟩ := exists_btwn p (Real.logb_lt_logb_of_base_lt_one r0 r1 y0 (lt_mul_left y0 k1))
  rw [Real.logb_lt_iff_lt_rpow_of_base_lt_one r0 r1 (by positivity), ← norm_xiMonomial] at q1
  rw [Real.lt_logb_iff_rpow_lt_of_base_lt_one r0 r1 y0, ← norm_xiMonomial] at q2
  have le : ‖y / xm Λ q‖ ≤ 1 := by rw [norm_div, div_le_one (norm_xm_pos q)]; exact q2.le
  obtain ⟨a, a1, a2⟩ := graph_right le
  obtain ⟨f, f1, f2⟩ := exists_value Λ ((graph_norm a1 prime_inv_lt_one.le).1 le) fun g hg =>
    a2 g (mem_inertia.1 (reciprocityKer_le_inertia hg)).2 (by rw [div_eq_mul_inv, smul_mul', smul_inv'', hy g hg, reciprocityKer_smul_xiMonomial hg])
  obtain ⟨z, z1, z2⟩ := mem_graph.1 a1
  have e := Hol.ev_mk (Disc.mem_hol f1)
  replace H := H (Hol.mk _ f) (by simpa only [e]) z (by rwa [e, f2, np])
  rw [z1, ← Per.period_res_teichmuller, ← map_sub] at H
  refine ⟨Per.res J (io Λ R (Hol.mk _ f) * pm Λ R q), cl.mem_of_tendsto (((hasSum_periodEval R _).mul_right _).map _ (Per.continuous_res J))
    (.of_forall fun s => Submodule.sum_mem _ fun a _ => ?_), ?_⟩
  · rw [Function.comp, smul_mul_assoc, ← periodMonomial_add, map_smul]
    exact Submodule.smul_mem _ _ (subset_closure (Submodule.subset_span ⟨_, rfl⟩))
  have := norm_mul_le_of_le ((norm_map_le (R := R) _).trans H) ((Ann.norm_teichmuller_le_gw _).trans (hk _ _ q1.le))
  rwa [map_sub, map_sub, Per.map_teichmuller_of_isHom, Per.period_res_teichmuller, sub_mul, ← map_mul, div_mul_cancel₀ _ (norm_pos_iff.1 (norm_xm_pos q)), ← mul_assoc,
    mul_div_cancel₀ _ c0.ne', ← Per.period_res_teichmuller (xm Λ q), ← map_mul, norm_sub_rev] at this

variable (Λ) in
theorem exists_laurentPolynomial_approx {x : Ann p R J} (h : ∀ g ∈ reciprocityKer K, Ann.ia g x = x) (e0 : 0 < ε) : ∃ z ∈ LaurentPolynomials Λ R, ‖Per.res J z - x‖ < ε := by
  obtain ⟨z, m, b⟩ := Metric.mem_closure_iff.1 (mem_clSpan Λ h) ε e0
  obtain ⟨z, a, rfl⟩ : z ∈ (LaurentPolynomials Λ R).map (Per.res J).toLinearMap := by rwa [LaurentPolynomials, Submodule.map_span, ← Set.range_comp]
  exact ⟨z, a, (dist_eq_norm' _ _).symm.trans_lt b⟩

theorem exists_interval_exhaustion : ∃ (E : ℕ → Ivl) (e : ℕ → ℝ), Monotone E ∧ (∀ n, 0 < e n) ∧ ∀ J, ∀ ε > 0, ∀ᶠ n in atTop, J ≤ E n ∧ e n < ε := by
  obtain ⟨E, -, m, t, -⟩ := FrobeniusEquationRadii.exists_exhaust 0 one_pos
  exact ⟨E, _, m, fun _ => Nat.one_div_pos_of_nat, fun J ε h => (t.eventually_ge_atTop J).and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const h)⟩

variable (Λ) in
@[elab_as_elim] theorem inv_ind {P : Blk.Per p R → Prop} {x} (h : x ∈ Inv K R) (cl : IsClosed {x | P x}) (mon : ∀ (r : R) q, P (r • pm Λ R q))
    (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  obtain ⟨E, e, -, e0, H⟩ := exists_interval_exhaustion
  choose z a b using fun n => exists_laurentPolynomial_approx Λ (res_fixed h (E n)) (e0 n)
  refine cl.mem_of_tendsto (f := z) (b := atTop) (tendsto_per.2 fun J => Metric.tendsto_nhds.2 fun ε h => (H J ε h).mono fun n k => ?_) (.of_forall fun n => ?_)
  · simp only [dist_eq_norm, ← map_sub] at b ⊢; exact (norm_res_le k.1 _).trans_lt ((b n).trans k.2)
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (a n)
  exact e ▸ Finset.sum_induction _ P add (by simpa using mon 0 0) fun _ _ => mon _ _

variable (R y) in
theorem exists_val : ∃ v : Blk.Per p R →L[R] R, (∀ q, v (pm Λ R q) = algebraMap _ _ (ym y q)) ∧ ∀ x ∈ Inv K R, ‖v x‖ ≤ ‖Per.res (.pure (lr y)) x‖ := by
  have pos (q) := Real.rpow_pos_of_pos (norm_xm_pos (Λ := Λ) q) ((p : ℝ) ^ lr y)
  have O : Tate.Orth R (fun q => Per.res (.pure (lr y)) (pm Λ R q)) _ 1 := ⟨pos, zero_le_one, fun c q => by
    by_cases h : c q = 0
    · simp [h]
    rw [one_mul]
    refine Ann.orthogonal _ (xm Λ) _ (fun a _ b _ e => ?_) (by simp [pm, pos]) c (Finsupp.mem_support_iff.2 h)
    simpa [norm_xiMonomial, Real.rpow_right_inj (rd_point_pos _) (radius_lt_one₃ _).ne] using e⟩
  obtain ⟨P, P1, -⟩ := Tate.exists_proj_cyclotomicKernelInvariants (.pure (lr y)) (1 : ContinuousWeilRep K R Unit) isClosed_reciprocityKer reciprocityKer_le_inertia one_lt_two
  have b (q) : ‖algebraMap _ R (ym y q)‖ ≤ ‖xm Λ q‖ ^ (p : ℝ) ^ lr y * 1 := by simp [norm_pointMonomial]
  obtain ⟨G, e⟩ := O.extend (P := .proj (φ := fun _ => Ann p R (.pure (lr y))) () ∘L Submodule.subtypeL _ ∘L P ∘L .pi fun _ => .id _ _)
    (fun q => congrFun (P1 (fun _ => Per.res _ (pm Λ R q)) fun g h => by ext; simpa [Tate.inertiaTwist_apply] using res_fixed (periodMonomial_mem_invariants (Λ := Λ) (R := R) q) (.pure (lr y)) _ h.2) ())
    (fun x => mem_clSpan Λ fun g h => by simpa [Tate.inertiaTwist_apply] using congrFun ((P fun _ => x).2 ⟨g, reciprocityKer_le_inertia h⟩ ⟨reciprocityKer_le_cycKer K h, h⟩) ()) _ zero_le_one b
  exact ⟨G ∘L ⟨(Per.res _).toLinearMap, Per.continuous_res _⟩, e, fun x h =>
    (O.bound G zero_le_one (fun q => e q ▸ b q) (mem_clSpan Λ (res_fixed h _))).trans (by simp)⟩

variable (y) in
def val : Blk.Per p R →L[R] R := (exists_val R y).choose
@[simp] theorem val_periodMonomial (q) : val y (pm Λ R q) = algebraMap _ _ (ym y q) := (exists_val R y).choose_spec.1 q
variable {x z : Blk.Per p R}
theorem norm_val_le (h : x ∈ Inv K R) (k : lr y ∈ J) : ‖val y x‖ ≤ ‖Per.res J x‖ := ((exists_val R y).choose_spec.2 x h).trans (norm_res_le (Ann.pure_le k) x)

theorem val_mul (h : x ∈ Inv K R) (k : z ∈ Inv K R) : val y (x * z) = val y x * val y z := by
  refine inv_ind Λ h (isClosed_eq (by fun_prop) (by fun_prop)) (fun r a => ?_) fun _ _ a b => by simp only [add_mul, map_add, a, b]
  refine inv_ind Λ k (isClosed_eq (by fun_prop) (by fun_prop)) (fun s b => ?_) fun _ _ a b => by simp only [mul_add, map_add, a, b]
  simp [← periodMonomial_add, ym_add_eq_mul]; ring

@[simp] theorem val_periodEval (f) : val y (io Λ R f) = algebraMap _ _ (Hol.ev _ y.1 f) := ((hasSum_periodEval R f).mapL _).unique <| by
  simpa [Function.comp_def, ym_df_eq_div, Algebra.smul_def (R := ℂ_[p])] using (hasSum_ev f y.1).map _ (continuous_algebraMap ℂ_[p] R)

theorem smul_mem (w : weil K) (h : x ∈ Inv K R) : w.1 • x ∈ Inv K R := mem_inv.2 fun v e => by
  simpa [mul_smul, inv_smul_eq_iff] using mem_inv.1 h (w⁻¹ * v * w) (by simp [e])

theorem val_smul (w : weil K) (h : x ∈ Inv K R) : val y (w.1 • x) = val (recip w • y) x := by
  refine inv_ind Λ h (isClosed_eq (by fun_prop) (by fun_prop)) (fun r q => ?_) fun _ _ a b => by simp only [smul_add, map_add, a, b]
  obtain ⟨a, b, rfl⟩ := exists_df q
  have e : pm Λ R (df a b) * io Λ R (tt _ b) = io Λ R (tt _ a) := by
    simp only [periodEval_apply, iota_tt, Per.map_teichmuller_of_isHom]
    rw [pm, ← map_mul, xm_df_eq_div, div_mul_cancel₀ _ (character_apply_ne_zero₂ (rd_point_pos (gen Λ)) norm_xi b)]
  have := val_mul (y := y) (R := R) (smul_mem w (periodMonomial_mem_invariants (Λ := Λ) (df a b))) (smul_mem w (periodEval_mem_invariants (tt Λ.B1.D b)))
  rw [← smul_mul', e] at this
  simp only [weil_smul_periodEval, val_periodEval, ev_dil, ev_tt, show (recip w : K) • y.1 = (recip w • y).1 from rfl] at this
  rw [smul_comm, map_smul _ r, map_smul _ r, val_periodMonomial, ym_df_eq_div, div_eq_mul_inv, map_mul, this, mul_assoc, ← map_mul,
    mul_inv_cancel₀ (character_apply_ne_zero₂ (rd_point_pos _) (norm_addChar _) b), map_one, mul_one]

theorem val_map (φ : R →A[ℂ_[p]] S) (k : IsHom p φ.toRingHom) (h : x ∈ Inv K R) : val y (Per.map k x) = φ (val y x) := by
  refine inv_ind Λ h (isClosed_eq (by fun_prop) (by fun_prop)) (fun r q => ?_) fun _ _ a b => by simp only [map_add, a, b]
  rw [Per.map_smul, show Per.map k (pm Λ R q) = pm Λ S q from Per.map_teichmuller_of_isHom ..]
  simp [AlgHomClass.commutes]

variable (Λ R J) in
theorem exists_max : ∃ J' : Ivl, ∀ x ∈ Inv K R, ∀ ε > 0, (∀ y : Pts Λ, lr y ∈ J' → ‖val y x‖ ≤ ε) → ‖Per.res J x‖ ≤ ε := by
  obtain ⟨I, le, ⟨u, hu⟩, v, hv⟩ : ∃ I, J ≤ I ∧ (∃ y : Pts Λ, lr y = I.fst) ∧ ∃ y : Pts Λ, lr y = I.snd :=
    ⟨⟨(⌊J.fst⌋, ⌈J.snd⌉), (Int.floor_le _).trans (J.2.trans (Int.le_ceil _))⟩, ⟨Int.floor_le _, Int.le_ceil _⟩, exists_lr Λ _, exists_lr Λ _⟩
  refine ⟨I, fun x hx ε e0 h => (norm_res_le le x).trans ?_⟩
  obtain ⟨z, a, b⟩ := exists_laurentPolynomial_approx Λ (res_fixed hx I) e0
  replace h (y : Pts Λ) (k) : ‖val y z‖ ≤ ε := ultrametric_norm_le_of_eq_add (h y k) ((norm_val_le (sub_mem (mem_invariants_of_mem_laurent a) hx) k).trans (by rw [map_sub]; exact b.le)) (by simp)
  rw [norm_sub_rev] at b
  refine ultrametric_norm_le_of_eq_add b.le ?_ (sub_add_cancel ..).symm
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 a
  rw [Finsupp.sum, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg e0.le fun q hq => ?_
  have (y : Pts Λ) (k : lr y ∈ I) : ‖c q‖ * ‖xm Λ q‖ ^ (p : ℝ) ^ lr y ≤ ε := by
    rw [← norm_pointMonomial, mul_comm]
    refine term_le _ (c.support.notMem_erase q) c fun z e => ?_
    rw [Finset.add_sum_erase _ (fun b => ym z b • c b) hq]
    simpa [Finsupp.sum, Algebra.smul_def (R := ℂ_[p]), mul_comm] using h z (e ▸ k)
  rw [map_smul, pm, Per.period_res_teichmuller]
  refine (Ann.norm_smul_teichmuller_le_gw _ _).trans ?_
  rw [gw, mul_max_of_nonneg _ _ (norm_nonneg _), ← hu, ← hv]
  exact max_le (this u (hu ▸ ⟨le_rfl, I.2⟩)) (this v (hv ▸ ⟨I.2, le_rfl⟩))

end ArtinSoluble.L.BerkovichSpaces.PuncturedDisc₂
