import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.AnnulusSheaf
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Div
open Tilt
set_option linter.unusedSectionVars false

theorem exists_section {A Y : Type} [AddCommGroup A] [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A] [AddCommGroup Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [T2Space Y] (π : A →+ Y) (hπ : Continuous π) (V : ℕ → AddSubgroup A) (anti : Antitone V)
    (small : ∀ U ∈ 𝓝 0, ∃ n, (V n : Set A) ⊆ U) (op : ∀ n, IsOpen (((V n).map π).topologicalClosure : Set Y))
    (top : ∀ y, y ∈ ((V 0).map π).topologicalClosure) : ∃ s : Y → A, Continuous s ∧ ∀ y, π (s y) = y := by
  let W n := ((V n).map π).topologicalClosure
  have (n : ℕ) : ∃ c : Y → A, Continuous c ∧ ∀ y ∈ W n, c y ∈ V n ∧ y - π (c y) ∈ W (n + 1) := by
    have : DiscreteTopology (Y ⧸ W (n + 1)) := QuotientAddGroup.discreteTopology (op _)
    let g (x : V n) : Y ⧸ W (n + 1) := π x
    refine ⟨fun y => (Function.invFun g y).1, ((continuous_of_discreteTopology (f := Function.invFun g)).comp QuotientAddGroup.continuous_mk).subtype_val,
      fun y hy => ⟨Subtype.prop _, QuotientAddGroup.eq_iff_sub_mem.1 (Function.invFun_eq (f := g) ?_).symm⟩⟩
    refine closure_minimal (t := (↑) ⁻¹' Set.range g) ?_ ((isClosed_discrete _).preimage QuotientAddGroup.continuous_mk) hy
    rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  choose c cc hc using this
  let s (n : ℕ) (y : Y) : A := Nat.rec 0 (fun n x => x + c n (y - π x)) n
  have step n y : s (n + 1) y = s n y + c n (y - π (s n y)) := rfl
  have hs n : Continuous (s n) ∧ ∀ y, y - π (s n y) ∈ W n := by
    induction n with
    | zero => exact ⟨continuous_const, fun _ => top _⟩
    | succ n ih => exact ⟨ih.1.add ((cc n).comp (continuous_id.sub (hπ.comp ih.1))), fun y => by rw [step, map_add, ← sub_sub]; exact (hc n _ (ih.2 y)).2⟩
  have uc : UniformCauchySeqOn s atTop .univ := fun u hu => by
    rw [uniformity_eq_comap_nhds_zero] at hu
    obtain ⟨U, hU, sub⟩ := hu
    obtain ⟨n, hn⟩ := small U hU
    have key y : ∀ m ≥ n, s m y - s n y ∈ V n := Nat.le_induction (by simp) fun m h ih => by
      rw [step, add_sub_right_comm]; exact add_mem ih (anti h (hc m _ ((hs m).2 y)).1)
    filter_upwards [(eventually_ge_atTop n).prod_mk (eventually_ge_atTop n)] with m hm y _
    exact sub (hn (by simpa using sub_mem (key y _ hm.2) (key y _ hm.1)))
  choose t ht using fun y => cauchySeq_tendsto_of_complete (uc.cauchySeq (Set.mem_univ y))
  refine ⟨t, (tendstoUniformlyOn_univ.1 (uc.tendstoUniformlyOn_of_tendsto fun y _ => ht y)).continuous (.of_forall fun n => (hs n).1), fun y => ?_⟩
  refine (sub_eq_zero.1 (tendsto_nhds_unique (((hπ.tendsto _).comp (ht y)).const_sub y) ((closed_nhds_basis 0).tendsto_right_iff.2 fun U hU => ?_))).symm
  obtain ⟨n, hn⟩ := small _ (hπ.tendsto' 0 0 (map_zero _) hU.1)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact closure_minimal (Set.image_subset_iff.2 fun x hx => hn (anti hm hx)) hU.2 ((hs m).2 y)

variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R]
  [CompleteSpace R] {J J' : Ivl} {n : ℤ} {s : ℝ}

theorem norm_res_le (h : J' ≤ J) (x : Ann p R J) : ‖Ann.res h x‖ ≤ ‖x‖ := Ann.norm_mor_le _ _ _

theorem tendsto_iff {ι : Type} {l : Filter ι} {x : ι → Per p R} {y} : Tendsto x l (𝓝 y) ↔ ∀ J, Tendsto (fun i => Per.res J (x i)) l (𝓝 (Per.res J y)) :=
  Per.isUniformEmbedding.isEmbedding.tendsto_nhds_iff.trans tendsto_pi_nhds

theorem null {V : Type} [NormedAddCommGroup V] [Module R V] (P : Ann p R J →L[R] V) {v : Per p R} (hv : ‖Per.res J' v‖ < 1) (C C' : ℝ)
    (h : ∀ (k : ℕ) x, ‖P (Per.res J v ^ k * x)‖ ≤ ‖x‖ / C) (h' : ∀ x, ‖P (Per.res J x)‖ ≤ ‖Per.res J' x‖ / C') (x) :
    Tendsto (fun k : ℕ => P (Per.res J v ^ k * x)) atTop (𝓝 0) := by
  refine Ann.dense_res.induction_on x (Equicontinuous.isClosed_setOf_tendsto ?_ continuous_const) fun x => ?_
  · exact Metric.equicontinuous_of_continuity_modulus (· / C) (Continuous.tendsto' (by fun_prop) _ _ (by simp)) _
      fun x y k => by simpa [dist_eq_norm, mul_sub] using h k (x - y)
  · simp only [← map_pow, ← map_mul]
    exact squeeze_zero_norm (fun k => h' _) (by simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hv).mul_const (Per.res J' x)).norm.div_const C')

theorem exists_half {v : Per p R} (S : Set (basis p)) {I₀ I : Ivl} (h₀ : I₀ ≤ J) (h₁ : I ≤ J) (v₀ : ‖Per.res I₀ v‖ ≤ 1) (v₁ : ‖Per.res I v‖ ≤ 1)
    (v₂ : ‖Per.res J' v‖ < 1) (g₁ : ∀ b ∈ S, gw J b.1 ≤ gw I b.1) (g₂ : ∀ b ∈ S, gw J b.1 ≤ gw J' b.1) :
    ∃ Q : Ann p R J →L[R] Ann p R J, ∀ x z, Ann.res h₀ x = (1 - Per.res I₀ v) * z → ∀ b, Ann.coef b (Q x) = S.indicator 1 b * Ann.coef b z := by
  obtain ⟨P, hP, -⟩ := Ann.exists_clm (R := R) (J := J) (M := 1) (S.indicator fun b => Ann.tch R J b.1) fun b =>
    (norm_indicator_le_norm_self _ _).trans (by simpa using Ann.norm_teichmuller_le_gw (R := R) b.1)
  replace hP b x : Ann.coef b (P x) = S.indicator 1 b * Ann.coef b x :=
    Ann.clm_ext (Ann.coef b ∘L P).toLinearMap ((S.indicator 1 b : R) • Ann.coef b).toLinearMap (ContinuousLinearMap.continuous _)
      (ContinuousLinearMap.continuous _) (fun y => by by_cases h : y ∈ S <;> by_cases e : y = b <;> subst_vars <;> simp [hP, Ann.coef_teichmuller, *]) x
  have bd {I} (g : ∀ b ∈ S, gw J b.1 ≤ gw I b.1) x (y : Ann p R I) (e : ∀ b, Ann.coef b y = Ann.coef b x) : ‖P x‖ ≤ ‖y‖ := Ann.norm_le_iff.2 fun b => by
    by_cases h : b ∈ S
    · simpa [hP, h, e] using (mul_le_mul_of_nonneg_left (g b h) (norm_nonneg _)).trans (Ann.coef_le b y)
    · simp [hP, h]
  have pw {I} (h : ‖Per.res I v‖ ≤ 1) (k : ℕ) x : ‖Per.res I v ^ k * x‖ ≤ ‖x‖ :=
    (norm_pow_mul_le _ _ _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h))
  have cr I (x : Per p R) b : Ann.coef b (Per.res J' x) = Ann.coef b (Per.res I x) := by
    rw [← Ann.res_res (le_sup_left (b := I)), ← Ann.res_res (le_sup_right (a := J') (b := I)), Ann.coef_res, Ann.coef_res]
  have le (k : ℕ) x : ‖P (Per.res J v ^ k * x)‖ ≤ ‖x‖ :=
    (bd g₁ _ _ fun b => Ann.coef_res h₁ b _).trans (by simpa using (pw v₁ k _).trans (norm_res_le h₁ x))
  choose Q hQ using fun x => NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (Nat.cofinite_eq_atTop ▸ null P v₂ 1 1 (by simpa) (fun x => by simpa using bd g₂ _ _ (cr J x)) x)
  let L : Ann p R J →ₗ[R] Ann p R J := ⟨⟨Q, fun x y => (hQ _).unique (by simpa [mul_add] using (hQ x).add (hQ y))⟩,
    fun a x => (hQ _).unique (by simpa using (hQ x).const_smul a)⟩
  refine ⟨⟨L, AddMonoidHomClass.continuous_of_bound L 1 fun x => ?_⟩, fun x z e b => ?_⟩
  · rw [one_mul, show L x = _ from (hQ x).tsum_eq.symm]
    exact IsUltrametricDist.norm_tsum_le_of_forall_le (le · x)
  have t := null (Ann.coef b) v₂ _ _ (fun k x => (le_div_iff₀ (gaussWeight_pos (basis_pos b))).2 ((Ann.coef_le b _).trans (pw v₀ k x)))
    (fun x => cr I₀ x b ▸ (le_div_iff₀ (gaussWeight_pos (basis_pos b))).2 (Ann.coef_le b (Per.res J' x))) z
  refine (tendsto_nhds_unique ((Ann.coef b).hasSum (hQ x)).tendsto_sum_nat
    (((t.const_sub (Ann.coef b z)).const_mul (S.indicator 1 b)).congr fun k => ?_)).trans (by simp)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, hP, ← Ann.coef_res h₀ b (_ * x), ← mul_add, ← map_sub, ← map_sub, ← map_add, map_mul, e, map_pow, Ann.res_res]
    congr 2; ring

variable (p n) in
structure Factor where
  c : PadicAlgCl p
  y : Cfl p
  lt : ‖y‖ < 1
  eq : ‖c‖ * ‖y‖ ^ (p : ℝ) ^ (n : ℝ) = 1

namespace Factor
variable (z : Factor p n)
theorem c_ne : z.c ≠ 0 := norm_ne_zero_iff.1 (left_ne_zero_of_mul_eq_one z.eq)
theorem y_ne : z.y ≠ 0 := fun h => right_ne_zero_of_mul_eq_one z.eq (by rw [h, norm_zero, Real.zero_rpow (rad_pos _).ne'])

variable (R)
def u (k : ℤ) : Per p R := algebraMap _ R (z.c ^ k) • Per.tch R (z.y ^ k)
def d : Per p R := 1 - z.u R 1
def ρ (s : ℝ) : ℝ := ‖z.c‖ * ‖z.y‖ ^ (p : ℝ) ^ s

@[simp] theorem u_zero : z.u R 0 = 1 := by simp [u]
theorem u_add (j k) : z.u R (j + k) = z.u R j * z.u R k := by
  simp only [u, zpow_add₀ z.c_ne, zpow_add₀ z.y_ne, map_mul, smul_mul_smul_comm]
theorem u_neg : 1 - z.u R (-1) = -z.u R (-1) * z.d R := by simp [d, mul_sub, ← u_add]; ring
theorem d_dvd (k) : z.d R ∣ z.u R k - 1 := by
  have h (k) : z.d R ∣ z.u R k - 1 ↔ z.d R ∣ z.u R (k + 1) - 1 := dvd_iff_dvd_of_dvd_sub ⟨z.u R k, by rw [u_add, d]; ring⟩
  induction k with
  | zero => simp
  | succ k ih => rwa [← h]
  | pred k ih => rwa [h, sub_add_cancel]

theorem ρ_pos : 0 < z.ρ s := by have := z.c_ne; have := z.y_ne; unfold ρ; positivity
theorem anti : StrictAnti z.ρ := fun _ _ h => mul_lt_mul_of_pos_left
  (Real.rpow_lt_rpow_of_exponent_gt (norm_pos_iff.2 z.y_ne) z.lt (Real.rpow_lt_rpow_of_exponent_lt one_lt_p h)) (norm_pos_iff.2 z.c_ne)
theorem ρ_zpow (k : ℤ) : z.ρ s ^ k = ‖z.c ^ k‖ * ‖z.y ^ k‖ ^ (p : ℝ) ^ s := by
  rw [ρ, mul_zpow, norm_zpow, norm_zpow, Real.rpow_zpow_comm (norm_nonneg _)]

theorem norm_u (k) : ‖Per.res (.pure s) (z.u R k)‖ ≤ z.ρ s ^ k := by
  rw [u, map_smul, Per.period_res_teichmuller, ρ_zpow, ← gw_pure_eq_rpow, ← norm_algebraMap' R (z.c ^ k)]; exact Ann.norm_smul_teichmuller_le_gw _ _

theorem up_le (h : n ≤ s) : ‖Per.res (.pure s) (z.u R 1)‖ ≤ 1 := (z.norm_u R 1).trans (by simpa using (z.anti.antitone h).trans z.eq.le)
theorem up_lt (h : n < s) : ‖Per.res (.pure s) (z.u R 1)‖ < 1 := (z.norm_u R 1).trans_lt (by simpa using (z.anti h).trans_eq z.eq)
theorem down_le (h : s ≤ n) : ‖Per.res (.pure s) (z.u R (-1))‖ ≤ 1 :=
  (z.norm_u R _).trans (by simpa using inv_le_one_of_one_le₀ (z.eq.ge.trans (z.anti.antitone h)))
theorem down_lt (h : s < n) : ‖Per.res (.pure s) (z.u R (-1))‖ < 1 :=
  (z.norm_u R _).trans_lt (by simpa using inv_lt_one_of_one_lt₀ (z.eq.ge.trans_lt (z.anti h)))

theorem small (h : (n : ℝ) ∉ J) : ∃ k, ‖Per.res J (z.u R k)‖ < 1 := by
  obtain h | h := (not_and_or.1 h).imp not_le.1 not_le.1
  · exact ⟨1, by rw [Ann.norm_eq_max, Ann.res_res, Ann.res_res]; exact max_lt (z.up_lt R h) (z.up_lt R (h.trans_le J.2))⟩
  · exact ⟨-1, by rw [Ann.norm_eq_max, Ann.res_res, Ann.res_res]; exact max_lt (z.down_lt R (J.2.trans_lt h)) (z.down_lt R h)⟩

theorem isUnit (h : (n : ℝ) ∉ J) : IsUnit (Per.res J (z.d R)) := (z.small R h).elim fun k h =>
  isUnit_of_dvd_unit (map_dvd _ (z.d_dvd R k)) (by simpa using (isUnit_one_sub_of_norm_lt_one h).neg)

theorem exists_quot (h : (n : ℝ) ∈ J) : ∃ Q : Ann p R J →L[R] Ann p R J,
    ∀ x y, Ann.res (Ann.pure_le h) x = Per.res _ (z.d R) * y → Ann.res (Ann.pure_le h) (Q x) = y := by
  have g {s} (k : J.snd ≤ s) (b : basis p) (h : 1 ≤ ‖b.1‖) : gw J b.1 ≤ gw (.pure s) b.1 := by
    rw [gw_pure_eq_rpow, gw_eq_of_one_le_norm h]; exact Real.rpow_le_rpow_of_exponent_le h (rad_le k)
  have g' {s} (k : s ≤ J.fst) (b : basis p) (h : ¬ 1 ≤ ‖b.1‖) : gw J b.1 ≤ gw (.pure s) b.1 := by
    rw [gw_pure_eq_rpow, gw_eq_of_norm_le_one (le_of_not_ge h)]; exact Real.rpow_le_rpow_of_exponent_ge (basis_pos b) (le_of_not_ge h) (rad_le k)
  obtain ⟨P, hP⟩ := exists_half {b | 1 ≤ ‖b.1‖} (Ann.pure_le h) (Ann.pure_le ⟨J.2, le_rfl⟩) (z.up_le R le_rfl) (z.up_le R h.2)
    (z.up_lt R (h.2.trans_lt (lt_add_one _))) (g le_rfl) (g (by simp))
  obtain ⟨Q, hQ⟩ := exists_half {b | 1 ≤ ‖b.1‖}ᶜ (Ann.pure_le h) (Ann.pure_le ⟨le_rfl, J.2⟩) (z.down_le R le_rfl) (z.down_le R h.1)
    (z.down_lt R ((sub_one_lt _).trans_le h.1)) (g' le_rfl) (g' (by simp))
  refine ⟨P + Q ∘L ⟨.mulLeft R (Per.res J (-z.u R (-1))), continuous_const_mul _⟩, fun x y e => Ann.coef_ext fun b => ?_⟩
  rw [Ann.coef_res, ContinuousLinearMap.add_apply, map_add, hP x y (by simpa [d] using e), ContinuousLinearMap.comp_apply, hQ _ y, ← add_mul, Set.indicator_self_add_compl_apply]
  · exact one_mul _
  · rw [← map_one (Per.res _), ← map_sub, u_neg, map_mul, mul_assoc, ← e, ← Ann.res_res (Ann.pure_le h)]; exact map_mul _ _ x

def Moves (J : Ivl) (C : ℝ) : Prop := ∀ b : basis p, ∃ k, ‖Per.res J (z.u R k * Per.tch R b.1)‖ ≤ C * gw (.pure n) b.1

theorem exists_moves (J : Ivl) : ∃ C > 0, z.Moves R J C := by
  have y0 := norm_pos_iff.2 z.y_ne
  refine ⟨gw J z.y⁻¹, gaussWeight_pos (by simpa using z.y_ne), fun b => ?_⟩
  obtain ⟨k, h1, h2⟩ := exists_mem_Ico_zpow (basis_pos b) ((one_lt_inv₀ y0).2 z.lt)
  rw [inv_zpow, inv_le_iff_one_le_mul₀' (by positivity), ← norm_zpow] at h1
  rw [zpow_add_one₀ (by positivity), inv_zpow, lt_inv_mul_iff₀ (by positivity)] at h2
  refine ⟨k, ?_⟩
  rw [u, smul_mul_assoc, ← map_mul, map_smul, Per.period_res_teichmuller, mul_comm (gw _ _)]
  refine (Ann.norm_smul_teichmuller_le_gw _ _).trans (mul_le_mul ?_ (gaussWeight_mono (by simpa using h2.le)) (gaussWeight_nonneg₂ _) (gaussWeight_nonneg₂ _))
  refine (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_rpow h1 (rad_pos (p := p) n).le)).trans_eq ?_
  rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ← mul_assoc, norm_algebraMap', ← ρ_zpow, ρ, z.eq, one_zpow, one_mul, gw_pure_eq_rpow]

theorem moves (h : (n : ℝ) ∉ J) {C : ℝ} (hC : 0 < C) : z.Moves R J C := fun b => by
  obtain ⟨k, hk⟩ := z.small R h
  have e (j : ℕ) : z.u R (j * k) = z.u R k ^ j := by induction j <;> simp [add_mul, u_add, pow_succ, *]
  obtain ⟨j, hj⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hk).mul_const (Ann.tch R J b.1)).norm.eventually_le_const
    (lt_of_eq_of_lt (by simp) (mul_pos hC (gaussWeight_pos (J := .pure n) (basis_pos b))))).exists
  exact ⟨j * k, by rwa [e, map_mul, map_pow, Per.period_res_teichmuller]⟩
end Factor

def Splits (T : Set ℤ) (z : ∀ n, Factor p n) (l : Per p R) : Prop :=
  ∀ J : Ivl, ∃ S : Finset ℤ, (∀ n : ℤ, (n : ℝ) ∈ J → (n ∈ S ↔ n ∈ T)) ∧ Associated (∏ n ∈ S, Per.res J ((z n).d R)) (Per.res J l)

namespace Splits
variable {T : Set ℤ} {z : ∀ n, Factor p n} {l x : Per p R} (h : Splits T z l)

variable (R z n) in
theorem single : Splits {n} z ((z n).d R) := fun _ => ⟨{n}, by simp, .of_eq (by simp)⟩

include h

theorem assoc (S : Finset ℤ) (hS : ∀ n : ℤ, (n : ℝ) ∈ J → (n ∈ S ↔ n ∈ T)) : Associated (∏ n ∈ S, Per.res J ((z n).d R)) (Per.res J l) := by
  classical
  have key (S : Finset ℤ) : Associated (∏ n ∈ S, Per.res J ((z n).d R)) (∏ n ∈ S with ((n : ℤ) : ℝ) ∈ J, Per.res J ((z n).d R)) := by
    rw [Finset.prod_filter]
    refine Associated.prod _ _ _ fun n _ => ?_
    split_ifs with k
    exacts [.rfl, associated_one_iff_isUnit.2 ((z n).isUnit R k)]
  obtain ⟨S', hS', a⟩ := h J
  exact (key S).trans (.trans (.of_eq (Finset.prod_congr (by grind) fun _ _ => rfl)) ((key S').symm.trans a))

theorem isUnit (k : ∀ n ∈ T, (n : ℝ) ∉ J) : IsUnit (Per.res J l) := (h.assoc ∅ (by grind)).isUnit (by simp)

theorem assoc_one (hn : n ∈ T) (k : ∀ m ∈ T, (m : ℝ) ∈ J → m = n) : Associated (Per.res J ((z n).d R)) (Per.res J l) := by
  simpa using h.assoc (J := J) {n} (by grind)

theorem circle (hn : n ∈ T) : Associated (Per.res (.pure n) ((z n).d R)) (Per.res (.pure n) l) := h.assoc_one hn (by simp +contextual)

theorem retraction (J : Ivl) : ∃ q : Ann p R J →L[R] Ann p R J, ∀ x, q (Per.res J l * x) = x := by
  let M : Submonoid (Ann p R J) := ⟨⟨{a | ∃ q : Ann p R J →L[R] Ann p R J, ∀ x, q (a * x) = x},
    fun ⟨q, a⟩ ⟨r, b⟩ => ⟨r ∘L q, by simp [mul_assoc, a, b]⟩⟩, 1, by simp⟩
  have un (u : (Ann p R J)ˣ) : u.1 ∈ M := ⟨⟨.mulLeft R u⁻¹.1, continuous_const_mul _⟩, u.inv_mul_cancel_left⟩
  obtain ⟨S, -, u, e⟩ := h J
  rw [← e]
  refine M.mul_mem (prod_mem fun n _ => ?_) (un u)
  by_cases k : (n : ℝ) ∈ J
  · exact ((z n).exists_quot R k).imp fun Q hQ x => Ann.res_injective _ (hQ _ _ (by simp))
  · exact un ((z n).isUnit R k).unit

theorem cancel {x y : Ann p R J} (e : Per.res J l * x = Per.res J l * y) : x = y := (h.retraction J).elim fun q k => by rw [← k x, e, k]

theorem isClosedEmbedding : IsClosedEmbedding fun x : Per p R => l * x := by
  choose q hq using h.retraction
  refine (IsUniformInducing.of_comp (g := fun x J => q J (Per.res J x))
    (uniformContinuous_addMonoidHom_of_continuous (f := AddMonoidHom.mulLeft l) (continuous_const_mul l))
    (uniformContinuous_pi.2 fun J => (q J).uniformContinuous.comp (uniformContinuous_addMonoidHom_of_continuous (Per.continuous_res J)))
    ?_).isUniformEmbedding.isClosedEmbedding
  simpa [Function.comp_def, hq] using (Per.isUniformEmbedding (p := p) (R := R)).1

theorem ann_dvd {x : Ann p R J} (k : ∀ n ∈ T, ∀ hn : (n : ℝ) ∈ J, Per.res _ l ∣ Ann.res (Ann.pure_le hn) x) : Per.res J l ∣ x := by
  obtain ⟨S, hS, a⟩ := h J
  replace k n (m : n ∈ S) hn := (h.circle ((hS n hn).1 m)).dvd.trans (k n ((hS n hn).1 m) hn)
  refine a.symm.dvd.trans ?_
  clear a hS
  induction S using Finset.induction with
  | empty => simp
  | insert n S hn ih =>
    obtain ⟨x, rfl⟩ := ih fun n m => k n (by simp [m])
    rw [Finset.prod_insert hn, mul_comm]
    refine mul_dvd_mul_left _ (by_cases (fun m => ?_) fun m => ((z n).isUnit R m).dvd)
    have := k n (by simp) m
    simp only [map_mul, map_prod, Ann.res_res] at this
    obtain ⟨y, e⟩ := (IsUnit.prod_iff.2 fun i hi => (z i).isUnit R (by simpa using ne_of_mem_of_not_mem hi hn)).dvd_mul_left.1 this
    obtain ⟨Q, hQ⟩ := (z n).exists_quot R m
    exact ⟨Q x, Ann.res_injective (Ann.pure_le m) (by rw [map_mul, hQ x y e, e, Ann.res_res])⟩

theorem dvd (k : ∀ n ∈ T, Per.res (.pure n) l ∣ Per.res (.pure n) x) : l ∣ x := by
  choose y hy using fun J => h.ann_dvd (x := Per.res J x) fun n m _ => by simpa using k n m
  obtain ⟨w, hw⟩ := Per.exists_of_compatible y fun J J' le => h.cancel (by rw [← hy, ← Ann.res_res le l, ← map_mul, ← hy, Ann.res_res])
  exact ⟨w, Per.res_injective (.pure 0) (by rw [map_mul, hw, hy])⟩

theorem isClosed_span (J) : IsClosed (Ideal.span {Per.res J l} : Set (Ann p R J)) := by
  obtain ⟨q, hq⟩ := h.retraction J
  convert Function.LeftInverse.isClosed_range hq q.2 (continuous_const_mul _) using 1
  ext; simp [Ideal.mem_span_singleton', mul_comm]

theorem exists_cofactor (n : ℤ) : Per.res (.pure n) l ∣ Per.res _ ((z n).d R) ∧
    ∃ e : Per p R, IsUnit (Per.res (.pure n) e) ∧ ∀ m ≠ n, Per.res (.pure m) l ∣ Per.res _ e := by
  by_cases hn : n ∈ T
  · have a := h.circle hn
    obtain ⟨e, rfl⟩ := (single R n z).dvd (x := l) (by simpa using a.dvd)
    refine ⟨a.symm.dvd, e, a.elim fun u k => ⟨u, (single R n z).cancel (by rw [k, map_mul])⟩, fun m k => ?_⟩
    rw [map_mul, ((z n).isUnit R (by simpa using k.symm)).mul_left_dvd]
  · have := h.isUnit (J := .pure n) fun m k => by simpa using ne_of_mem_of_not_mem k hn
    exact ⟨this.dvd, l, this, fun _ _ => dvd_rfl⟩

theorem interpolate : ∃ s : (∀ d : ℤ, Ann p R (.pure d)) → Per p R, Continuous s ∧
    ∀ y (d : ℤ), Per.res (.pure d) l ∣ Per.res (.pure d) (s y) - y d := by
  have (d : ℤ) : ∃ (Y : Type) (_ : NormedCommRing Y) (q : Ann p R (.pure d) →+* Y), IsOpenQuotientMap q ∧ ∀ x, q x = 0 ↔ Per.res _ l ∣ x :=
    have := h.isClosed_span (.pure d)
    ⟨_ ⧸ Ideal.span {Per.res (.pure d) l}, inferInstance, Ideal.Quotient.mk _, QuotientRing.isOpenQuotientMap_mk _, Ideal.Quotient.eq_zero_iff_dvd _⟩
  choose Y _ q oq hq using this
  let π : Per p R →+ ∀ d, Y d := .mk' (fun x d => q d (Per.res _ x)) fun _ _ => by ext; simp
  let I (k : ℕ) : Ivl := ⟨(-k, k), by simp⟩
  let V (k : ℕ) : AddSubgroup (Per p R) :=
    { carrier := {x | k * ‖Per.res (I k) x‖ ≤ 1}
      zero_mem' := by simp
      neg_mem' := by simp
      add_mem' {x y} a b := by
        grw [Set.mem_setOf, map_add, IsUltrametricDist.norm_add_le_max, mul_max_of_nonneg _ _ k.cast_nonneg]; exact max_le a b }
  have anti : Antitone V := fun j k le x hx => le_trans (mul_le_mul (Nat.cast_le.2 le)
    (by simpa using norm_res_le (J' := I j) ⟨by simpa [I], by simpa [I]⟩ (Per.res (I k) x)) (norm_nonneg _) k.cast_nonneg) hx
  let G k := ((V k).map π).topologicalClosure
  have sum {k} {ι : Type} {f : ι → _} {y} (h : HasSum f y) (m : ∀ i, f i ∈ G k) : y ∈ G k :=
    isClosed_closure.mem_of_tendsto h (.of_forall fun _ => (G k).sum_mem fun i _ => m i)
  have all {k} {y : ∀ d, Y d} : (∀ d, Pi.single d (y d) ∈ G k) → y ∈ G k :=
    sum (Pi.hasSum.2 fun d => by simpa using hasSum_single (f := fun i => Pi.single i (y i) d) d fun i h => by simp [h])
  have key (k : ℕ) (d : ℤ) : ∃ M, ∀ C > 0, (z d).Moves R (I k) C → ∀ y, k * M * C * ‖y‖ ≤ 1 → Pi.single d (q d y) ∈ G k := by
    obtain ⟨dv, e, ⟨u, hu⟩, he⟩ := h.exists_cofactor d
    refine ⟨‖Per.res (I k) e‖ * ‖u⁻¹.1‖, fun C C0 hC y hy => ?_⟩
    rw [← u.mul_inv_cancel_left y]
    refine sum ((((Ann.hasSum_coef _).mul_left _).map (q d) (oq d).continuous).map (AddMonoidHom.single Y d) (continuous_single d)) fun b => ?_
    obtain ⟨j, hj⟩ := hC b
    refine subset_closure ⟨e * Ann.coef b (u⁻¹.1 * y) • ((z d).u R j * Per.tch R b.1), le_trans ?_ hy, funext fun m => ?_⟩
    · grw [map_mul, norm_mul_le, map_smul, norm_smul_le, hj, mul_left_comm _ C, Ann.coef_le, norm_mul_le]
      exact le_of_eq (by ring)
    obtain rfl | ne := eq_or_ne m d
    · have : q m (Per.res _ ((z m).u R j)) = 1 := by simpa [sub_eq_zero] using (hq m _).2 (dv.trans (map_dvd _ ((z m).d_dvd R j)))
      simp [π, Algebra.smul_def, this, hu]
    · simp [π, Algebra.smul_def, (hq m _).2 (he m ne), ne]
  choose M hM using key
  choose C C0 hC using fun k d => (z d).exists_moves R (I k)
  suffices H : ∃ s : _ → Per p R, Continuous s ∧ ∀ y, π (s y) = y from H.elim fun s hs =>
    ⟨fun y => s fun d => q d (y d), hs.1.comp (.piMap fun d => (oq d).continuous), fun y d =>
      (hq d _).1 (by rw [map_sub, sub_eq_zero]; exact congrFun (hs.2 _) d)⟩
  refine exists_section π (continuous_pi fun d => (oq d).continuous.comp (Per.continuous_res _)) V anti (fun U hU => ?_) (fun k => ?_) fun y => all fun d => ?_
  · by_contra! H
    choose x h1 h2 using fun k => Set.not_subset.1 (H k)
    suffices Tendsto x atTop (𝓝 0) from (this.eventually hU).exists.elim h2
    refine tendsto_iff.2 fun J => ?_
    rw [map_zero]
    refine squeeze_zero_norm' ?_ tendsto_one_div_atTop_nhds_zero_nat
    have t := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    filter_upwards [t 0, t (-J.fst), t J.snd] with k k0 k1 k2
    simpa using (norm_res_le (J' := J) ⟨neg_le.1 k1.le, k2.le⟩ _).trans ((le_div_iff₀' k0).2 (h1 k))
  · have (d : ℤ) : ∀ᶠ y in 𝓝 (0 : Y d), Pi.single d y ∈ G k := by
      rw [← map_zero (q d), ← (oq d).map_nhds_eq, eventually_map]
      exact ((tendsto_norm_zero.const_mul _).eventually_le_const (by simp)).mono (hM k d _ (C0 k d) (hC k d))
    refine (G k).isOpen_of_mem_nhds (g := 0) ?_
    filter_upwards [(Set.finite_Icc (-k : ℤ) k).eventually_all.2 fun d _ => ((continuous_apply d).tendsto 0).eventually (this d)] with y hy
    refine all fun d => by_cases (hy d) fun hd => ?_
    obtain ⟨x, hx⟩ := (oq d).1 (y d)
    obtain ⟨C, C0, hC⟩ := ((((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (k * M k d)).mul_const ‖x‖).eventually_le_const (u := 1) (by simp)).exists_gt
    exact hx ▸ hM k d C C0 ((z d).moves R (fun (m : -(k : ℝ) ≤ d ∧ (d : ℝ) ≤ k) => hd ⟨mod_cast m.1, mod_cast m.2⟩) C0) x hC
  · obtain ⟨x, hx⟩ := (oq d).1 (y d)
    exact hx ▸ hM 0 d _ (C0 0 d) (hC 0 d) x (by simp)

end Splits
end ArtinSoluble.L.Blk.Div
