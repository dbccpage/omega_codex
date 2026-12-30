import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.UltrametricMatrices
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.OpenStabilisers

open NumberField IsDedekindDomain RamanujanSelberg Matrix Polynomial IsUltrametricDist

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
namespace IwahoriMatrixBounds
open GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem hq : 1 < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds k).1 v)
theorem q0 : 0 < q v := one_pos.trans hq
instance ultra : IsUltrametricDist (v.adicCompletion k) := isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => (((adelic_analysis_basis_statement k).nrm v x).2.2 y).2
theorem nrm {x : v.adicCompletion k} (h : x ≠ 0) : ∃ j : ℤ, ‖x‖ = q v ^ (-j) :=
  ⟨-WithZero.log (Valued.v x), (((adelic_analysis_basis_statement k).nrm v x).2.1 _).1 (by rw [neg_neg, WithZero.exp_log (by simpa using h)])⟩
theorem nrm_unif {ϖ} (h : Unif v ϖ) : ‖ϖ.val‖ = (q v)⁻¹ := by simpa using (((adelic_analysis_basis_statement k).nrm v ϖ.val).2.1 1).1 h
theorem nrm_lt {x : v.adicCompletion k} (h : ‖x‖ < 1) : ‖x‖ ≤ (q v)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simpa using q0.le
  obtain ⟨j, hj⟩ := nrm h0
  rw [hj, zpow_lt_one_iff_right₀ hq] at h
  rw [hj, ← _root_.zpow_neg_one]; exact zpow_le_zpow_right₀ hq.le (by omega)

theorem irr {p} (h : Eis v p) : Irreducible p := by
  obtain ⟨hm, h0, hc⟩ := h
  have B := (adelic_analysis_basis_statement k).nrm v
  have hi : (q v)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  obtain ⟨f, rfl, hd, hf⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (v.adicCompletionIntegers k) _) ((lifts_iff_coeff_lifts p).2 fun i => by
    refine ⟨⟨p.coeff i, (B _).1.1 ?_⟩, rfl⟩
    rcases lt_trichotomy i p.natDegree with h | rfl | h
    exacts [(hc i h).le, by simp [hm.leadingCoeff], by simp [coeff_eq_zero_of_natDegree_lt h]]) hm
  let P : Ideal (v.adicCompletionIntegers k) :=
    { carrier := {x | ‖x.val‖ < 1}
      add_mem' := fun hx hy => (norm_add_le_max _ _).trans_lt (max_lt hx hy)
      zero_mem' := by simp
      smul_mem' := fun c x hx => (norm_mul c.val x.val).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) ((B _).1.2 c.2)).trans_lt hx) }
  have m (x) : x ∈ P ↔ ‖x.val‖ < 1 := .rfl
  simp only [coeff_map, ← hd] at h0 hc
  refine hf.irreducible_iff_irreducible_map_fraction_map.1 (irreducible_of_eisenstein_criterion (P := P) ⟨?_, fun {x y} h => ?_⟩ ?_ (fun i h => hc i (coe_lt_degree.1 h)) ?_ (fun h => ?_) hf.isPrimitive)
  · simp [Ideal.eq_top_iff_one, m]
  · by_contra! c
    simp only [m, not_lt] at c
    exact (one_le_mul_of_one_le_of_one_le c.1 c.2).not_gt ((norm_mul x.val y.val).symm.trans_lt h)
  · simp [m, hf.leadingCoeff]
  · refine hf.degree_pos.2 ?_
    rintro rfl
    exact hi.ne (by simpa using h0.symm)
  · refine (Submodule.mul_induction_on (C := fun x => ‖x.val‖ < (q v)⁻¹) (pow_two P ▸ h) (fun x hx y hy => ?_)
      fun x y hx hy => (norm_add_le_max _ _).trans_lt (max_lt hx hy)).ne h0
    exact (norm_mul x.val y.val).trans_lt ((mul_le_mul_of_nonneg_left (nrm_lt hy) (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left (inv_pos.2 q0) hx))

variable (v n) in
def wt (a : Fin n) : ℝ := q v ^ (a.val - (a.val : ℝ) / n)
variable (v n) in
def T (j : ℤ) : ℝ := q v ^ (-(j : ℝ) / n)
theorem hw (a : Fin n) : 0 < wt v n a := Real.rpow_pos_of_pos q0 _
theorem hT (j) : 0 < T v n j := Real.rpow_pos_of_pos q0 _
theorem T_add (i j) : T v n (i + j) = T v n i * T v n j := by rw [T, T, T, ← Real.rpow_add q0]; congr 1; push_cast; ring
theorem T_neg (i) : T v n (-i) = (T v n i)⁻¹ := by rw [T, T, ← Real.rpow_neg q0.le]; congr 1; push_cast; ring
theorem mem {j g} : g ∈ piI v n j ↔ ‖g.val.det‖ = q v ^ (-j) ∧ Bd (wt v n) (T v n j) g.val := by
  refine and_congr_right' (forall₂_congr fun a b => ?_)
  rw [sz_le hw, wt, wt, T, ← Real.rpow_sub q0, ← Real.rpow_add q0]; congr! 2; ring
theorem one : 1 ∈ piI v n 0 := mem.2 ⟨by simp, by simpa [T] using bd_one hw⟩
theorem mul {i j x y} (hx : x ∈ piI v n i) (hy : y ∈ piI v n j) : x * y ∈ piI v n (i + j) :=
  mem.2 ⟨by rw [Units.val_mul, det_mul, norm_mul, hx.1, hy.1, neg_add, zpow_add₀ q0.ne'], T_add (v := v) i j ▸ bd_mul hw (mem.1 hx).2 (mem.1 hy).2⟩
theorem pow {x} (hx : x ∈ piI v n 1) : ∀ i : ℕ, x ^ i ∈ piI v n i
  | 0 => one
  | i + 1 => by simpa [pow_succ] using mul (pow hx i) hx

variable (hn : 1 ≤ n)
include hn
theorem T_pow (j) : T v n j ^ Fintype.card (Fin n) = q v ^ (-j) := by
  have : (n : ℝ) ≠ 0 := by positivity
  rw [Fintype.card_fin, T, ← Real.rpow_natCast, ← Real.rpow_mul q0.le, div_mul_cancel₀ _ this, ← Real.rpow_intCast, Int.cast_neg]
theorem inv {i x} (hx : x ∈ piI v n i) : x⁻¹ ∈ piI v n (-i) := by
  rw [mem, coe_units_inv, T_neg, det_nonsing_inv, Ring.inverse_eq_inv, norm_inv, hx.1, _root_.zpow_neg _ (-i)]
  exact ⟨rfl, bd_inv hw (mem.1 hx).2 (hT i) (hx.1.trans (T_pow hn i).symm)⟩
theorem dvd {x : v.adicCompletion k} {a b : Fin n} {j} (h : ‖x‖ * (wt v n a / wt v n b) = T v n j) : (n : ℤ) ∣ a.val - b.val - j := by
  obtain ⟨m, hm⟩ := nrm (x := x) (by rintro rfl; exact (hT j).ne (by simpa using h))
  rw [hm, wt, wt, T, ← Real.rpow_intCast, ← Real.rpow_sub q0, ← Real.rpow_add q0, Real.rpow_right_inj q0 hq.ne'] at h
  have : (n : ℝ) ≠ 0 := by positivity
  refine ⟨a.val - b.val - m, Int.cast_injective (α := ℝ) ?_⟩
  field_simp at h; push_cast at h ⊢; linarith
theorem eq_of_dvd {a b : Fin n} (h : (n : ℤ) ∣ a.val - b.val) : a = b :=
  Fin.ext (by have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega); omega)

theorem top (i) : IsCompact (piI v n i) ∧ IsOpen (piI v n i) := by
  have := (s_GodementJacquet_St_lcF k v).1
  have cv : Continuous fun g : AdicGeneralLinear v n => g.val := Units.continuous_val
  have cl : IsClopen (piI v n i) := by
    rw [piI, Set.ofPred_and, Set.ofPred_forall]
    refine .inter ?_ (isClopen_iInter_of_finite fun a => Set.ofPred_forall _ ▸ isClopen_iInter_of_finite fun b => ?_)
    · simpa only [Metric.sphere, dist_zero_right] using! (isClopen_sphere 0 (zpow_pos q0 (-i)).ne').preimage cv.matrix_det
    · simpa only [Metric.closedBall, dist_zero_right] using! (isClopen_closedBall 0 (Real.rpow_pos_of_pos q0 _).ne').preimage (cv.matrix_elem a b)
  have cp (r : Fin n → Fin n → ℝ) : IsCompact {M : Matrix (Fin n) (Fin n) (v.adicCompletion k) | ∀ a b, ‖M a b‖ ≤ r a b} := by
    simpa only [Metric.closedBall, dist_zero_right] using! isCompact_pi_infinite fun a => isCompact_pi_infinite fun b => isCompact_closedBall (0 : v.adicCompletion k) (r a b)
  exact ⟨(Units.isClosedEmbedding_embedProduct.isCompact_preimage ((cp _).prod ((cp _).image MulOpposite.continuous_op))).of_isClosed_subset cl.1
    fun g hg => ⟨hg.2, _, (inv hn hg).2, rfl⟩, cl.2⟩

theorem eis {x} (hx : x ∈ piI v n 1) : Eis v x.val.charpoly := by
  refine ⟨charpoly_monic _, by simpa [det_eq_sign_charpoly_coeff] using hx.1, fun i hi => bd_coeff hw (mem.1 hx).2 (hT 1).le ?_ (by simpa using hi)⟩
  exact Real.rpow_lt_one_of_one_lt_of_neg hq (div_neg_of_neg_of_pos (by simp) (by positivity))

theorem into {x : AdicGeneralLinear v n} (hx : Eis v x.val.charpoly) : ∃ g, g⁻¹ * x * g ∈ piI v n 1 := by
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc.unif_ex v
  obtain ⟨g, hg⟩ := companion hn x (irr hx) ϖ.ne_zero
  have n0 : (0 : ℝ) < n := by positivity
  refine ⟨g, ?_, fun a b => ?_⟩
  · rw [Units.val_mul, Units.val_mul, det_units_conj']; simpa [det_eq_sign_charpoly_coeff] using hx.2.1
  rw [hg, of_apply]; split_ifs with h h'
  · rw [norm_mul, norm_neg, norm_div, norm_pow, norm_pow, nrm_unif hϖ]
    refine (mul_le_mul_of_nonneg_right (nrm_lt (hx.2.2 a (by simp))) (by have := q0 (v := v); positivity)).trans ?_
    rw [← Real.rpow_neg_one, ← Real.rpow_mul_natCast q0.le, ← Real.rpow_mul_natCast q0.le, ← Real.rpow_sub q0, ← Real.rpow_add q0]
    have : -1 ≤ ((a.val : ℝ) - b.val - (1 : ℤ)) / n := by
      rw [le_div_iff₀ n0, ← congrArg (Nat.cast (R := ℝ)) h]; push_cast; linarith [a.val.cast_nonneg (α := ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
  · rw [nrm_unif hϖ, h', ← Real.rpow_neg_one]; exact le_of_eq (by congr 1; simp)
  · exact norm_zero.trans_le (Real.rpow_nonneg q0.le _)

theorem ex {ϖ} (h : Unif v ϖ) : ∃ P ∈ piI v n 1, P ^ n = blockScalarDiagonal n ϖ := by
  have n0 : n ≠ 0 := by omega
  obtain ⟨M, hM⟩ := ex_charpoly (monic_X_pow_sub_C ϖ.val n0) natDegree_X_pow_sub_C
  have c0 : M.charpoly.coeff 0 = -ϖ.val := by simp [hM, n0.symm]
  obtain ⟨g, hg⟩ := into hn (x := .mkOfDetNeZero M (by simp [det_eq_sign_charpoly_coeff, c0])) ⟨charpoly_monic _, (congrArg norm c0).trans (by simpa using nrm_unif h), fun i hi => by
    change ‖M.charpoly.coeff i‖ < 1
    rw [hM, coeff_sub, coeff_X_pow, ite_eq_right (by simpa using hi.ne), coeff_C]; split_ifs
    · simpa [nrm_unif h] using inv_lt_one_of_one_lt₀ (hq (v := v))
    · simp⟩
  refine ⟨_, hg, Units.ext ?_⟩
  have c := aeval_self_charpoly (g.val⁻¹ * M * g.val)
  rw [charpoly_units_conj', hM, map_sub, aeval_X_pow, aeval_C, sub_eq_zero] at c
  simpa [blockScalarDiagonal, algebraMap_eq_diagonal] using! c

theorem rigid {x g} (hx : x ∈ piI v n 1) (hy : g⁻¹ * x * g ∈ piI v n 1) : ∃ j, g ∈ piI v n j := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨a, b, S0, hS⟩ := ex_max (hw (v := v)) g.det_ne_zero
  obtain ⟨e, d, T0, hN⟩ := ex_max (hw (v := v)) g⁻¹.det_ne_zero
  obtain ⟨j, hj⟩ := nrm g.det_ne_zero
  obtain ⟨i, hi⟩ : ∃ i : ℕ, i + b.val = e.val + n := ⟨e.val + n - b.val, by omega⟩
  have h1 := (mem.1 (inv hn (pow hx i))).2
  have eg : ((x ^ i)⁻¹).val * g.val * ((g⁻¹ * x * g) ^ i).val = g.val := by
    rw [← Units.val_mul, ← Units.val_mul, ← inv_inv g, inv_inv g⁻¹, conj_pow]; congr 1; group
  obtain ⟨e', h2, h3⟩ := tight hw (a := a) (b := b) (bd_mul hw h1 hS) (mem.1 (pow hy i)).2 (mul_pos (hT _) S0) (hT _)
    (by rw [eg, T_neg, mul_right_comm, inv_mul_cancel₀ (hT _).ne', one_mul])
  obtain ⟨c, -, h4⟩ := tight hw h1 hS (hT _) S0 h2.ge
  obtain rfl : e' = e := eq_of_dvd hn (by convert (dvd hn h3).add dvd_rfl using 1; omega)
  have h5 := det_eq hw hS hN S0 T0 h4 rfl (fun c hc => eq_of_dvd hn ?_) g.mul_inv
  · refine ⟨j, mem.2 ⟨hj, ?_⟩⟩
    rwa [← (pow_left_inj₀ S0.le (hT j).le Fintype.card_ne_zero).1 (h5.symm.trans (hj.trans (T_pow hn j).symm))]
  have := dvd hn (x := g⁻¹.val c d / g⁻¹.val e' d) (a := c) (b := e') (j := 0) (by
    have := hw (v := v) d; have := hw (v := v) e'
    have : ‖g⁻¹.val e' d‖ ≠ 0 := left_ne_zero_of_mul T0.ne'
    rw [sz, sz] at hc
    rw [norm_div, T, Int.cast_zero, neg_zero, zero_div, Real.rpow_zero]; field_simp at hc ⊢; linarith)
  rwa [sub_zero] at this

end IwahoriMatrixBounds

theorem iwahori_eisenstein_cosets (k : Type) [Field k] [NumberField k] [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties k] : IwahoriCosetRulesAllPlaces k := fun v n hn =>
  have z : piI v n 0 = Steinberg.iwahoriSet₅ v n := by simp [piI, Steinberg.iwahoriSet₅, Steinberg.stab]
  ⟨z, z ▸ IwahoriMatrixBounds.one, fun _ _ _ hx _ => IwahoriMatrixBounds.mul hx, fun _ _ => IwahoriMatrixBounds.inv hn, fun _ => IwahoriMatrixBounds.ex hn, IwahoriMatrixBounds.top hn, fun _ => IwahoriMatrixBounds.eis hn, fun _ => IwahoriMatrixBounds.irr,
    fun _ => IwahoriMatrixBounds.into hn, fun _ hx _ => IwahoriMatrixBounds.rigid hn hx⟩

end GeneralLinearForms.JacquetLanglandsSteinberg
