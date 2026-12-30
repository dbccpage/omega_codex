import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Weights.SchwartzLift
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsLattice
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.WeightEigenvalues
open Function Filter Topology Matrix _root_.ArtinAllFields.Cx Lc BorelIwasawa
variable {p N m : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {g : GA K N} {v : Pl K}

theorem det_of_near {F : Type} [NormedField F] [IsUltrametricDist F] {y : Matrix (Fin N) (Fin N) F} (h : ∀ i j, ‖(y - 1) i j‖ < 1) :
    (∀ i j, ‖y i j‖ ≤ 1) ∧ ‖y.det‖ = 1 := by
  have near {a b : F} (h : ‖a - b‖ < 1) (e : ‖b‖ = 1) : ‖a‖ = 1 := by
    simpa [e, h.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (h.trans_eq e.symm).ne
  have o : y ∈ Loc.IwahoriGroup₂.order F id := by
    simpa using add_mem (show y - 1 ∈ Loc.IwahoriGroup₂.order F id from ⟨fun i j => (h i j).le, fun i j _ => h i j⟩) (one_mem _)
  exact ⟨o.1, near (Loc.IwahoriGroup₂.det_near o) (by rw [norm_prod]; exact Finset.prod_eq_one fun i _ => near (h i i) (by simp))⟩

theorem mul_inv_upper_part_sub_one_apply_eq_zero {F : Type} [CommRing F] {g u : GL (Fin N) F} (e : ∀ i j, u.val i j = if i ≤ j then g.val i j else 0) {i j : Fin N}
    (h : ∀ k < i, ∀ j, k ≤ j → (g.val - 1) k j = 0) (le : i ≤ j) : ((g * u⁻¹).val - 1) i j = 0 := by
  have z (j) : ((g.val - u.val) * (u.val - 1) : Matrix (Fin N) (Fin N) F) i j = 0 := Matrix.mul_apply.trans <| Finset.sum_eq_zero fun k _ => by
    obtain l | l := le_or_gt i k
    · simp [e, l]
    obtain c | c := le_or_gt k j
    · simp [e, c, sub_eq_zero.1 (h k l j c)]
    · simp [e, c.not_ge, c.ne']
  rw [show (g * u⁻¹).val - 1 = g.val - u.val - (g.val - u.val) * (u.val - 1) * u⁻¹.val by simp [-coe_units_inv, mul_sub, sub_mul], Matrix.sub_apply, mul_apply]
  simp [z, e, le]

def dst (v : Pl K) (g : GA K N) (i j : Fin N) : ℝ := ‖((evG v g).val - 1) i j‖

theorem norm_le_nat (x : Af K) : ArtinSoluble.Z.K.Ad.val v x ≤ v.valuation K m ↔ ‖ev v x‖ ≤ ‖(m : v.adicCompletion K)‖ := by
  rw [Valued.toNormedField.norm_le_iff, ArtinSoluble.Z.K.Ad.val_eq, ← v.valuedAdicCompletion_eq_valuation', ← map_natCast (algebraMap K (v.adicCompletion K))]; rfl

theorem nat_pos (v : Pl K) (m : ℕ) [NeZero m] : 0 < ‖(m : v.adicCompletion K)‖ := by
  rw [norm_pos_iff, ← map_natCast (algebraMap K (v.adicCompletion K)), map_ne_zero]; exact NeZero.ne _

theorem nat_lt (hv : v ∈ wild p K) (dv : p ∣ m) : ‖(m : v.adicCompletion K)‖ < 1 := by
  obtain ⟨q, rfl⟩ := dv
  have := mem_wild.1 (show v ∈ wild (p * q) K by rw [wild, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ hv)
  rw [← v.valuedAdicCompletion_eq_valuation'] at this
  rwa [Valued.toNormedField.norm_lt_one_iff, ← map_natCast (algebraMap K (v.adicCompletion K))]

theorem mem_cong_wild [NeZero m] (dv : p ∣ m) : part (wild p K) g ∈ cong m K N ↔ ∀ v ∈ wild p K, ∀ i j, dst v g i j ≤ ‖(m : v.adicCompletion K)‖ := by
  have e (v) (g : GA K N) (i j) : ‖ev v ((g.val - 1) i j)‖ = dst v g i j := by
    rw [dst, Matrix.sub_apply, Matrix.sub_apply, _root_.map_sub]; congr 2; simp [one_apply]
  simp only [mem_cong, norm_le_nat, e]
  refine ⟨fun h v hv i j => by simpa only [dst, evalGL_part, hv, if_true] using h.2 i j v, fun h => ⟨(mem_cong_one.1 (ExactFreeChains.mem_sph.1 ?_)).2, fun i j v => ?_⟩⟩
  · simp only [sph, Subgroup.mem_iInf, Subgroup.mem_comap, Loc.IwahoriGroup₂.mem_maxCompact_iff_det]
    exact fun v hv => det_of_near fun i j => (h v hv i j).trans_lt (nat_lt hv dv)
  · rw [dst, evalGL_part]; split_ifs with hv; exacts [h v hv i j, by simp]

variable (p N m K) in
def lv : Subgroup (GA K N) := (cong m K N).comap (part (wild p K)) ⊓ (cong p K N).comap (part (wild p K)ᶜ)

theorem mem_level_iff_part_mem_congruence : g ∈ lv p N m K ↔ part (wild p K) g ∈ cong m K N ∧ part (wild p K)ᶜ g ∈ cong p K N := Iff.rfl

theorem part_mem_borel_iff {S} : part S g ∈ borel₂ N K ↔ ∀ v ∈ S, ∀ i j, j < i → (evG v g).val i j = 0 := by
  have e (v) {i j : Fin N} (l : j < i) : ev v ((part S g).val i j) = if v ∈ S then (evG v g).val i j else 0 := by
    rw [show ev v _ = (evG v (part S g)).val i j from rfl, evalGL_part]; split_ifs; exacts [rfl, one_apply_ne l.ne']
  exact ⟨fun h v hv i j l => by simpa only [h l, _root_.map_zero, hv, if_true] using (e v l).symm,
    fun h i j (l : j < i) => ArtinSoluble.Z.K.Ad.ev_ext fun v => by rw [e v l, _root_.map_zero]; exact ite_eq_right_iff.2 (h v · i j l)⟩

variable [NeZero m] (dv : p ∣ m)

include dv in
theorem exists_mul_sub_one_upper_eq_zero (h : g ∈ lv p N m K) (r : ℕ) : ∃ b ∈ lv p N m K ⊓ standardFlagStabilizer p N (wild p K), part (wild p K)ᶜ (g * b) = 1 ∧
    ∀ v ∈ wild p K, ∀ i j, i.1 < r → i ≤ j → ((evG v (g * b)).val - 1) i j = 0 := by
  induction r with
  | zero =>
    refine ⟨(part (wild p K)ᶜ g)⁻¹, ?_, ?_, by simp⟩ <;> simp [mem_level_iff_part_mem_congruence, mem_stb_iff_part_mem, part_part, (mem_level_iff_part_mem_congruence.1 h).2]
  | succ r ih =>
  obtain ⟨b, hb, one, low⟩ := ih
  let y : Mat K N N := .of fun i j => if i ≤ j then (g * b).val i j else 0
  have e (v i j) : y.map (ev v) i j = if i ≤ j then (evG v (g * b)).val i j else 0 := (apply_ite (ev v) ..).trans (by rw [_root_.map_zero]; rfl)
  have near (v) (hv : v ∈ wild p K) (i j) : ‖(y.map (ev v) - 1) i j‖ ≤ ‖(m : v.adicCompletion K)‖ := by
    rw [Matrix.sub_apply, e]; split_ifs with l
    exacts [(mem_cong_wild dv).1 (mem_level_iff_part_mem_congruence.1 (mul_mem h hb.1)).1 v hv i j, by simp [(not_le.1 l).ne']]
  obtain ⟨L, -, rel⟩ := Tr.exists_lift (N := N) (finite_wild (p := p) (K := K))
  obtain ⟨u, off, hu⟩ : ∃ u : GA K N, part (wild p K)ᶜ u = 1 ∧ ∀ v ∈ wild p K, (evG v u).val = y.map (ev v) := by
    have m : y ∈ invOn N (wild p K) := fun v hv => by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, ← norm_ne_zero_iff, (det_of_near fun i j => (near v hv i j).trans_lt (nat_lt hv dv)).2]; simp
    exact ⟨part (wild p K) (L ⟨y, m⟩), by simp [part_part], fun v hv => by rw [evalGL_part, if_pos hv]; exact ((rel ⟨y, m⟩).map hv).symm⟩
  refine ⟨b * u⁻¹, mul_mem hb (inv_mem ⟨mem_level_iff_part_mem_congruence.2 ⟨(mem_cong_wild dv).2 fun v hv => ?_, by simp [off]⟩, mem_stb_iff_part_mem.2 ⟨part_mem_borel_iff.2 fun v hv i j l => ?_, by simp [off]⟩⟩),
    by rw [← mul_assoc, _root_.map_mul, one]; simp [off], fun v hv i j l le => ?_⟩
  · simpa only [dst, hu v hv] using near v hv
  · rw [hu v hv, e, if_neg l.not_ge]
  · rw [← mul_assoc, _root_.map_mul, map_inv]
    exact mul_inv_upper_part_sub_one_apply_eq_zero (hu v hv ▸ e v) (fun k c j => low v hv k j (by omega)) le

variable (p N K) in
theorem exists_torus (n : ℕ) : ∃ t ∈ standardFlagStabilizer p N (wild p K), part (wild p K)ᶜ t = 1 ∧ ∀ v ∈ wild p K, ∀ g i j,
    dst v (t * g * t⁻¹) i j = (‖(p : v.adicCompletion K)‖ ^ j.1 / ‖(p : v.adicCompletion K)‖ ^ i.1) ^ n * dst v g i j := by
  obtain ⟨P, hP⟩ : IsUnit (p : Af K) := by simpa using (NeZero.ne (p : K)).isUnit.map (algebraMap K (Af K))
  refine ⟨part (wild p K) (Cx.diag fun i => ((P ^ i.1) ^ n)⁻¹), part_mem_stb_of_mem_borel (blockTriangular_diagonal _), by simp [part_part], fun v hv g i j => ?_⟩
  have k (t g : GL (Fin N) (v.adicCompletion K)) : (t * g * t⁻¹).val - 1 = t.val * (g.val - 1) * t⁻¹.val := by simp [-coe_units_inv, mul_sub, sub_mul]
  have d (t : Fin N → (Af K)ˣ) : (evG v (Cx.diag t)).val = diagonal fun i => ev v (t i).val := map_diag ..
  rw [dst, _root_.map_mul, _root_.map_mul, map_inv, k, evalGL_part, if_pos hv, ← map_inv, ← map_inv, d, d, mul_diagonal, diagonal_mul, norm_mul, norm_mul, ← dst]
  simp only [Pi.inv_apply, inv_inv, map_units_inv, Units.val_pow_eq_pow_val, hP, _root_.map_pow, _root_.map_natCast, norm_inv, norm_pow]
  ring

include dv in
theorem exists_contr {H : Subgroup (GA K N)} (hH : ∀ g, g ∈ H ↔ g ∈ standardFlagStabilizer p N (wild p K) ∧ ∀ v ∈ wild p K, ∀ i, dst v g i i ≤ ‖(m : v.adicCompletion K)‖) :
    ∃ t, (∀ n, t n ∈ standardFlagStabilizer p N (wild p K)) ∧ Contr H (lv p N m K) t := by
  choose t ht off conj using exists_torus p N K
  have op : IsOpen (lv p N m K : Set (GA K N)) := (isOpen_cong.preimage (continuous_part _)).inter (isOpen_cong.preimage (continuous_part _))
  have lim (M : Pl K → Fin N → Fin N → ℝ) (q : ℕ) [NeZero q] : ∀ᶠ n : ℕ in atTop, ∀ v ∈ wild p K, ∀ i j : Fin N, i < j →
      (‖(p : v.adicCompletion K)‖ ^ j.1 / ‖(p : v.adicCompletion K)‖ ^ i.1) ^ n * M v i j ≤ ‖(q : v.adicCompletion K)‖ := by
    simp only [(finite_wild (p := p) (K := K)).eventually_all, eventually_all]
    exact fun v hv i j l => ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one (pow_pos (nat_pos v p) _)).2
      (pow_lt_pow_right_of_lt_one₀ (nat_pos v p) (nat_lt hv dvd_rfl) l))).mul_const _).eventually_le_const (by rw [zero_mul]; exact nat_pos v q)
  have dg (n v) (hv : v ∈ wild p K) (g i) : dst v (t n * g * (t n)⁻¹) i i = dst v g i i := by
    rw [conj n v hv, div_self (pow_pos (nat_pos v p) _).ne', one_pow, one_mul]
  refine ⟨t, ht, op, (isCompact_cong (p := p)).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ op) fun g h => ?_, fun C c => ?_, fun V hV => ?_⟩
  · rw [← part_mul_compl (wild p K) g]; exact mul_mem (cong_anti dv (mem_level_iff_part_mem_congruence.1 h).1) (mem_level_iff_part_mem_congruence.1 h).2
  · have bd (v i j) : BddAbove ((dst v · i j) '' C) := c.bddAbove_image
      (((ArtinSoluble.Z.K.Ad.continuous_ev v).comp (Units.continuous_val.matrix_elem i j)).sub continuous_const).norm.continuousOn
    choose M hM using bd
    filter_upwards [lim M m] with n lim g mem h
    obtain ⟨b, d⟩ := (hH g).1 h
    refine mem_level_iff_part_mem_congruence.2 ⟨(mem_cong_wild dv).2 fun v hv i j => ?_, by simpa [off] using (mem_stb_iff_part_mem.1 b).2⟩
    obtain l | rfl | l := lt_trichotomy i j
    · rw [conj n v hv]; exact (mul_le_mul_of_nonneg_left (hM v i j ⟨g, mem, rfl⟩) (by positivity)).trans (lim v hv i j l)
    · rw [dg n v hv]; exact d v hv i
    · rw [conj n v hv, dst, Matrix.sub_apply, part_mem_borel_iff.1 (mem_stb_iff_part_mem.1 b).1 v hv i j l]; simp [l.ne']
  obtain ⟨q, ne, le⟩ := hasBasis_cong.mem_iff.1 hV
  have : NeZero q := ⟨ne⟩
  filter_upwards [lim (fun v _ _ => ‖(m : v.adicCompletion K)‖) (p * q)] with n lim x hx
  obtain ⟨b, ⟨hb, st⟩, one, low⟩ := exists_mul_sub_one_upper_eq_zero dv hx N
  obtain ⟨h, rfl⟩ : ∃ h, t n * h * (t n)⁻¹ = b := (MulAut.conj (t n)).surjective b
  have near := (mem_cong_wild dv).1 (mem_level_iff_part_mem_congruence.1 (mul_mem hx hb)).1
  rw [conj_mul] at one low near
  refine ⟨h, (hH h).2 ⟨by simpa [mul_assoc] using mul_mem (mul_mem (inv_mem (ht n)) st) (ht n),
    fun v hv i => dg n v hv h i ▸ (mem_cong_wild dv).1 (mem_level_iff_part_mem_congruence.1 hb).1 v hv i i⟩, hb, le (cong_anti (dvd_mul_left q p) ?_)⟩
  generalize x * h = y at one low near
  rw [← part_mul_compl (wild p K) y, show part (wild p K)ᶜ y = 1 by simpa [off] using one, mul_one, mem_cong_wild (dvd_mul_right p q)]
  intro v hv i j
  have pos := nat_pos v p
  rw [show dst v y i j = (‖(p : v.adicCompletion K)‖ ^ i.1 / ‖(p : v.adicCompletion K)‖ ^ j.1) ^ n * dst v (t n * y * (t n)⁻¹) i j by
    rw [conj n v hv, div_pow, div_pow]; field_simp]
  obtain l | l := le_or_gt i j
  · rw [dst, low v hv i j i.2 l, norm_zero, mul_zero]; exact norm_nonneg _
  · exact (mul_le_mul_of_nonneg_left (near v hv i j) (by positivity)).trans (lim v hv j i l)
end ArtinAllFields.EF.Sh.WeightEigenvalues
