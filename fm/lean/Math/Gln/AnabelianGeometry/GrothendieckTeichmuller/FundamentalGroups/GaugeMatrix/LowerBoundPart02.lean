import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.Hypotheses
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem rm_rm_eq_rm_mul₂ (v : V) (g h : SL(2, ℤ)) : rm (rm v g) h = rm v (g * h) := by
  ext k
  simp [rm, vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem rm_one_eq_self (v : V) : rm v 1 = v := by
  ext k
  fin_cases k <;> simp [rm, vecMul, dotProduct, Fin.sum_univ_two]

theorem rm_smul_vector (c : ℝ) (v : V) (g : SL(2, ℤ)) : rm (c • v) g = c • rm v g := by
  simp [rm, smul_vecMul]

theorem lat_rm_of_lat {n : ℤ} {v : V} (g : SL(2, ℤ)) (h : Lat n v) : Lat n (rm v g) := by
  intro k
  obtain ⟨a, ha⟩ := h 0
  obtain ⟨b, hb⟩ := h 1
  refine ⟨a * g.1 0 k + b * g.1 1 k, ?_⟩
  simp [rm, vecMul, dotProduct, Fin.sum_univ_two, ha, hb]
  ring

theorem lat_of_lat_rm {n : ℤ} {v : V} (g : SL(2, ℤ)) (h : Lat n (rm v g)) : Lat n v := by
  have := lat_rm_of_lat g⁻¹ h
  rwa [rm_rm_eq_rm_mul₂, mul_inv_cancel, rm_one_eq_self] at this

theorem lat_of_eq_neg {n : ℤ} {v w : V} (h : Lat n v) (e : w = -v) : Lat n w := by
  intro k
  obtain ⟨a, ha⟩ := h k
  exact ⟨-a, by simp [e, ha]⟩

theorem ok_rm_of_ok {K : Type} {w : K → V} (g : SL(2, ℤ)) (h : IsAdmissibleTuple w) : IsAdmissibleTuple fun i => rm (w i) g := by
  refine ⟨fun i H => h.1 i (lat_of_lat_rm g H), fun i j ij =>
    ⟨fun H => (h.2 i j ij).1 (lat_of_lat_rm g ?_), fun H => (h.2 i j ij).2 (lat_of_lat_rm g ?_)⟩⟩
  · simpa [rm, sub_vecMul] using H
  · simpa [rm, add_vecMul] using H

theorem ok_sign_smul_of_ok {K : Type} {w : K → V} (s : K → ℤˣ) (h : IsAdmissibleTuple w) :
    IsAdmissibleTuple fun i => ((s i : ℤ) : ℝ) • w i := by
  refine ⟨fun i H => h.1 i ?_, fun i j ij => ?_⟩
  · rcases Int.units_eq_one_or (s i) with a | a
    · simpa [a] using H
    · exact lat_of_eq_neg H (by simp [a])
  · obtain ⟨h1, h2⟩ := h.2 i j ij
    rcases Int.units_eq_one_or (s i) with a | a <;> rcases Int.units_eq_one_or (s j) with b | b
    · simpa [a, b] using ⟨h1, h2⟩
    · simpa [a, b, ← sub_eq_add_neg] using ⟨h2, h1⟩
    · exact ⟨fun H => h2 (lat_of_eq_neg H (by simp [a, b]; abel)),
        fun H => h1 (lat_of_eq_neg H (by simp [a, b]; abel))⟩
    · exact ⟨fun H => h1 (lat_of_eq_neg H (by simp [a, b]; abel)),
        fun H => h2 (lat_of_eq_neg H (by simp [a, b]; abel))⟩

def linearDeckMap {K : Type} (g : SL(2, ℤ)) (s : K → ℤˣ) : C(X K, X K) where
  toFun z := ⟨(g⁻¹ • z.1.1, fun i => ((s i : ℤ) : ℝ) • rm (z.1.2 i) g), ok_sign_smul_of_ok s (ok_rm_of_ok g z.2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (continuous_pi fun i => ?_)) _
    · exact (continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ (g⁻¹ : SL(2, ℤ)))).comp (continuous_fst.comp continuous_subtype_val)
    · have : Continuous fun a : X K => rm (a.1.2 i) g :=
        Continuous.matrix_vecMul (by fun_prop) continuous_const
      exact this.const_smul ((s i : ℤ) : ℝ)

theorem dk_zero_iff_g2_and_eq_linearDeckMap {K : Type} {x y : X K} {g : SL(2, ℤ)} {s : K → ℤˣ} :
    IsDeckRelated x y g s 0 ↔ G2 g ∧ y = linearDeckMap g s x := by
  have z : ∀ i, (fun k => ((2 * (0 : K → Fin 2 → ℤ) i k : ℤ) : ℝ)) = (0 : V) := fun i => by ext; simp
  simp only [IsDeckRelated, z, add_zero]
  refine and_congr_right fun _ => ⟨fun ⟨a, b⟩ => Subtype.ext (Prod.ext ?_ (funext b)), ?_⟩
  · change _ = g⁻¹ • x.1.1
    rw [a, inv_smul_smul]
  · rintro rfl
    exact ⟨(smul_inv_smul g _).symm, fun _ => rfl⟩

theorem g2_mul_of_g2 {g h : SL(2, ℤ)} (a : G2 g) (b : G2 h) : G2 (g * h) := by
  intro i j
  have e : (g * h).1 - 1 = (g.1 - 1) * h.1 + (h.1 - 1) := by
    simp [sub_mul]
  have := congrFun (congrFun e i) j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply (M := g.1 - 1), Fin.sum_univ_two] at this
  rw [this]
  exact (((a i 0).mul_right _).add ((a i 1).mul_right _)).add (b i j)

theorem one_mem_levelTwo : G2 1 := fun i j => by simp

theorem linearDeckMap_linearDeckMap {K : Type} (g g' : SL(2, ℤ)) (s s' : K → ℤˣ) (x : X K) :
    linearDeckMap g s (linearDeckMap g' s' x) = linearDeckMap (g' * g) (s' * s) x := by
  refine Subtype.ext (Prod.ext ?_ (funext fun i => ?_))
  · change g⁻¹ • g'⁻¹ • x.1.1 = (g' * g)⁻¹ • x.1.1
    rw [_root_.mul_inv_rev, mul_smul]
  · change ((s i : ℤ) : ℝ) • rm (((s' i : ℤ) : ℝ) • rm (x.1.2 i) g') g = (((s' * s) i : ℤ) : ℝ) • rm (x.1.2 i) (g' * g)
    rw [rm_smul_vector, rm_rm_eq_rm_mul₂, smul_smul]
    simp [mul_comm]

def allScalingsAdmissible {K : Type} (w : K → V) : Prop := ∀ r ∈ Set.Ioc (0 : ℝ) 1, IsAdmissibleTuple (r • w)

theorem allScalingsAdmissible_sign_smul_rm {K : Type} (g : SL(2, ℤ)) (s : K → ℤˣ) {w : K → V} (h : allScalingsAdmissible w) :
    allScalingsAdmissible fun i => ((s i : ℤ) : ℝ) • rm (w i) g := fun r hr => by
  have := ok_sign_smul_of_ok s (ok_rm_of_ok g (h r hr))
  convert this using 1
  ext1 i
  simp only [Pi.smul_apply, rm_smul_vector]
  rw [smul_comm]

theorem allScalingsAdmissible_smul {K : Type} {w : K → V} (h : allScalingsAdmissible w) {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    allScalingsAdmissible (c • w) := fun r hr => by
  rw [smul_smul]
  exact h _ ⟨mul_pos hr.1 hc.1, mul_le_one₀ hr.2 hc.1.le hc.2⟩

theorem eq_zero_of_lat_of_norm_lt {n : ℕ} {v : V} (h : Lat n v) (hv : ‖v‖ < n) : v = 0 := by
  ext k
  obtain ⟨m, hm⟩ := h k
  have h1 : |v k| < n := (norm_le_pi_norm v k).trans_lt hv
  rw [hm] at h1 ⊢
  have h2 : |(n : ℤ) * m| < n := by exact_mod_cast h1
  have : m = 0 := by
    by_contra h0
    rw [abs_mul, Nat.abs_cast] at h2
    have := Int.one_le_abs h0
    nlinarith [Int.natCast_nonneg n]
  simp [this]

def dgeLin {K : Type} (w : K → V) : Prop :=
  (∀ i, w i ≠ 0) ∧ ∀ i j, i ≠ j → w i - w j ≠ 0 ∧ w i + w j ≠ 0

theorem lat_zero_vector (n : ℤ) : Lat n 0 := fun _ => ⟨0, by simp⟩

theorem lin_of_ok {K : Type} {w : K → V} (h : IsAdmissibleTuple w) : dgeLin w :=
  ⟨fun i e => h.1 i (e ▸ lat_zero_vector _), fun i j ij =>
    ⟨fun e => (h.2 i j ij).1 (e ▸ lat_zero_vector _), fun e => (h.2 i j ij).2 (e ▸ lat_zero_vector _)⟩⟩

theorem ok_of_lin_of_norm_lt_one {K : Type} {w : K → V} (h : dgeLin w) (hn : ∀ i, ‖w i‖ < 1) : IsAdmissibleTuple w := by
  refine ⟨fun i H => h.1 i (eq_zero_of_lat_of_norm_lt (n := 1) H (by simpa using hn i)), fun i j ij =>
    ⟨fun H => (h.2 i j ij).1 (eq_zero_of_lat_of_norm_lt (n := 2) H ?_),
     fun H => (h.2 i j ij).2 (eq_zero_of_lat_of_norm_lt (n := 2) H ?_)⟩⟩
  · have := norm_sub_le (w i) (w j); have := hn i; have := hn j; push_cast; linarith
  · have := norm_add_le (w i) (w j); have := hn i; have := hn j; push_cast; linarith

theorem lin_map_of_ker_trivial {K : Type} {w : K → V} (h : dgeLin w) (f : V →+ V) (hf : ∀ v, f v = 0 → v = 0) :
    dgeLin fun i => f (w i) :=
  ⟨fun i e => h.1 i (hf _ e), fun i j ij =>
    ⟨fun e => (h.2 i j ij).1 (hf _ (by rw [map_sub]; exact e)),
     fun e => (h.2 i j ij).2 (hf _ (by rw [map_add]; exact e))⟩⟩

theorem lin_smul_of_ne_zero {K : Type} {w : K → V} (h : dgeLin w) {r : ℝ} (hr : r ≠ 0) : dgeLin (r • w) :=
  lin_map_of_ker_trivial h (DistribSMul.toAddMonoidHom V r) fun _ e => (smul_eq_zero.1 e).resolve_left hr

theorem allScalingsAdmissible_of_lin_of_norm_lt_one {K : Type} {w : K → V} (h : dgeLin w) (hn : ∀ i, ‖w i‖ < 1) : allScalingsAdmissible w :=
  fun r hr => ok_of_lin_of_norm_lt_one (lin_smul_of_ne_zero h hr.1.ne') fun i => by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hr.1.le]
    have := hn i
    nlinarith [norm_nonneg (w i), hr.1, hr.2]

variable (e : El) {K : Type} [Finite K]

theorem w_cls_mem_dn_of_allScalingsAdmissible {x y : X K} (p : Path x y) {g s} (hg : G2 g) (hy : y = linearDeckMap g s x)
    (hp : ∀ a, allScalingsAdmissible (p a).1.2) : e.w (cls p) ∈ e.AuxiliaryModuliSubset x :=
  subset_closure ⟨y, p, g, s, dk_zero_iff_g2_and_eq_linearDeckMap.2 ⟨hg, hy⟩, hp, rfl⟩

theorem mul_mem_dn {x : X K} {a b : G (MM K)} (ha : a ∈ e.AuxiliaryModuliSubset x) (hb : b ∈ e.AuxiliaryModuliSubset x) : a * b ∈ e.AuxiliaryModuliSubset x := by
  refine map_mem_closure₂ (f := fun a b : G (MM K) => a * b) continuous_mul ha hb ?_
  rintro _ ⟨y', p', g', s', h', hp', rfl⟩ _ ⟨y, p, g, s, h, hp, rfl⟩
  obtain ⟨hg, rfl⟩ := dk_zero_iff_g2_and_eq_linearDeckMap.1 h
  obtain ⟨hg', rfl⟩ := dk_zero_iff_g2_and_eq_linearDeckMap.1 h'
  refine ⟨_, p.trans (p'.map (linearDeckMap g s).continuous), g' * g, s' * s,
    dk_zero_iff_g2_and_eq_linearDeckMap.2 ⟨g2_mul_of_g2 hg' hg, linearDeckMap_linearDeckMap ..⟩, fun a => ?_, ?_⟩
  · have : (p.trans (p'.map (linearDeckMap g s).continuous)) a ∈ Set.range (p.trans (p'.map (linearDeckMap g s).continuous)) := ⟨a, rfl⟩
    rw [Path.trans_range] at this
    rcases this with ⟨t, ht⟩ | ⟨t, ht⟩ <;> rw [← ht]
    · exact hp t
    · exact allScalingsAdmissible_sign_smul_rm g s (hp' t)
  · simp only [El.w, cls_trans, map_mul, gmap_cls_eq_cls_map]
    congr 1
    exact cls_congr _ _ fun t => (e.cov.fib K _ _).2 ⟨g, s, 0, dk_zero_iff_g2_and_eq_linearDeckMap.2 ⟨hg, rfl⟩⟩

end PadicSections.GrothendieckTeichmullerTheory.R
