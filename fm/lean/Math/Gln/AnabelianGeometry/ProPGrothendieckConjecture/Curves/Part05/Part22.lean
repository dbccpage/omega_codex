import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.F Module
variable {p : ℕ} [hp : Fact p.Prime]

theorem frobenius_exists_sum_pow_eq_sum_pow_add_p_mul {R ι : Type} [CommRing R] (s : Finset ι) (a : ι → R) : ∃ w, (∑ i ∈ s, a i) ^ p = ∑ i ∈ s, a i ^ p + p * w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [hp.out.ne_zero]⟩
  | insert i s hi ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out (a i) (∑ i ∈ s, a i)
    exact ⟨w + a i * (∑ i ∈ s, a i) * r, by rw [Finset.sum_insert hi, Finset.sum_insert hi, hr, hw]; ring⟩

theorem frobenius_exists_mem_sum_pow_eq_sum_pow_add_p_mul {R ι : Type} [CommRing R] [Fintype ι] (E : Subring R) (a : ι → R) (h : ∀ i, a i ∈ E) : ∃ w ∈ E, (∑ i, a i) ^ p = ∑ i, a i ^ p + p * w := by
  obtain ⟨w, hw⟩ := frobenius_exists_sum_pow_eq_sum_pow_add_p_mul (p := p) Finset.univ fun i => (⟨a i, h i⟩ : E)
  exact ⟨w, w.2, by simpa using congrArg E.subtype hw⟩

variable {Φ M ι : Type} [Field Φ] [Field M] [Algebra Φ M] [Fintype ι]
def dsE (b : Basis ι Φ M) (N : Subring Φ) (h1 : ∀ k, b.repr 1 k ∈ N) (h2 : ∀ i j k, b.repr (b i * b j) k ∈ N) : Subring M where
  carrier := {z | ∀ k, b.repr z k ∈ N}
  one_mem' := h1
  zero_mem' := fun k => by simp
  add_mem' := fun ha hb k => by simpa using add_mem (ha k) (hb k)
  neg_mem' := fun ha k => by simpa using ha k
  mul_mem' := fun {z w} ha hb k => by
    rw [← b.sum_repr z, ← b.sum_repr w, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
    exact sum_mem fun i _ => sum_mem fun j _ => mul_mem (mul_mem (ha i) (hb j)) (h2 i j k)

variable {v : AbsoluteValue M ℝ} (hv : IsNonarchimedean v)
include hv
theorem exists_basis_mem_abv_repr_le (b : Basis ι Φ M) (N : Subfield Φ) (E : Subring M) (hE : ∀ z, z ∈ E ↔ ∀ k, b.repr z k ∈ N) (hb : ∀ l : M →ₗ[Φ] Φ, ∃ C, ∀ z, v (algebraMap _ M (l z)) ≤ C * v z)
    (hval : ∀ z ∈ E, ∃ c ∈ N, v z = v (algebraMap _ M c)) {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (hr : ∀ z ∈ E, v z < 1 → v z ≤ r) :
    ∃ e : Basis ι Φ M, (∀ j, e j ∈ E ∧ v (e j) ≤ 1) ∧ ∀ z ∈ E, ∀ j, e.repr z j ∈ N ∧ v (algebraMap _ M (e.repr z j)) ≤ v z := by
  classical
  have sm : ∀ c ∈ N, ∀ z ∈ E, c • z ∈ E := fun c hc z hz => (hE _).2 fun k => by simpa using mul_mem hc ((hE _).1 hz k)
  have am : ∀ c ∈ N, algebraMap _ M c ∈ E := fun c hc => by rw [Algebra.algebraMap_eq_smul_one]; exact sm c hc _ (one_mem _)
  have dN : ∀ e : ι → M, (∀ j, e j ∈ E) → b.det e ∈ N := fun e he => by
    rw [Basis.det_apply, Matrix.det_apply']
    exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => (hE _).1 (he i) _)
  choose C hC using fun i => hb (b.coord i)
  let S : Set ℝ := {t | ∃ e : ι → M, (∀ j, e j ∈ E ∧ v (e j) ≤ 1) ∧ t = v (algebraMap _ M (b.det e))}
  have bd : BddAbove S := ⟨∏ i, |C i|, by
    rintro _ ⟨e, he, rfl⟩
    rw [Basis.det_apply, Matrix.det_apply', map_sum]
    refine s0_sum hv _ _ (by positivity) fun σ _ => ?_
    rw [map_mul, map_mul, map_intCast, map_prod, map_prod, ← Equiv.prod_comp σ fun i => |C i|]
    refine (mul_le_of_le_one_left (by positivity) (CompatibilityTheory.IsNonarchimedean.apply_intCast_le_one hv)).trans (Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => ?_)
    exact (hC _ _).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (v.nonneg _)).trans (mul_le_of_le_one_right (abs_nonneg _) (he _).2))⟩
  have nz : ∀ z ∈ E, z ≠ 0 → ∃ c ∈ N, c ≠ 0 ∧ v z = v (algebraMap _ M c) ∧ v (c⁻¹ • z) = 1 := fun z hz z0 => by
    obtain ⟨c, hc, e⟩ := hval z hz
    have : v (algebraMap _ M c) ≠ 0 := e ▸ v.ne_zero z0
    exact ⟨c, hc, by simpa using this, e, by rw [Algebra.smul_def, map_mul, map_inv₀, map_inv₀, e, inv_mul_cancel₀ this]⟩
  have bE : ∀ j, b j ∈ E := fun j => (hE _).2 fun k => by
    rw [b.repr_self, Finsupp.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  choose c c1 c2 c3 c4 using fun j => nz _ (bE j) (b.ne_zero j)
  have m0 : v (algebraMap _ M (b.det fun j => (c j)⁻¹ • b j)) ∈ S := ⟨_, fun j => ⟨sm _ (inv_mem (c1 j)) _ (bE j), (c4 j).le⟩, rfl⟩
  have s0 : 0 < sSup S := lt_of_lt_of_le (v.pos (by
    rw [AlternatingMap.map_smul_univ, Basis.det_self]; simp [Finset.prod_ne_zero_iff, c2])) (le_csSup bd m0)
  obtain ⟨_, ⟨e, he, rfl⟩, lt⟩ := exists_lt_of_lt_csSup ⟨_, m0⟩ (mul_lt_of_lt_one_left s0 r1)
  have p0 : 0 < v (algebraMap _ M (b.det e)) := lt_of_le_of_lt (by positivity) lt
  have d0 : b.det e ≠ 0 := fun o => by simp [o] at p0
  have mx : ∀ e' : ι → M, (∀ j, e' j ∈ E ∧ v (e' j) ≤ 1) → v (algebraMap _ M (b.det e')) ≤ v (algebraMap _ M (b.det e)) := fun e' he' => not_lt.1 fun o => by
    have := hr _ (am _ (div_mem (dN e fun j => (he j).1) (dN e' fun j => (he' j).1))) (by rw [map_div₀, map_div₀, div_lt_one (p0.trans o)]; exact o)
    rw [map_div₀, map_div₀, div_le_iff₀ (p0.trans o)] at this
    exact lt.not_ge (this.trans (mul_le_mul_of_nonneg_left (le_csSup bd ⟨e', he', rfl⟩) r0))
  obtain ⟨li, sp⟩ := (b.is_basis_iff_det).2 d0.isUnit
  have cr : ∀ z j, (Basis.mk li sp.ge).repr z j = b.det (Function.update e j z) / b.det e := fun z j => by
    rw [eq_div_iff d0, mul_comm]
    exact LinearMap.congr_fun (b.det_smul_mk_coord_eq_det_update li sp.ge j) z
  refine ⟨Basis.mk li sp.ge, by simpa using he, fun z hz j => ⟨?_, ?_⟩⟩
  · rw [cr]
    exact div_mem (dN _ ((Function.forall_update_iff e fun _ z => z ∈ E).2 ⟨hz, fun i _ => (he i).1⟩)) (dN e fun j => (he j).1)
  by_cases z0 : z = 0
  · rw [z0, map_zero]; simp
  obtain ⟨d, d1, d2, d3, d4⟩ := nz z hz z0
  have := mx _ ((Function.forall_update_iff (b := d⁻¹ • z) (a := j) e fun _ z => z ∈ E ∧ v z ≤ 1).2 ⟨⟨sm _ (inv_mem d1) _ hz, d4.le⟩, fun i _ => he i⟩)
  rw [← div_le_one p0, ← map_div₀, ← map_div₀, ← cr, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, map_mul, map_inv₀, map_inv₀, ← d3,
    inv_mul_le_iff₀ (v.pos z0), mul_one] at this
  exact this

omit hv in
theorem abv_coeff_le_abv_sum_smul (f : ι → M) (N : Subfield Φ) (h : ∀ r : ι → Φ, (∀ j, r j ∈ N ∧ v (algebraMap _ M (r j)) ≤ 1) → v (∑ j, r j • f j) < 1 → ∀ j, v (algebraMap _ M (r j)) < 1)
    (r : ι → Φ) (hr : ∀ j, r j ∈ N) (j : ι) : v (algebraMap _ M (r j)) ≤ v (∑ j, r j • f j) := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => v (algebraMap _ M (r i))) ⟨j, Finset.mem_univ _⟩
  refine (hm j (Finset.mem_univ _)).trans (not_lt.1 fun o => ?_)
  have p0 := (v.nonneg _).trans_lt o
  have r0 : r m ≠ 0 := fun e => by simp [e] at p0
  have := h (fun j => (r m)⁻¹ * r j) (fun j => ⟨mul_mem (inv_mem (hr _)) (hr _), by
    rw [map_mul, map_mul, map_inv₀, map_inv₀, inv_mul_le_iff₀ p0, mul_one]; exact hm _ (Finset.mem_univ _)⟩) (by
    simp only [mul_smul, ← Finset.smul_sum]
    rwa [Algebra.smul_def, map_mul, map_inv₀, map_inv₀, inv_mul_lt_iff₀ p0, mul_one]) m
  simp [r0] at this

theorem exists_orthonormal_basis_abv (b : Basis ι Φ M) (N : Subfield Φ) (E : Subring M) (hE : ∀ z, z ∈ E ↔ ∀ k, b.repr z k ∈ N) (hb : ∀ l : M →ₗ[Φ] Φ, ∃ C, ∀ z, v (algebraMap _ M (l z)) ≤ C * v z)
    (hval : ∀ z ∈ E, ∃ c ∈ N, v z = v (algebraMap _ M c)) {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (hr : ∀ z ∈ E, v z < 1 → v z ≤ r) (hp1 : v (p : M) < 1) (y : M) (y1 : v y ≤ 1)
    (hi : ∀ (a : Fin p → M) j, v (a j) ^ p ≤ v (∑ i, y ^ i.1 * a i ^ p))
    (hs : ∀ c ∈ N, v (algebraMap _ M c) ≤ 1 → ∃ a : Fin p → Φ, (∀ i, a i ∈ N ∧ v (algebraMap _ M (a i)) ≤ 1) ∧ v (algebraMap _ M c - ∑ i, y ^ i.1 * algebraMap _ M (a i) ^ p) < 1) :
    ∃ e : Basis ι Φ M, (∀ j, v (e j) ≤ 1) ∧ ∀ z j, v (algebraMap _ M (e.repr z j)) ≤ v z := by
  classical
  obtain ⟨e, he, ho⟩ := exists_basis_mem_abv_repr_le hv b N E hE hb hval r0 r1 hr
  have sm : ∀ c ∈ N, ∀ z ∈ E, c • z ∈ E := fun c hc z hz => (hE _).2 fun k => by simpa using mul_mem hc ((hE _).1 hz k)
  obtain ⟨O, -, -, -, -, hO, -⟩ := s0_res hv hp1 ⊤
  simp only [Subfield.mem_top, true_and] at hO
  have ml : ∀ a b : M, v a < 1 → v b ≤ 1 → v (a * b) < 1 := fun a b ha hb => by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) ha hb
  have pw : ∀ (a : M) (n : ℕ), v a ≤ 1 → v (a ^ n) ≤ 1 := fun a n ha => by rw [map_pow]; exact pow_le_one₀ (v.nonneg _) ha
  have k1 := abv_coeff_le_abv_sum_smul (v := v) (fun j => e j ^ p) N fun c hc lt j => by
    choose a a1 a2 using fun j => hs _ (hc j).1 (hc j).2
    choose w w1 w2 using fun i => frobenius_exists_mem_sum_pow_eq_sum_pow_add_p_mul (p := p) O (fun j => a j i • e j) fun j => by
      rw [Algebra.smul_def]; exact mul_mem ((hO _).2 (a1 j i).2) ((hO _).2 (he j).2)
    have : ∑ i : Fin p, y ^ i.1 * (∑ j, a j i • e j) ^ p = ∑ j, c j • e j ^ p - ∑ j, (algebraMap _ M (c j) - ∑ i : Fin p, y ^ i.1 * algebraMap _ M (a j i) ^ p) * e j ^ p +
        ∑ i : Fin p, p * (w i * y ^ i.1) := by
      simp only [w2]
      simp only [Algebra.smul_def, sub_mul, Finset.sum_sub_distrib, sub_sub_cancel, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1 <;> simp only [mul_pow, mul_assoc, mul_comm, mul_left_comm]
    have l1 : v (∑ i : Fin p, y ^ i.1 * (∑ j, a j i • e j) ^ p) < 1 := by
      rw [this]
      refine (hv _ _).trans_lt (max_lt ((s0_sub hv _ _).trans_lt (max_lt lt (valuation_sum_lt hv _ _ one_pos fun j _ => ml _ _ (a2 j) (pw _ _ (he j).2))))
        (valuation_sum_lt hv _ _ one_pos fun i _ => ml _ _ hp1 ((hO _).1 (mul_mem (w1 i) (pow_mem ((hO _).2 y1) _)))))
    have l2 : ∀ i, v (algebraMap _ M (a j i)) < 1 := fun i => by
      have := (ho _ (sum_mem fun j _ => sm _ (a1 j i).1 _ (he j).1 : ∑ j, a j i • e j ∈ E) j).2
      rw [e.repr_sum_self] at this
      exact this.trans_lt ((pow_lt_one_iff_of_nonneg (v.nonneg _) hp.out.ne_zero).1 ((hi (fun i => ∑ j, a j i • e j) i).trans_lt l1))
    have := (hv _ _).trans_lt (max_lt (a2 j) (valuation_sum_lt hv Finset.univ (fun i : Fin p => y ^ i.1 * algebraMap _ M (a j i) ^ p) one_pos fun i _ => by
      rw [mul_comm]; exact ml _ _ (by rw [map_pow]; exact pow_lt_one₀ (v.nonneg _) (l2 i) hp.out.ne_zero) (pw _ _ y1)))
    rwa [sub_add_cancel] at this
  let P : Matrix ι ι N := fun j k => ⟨e.repr (e j ^ p) k, (ho _ (pow_mem (he j).1 _) k).1⟩
  have vm : ∀ (c : ι → Φ) k, e.repr (∑ j, c j • e j ^ p) k = ∑ j, c j * P j k := fun c k => by simp [P]
  have dP : IsUnit P.det := (Ne.isUnit fun o => by
    obtain ⟨c, c0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 o
    have : ∑ j, (c j).1 • e j ^ p = 0 := e.ext_elem fun k => by
      rw [vm]; simpa [Matrix.vecMul, dotProduct] using congrArg N.subtype (congrFun hc k)
    refine c0 (funext fun j => ?_)
    have h := k1 (fun j => c j) (fun j => (c j).2) j
    rw [this, map_zero] at h
    simpa using le_antisymm h (v.nonneg _))
  have q1 : ∀ k j, v (algebraMap _ M (P⁻¹ k j).1) ≤ 1 := fun k j => by
    refine (k1 (fun j => P⁻¹ k j) (fun j => (P⁻¹ k j).2) j).trans (le_of_eq_of_le (congrArg v (e.ext_elem fun l => ?_)) (he k).2)
    rw [vm]
    have := congrArg N.subtype (congrFun (congrFun (P.nonsing_inv_mul dP) k) l)
    rw [Matrix.mul_apply, map_sum] at this
    refine this.trans ?_
    rw [e.repr_self, Finsupp.single_apply, Matrix.one_apply]; split_ifs <;> simp
  have k2 : ∀ c : ι → Φ, (∀ k, v (algebraMap _ M (e.repr (∑ j, c j • e j ^ p) k)) < 1) → ∀ j, v (algebraMap _ M (c j)) < 1 := fun c h j => by
    have : c j = ∑ k, e.repr (∑ j, c j • e j ^ p) k * P⁻¹ k j := by
      simp only [vm, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, ← Subfield.coe_mul, ← AddSubmonoidClass.coe_finsetSum, ← Matrix.mul_apply, P.mul_nonsing_inv dP, Matrix.one_apply]
      simp [apply_ite]
    rw [this, map_sum]
    exact valuation_sum_lt hv _ _ one_pos fun k _ => by rw [map_mul]; exact ml _ _ (h k) (q1 k j)
  let G := dsE e (O.comap (algebraMap Φ M)) (fun k => (hO _).2 (by simpa using (ho 1 (one_mem _) k).2)) fun i j k =>
    (hO _).2 ((ho _ (mul_mem (he i).1 (he j).1) k).2.trans ((hO _).1 (mul_mem ((hO _).2 (he i).2) ((hO _).2 (he j).2))))
  have k3 : ∀ z ∈ G, (∀ k, v (algebraMap _ M (e.repr (z ^ p) k)) < 1) → ∀ j, v (algebraMap _ M (e.repr z j)) < 1 := fun z hz h j => by
    obtain ⟨w, w1, w2⟩ := frobenius_exists_mem_sum_pow_eq_sum_pow_add_p_mul (p := p) G (fun j => e.repr z j • e j) fun j k => by
      rw [map_smul, e.repr_self, Finsupp.smul_apply, Finsupp.single_apply]; split_ifs
      · simpa using hz j
      · simp
    rw [e.sum_repr] at w2
    have := k2 (fun j => e.repr z j ^ p) (fun k => by
      simp only [← smul_pow]
      rw [← sub_eq_iff_eq_add.2 w2, map_sub, Finsupp.sub_apply, map_sub, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, map_nsmul, nsmul_eq_mul]
      exact (s0_sub hv _ _).trans_lt (max_lt (h k) (ml _ _ hp1 ((hO _).1 (w1 k))))) j
    rwa [map_pow, map_pow, pow_lt_one_iff_of_nonneg (v.nonneg _) hp.out.ne_zero] at this
  have k4 : ∀ n : ℕ, ∀ z ∈ G, (∀ k, v (algebraMap _ M (e.repr (z ^ p ^ n) k)) < 1) → ∀ j, v (algebraMap _ M (e.repr z j)) < 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => exact fun z hz h => k3 z hz (ih _ (pow_mem hz p) (by simpa only [← pow_mul, ← pow_succ'] using h))
  refine ⟨e, fun j => (he j).2, fun z j => ?_⟩
  have := abv_coeff_le_abv_sum_smul (v := v) e ⊤ (fun c hc lt => by
    choose C hC using fun i => hb (e.coord i)
    have t : ∀ k, ∀ᶠ n : ℕ in Filter.atTop, C k * v (∑ j, c j • e j) ^ p ^ n < 1 := fun k =>
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg _) lt).comp (tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt)).const_mul (C k)).eventually_lt_const (by simp)
    obtain ⟨n, hn⟩ := (Filter.eventually_all.2 t).exists
    have := k4 n (∑ j, c j • e j) (fun k => by rw [e.repr_sum_self]; exact (hO _).2 (hc k).2) fun k => (hC k _).trans_lt (by rw [map_pow]; exact hn k)
    rwa [e.repr_sum_self] at this) (e.repr z) (fun _ => trivial) j
  rwa [e.sum_repr] at this
end ProPGrothendieck.CurveTowers.G
