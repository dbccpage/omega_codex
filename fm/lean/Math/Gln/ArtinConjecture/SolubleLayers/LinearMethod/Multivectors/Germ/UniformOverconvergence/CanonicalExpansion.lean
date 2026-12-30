import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Convergence
noncomputable section
namespace ArtinSoluble.L.Multivectors.UniformOverconvergence
open Filter Finset Bdry
variable {R B : Type} [CommRing R] [CommRing B] {I J : Ideal R} {T : R} {c m : ℕ} {x : Bdry I T} {b : ℕ → R}

def num (t : R) (b : ℕ → R) : ℕ → R
  | 0 => b 0
  | k + 1 => t * num t b k + b (k + 1)

theorem exists_num (t : R) (a : ℕ → R) : ∃ b, ∀ k, num t b k = a k :=
  ⟨fun | 0 => a 0 | k + 1 => a (k + 1) - t * a k, fun k => by induction k <;> simp [num, *]⟩

theorem sum_eq (g : R →+* B) {u} (h : g T * u = 1) (K) :
    ∑ k ∈ range (K + 1), g (b k) * u ^ (c * k + m) = g (num (T ^ c) b K) * u ^ (c * K + m) := by
  induction K with
  | zero => simp [num]
  | succ K ih =>
    rw [sum_range_succ, ih, num, map_add, map_mul, map_pow]
    linear_combination -g (num (T ^ c) b K) * u ^ (c * K + m) * pow_mul_pow_eq_one c h

theorem regroup [IsNoetherianRing R] [Regular I T] (rad : I ≤ J.radical) (c m) :
    ∃ c' m', 0 < c' ∧ ∀ x : Bdry I T, x.Over c m → ∃ b, x.HasExp c' m' b ∧ ∀ k, b k ∈ J ^ k := by
  obtain ⟨e, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg rad (IsNoetherian.noetherian _)
  obtain ⟨c', m', c0, eq⟩ : ∃ c' m', 0 < c' ∧ ∀ k, (c + 1) * ((e + 1) * (k + 1)) + m = c' * k + m' :=
    ⟨(c + 1) * (e + 1), (c + 1) * (e + 1) + m, by positivity, fun k => by ring⟩
  refine ⟨c', m', c0, fun x h => ?_⟩
  choose a h using fun k => over_iff.1 (h.mono (c.le_add_right 1) le_rfl) ((e + 1) * (k + 1))
  obtain ⟨b, hb⟩ := exists_num (T ^ c') a
  simp only [eq, ← hb, ← sum_eq _ (T_mul_inv I T)] at h
  have mem : ∀ k, b k ∈ I ^ ((e + 1) * k)
    | 0 => by simp
    | k + 1 => by
      have := (ideal I T ^ ((e + 1) * (k + 1))).sub_mem (Ideal.pow_le_pow_right (by omega) (h k)) (Ideal.pow_le_pow_right (by nlinarith) (h (k + 1)))
      rwa [sub_sub_sub_cancel_left, sum_range_succ_sub_sum, term_mem_iff] at this
  refine ⟨b, ⟨fun k => Ideal.pow_le_pow_right (by nlinarith) (mem k), fun | 0 => by simp | k + 1 => Ideal.pow_le_pow_right (by nlinarith) (h k)⟩,
    fun k => Ideal.pow_right_mono le k ?_⟩
  rw [← pow_mul]; exact Ideal.pow_le_pow_right (by nlinarith) (mem k)

variable (c m x b) in
def Sums : Prop := ∀ j : ℕ, ∀ᶠ K in atTop, x - ∑ k ∈ range K, algebraMap R _ (b k) * Bdry.inv I T ^ (c * k + m) ∈ ideal I T ^ j

theorem Sums.sub_mem (h : Sums c m x b) {j K : ℕ} (le : I ^ j ≤ J) (mem : ∀ k ≥ K, b k ∈ J) :
    x - ∑ k ∈ range K, algebraMap R _ (b k) * Bdry.inv I T ^ (c * k + m) ∈ J.map (algebraMap R _) := by
  obtain ⟨N, h, l⟩ := ((h j).and (eventually_ge_atTop K)).exists
  rw [ideal, ← Ideal.map_pow, ← sum_range_add_sum_Ico _ l, ← sub_sub] at h
  exact (Submodule.sub_mem_iff_left _ (sum_mem fun k i => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (mem k (mem_Ico.1 i).1)))).1 (Ideal.map_mono le h)

theorem Sums.hasExp (h : Sums c m x b) {N} (mem : ∀ k, N * b k ∈ I ^ k) : HasExp c m (algebraMap R _ N * x) (N * b ·) := by
  refine ⟨mem, fun K => (Ideal.map_pow ..).le (Sums.sub_mem (fun j => (h j).mono fun K h => ?_) le_rfl fun k l => Ideal.pow_le_pow_right l (mem k))⟩
  simpa only [mul_sub, mul_sum, map_mul, mul_assoc] using Ideal.mul_mem_left _ (algebraMap R _ N) h

theorem Sums.isOver [IsNoetherianRing R] [Regular I T] (h : Sums c m x b) {N} (reg : IsLeftRegular N) (mem : ∀ k, N * b k ∈ I ^ k) : x.IsOver := by
  obtain ⟨e, ar⟩ := I.exists_pow_inf_eq_pow_smul (Ideal.span {N})
  simp only [smul_eq_mul, Ideal.mul_top] at ar
  refine ⟨c, c * e + m, over_iff.2 fun K => ⟨num (T ^ c) b (K + e), ?_⟩⟩
  rw [← add_assoc, ← mul_add, ← sum_eq _ (T_mul_inv I T)]
  refine (Ideal.map_pow ..).le (h.sub_mem le_rfl fun k l => ?_)
  obtain ⟨z, m, e⟩ := Ideal.mem_mul_span_singleton.1 (Ideal.mul_mono_right inf_le_right
    ((ar k (by omega)).le ⟨mem k, Ideal.mem_span_singleton.2 (dvd_mul_right ..)⟩))
  exact reg ((mul_comm ..).trans e) ▸ Ideal.pow_le_pow_right (by omega) m

variable (J) in
structure Keeps (P : Bdry I T →+ R) : Prop where
  alg : ∀ a, P (algebraMap R _ a) = a
  mem : ∀ k : ℕ, ∀ x ∈ (J ^ k).map (algebraMap R _), P x ∈ J ^ k

variable {P : Bdry I T →+ R}

theorem Keeps.sub_mem (h : Keeps J P) {a} {n k : ℕ} (m : x - algebraMap R _ a * Bdry.inv I T ^ n ∈ (J ^ k).map (algebraMap R _)) :
    P (algebraMap R _ (T ^ n) * x) - a ∈ J ^ k := by
  have := h.mem k _ (Ideal.mul_mem_left _ (algebraMap R _ T ^ n) m)
  rwa [mul_sub, mul_left_comm, pow_mul_inv_pow, mul_one, map_sub, h.alg, ← map_pow] at this

variable [IsNoetherianRing R]

theorem Keeps.sums (h : Keeps I P) (c0 : 0 < c) (e : ∀ K, num (T ^ c) b K = P (algebraMap R _ (T ^ (c * K + m)) * x)) : Sums c m x b := fun j => by
  obtain ⟨a, i, k⟩ := approx x j
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  filter_upwards [eventually_ge_atTop i] with K l
  rw [← term_eq a (j := c * K + m) (by nlinarith)] at k
  rw [sum_eq _ (T_mul_inv I T), e, ← Submodule.sub_mem_iff_right _ k, sub_sub_sub_cancel_left, ← sub_mul, ← map_sub]
  exact Ideal.mul_mem_right _ _ (Bdry.algebraMap_mem (h.sub_mem ((Ideal.map_pow ..).ge k)))

theorem Keeps.sub_num (h : Keeps J P) (rad : I ≤ J.radical) (ex : x.HasExp c m b) (mem : ∀ k, b k ∈ J ^ k) (K) :
    P (algebraMap R _ (T ^ (c * K + m)) * x) - num (T ^ c) b K ∈ J ^ (K + 1) := h.sub_mem <| by
  obtain ⟨e, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg rad (IsNoetherian.noetherian _)
  rw [← sum_eq _ (T_mul_inv I T)]
  exact Sums.sub_mem (fun j => (eventually_ge_atTop j).mono fun K l => Ideal.pow_le_pow_right l (ex.sub_mem K))
    ((pow_mul ..).trans_le (Ideal.pow_right_mono le _)) fun k l => Ideal.pow_le_pow_right l (mem k)

omit [IsNoetherianRing R] in
theorem mem_of_num (f : B →+* R) {t β} (e : f t = T) (h : ∀ K, f (num t β K) - num T b K ∈ J ^ (K + 1)) (mem : ∀ k, b k ∈ J ^ k) : ∀ k, f (β k) ∈ J ^ k
  | 0 => by simp
  | k + 1 => by
    convert add_mem (sub_mem (Ideal.pow_le_pow_right (Nat.le_succ _) (h (k + 1))) (Ideal.mul_mem_left _ T (h k))) (mem (k + 1)) using 1
    simp only [num, map_add, map_mul, e]; ring

end ArtinSoluble.L.Multivectors.UniformOverconvergence
