import Gln.GaussianModel.AllRanks.Line.Shear
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.GeomSum

noncomputable section
namespace Grand.Tangent
open Polynomial Line Finset
open scoped TensorProduct

variable {K : Type} [Field K] {p q g H U : K[X]} {a c c' : K} {d e i j m n : ℕ} {f : Poly₂ K}

theorem coeff_mod (p : K[X]) (n i : ℕ) : (p %ₘ X ^ n).coeff i = if i < n then p.coeff i else 0 := by
  rw [← sum_coeff_smul, Fin.sum_univ_eq_sum_range (fun u => p.coeff u • (X : K[X]) ^ u)]; simp

theorem eq_zero_of_coeff₂ (h : ∀ i j, coeff₂ i j f = 0) : f = 0 := by
  refine ((basisMonomials K).tensorProduct (basisMonomials K)).forall_coord_eq_zero_iff.1 fun u => Eq.trans ?_ (h u.1 u.2)
  congr 1; exact TensorProduct.ext' fun p q => (Module.Basis.tensorProduct_repr_tmul_apply ..).trans (mul_comm ..)

theorem coeff₂_map {S T : K[X] →ₗ[K] K[X]} {φ : Poly₂ K →ₗ[K] K} (Z : Prop) [Decidable Z]
    (h : ∀ p q, (S p).coeff i * (T q).coeff j = if Z then φ (p ⊗ₜ q) else 0) (f) : coeff₂ i j (TensorProduct.map S T f) = if Z then φ f else 0 := by
  induction f using TensorProduct.inductionOn <;> simp [*, ite_add_ite]

theorem mem_rect : f ∈ rect 1 1 m n ↔ ∀ i j, coeff₂ i j f ≠ 0 → i < m ∧ j < n := by
  have (i j : ℕ) : coeff₂ i j (rem₂ (X ^ m) (X ^ n) f) = if i < m ∧ j < n then coeff₂ i j f else 0 := coeff₂_map _ (by simp [coeff_mod]; grind) f
  refine ⟨fun h i j z => ?_, fun h => ?_⟩
  · have := this i j; rw [rem₂_of_mem h] at this; grind
  rw [← sub_eq_zero.1 (eq_zero_of_coeff₂ (f := rem₂ (X ^ m) (X ^ n) f - f) fun i j => by rw [map_sub, this]; grind)]
  simpa using rem₂_mem_rect (monic_X_pow m) (monic_X_pow n) f

def row (j : ℕ) : Poly₂ K →ₗ[K] K[X] := (TensorProduct.rid K K[X]).toLinearMap ∘ₗ (lcoeff K j).lTensor _

@[simp] theorem row_tmul : row j (p ⊗ₜ q) = q.coeff j • p := rfl
@[simp] theorem coeff_row : (row j f).coeff i = coeff₂ i j f := by induction f using TensorProduct.inductionOn <;> simp [*, mul_comm]
theorem row_map (S : K[X] →ₗ[K] K[X]) : row j (TensorProduct.map S .id f) = S (row j f) := by induction f using TensorProduct.inductionOn <;> simp [*]

def jet (c c' : K) (i j : ℕ) : Poly₂ K →ₗ[K] K := coeff₂ i j ∘ₗ TensorProduct.map (taylor c) (taylor c')

@[simp] theorem jet_tmul : jet c c' i j (p ⊗ₜ q) = (taylor c p).coeff i * (taylor c' q).coeff j := rfl
@[simp] theorem jet_zero : jet (0 : K) 0 i j = coeff₂ i j := TensorProduct.ext' (by simp)

theorem eq_zero_of_jet (c c') (h : ∀ i j, jet c c' i j f = 0) : f = 0 := by
  have : TensorProduct.map (taylor (-c)) (taylor (-c')) (TensorProduct.map (taylor c) (taylor c') f) = f := by clear h; induction f using TensorProduct.inductionOn <;> simp [*, taylor_taylor]
  rw [← this, eq_zero_of_coeff₂ (f := TensorProduct.map (taylor c) (taylor c') f) h, map_zero]

def ray (c : K) (q : K[X]) : K[X] →ₐ[K] K[X][X] := aeval (C q * X + C (C c))

theorem coeff_ray : (ray c q p).coeff d = C ((taylor c p).coeff d) * q ^ d := by
  rw [← coeff_map, ← comp_C_mul_X_coeff]; congr 1
  induction p using Polynomial.induction_on' <;> simp_all [ray, Polynomial.map_pow]

def cone (c c' : K) : Poly₂ K →ₐ[K] K[X][X] := Algebra.TensorProduct.productMap (ray c X) (ray c' 1)

theorem cone_tmul : cone c c' (p ⊗ₜ q) = ray c X p * ray c' 1 q := rfl

theorem coeff_cone : ((cone c c' f).coeff d).coeff i = if i ≤ d then jet c c' i (d - i) f else 0 := by
  induction f using TensorProduct.inductionOn with
  | tmul p q => rw [cone_tmul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp only [coeff_ray, one_pow, mul_one, finsetSum_coeff, coeff_mul_C, coeff_C_mul_X_pow]; simp
  | _ => simp [*, ite_add_ite]

theorem coeff_cone_eq_zero : (cone c c' f).coeff d = 0 ↔ ∀ i j, i + j = d → jet c c' i j f = 0 := by
  simp only [Polynomial.ext_iff, coeff_cone, coeff_zero, ite_eq_right_iff]
  exact ⟨fun h i j e => by simpa [← e] using h i, fun h i l => h _ _ (by omega)⟩

theorem degree_coeff_cone (h : ∀ i j, i + j = d → n ≤ i → jet c c' i j f = 0) : ((cone c c' f).coeff d).degree < n :=
  (degree_lt_iff_coeff_zero ..).2 fun i l => by rw [coeff_cone, ite_eq_right_iff]; exact fun _ => h _ _ (by omega) l

theorem jet_eq_coeff : jet c c' i j f = ((cone c c' f).coeff (i + j)).coeff i := by simp [coeff_cone]

theorem exists_cone_eq (c c' : K) (h : g.natDegree ≤ d) : ∃ f, cone c c' f = C g * X ^ d := by
  refine ⟨∑ i ∈ range (d + 1), (C (g.coeff i) * (X - C c) ^ i) ⊗ₜ ((X - C c') ^ (d - i)), ?_⟩
  conv_rhs => rw [g.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h)]
  simp only [map_sum, sum_mul]
  refine sum_congr rfl fun i m => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 m)
  simp [cone_tmul, ray]; ring

def slope (a : K) : K[X] →ₐ[K] Poly₂ K := (shear (-a)).comp Algebra.TensorProduct.includeLeft

theorem cone_slope : cone c c' (slope a H) = ray (c - a * c') (X - C a) H :=
  DFunLike.congr_fun (f := (cone c c').comp (slope a)) (algHom_ext (by
    simp only [slope, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, shear_tmul, aeval_X, map_mul, map_add, cone_tmul]
    simp [ray, Algebra.smul_def]; ring)) H

theorem natDegree_root_mul (z : g ≠ 0) : ((X - C a) ^ m * g).natDegree = m + g.natDegree := by rw [((monic_X_sub_C a).pow m).natDegree_mul' z]; simp

theorem cofactor_coeff (o : H.Monic) (h : ∀ d, n ≤ d → (cone (0 : K) 0 (slope a H * f)).coeff d = 0) (l : n ≤ H.natDegree + d) : (cone (0 : K) 0 f).coeff d = 0 := by
  by_contra z
  have y : (cone (0 : K) 0 (slope a H)).coeff H.natDegree ≠ 0 := by simp [cone_slope, coeff_ray, o, X_sub_C_ne_zero]
  have := h _ (l.trans (add_le_add (le_natDegree_of_ne_zero y) (le_natDegree_of_ne_zero z)))
  rw [map_mul, coeff_mul_degree_add_degree, mul_eq_zero, leadingCoeff_eq_zero, leadingCoeff_eq_zero] at this
  rcases this with e | e <;> simp [e] at y z

theorem dvd_top (o : H.Monic) (h : ∀ d, n ≤ d → (cone (0 : K) 0 (slope a H * f)).coeff d = 0) (l : n ≤ d + e) :
    (X - C a) ^ (H.natDegree - e) ∣ (cone (0 : K) 0 (slope a H * f)).coeff d := by
  rw [map_mul, coeff_mul]
  refine dvd_sum fun u m => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at m
  by_cases k : n ≤ H.natDegree + u.2
  · simp [cofactor_coeff o h k]
  · rw [cone_slope, coeff_ray]; exact ((pow_dvd_pow _ (by omega)).mul_left _).mul_right _

theorem exists_top (o : H.Monic) (h : (X - C a) ^ (H.natDegree + e) ∣ g) (l : g.natDegree ≤ d) : ∃ f, ∀ k,
    ((cone (0 : K) 0 (slope a H * f)).coeff k).degree ≤ g.degree ∧ (d ≤ k + e → (cone (0 : K) 0 (slope a H * f)).coeff k = if k = d then g else 0) := by
  obtain ⟨g, rfl⟩ := h
  obtain rfl | z := eq_or_ne g 0
  · exact ⟨0, by simp⟩
  rw [natDegree_root_mul z] at l
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans l)
  obtain ⟨f, s⟩ := exists_cone_eq 0 0 (le_of_add_le_add_left l)
  refine ⟨slope a (X ^ (H.natDegree + e) /ₘ H) * f, fun k => ?_⟩
  have t (i) (l : H.natDegree ≤ i) : (H * (X ^ (H.natDegree + e) /ₘ H)).coeff i = if i = H.natDegree + e then 1 else 0 := by
    rw [eq_sub_of_add_eq' (modByMonic_add_div _ H), coeff_sub, (degree_lt_iff_coeff_zero ..).1 (degree_rem_lt o _) i l, sub_zero, coeff_X_pow]
  rw [← mul_assoc, ← map_mul, map_mul (cone (0 : K) 0), s, cone_slope, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C, coeff_ray, mul_zero, sub_zero, taylor_zero]
  refine ⟨?_, fun l => ?_⟩
  · split; swap; · simp
    by_cases y : k - b ≤ H.natDegree + e
    · rw [mul_assoc, C_mul']; exact (degree_smul_le ..).trans (degree_le_of_dvd (mul_dvd_mul_right (pow_dvd_pow _ y) g) (by simp [z, X_sub_C_ne_zero]))
    · simp [t (k - b) (by omega), (not_le.1 y).ne']
  rw [t _ (by omega)]; split_ifs with x y <;> first | omega | simp [y]

theorem ray_root : ray c q ((X - C c) ^ m) = C (q ^ m) * X ^ m := by simp [ray, mul_pow]

theorem dvd_ray (h : (X - C c) ^ m ∣ p) : X ^ m ∣ ray c q p := (Dvd.intro_left _ ray_root.symm).trans (_root_.map_dvd (ray c q) h)

theorem dvd_bottom (h : (X - C (c - a * c')) ^ m ∣ H) (f) : (X - C a) ^ m ∣ (cone c c' (slope a H * f)).coeff d := by
  obtain ⟨U, rfl⟩ := h
  rw [map_mul, cone_slope, map_mul, ray_root, mul_assoc, mul_assoc, coeff_C_mul]; exact dvd_mul_right ..

theorem dvd_cone_rem (h : (X - C c) ^ n ∣ H) (h' : (X - C c') ^ n ∣ H) (f) : X ^ n ∣ cone c c' (rem₂ H H f) - cone c c' f := by
  induction f using TensorProduct.inductionOn with
  | tmul p q => exact dvd_mul_sub_mul (map_sub (ray c X) .. ▸ dvd_ray (h.trans (dvd_modByMonic_sub p H))) (map_sub (ray c' 1) .. ▸ dvd_ray (h'.trans (dvd_modByMonic_sub q H)))
  | add f g x y => simpa only [map_add, add_sub_add_comm] using x.add y

theorem exists_reduced {α : Type} [Fintype α] (s : α → K) (n : ℕ) (g : Poly₂ K) : ∃ f ∈ rect 1 1 (Fintype.card α * n) (Fintype.card α * n),
    ∀ (h) (t : α × α), ∀ k < n, (cone (s t.1) (s t.2) (h * f)).coeff k = (cone (s t.1) (s t.2) (h * g)).coeff k := by
  have o : (∏ j, (X - C (s j)) ^ n).Monic := monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
  have d (i : α) := dvd_prod_of_mem (fun j => (X - C (s j)) ^ n) (mem_univ i)
  have l : (∏ j, (X - C (s j)) ^ n).natDegree ≤ Fintype.card α * n := (natDegree_prod_le ..).trans (by simp)
  refine ⟨_, rect_mono l l (rem₂_mem_rect o o g), fun h t k l => ?_⟩
  rw [← sub_eq_zero, ← coeff_sub, map_mul, map_mul, ← mul_sub]; exact X_pow_dvd_iff.1 ((dvd_cone_rem (d t.1) (d t.2) g).mul_left _) k l

theorem exists_inverse {κ : K} (z : κ ≠ 0) (e : (cone c c' f).coeff 0 = C κ) (n : ℕ) : ∃ g, X ^ n ∣ cone c c' f * cone c c' g - 1 := by
  have : X ∣ 1 - cone c c' f * C (C κ⁻¹) := by rw [X_dvd_iff, coeff_sub, coeff_mul_C, e, ← C_mul]; simp [z]
  refine ⟨algebraMap K _ κ⁻¹ * ∑ k ∈ range n, (1 - f * algebraMap K _ κ⁻¹) ^ k, (pow_dvd_pow_of_dvd this n).trans ⟨-1, ?_⟩⟩
  simp only [map_mul, map_sum, map_pow, map_sub, map_one, AlgHom.commutes, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
  linear_combination -geom_sum_mul (1 - cone c c' f * C (C κ⁻¹)) n

theorem exists_bottom {α : Type} [Fintype α] {s : α → K} (inj : s.Injective) (t : α × α) (u : U.eval (s t.1 - a * s t.2) ≠ 0)
    (e : H = (X - C (s t.1 - a * s t.2)) ^ m * U) (h : (X - C a) ^ m ∣ g) (l : g.natDegree ≤ d) (n : ℕ) :
    ∃ f ∈ rect 1 1 (Fintype.card α * n) (Fintype.card α * n), ∀ k < n, (cone (s t.1) (s t.2) (slope a H * f)).coeff k = (if k = d then g else 0) ∧
      ∀ t' ≠ t, (cone (s t'.1) (s t'.2) (slope a H * f)).coeff k = 0 := by
  classical
  obtain ⟨g, rfl⟩ := h
  obtain rfl | z := eq_or_ne g 0
  · exact ⟨0, by simp⟩
  rw [natDegree_root_mul z] at l
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans l)
  obtain ⟨G, val⟩ := exists_cone_eq (s t.1) (s t.2) (le_of_add_le_add_left l)
  obtain ⟨ω, unit, zero⟩ : ∃ ω : α → K[X], (∀ i, (ω i).eval (s i) ≠ 0) ∧ ∀ {i j}, j ≠ i → (X - C (s j)) ^ n ∣ ω i :=
    ⟨fun i => ∏ j ∈ {i}ᶜ, (X - C (s j)) ^ n, fun i => by simp [eval_prod, prod_eq_zero_iff, sub_eq_zero, inj.eq_iff], fun y =>
      by simp only [← mul_prod_erase _ _ (mem_compl.2 (notMem_singleton.2 y)), dvd_mul_right]⟩
  obtain ⟨inv, near⟩ := exists_inverse (c := s t.1) (c' := s t.2) (f := slope a U * ω t.1 ⊗ₜ[K] ω t.2) (mul_ne_zero u (mul_ne_zero (unit t.1) (unit t.2)))
    (by simp [cone_slope, cone_tmul, coeff_ray]) n
  obtain ⟨f, mem, r⟩ := exists_reduced s n (ω t.1 ⊗ₜ[K] ω t.2 * (inv * G))
  refine ⟨f, mem, fun k l => ⟨(r (slope a H) t k l).trans ?_, fun t' y => (r (slope a H) t' k l).trans (X_pow_dvd_iff.1 ?_ k l)⟩⟩
  · rw [← coeff_C_mul_X_pow, ← sub_eq_zero, ← coeff_sub]
    refine X_pow_dvd_iff.1 (near.trans ⟨C ((X - C a) ^ m * g) * X ^ (m + b), ?_⟩) k l
    simp only [e, map_mul, cone_slope, ray_root, val]; ring
  rw [map_mul, map_mul, cone_tmul]; rw [Ne, Prod.ext_iff, not_and_or] at y
  refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ?_ _) _
  rcases y with y | y
  exacts [dvd_mul_of_dvd_left (dvd_ray (zero y)) _, dvd_mul_of_dvd_right (dvd_ray (zero y)) _]

end Grand.Tangent
