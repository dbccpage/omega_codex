import Mathlib

noncomputable section
namespace Grand.Line
open Polynomial
open scoped TensorProduct

variable {K : Type} [Field K] {p q H H' : K[X]} {a c c' : K} {m n n' u v : ℕ}

variable (K) in
abbrev Poly₂ := K[X] ⊗[K] K[X]

variable {g : Poly₂ K} {M : Submodule K (Poly₂ K)}

def coeff₂ (u v : ℕ) : Poly₂ K →ₗ[K] K := TensorProduct.lift ((LinearMap.mul K K).compl₁₂ (lcoeff K u) (lcoeff K v))

@[simp] theorem coeff₂_tmul : coeff₂ u v (p ⊗ₜ q) = p.coeff u * q.coeff v := rfl

abbrev rem₂ (H H' : K[X]) : Poly₂ K →ₗ[K] Poly₂ K := TensorProduct.map (modByMonicHom H) (modByMonicHom H')

theorem sum_coeff_smul (p : K[X]) (n : ℕ) : ∑ u : Fin n, p.coeff u • X ^ u.1 = p %ₘ X ^ n := by
  refine ((div_modByMonic_unique (p /ₘ X ^ n) _ (monic_X_pow n) ⟨?_, ?_⟩).2).symm
  · ext j
    have h := congr(coeff $(modByMonic_add_div p (X ^ n)) j)
    rw [coeff_add, coeff_X_pow_mul'] at h ⊢
    rw [Fin.sum_univ_eq_sum_range (fun u => p.coeff u • (X : K[X]) ^ u)]
    obtain l | l := le_or_gt n j
    · rw [(degree_lt_iff_coeff_zero _ n).1 (by simpa using degree_modByMonic_lt p (monic_X_pow n)) j l] at h
      simpa [l.not_gt] using h
    · simp [l, l.not_ge]
  · simpa [smul_eq_C_mul] using degree_sum_fin_lt fun u : Fin n => p.coeff u

theorem sum_coeff₂ (g : Poly₂ K) (n n' : ℕ) : ∑ u : Fin n × Fin n', coeff₂ u.1 u.2 g • (X ^ u.1.1) ⊗ₜ[K] (X ^ u.2.1) = rem₂ (X ^ n) (X ^ n') g := by
  induction g using TensorProduct.inductionOn with
  | add f g h k => simp [add_smul, Finset.sum_add_distrib, h, k]
  | tmul p q =>
    rw [TensorProduct.map_tmul, modByMonicHom_apply, modByMonicHom_apply, ← sum_coeff_smul, ← sum_coeff_smul, TensorProduct.sum_tmul, Fintype.sum_prod_type]
    simp only [TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul, coeff₂_tmul]

def rect (H H' : K[X]) (n n' : ℕ) : Submodule K (Poly₂ K) := .span K {g | ∃ p q, H ∣ p ∧ H' ∣ q ∧ p.degree < n ∧ q.degree < n' ∧ p ⊗ₜ q = g}

theorem rect_le (h : ∀ p q, H ∣ p → H' ∣ q → p.degree < n → q.degree < n' → p ⊗ₜ q ∈ M) : rect H H' n n' ≤ M :=
  Submodule.span_le.2 fun _ ⟨p, q, a, b, c, d, e⟩ => e ▸ h p q a b c d

theorem tmul_mem_rect (a : H ∣ p) (b : H' ∣ q) (c : p.degree < n) (d : q.degree < n') : p ⊗ₜ q ∈ rect H H' n n' :=
  Submodule.subset_span ⟨p, q, a, b, c, d, rfl⟩

theorem rect_mono {m'} (l : n ≤ m) (l' : n' ≤ m') : rect H H' n n' ≤ rect 1 1 m m' :=
  rect_le fun _ _ _ _ c d => tmul_mem_rect (one_dvd _) (one_dvd _) (c.trans_le (by simpa)) (d.trans_le (by simpa))

theorem rem₂_of_mem (h : g ∈ rect H H' n n') : rem₂ (X ^ n) (X ^ n') g = g :=
  rect_le (M := (rem₂ (X ^ n) (X ^ n')).eqLocus .id) (fun p q _ _ c d => by
    simp [(modByMonic_eq_self_iff (p := p) (monic_X_pow n)).2 (by simpa), (modByMonic_eq_self_iff (p := q) (monic_X_pow n')).2 (by simpa)]) h

theorem degree_rem_lt (h : H.Monic) (p : K[X]) : (p %ₘ H).degree < H.natDegree := (degree_modByMonic_lt p h).trans_le degree_le_natDegree

theorem rem₂_mem_rect (h : H.Monic) (h' : H'.Monic) (g) : rem₂ H H' g ∈ rect 1 1 H.natDegree H'.natDegree := by
  induction g using TensorProduct.inductionOn with
  | add f g a b => simpa only [map_add] using add_mem a b
  | tmul p q => exact tmul_mem_rect (one_dvd _) (one_dvd _) (degree_rem_lt h p) (degree_rem_lt h' q)

theorem rem₂_mul_left (h : H.Monic) (d : H ∣ p) (g) : rem₂ H H' (g * p ⊗ₜ q) = 0 := by
  induction g using TensorProduct.inductionOn with
  | add f g h k => simp [add_mul, h, k]
  | tmul r s => simp [(modByMonic_eq_zero_iff_dvd h).2 (d.mul_left r)]

theorem rem₂_mul_right (h : H'.Monic) (d : H' ∣ q) (g) : rem₂ H H' (g * p ⊗ₜ q) = 0 := by
  induction g using TensorProduct.inductionOn with
  | add f g h k => simp [add_mul, h, k]
  | tmul r s => simp [(modByMonic_eq_zero_iff_dvd h).2 (d.mul_left s)]

@[irreducible] def shear (a : K) : Poly₂ K →ₐ[K] Poly₂ K :=
  Algebra.TensorProduct.productMap (aeval (X ⊗ₜ 1 + 1 ⊗ₜ (a • X))) Algebra.TensorProduct.includeRight

theorem shear_tmul : shear a (p ⊗ₜ q) = aeval (X ⊗ₜ 1 + 1 ⊗ₜ (a • X) : Poly₂ K) p * 1 ⊗ₜ q := by rw [shear]; rfl

theorem shear_split : shear a (p ⊗ₜ q) = shear a (p ⊗ₜ 1) * 1 ⊗ₜ q := by simp [shear_tmul, mul_assoc]

@[simp] theorem shear_shear_neg (g : Poly₂ K) : shear a (shear (-a) g) = g := by
  have : (shear a).comp (shear (-a)) = .id K _ := by
    refine Algebra.TensorProduct.ext (algHom_ext ?_) (algHom_ext ?_) <;>
      simp [shear_tmul, ← Algebra.TensorProduct.one_def, TensorProduct.tmul_neg]
  exact congr($this g)

@[simp] theorem shear_neg_shear (g : Poly₂ K) : shear (-a) (shear a g) = g := by simpa using shear_shear_neg (a := -a) g

theorem shear_eq_sum (a : K) (p q : K[X]) : shear a (p ⊗ₜ q) =
    ∑ n ∈ .range (p.natDegree + 1), ∑ j ∈ .range (n + 1), (C (p.coeff n * n.choose j) * X ^ j) ⊗ₜ ((C a * X) ^ (n - j) * q) := by
  simp only [shear_tmul, aeval_eq_sum_range, add_pow, Finset.smul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul K, smul_smul, ← smul_eq_C_mul, ← smul_eq_C_mul, ← TensorProduct.smul_tmul', smul_mul_assoc]
  simp only [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, one_pow, mul_one, one_mul]

theorem shear_mul_mem (h : ∀ r s : K[X], r.natDegree + s.natDegree ≤ p.natDegree → r ⊗ₜ s * g ∈ M) : shear a (p ⊗ₜ 1) * g ∈ M := by
  simp only [shear_eq_sum, Finset.sum_mul, mul_one]
  refine sum_mem fun n l => sum_mem fun j k => h _ _ ?_
  grw [natDegree_C_mul_X_pow_le, natDegree_pow_le, natDegree_C_mul_le, natDegree_X]
  simp only [Finset.mem_range] at l k; omega

theorem degree_mul_lt (h : q.degree < n) (l : n + p.natDegree ≤ m) : (p * q).degree < m := by
  obtain rfl | z := eq_or_ne q 0
  · simp
  have := (natDegree_lt_iff_degree_lt z).2 h
  exact degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_mul_le.trans_lt (by omega)))

theorem shear_mem_rect (h : p.degree < n) (h' : q.degree < n') : shear a (p ⊗ₜ q) ∈ rect 1 1 n (n + n') := by
  obtain rfl | z := eq_or_ne p 0
  · simp
  have := (natDegree_lt_iff_degree_lt z).2 h
  rw [shear_split]
  exact shear_mul_mem fun r s l => by
    simpa using tmul_mem_rect (one_dvd r) (one_dvd (s * q)) (degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by omega))) (degree_mul_lt h' (by omega))

theorem shear_mul_mem_rect (h : g ∈ rect 1 1 n n') : shear a (H ⊗ₜ 1) * g ∈ rect 1 1 (n + H.natDegree) (n' + H.natDegree) :=
  suffices rect 1 1 n n' ≤ (rect 1 1 (n + H.natDegree) (n' + H.natDegree)).comap (LinearMap.mulLeft K (shear a (H ⊗ₜ 1))) from this h
  rect_le fun p q _ _ c d => Submodule.mem_comap.2 <| shear_mul_mem (g := p ⊗ₜ q) fun r s _ => by
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact tmul_mem_rect (one_dvd (r * p)) (one_dvd (s * q)) (degree_mul_lt (m := n + H.natDegree) c (by omega)) (degree_mul_lt (m := n' + H.natDegree) d (by omega))

theorem tmul_mul_mem_rect (h : g ∈ rect 1 1 n n') : H ⊗ₜ 1 * g ∈ rect H 1 (n + H.natDegree) n' :=
  suffices rect 1 1 n n' ≤ (rect H 1 (n + H.natDegree) n').comap (LinearMap.mulLeft K (H ⊗ₜ 1)) from this h
  rect_le fun p q _ _ c d => by simpa using tmul_mem_rect (dvd_mul_right H p) (one_dvd q) (degree_mul_lt c le_rfl) d

theorem map_mem_rect {e e' : K[X] →ₗ[K] K[X]} {m'} (h : g ∈ rect H H' n n') (l : ∀ p : K[X], p.degree < n → (e p).degree < m)
    (l' : ∀ p : K[X], p.degree < n' → (e' p).degree < (m' : ℕ)) : TensorProduct.map e e' g ∈ rect 1 1 m m' :=
  suffices rect H H' n n' ≤ (rect 1 1 m m').comap (TensorProduct.map e e') from this h
  rect_le fun p q _ _ c d => tmul_mem_rect (one_dvd (e p)) (one_dvd (e' q)) (l p c) (l' q d)

theorem rem₂_rem₂ (h : H.Monic) (h' : H'.Monic) (d : H ∣ p) (d' : H' ∣ q) (g) : rem₂ H H' (rem₂ p q g) = rem₂ H H' g := by
  have e {H p : K[X]} (h : H.Monic) (d : H ∣ p) (r) : r %ₘ p %ₘ H = r %ₘ H := modByMonic_eq_of_dvd_sub h (d.trans (dvd_modByMonic_sub ..))
  induction g using TensorProduct.inductionOn with
  | add f g h k => simp only [map_add, h, k]
  | tmul r s => simp [e h d, e h' d']

theorem rem₂_shear (d : (X - C (c + a * c')) ^ (m + n) ∣ p) (g) : rem₂ ((X - C c) ^ m) ((X - C c') ^ n) (shear a (p ⊗ₜ 1) * g) = 0 := by
  obtain ⟨r, rfl⟩ := d
  have e : shear a ((X - C (c + a * c')) ⊗ₜ 1) = (X - C c) ⊗ₜ 1 + algebraMap K _ a * 1 ⊗ₜ (X - C c') := by
    have l (c) : C c ⊗ₜ[K] (1 : K[X]) = algebraMap K _ c := rfl
    have r (c) : (1 : K[X]) ⊗ₜ[K] C c = algebraMap K _ c := (Algebra.TensorProduct.algebraMap_apply' c).symm
    rw [shear_tmul, ← Algebra.TensorProduct.one_def, map_sub, aeval_X, aeval_C, TensorProduct.sub_tmul, TensorProduct.tmul_sub, l, r, TensorProduct.tmul_smul,
      ← Algebra.smul_def a, map_add, map_mul, Algebra.smul_def (A := Poly₂ K), Algebra.smul_def (A := Poly₂ K)]
    ring
  have : shear a ((X - C (c + a * c')) ⊗ₜ 1) ^ (m + n) ∈ Ideal.span {((X - C c) ⊗ₜ 1 : Poly₂ K) ^ m, (1 ⊗ₜ (X - C c')) ^ n} :=
    e ▸ Ideal.add_pow_mem_of_pow_mem_of_le (m := m) (n := n) _ (Ideal.subset_span (.inl rfl))
      (mul_pow (algebraMap K (Poly₂ K) a) .. ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span (.inr rfl))) (by omega)
  obtain ⟨u, v, h⟩ := Ideal.mem_span_pair.1 this
  rw [show ((X - C (c + a * c')) ^ (m + n) * r) ⊗ₜ[K] (1 : K[X]) = ((X - C (c + a * c')) ⊗ₜ 1) ^ (m + n) * r ⊗ₜ 1 by simp, map_mul (shear a), map_pow, ← h, mul_assoc,
    add_mul, mul_right_comm u, mul_right_comm v, map_add, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    rem₂_mul_left ((monic_X_sub_C c).pow m) dvd_rfl, rem₂_mul_right ((monic_X_sub_C c').pow n) dvd_rfl, add_zero]

theorem rem₂_shear_right (h : H'.Monic) (d : H' ∣ q) : rem₂ H H' (shear a (p ⊗ₜ q)) = 0 := by rw [shear_split, rem₂_mul_right h d]

theorem rem₂_shear_rem (h : H'.Monic) (g) : rem₂ H H' (shear a (TensorProduct.map .id (modByMonicHom H') g)) = rem₂ H H' (shear a g) := by
  induction g using TensorProduct.inductionOn with
  | add f g h k => simp only [map_add, h, k]
  | tmul p q =>
    conv_rhs => rw [← modByMonic_add_div q H', TensorProduct.tmul_add, map_add, map_add, rem₂_shear_right h (dvd_mul_right ..)]
    simp

end Grand.Line
