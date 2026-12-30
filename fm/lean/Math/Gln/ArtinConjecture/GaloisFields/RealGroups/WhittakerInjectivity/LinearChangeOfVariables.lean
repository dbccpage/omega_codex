import Gln.ArtinConjecture.GaloisFields.RealGroups.WhittakerInjectivity.Recursion
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.a5_l2c
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {N : ℕ}

theorem sum_dite_lt {M : Type*} [AddCommMonoid M] (m n : ℕ) (hmn : m ≤ n) (g : Fin m → M) :
    ∑ k : Fin n, (if h : k.val < m then g ⟨k.val, h⟩ else 0) = ∑ k : Fin m, g k := by
  have e1 := Fin.sum_univ_eq_sum_range (fun k => if h : k < m then g ⟨k, h⟩ else 0) n
  have e2 := Fin.sum_univ_eq_sum_range (fun k => if h : k < m then g ⟨k, h⟩ else 0) m
  rw [e1, ← Finset.sum_subset (Finset.range_mono hmn)
    (fun k _ hk => dif_neg (by simpa using hk)), ← e2]
  exact Finset.sum_congr rfl fun k _ => dif_pos k.2

def rowReplacedIdentity (n j : ℕ) (w : Fin j → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b =>
  if a.val + 1 = j then (if h : b.val < j then w ⟨b.val, h⟩ else 0) else (if a = b then 1 else 0)

theorem rowReplacedIdentity_isLowerTriangular (n j : ℕ) (w : Fin j → ℝ) : (rowReplacedIdentity n j w).IsLowerTriangular := by
  intro a b h
  have h' : a < b := OrderDual.toDual_lt_toDual.1 h
  have hv := Fin.lt_def.1 h'
  simp only [rowReplacedIdentity, Matrix.of_apply]
  split_ifs with h1 h2 h3
  · exfalso; omega
  · rfl
  · exact absurd h3 (ne_of_lt h')
  · rfl

theorem det_rowReplacedIdentity (n j : ℕ) (w : Fin j → ℝ) (hj : 1 ≤ j) (hjn : j ≤ n) :
    (rowReplacedIdentity n j w).det = w ⟨j - 1, by omega⟩ := by
  rw [Matrix.det_of_isLowerTriangular _ (rowReplacedIdentity_isLowerTriangular n j w), Finset.prod_eq_single (⟨j - 1, by omega⟩ : Fin n)]
  · simp only [rowReplacedIdentity, Matrix.of_apply]
    rw [if_pos (show j - 1 + 1 = j by omega), dif_pos (show j - 1 < j by omega)]
  · intro b _ hb
    simp only [rowReplacedIdentity, Matrix.of_apply]
    rw [if_neg]
    · simp
    · intro h; apply hb; ext; show b.val = j - 1; omega
  · simp

def complexRowReplacedIdentity (N j : ℕ) (w : Fin j → ℝ) : Matrix (Fin N) (Fin N) ℂ := (rowReplacedIdentity N j w).map ((↑) : ℝ → ℂ)

theorem pC_map_conj_eq_self (j : ℕ) (w : Fin j → ℝ) : (complexRowReplacedIdentity N j w).map conj = complexRowReplacedIdentity N j w := by
  ext a b; simp [complexRowReplacedIdentity]

theorem det_complexRowReplaced (j : ℕ) (w : Fin j → ℝ) : (complexRowReplacedIdentity N j w).det = ((rowReplacedIdentity N j w).det : ℂ) := by
  have := RingHom.map_det Complex.ofRealHom (rowReplacedIdentity N j w)
  rw [RingHom.mapMatrix_apply] at this
  unfold complexRowReplacedIdentity; exact this.symm

theorem FF_pC_mul_eq {Φ : Matrix (Fin N) (Fin N) ℂ → ℂ} (j : ℕ) (w : Fin j → ℝ) (hp : IsUnit (complexRowReplacedIdentity N j w).det)
    (x : Matrix (Fin N) (Fin N) ℂ) : TransportedFunction Φ (complexRowReplacedIdentity N j w * x) = TransportedFunction Φ x := by
  unfold TransportedFunction T
  rw [Matrix.mul_inv_rev, Matrix.map_mul, pC_map_conj_eq_self, Matrix.mul_assoc, ← Matrix.mul_assoc (complexRowReplacedIdentity N j w)⁻¹,
    Matrix.nonsing_inv_mul _ hp, Matrix.one_mul]

theorem Ec_mul_pC_eq_self (j c : ℕ) (hjc : j ≤ c) (hc : c < N) (w : Fin j → ℝ) (d : Fin c → ℝ) :
    ImaginaryColumnMatrix c d * complexRowReplacedIdentity N j w = ImaginaryColumnMatrix c d := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨c, hc⟩ : Fin N)]
  · simp only [ImaginaryColumnMatrix, complexRowReplacedIdentity, rowReplacedIdentity, Matrix.of_apply, Matrix.map_apply]
    rw [if_neg (show ¬ c + 1 = j by omega)]
    by_cases hb : b = ⟨c, hc⟩
    · subst hb; simp
    · have hb' : ¬ b.val = c := fun h => hb (Fin.ext h)
      rw [if_neg (Ne.symm hb)]; simp [hb']
  · intro k _ hk
    have hk' : ¬ k.val = c := fun h => hk (Fin.ext h)
    simp [ImaginaryColumnMatrix, hk']
  · simp

theorem pC_mul_Ec_eq_mulVec (j c : ℕ) (hjc : j ≤ c) (hc : c < N) (w : Fin j → ℝ) (e : Fin c → ℝ) :
    complexRowReplacedIdentity N j w * ImaginaryColumnMatrix c e = ImaginaryColumnMatrix c ((rowReplacedIdentity c j w).mulVec e) := by
  ext a b
  rw [Matrix.mul_apply]
  by_cases hb : b.val = c
  · by_cases ha : a.val + 1 = j
    · have hac : a.val < c := by omega
      have hs : ∀ k : Fin N, complexRowReplacedIdentity N j w a k * ImaginaryColumnMatrix c e k b =
          if h : k.val < c then ((rowReplacedIdentity c j w ⟨a.val, hac⟩ ⟨k.val, h⟩ : ℝ) : ℂ) * (Complex.I * (e ⟨k.val, h⟩ : ℂ)) else 0 := by
        intro k
        simp only [complexRowReplacedIdentity, rowReplacedIdentity, ImaginaryColumnMatrix, Matrix.of_apply, Matrix.map_apply, hb, ha]
        by_cases hk : k.val < c
        · simp [hk]
        · simp [hk]
      simp only [hs]
      rw [sum_dite_lt c N hc.le (fun k : Fin c => ((rowReplacedIdentity c j w ⟨a.val, hac⟩ k : ℝ) : ℂ) * (Complex.I * (e k : ℂ)))]
      simp only [ImaginaryColumnMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct]
      rw [dif_pos ⟨hac, hb⟩, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    · have hs : ∀ k : Fin N, complexRowReplacedIdentity N j w a k * ImaginaryColumnMatrix c e k b = if a = k then ImaginaryColumnMatrix c e k b else 0 := by
        intro k
        simp only [complexRowReplacedIdentity, rowReplacedIdentity, Matrix.of_apply, Matrix.map_apply, ha, if_false]
        split_ifs <;> simp
      simp only [hs, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      simp only [ImaginaryColumnMatrix, Matrix.of_apply]
      by_cases hac : a.val < c
      · rw [dif_pos ⟨hac, hb⟩, dif_pos ⟨hac, hb⟩]
        congr 2
        simp only [Matrix.mulVec, dotProduct, rowReplacedIdentity, Matrix.of_apply, ha, if_false]
        rw [Finset.sum_eq_single (⟨a.val, hac⟩ : Fin c)]
        · simp
        · intro k _ hk; rw [if_neg (Ne.symm hk), zero_mul]
        · simp
      · rw [dif_neg (fun h => hac h.1), dif_neg (fun h => hac h.1)]
  · have h0 : ∀ k : Fin N, ImaginaryColumnMatrix c e k b = 0 := fun k => by simp [ImaginaryColumnMatrix, hb]
    simp only [h0, mul_zero, Finset.sum_const_zero]
    simp [ImaginaryColumnMatrix, hb]

theorem uc_mulVec_mul_pC_eq_pC_mul_uc (j c : ℕ) (hjc : j ≤ c) (hc : c < N) (w : Fin j → ℝ) (e : Fin c → ℝ) :
    uc c ((rowReplacedIdentity c j w).mulVec e) * complexRowReplacedIdentity N j w = complexRowReplacedIdentity N j w * uc c e := by
  rw [uc, uc, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Ec_mul_pC_eq_self j c hjc hc,
    pC_mul_Ec_eq_mulVec j c hjc hc, add_comm]

theorem rowReplacedIdentity_mulVec_replaced_row (j c : ℕ) (hj : 1 ≤ j) (hjc : j ≤ c) (w : Fin j → ℝ) (e : Fin c → ℝ) :
    (rowReplacedIdentity c j w).mulVec e ⟨j - 1, by omega⟩ = ∑ k : Fin j, w k * e ⟨k.val, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, rowReplacedIdentity, Matrix.of_apply]
  simp only [show j - 1 + 1 = j from by omega, ↓reduceIte]
  have := sum_dite_lt j c hjc (fun k : Fin j => w k * e ⟨k.val, by omega⟩)
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem rowReplacedIdentity_mulVec_last_of_lt (j c : ℕ) (hjc : j < c) (w : Fin j → ℝ) (e : Fin c → ℝ) :
    (rowReplacedIdentity c j w).mulVec e ⟨c - 1, by omega⟩ = e ⟨c - 1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, rowReplacedIdentity, Matrix.of_apply]
  simp only [show ¬ (c - 1 + 1 = j) from by omega, ↓reduceIte]
  rw [Finset.sum_eq_single (⟨c - 1, by omega⟩ : Fin c)]
  · simp
  · intro k _ hk; rw [if_neg (Ne.symm hk), zero_mul]
  · simp

theorem integral_eq_abs_det_mul_integral_mulVec (c : ℕ) (M : Matrix (Fin c) (Fin c) ℝ) (hM : M.det ≠ 0) (h : (Fin c → ℝ) → ℂ)
    (hh : Continuous h) : ∫ d, h d = |M.det| * ∫ e, h (M.mulVec e) := by
  have hdet : LinearMap.det (Matrix.toLin' M) ≠ 0 := by rwa [LinearMap.det_toLin']
  have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet
  have hi := integral_map (μ := volume) (φ := Matrix.toLin' M)
    (Matrix.toLin' M).continuous_of_finiteDimensional.measurable.aemeasurable hh.aestronglyMeasurable
  rw [hmap, integral_smul_measure, LinearMap.det_toLin'] at hi
  simp only [Matrix.toLin'_apply] at hi
  rw [← hi, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (abs_ne_zero.2 hM), Complex.ofReal_one, one_mul]

end ArtinGaloisProofs.a5_l2c
