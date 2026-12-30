import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.Iteration
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertLastOrbit
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)

def low (n r : ℕ) (A : Fin (n - r) → Fin r → (LocalCorrespondence.lf Q.w).K) : Matrix (Fin n) (Fin n) Q.x.K := Matrix.of fun i c =>
  if h : r ≤ i.val ∧ c.val < r then A ⟨i.val - r, by omega⟩ ⟨c.val, h.2⟩ else 0

theorem low_mul_low (n r : ℕ) (A B : Fin (n - r) → Fin r → Q.x.K) : low Q n r A * low Q n r B = 0 := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases h : t.val < r
  · simp [low, show ¬ r ≤ t.val by omega]
  · simp [low, h]

theorem low_add (n r : ℕ) (A B : Fin (n - r) → Fin r → Q.x.K) :
    low Q n r A + low Q n r B = low Q n r (A + B) := by
  refine Matrix.ext fun i c => ?_
  by_cases h : r ≤ i.val ∧ c.val < r <;> simp [low, h]

theorem low_zero (n r : ℕ) : low Q n r 0 = 0 := Matrix.ext fun i c => by simp [low]

theorem one_low_mul (n r : ℕ) (A B : Fin (n - r) → Fin r → Q.x.K) :
    (1 + low Q n r A) * (1 + low Q n r B) = 1 + low Q n r (A + B) := by
  rw [add_mul, one_mul, mul_add, mul_one, low_mul_low, add_zero, add_assoc, add_comm (low Q n r B), low_add]

theorem sig_delta : Q.σ Q.δv = -Q.δv := by
  rw [QL.δv, Q.ext, G.δσ, map_neg]

theorem conj_embedding₂ (a : Q.y.K) : Q.σ (Q.e.f a) = Q.e.f a := (Q.fix _).2 ⟨a, rfl⟩

theorem conjMatrix_one_add_low (n r : ℕ) (A : Fin (n - r) → Fin r → Q.x.K) :
    Q.entrywiseConjugate (1 + low Q n r A) = 1 + low Q n r (fun i c => Q.σ (A i c)) := by
  refine Matrix.ext fun i c => ?_
  simp only [QL.entrywiseConjugate, low, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, map_add, apply_dite Q.σ,
    apply_ite Q.σ, map_one, map_zero]

theorem orbitPoint_eq_one_add_low (n r : ℕ) (X : Fin (n - r) → Fin r → Q.y.K) :
    Q.sX n r X = 1 + low Q n r (fun i c => 2 * Q.δv * Q.e.f (X i c)) := by
  refine Matrix.ext fun i c => ?_
  by_cases h' : i = c
  · subst h'
    simp [QL.sX, low, show ¬ (r ≤ i.val ∧ i.val < r) by omega]
  · by_cases h : r ≤ i.val ∧ c.val < r <;> simp [QL.sX, low, h, h']

theorem act_mul' (n : ℕ) (s g h : Matrix (Fin n) (Fin n) Q.x.K) : Q.act s (g * h) = Q.act (Q.act s g) h := by
  simp only [QL.act, QL.entrywiseConjugate, Matrix.mul_inv_rev, Matrix.map_mul, Matrix.mul_assoc]

theorem act_shift (n r : ℕ) (e X : Fin (n - r) → Fin r → Q.y.K) :
    Q.act (Q.sX n r e) (1 + low Q n r (fun i c => Q.δv * Q.e.f (X i c))) = Q.sX n r (e - X) := by
  have hinv : (1 + low Q n r (fun i c => Q.δv * Q.e.f (X i c)))⁻¹ = 1 + low Q n r (fun i c => -(Q.δv * Q.e.f (X i c))) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [one_low_mul, show ((fun i c => Q.δv * Q.e.f (X i c)) + fun i c => -(Q.δv * Q.e.f (X i c))) = 0 by
      funext i c; simp, low_zero, add_zero]
  rw [QL.act, hinv, conjMatrix_one_add_low, orbitPoint_eq_one_add_low, orbitPoint_eq_one_add_low, one_low_mul, one_low_mul]
  refine congrArg (fun A => 1 + low Q n r A) ?_
  funext i c
  simp only [Pi.add_apply, Pi.sub_apply, map_mul, sig_delta, conj_embedding₂, map_sub]
  ring

def X0 (n r j : ℕ) (X : Fin (j - r) × Fin r → Q.y.K) : Fin (n - r) → Fin r → Q.y.K := fun i c =>
  if h : i.val < j - r then X (⟨i.val, h⟩, c) else 0

variable {n r j : ℕ}

theorem lt_iff_lt_and_not_corner (hj : j + 1 = n) (p : Fin (n - r) × Fin (n - r)) :
    (p.1 < p.2) ↔ (p.1 < p.2 ∧ ¬ (j - r ≤ p.1.val ∧ n - 2 * r + (j + r - n) ≤ p.2.val)) := by
  refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
  have := p.2.isLt
  rw [Fin.lt_def] at h
  omega

def eY (hj : j + 1 = n) : Tri (n - r) ≃ TYd n r j := Equiv.subtypeEquivRight (lt_iff_lt_and_not_corner hj)

theorem isEmpty_cornerIndex (hj : j + 1 = n) : IsEmpty (TYk n r j) := ⟨fun p => by
  have := p.1.2.isLt
  have h := p.2.1
  have := p.2.2.1
  rw [Fin.lt_def] at h
  omega⟩

theorem uJ_eq_one_add_low_mul_lrU (hj : j + 1 = n) (hr : r ≤ j) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K)
    (yk : TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K) :
    Q.uJ n r j X yd yk z = (1 + low Q n r (fun i c => Q.δv * Q.e.f (X0 Q n r j X i c))) *
      Q.lrU n r (fun p => yd (eY hj p)) := by
  have hlow : ∀ A, low Q n r A * Q.lrU n r (fun p => yd (eY hj p)) = low Q n r A := by
    intro A
    refine Matrix.ext fun i c => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single c]
    · simp [QL.lrU]
    · intro t _ htc
      by_cases ht : t.val < r
      · simp [QL.lrU, htc, show ¬ r ≤ t.val by omega]
      · simp [low, ht]
    · simp
  rw [add_mul, one_mul, hlow]
  refine Matrix.ext fun i c => ?_
  rw [Matrix.add_apply]
  simp only [QL.uJ, QL.lrU, low, Matrix.of_apply]
  have hi := i.isLt
  have hc := c.isLt
  by_cases h : i = c
  · have : i.val = c.val := congrArg Fin.val h
    rw [if_pos h, if_pos h, dif_neg (by omega), add_zero]
  rw [if_neg h, if_neg h]
  by_cases h1 : r ≤ i.val ∧ r ≤ c.val ∧ i.val < c.val
  · have h2 : ¬ (j - r ≤ i.val - r ∧ n - 2 * r + (j + r - n) ≤ c.val - r) := by omega
    rw [dif_pos h1, dif_pos h1, dif_neg h2, dif_neg (show ¬ (r ≤ i.val ∧ c.val < r) by omega), add_zero]
    rfl
  rw [dif_neg h1, dif_neg h1, zero_add]
  by_cases h3 : r ≤ i.val ∧ c.val < r
  · rw [dif_pos h3]
    by_cases h4 : i.val < j
    · rw [dif_pos ⟨h3.1, h4, h3.2⟩, X0, dif_pos (show i.val - r < j - r by omega)]
    · rw [dif_neg (show ¬ (r ≤ i.val ∧ i.val < j ∧ c.val < r) by omega), dif_neg (show ¬ (i.val < r ∧ j + 1 ≤ c.val) by omega),
        X0, dif_neg (show ¬ i.val - r < j - r by omega), map_zero, mul_zero]
  · rw [dif_neg (show ¬ (r ≤ i.val ∧ i.val < j ∧ c.val < r) by omega), dif_neg (show ¬ (i.val < r ∧ j + 1 ≤ c.val) by omega),
      dif_neg h3]

theorem uJ_apply_eq_lrU_of_lt (hj : j + 1 = n) (hr : r ≤ j) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K)
    (yk : TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K) (i c : Fin n) (h : i.val < c.val) :
    Q.uJ n r j X yd yk z i c = Q.lrU n r (fun p => yd (eY hj p)) i c := by
  have hi := i.isLt
  have hc := c.isLt
  simp only [QL.uJ, QL.lrU, Matrix.of_apply]
  have hne : i ≠ c := fun e => by rw [e] at h; omega
  rw [if_neg hne, if_neg hne]
  by_cases h1 : r ≤ i.val ∧ r ≤ c.val ∧ i.val < c.val
  · have h2 : ¬ (j - r ≤ i.val - r ∧ n - 2 * r + (j + r - n) ≤ c.val - r) := by omega
    rw [dif_pos h1, dif_pos h1, dif_neg h2]
    rfl
  · rw [dif_neg h1, dif_neg h1, dif_neg (show ¬ (r ≤ i.val ∧ i.val < j ∧ c.val < r) by omega),
      dif_neg (show ¬ (i.val < r ∧ j + 1 ≤ c.val) by omega)]

theorem eJ_sub_X0_eq_dite (hj : j + 1 = n) (h2r : 2 * r < n) (hr : r ≤ j) (P : Fin (n - r - 1) × Fin r → Q.y.K)
    (X : Fin (j - r) × Fin r → Q.y.K) (hX : ∀ (i : Fin (n - r - 1)) (i' : Fin (j - r)) (c : Fin r),
      i'.val = i.val → X (i', c) = -P (i, c)) :
    Q.eJ n r j - X0 Q n r j X =
      fun i => if h : i.val < n - r - 1 then (fun c => P (⟨i.val, h⟩, c)) else Q.eLast r := by
  funext i c
  have hi := i.isLt
  have hc := c.isLt
  simp only [QL.eJ, X0, Pi.sub_apply]
  by_cases h : i.val < n - r - 1
  · have he : ¬ (i.val = n - 2 * r + c.val ∧ j + r - n ≤ c.val) := by omega
    have h' : i.val < j - r := by omega
    rw [if_neg he, dif_pos h', dif_pos h, hX ⟨i.val, h⟩ ⟨i.val, h'⟩ c rfl]
    simp
  · have h' : ¬ i.val < j - r := by omega
    rw [dif_neg h', dif_neg h, sub_zero]
    exact if_congr (by omega) rfl rfl

theorem matrixCharacter_section_eq_superdiagonal (hj : j + 1 = n) (hr : r ≤ j) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K)
    (yk : TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K) :
    Q.inertSuperdiagonalCharacter (Q.uJ n r j X yd yk z) =
      (Q.Dy.ψ (∑ q : Tri (n - r), if q.1.1.val + 1 = q.1.2.val then yd (eY hj q) else 0) : ℂ) := by
  rw [QL.inertSuperdiagonalCharacter, Q.psiF]
  congr 2
  rw [map_sum, Finset.mul_sum, ← Fintype.sum_prod_type' (f := fun i c : Fin n =>
    if i.val + 1 = c.val then Q.uJ n r j X yd yk z i c else 0)]
  refine (Finset.sum_bij_ne_zero (fun q _ _ => ((⟨q.1.1.val + r, by omega⟩ : Fin n), (⟨q.1.2.val + r, by omega⟩ : Fin n)))
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_).symm
  · intro q _ _ q' _ _ h
    simp only [Prod.ext_iff, Fin.ext_iff] at h
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · rintro ⟨i, c⟩ _ h
    have hi := i.isLt
    have hc := c.isLt
    have hh : i.val + 1 = c.val := by by_contra hh; exact h (if_neg hh)
    have hne : i ≠ c := fun e => by rw [e] at hh; omega
    rw [if_pos hh, uJ_apply_eq_lrU_of_lt Q hj hr X yd yk z i c (by omega)] at h
    simp only [QL.lrU, Matrix.of_apply, if_neg hne] at h
    by_cases h1 : r ≤ i.val ∧ r ≤ c.val ∧ i.val < c.val
    · rw [dif_pos h1] at h
      refine ⟨⟨(⟨i.val - r, by omega⟩, ⟨c.val - r, by omega⟩), by simp only [Fin.lt_def]; omega⟩, Finset.mem_univ _, ?_, ?_⟩
      · simp only
        rw [if_pos (show i.val - r + 1 = c.val - r by omega)]
        exact h
      · simp only [Prod.ext_iff, Fin.ext_iff]
        omega
    · rw [dif_neg h1] at h
      exact absurd rfl h
  · intro q _ h
    obtain ⟨⟨a, b⟩, hab⟩ := q
    have hab' : a.val < b.val := hab
    have hh : a.val + 1 = b.val := by by_contra hh; simp [hh] at h
    simp only
    rw [if_pos hh, if_pos (show a.val + r + 1 = b.val + r by omega), uJ_apply_eq_lrU_of_lt Q hj hr X yd yk z _ _ (by simp only; omega)]
    simp only [QL.lrU, Matrix.of_apply]
    rw [if_neg (by simp only [Fin.ext_iff]; omega), dif_pos (by omega)]
    simp [QL.δv]

end ArtinGaloisProofs.InertLastOrbit
