import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalConvergence.IntegrableOfProper
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertOrbitalIntegrability.jj
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

variable {n r j : ℕ}

theorem sum_cast {K : Type} [AddCommMonoid K] {l n : ℕ} (h : l ≤ n) (g : Fin n → K)
    (hg : ∀ b : Fin n, l ≤ b.val → g b = 0) : ∑ b, g b = ∑ b : Fin l, g (Fin.castLE h b) := by
  rw [show (∑ b : Fin l, g (Fin.castLE h b)) = ∑ b ∈ Finset.univ.map (Fin.castLEEmb h), g b from
    (Finset.sum_map Finset.univ (Fin.castLEEmb h) g).symm]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  apply hg
  by_contra hlt0
  have hlt := not_le.1 hlt0
  exact hx (Finset.mem_map.2 ⟨⟨x.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

theorem sX_apply_of_row_lt (X : Fin (n - r) → Fin r → Q.y.K) (i c : Fin n) (hi : i.val < r) :
    Q.sX n r X i c = if i = c then 1 else 0 := by
  by_cases h : i = c
  · simp [QL.sX, h]
  · simp only [QL.sX, Matrix.of_apply, if_neg h]; rw [dif_neg (by omega)]

theorem sX_apply_of_le_row (X : Fin (n - r) → Fin r → Q.y.K) (a c : Fin n) (ha : r ≤ a.val) :
    Q.sX n r X a c = if a = c then 1 else
      if h : c.val < r then 2 * Q.δv * Q.e.f (X ⟨a.val - r, by omega⟩ ⟨c.val, h⟩) else 0 := by
  by_cases h : a = c
  · simp [QL.sX, h]
  · simp only [QL.sX, Matrix.of_apply, if_neg h]
    by_cases hc : c.val < r
    · rw [dif_pos ⟨ha, hc⟩, dif_pos hc]
    · rw [dif_neg (by omega), dif_neg hc]

theorem ul_apply_eq_ite_of_le_row (P : Matrix (Fin r) (Fin r) Q.x.K) (b c : Fin n) (hb : r ≤ b.val) :
    Q.ul n P b c = if b = c then 1 else 0 := by
  simp only [QL.ul, Matrix.of_apply]; rw [dif_neg (by omega)]

theorem ul_apply_eq_ite_of_le_col₂ (P : Matrix (Fin r) (Fin r) Q.x.K) (b c : Fin n) (hc : r ≤ c.val) :
    Q.ul n P b c = if b = c then 1 else 0 := by
  simp only [QL.ul, Matrix.of_apply]; rw [dif_neg (by omega)]

theorem ul_apply_upper_left (P : Matrix (Fin r) (Fin r) Q.x.K) (b c : Fin n) (hb : b.val < r) (hc : c.val < r) :
    Q.ul n P b c = P ⟨b.val, hb⟩ ⟨c.val, hc⟩ := by
  simp only [QL.ul, Matrix.of_apply]; rw [dif_pos ⟨hb, hc⟩]

theorem uJ_zero_apply_of_row_lt (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (i c : Fin n) (hi : i.val < r) : Q.uJ n r j X yd yk (fun _ => 0) i c = if i = c then 1 else 0 := by
  by_cases h : i = c
  · simp [QL.uJ, h]
  · simp only [QL.uJ, Matrix.of_apply, if_neg h]
    rw [dif_neg (by omega), dif_neg (by omega)]
    split_ifs <;> rfl

theorem uJ_zero_eq_zero_of_below_diag (hrj : r ≤ j) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K)
    (yk : TYk n r j → Q.x.K) (a c : Fin n) (ha : j ≤ a.val) (hc : c.val < a.val) :
    Q.uJ n r j X yd yk (fun _ => 0) a c = 0 := by
  have hne : a ≠ c := fun h => by subst h; omega
  simp only [QL.uJ, Matrix.of_apply, if_neg hne]
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]

theorem uJ_zero_apply_self (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (a : Fin n) : Q.uJ n r j X yd yk (fun _ => 0) a a = 1 := by simp [QL.uJ]

theorem nZ_apply_of_le_row (z : Fin r × Fin (n - j - 1) → Q.x.K) (b c : Fin n) (hb : r ≤ b.val) :
    Q.nZ n r j z b c = if b = c then 1 else 0 := by
  by_cases h : b = c
  · simp [QL.nZ, h]
  · simp only [QL.nZ, Matrix.of_apply, if_neg h]; rw [dif_neg (by omega)]

theorem nZ_mul_ul_apply_of_le_row (z : Fin r × Fin (n - j - 1) → Q.x.K) (P : Matrix (Fin r) (Fin r) Q.x.K) (b c : Fin n)
    (hb : r ≤ b.val) : (Q.nZ n r j z * Q.ul n P) b c = if b = c then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · rw [nZ_apply_of_le_row Q z b b hb, if_pos rfl, one_mul, ul_apply_eq_ite_of_le_row Q P b c hb]
  · intro b' _ hb'; rw [nZ_apply_of_le_row Q z b b' hb, if_neg (Ne.symm hb'), zero_mul]
  · simp

theorem nZ_mul_ul_apply_of_row_lt (hrj : r ≤ j) (z : Fin r × Fin (n - j - 1) → Q.x.K) (P : Matrix (Fin r) (Fin r) Q.x.K)
    (i c : Fin n) (hi : i.val < r) (hc : c.val ≤ j) : (Q.nZ n r j z * Q.ul n P) i c = Q.ul n P i c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [QL.nZ]
  · intro b _ hb
    simp only [QL.nZ, Matrix.of_apply, if_neg (Ne.symm hb)]
    split_ifs with h1
    · rw [ul_apply_eq_ite_of_le_row Q P b c (by omega), if_neg (fun e => by subst e; omega), mul_zero]
    · rw [zero_mul]
  · simp

theorem hM_eq (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) (P : Matrix (Fin r) (Fin r) Q.x.K) :
    Q.stabiliserQuotientSection n r j X yd yk z * Q.ul n P = Q.uJ n r j X yd yk (fun _ => 0) * (Q.nZ n r j z * Q.ul n P) := by
  rw [QL.stabiliserQuotientSection, Matrix.mul_assoc]

theorem stabiliserQuotientSection_mul_ul_apply_of_le (hrj : r ≤ j) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K)
    (yk : TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K) (P : Matrix (Fin r) (Fin r) Q.x.K)
    (a c : Fin n) (ha : j ≤ a.val) :
    (Q.stabiliserQuotientSection n r j X yd yk z * Q.ul n P) a c = Q.uJ n r j X yd yk (fun _ => 0) a c := by
  rw [hM_eq, Matrix.mul_apply, Finset.sum_eq_single c]
  · by_cases hca : c.val < a.val
    · rw [uJ_zero_eq_zero_of_below_diag Q hrj X yd yk a c ha hca, zero_mul]
    · rw [nZ_mul_ul_apply_of_le_row Q z P c c (by omega), if_pos rfl, mul_one]
  · intro b _ hb
    by_cases hba : b.val < a.val
    · rw [uJ_zero_eq_zero_of_below_diag Q hrj X yd yk a b ha hba, zero_mul]
    · rw [nZ_mul_ul_apply_of_le_row Q z P b c (by omega), if_neg hb, mul_zero]
  · simp

theorem hM_top (hrj : r ≤ j) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K)
    (yk : TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K) (P : Matrix (Fin r) (Fin r) Q.x.K)
    (i c : Fin n) (hi : i.val < r) (hc : c.val ≤ j) :
    (Q.stabiliserQuotientSection n r j X yd yk z * Q.ul n P) i c = Q.ul n P i c := by
  rw [hM_eq, Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [uJ_zero_apply_of_row_lt Q X yd yk i i hi, if_pos rfl, one_mul, nZ_mul_ul_apply_of_row_lt Q hrj z P i c hi hc]
  · intro b _ hb; rw [uJ_zero_apply_of_row_lt Q X yd yk i b hi, if_neg (Ne.symm hb), zero_mul]
  · simp

theorem act_eq {n : ℕ} (s h : Matrix (Fin n) (Fin n) Q.x.K) (hu : IsUnit h.det) :
    h * Q.act s h = s * Q.entrywiseConjugate h := by
  rw [QL.act, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]

theorem vanish (hr : r ≤ n) (h2r : 2 * r ≤ n) (hrj : r ≤ j) (hl : n < j + r) (X : Fin (j - r) × Fin r → Q.y.K)
    (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K)
    (P : Matrix (Fin r) (Fin r) Q.x.K)
    (hP : ∀ b c : Fin r, j + r - n + 1 ≤ b.val → c.val < j + r - n + 1 → P b c = 0)
    (S : Matrix (Fin n) (Fin n) Q.x.K)
    (hS : (Q.stabiliserQuotientSection n r j X yd yk z * Q.ul n P) * S = Q.sX n r (Q.eJ n r j) * Q.entrywiseConjugate (Q.stabiliserQuotientSection n r j X yd yk z * Q.ul n P))
    (c : Fin n) (hc : c.val < j + r - n + 1) : ∀ a : Fin n, j + 1 ≤ a.val → S a c = 0 := by
  suffices H : ∀ d : ℕ, ∀ a : Fin n, j + 1 ≤ a.val → n - a.val ≤ d → S a c = 0 from
    fun a ha => H _ a ha le_rfl
  intro d
  induction d with
  | zero => intro a _ h; omega
  | succ d ih =>
    intro a ha hd
    have e := congrFun (congrFun hS a) c
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single a] at e
    · rw [stabiliserQuotientSection_mul_ul_apply_of_le Q hrj X yd yk z P a a (by omega), uJ_zero_apply_self, one_mul] at e
      rw [e]
      apply Finset.sum_eq_zero
      intro b _
      simp only [QL.entrywiseConjugate, Matrix.map_apply]
      rw [sX_apply_of_le_row Q _ a b (by omega)]
      by_cases hab : a = b
      · subst hab
        rw [if_pos rfl, one_mul, stabiliserQuotientSection_mul_ul_apply_of_le Q hrj X yd yk z P a c (by omega),
          uJ_zero_eq_zero_of_below_diag Q hrj X yd yk a c (by omega) (by omega), map_zero]
      · rw [if_neg hab]
        by_cases hb : b.val < r
        · rw [dif_pos hb]
          simp only [QL.eJ]
          split_ifs with h2
          · rw [hM_top Q hrj X yd yk z P b c hb (by omega), ul_apply_upper_left Q P b c hb (by omega),
              hP ⟨b.val, hb⟩ ⟨c.val, by omega⟩ (by obtain ⟨h3, h4⟩ := h2; simp only [Fin.val_mk] at h3 h4 ⊢; omega)
                (by simp only [Fin.val_mk]; omega), map_zero, mul_zero]
          · rw [map_zero, mul_zero, zero_mul]
        · rw [dif_neg hb, zero_mul]
    · intro b _ hb
      by_cases hba : b.val < a.val
      · rw [stabiliserQuotientSection_mul_ul_apply_of_le Q hrj X yd yk z P a b (by omega), uJ_zero_eq_zero_of_below_diag Q hrj X yd yk a b (by omega) hba, zero_mul]
      · rw [ih b (by omega) (by omega), mul_zero]
    · simp

end ArtinGaloisProofs.InertOrbitalIntegrability.jj
