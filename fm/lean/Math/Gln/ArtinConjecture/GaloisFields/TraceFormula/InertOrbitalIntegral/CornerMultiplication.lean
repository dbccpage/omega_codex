import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegral.CompactNeighbourhood
set_option autoImplicit false
open MeasureTheory Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MirabolicCoordinates
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)

theorem act_mul {n : ℕ} (s A B : Matrix (Fin n) (Fin n) Q.x.K) : Q.act s (A * B) = Q.act (Q.act s A) B := by
  have hm : ∀ X Y : Matrix (Fin n) (Fin n) Q.x.K, (X * Y).map Q.σ = X.map Q.σ * Y.map Q.σ :=
    fun X Y => Matrix.map_mul (f := (Q.σ : Q.x.K →+* Q.x.K))
  unfold QL.act QL.entrywiseConjugate
  rw [Matrix.mul_inv_rev, hm]
  simp only [Matrix.mul_assoc]

variable {Q}

theorem cornerBlock_apply_inside {n r : ℕ} (p : Matrix (Fin r) (Fin r) Q.x.K) (i j : Fin n) (hi : i.val < r) (hj : j.val < r) :
    Q.ul n p i j = p ⟨i, hi⟩ ⟨j, hj⟩ := by
  unfold QL.ul; rw [Matrix.of_apply, dif_pos ⟨hi, hj⟩]

theorem cornerBlock_apply_outside {n r : ℕ} (p : Matrix (Fin r) (Fin r) Q.x.K) (i j : Fin n) (h : ¬ (i.val < r ∧ j.val < r)) :
    Q.ul n p i j = (1 : Matrix (Fin n) (Fin n) Q.x.K) i j := by
  unfold QL.ul; rw [Matrix.of_apply, dif_neg h, Matrix.one_apply]

theorem sum_castLE {n r : ℕ} (h : r ≤ n) (f : Fin n → Q.x.K) (hf : ∀ k : Fin n, r ≤ k.val → f k = 0) :
    ∑ k : Fin n, f k = ∑ k : Fin r, f (Fin.castLE h k) := by
  have e := Finset.sum_map Finset.univ (Fin.castLEEmb h) f
  rw [show (∑ k : Fin r, f (Fin.castLE h k)) = ∑ x ∈ Finset.univ, f ((Fin.castLEEmb h) x) from rfl, ← e]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  apply hf
  by_contra hlt
  push Not at hlt
  apply hk
  rw [Finset.mem_map]
  exact ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩

theorem cornerBlock_map_mul {n r : ℕ} (h : r ≤ n) (a b : Matrix (Fin r) (Fin r) Q.x.K) :
    Q.ul n (a * b) = Q.ul n a * Q.ul n b := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply]
  by_cases hi : i.val < r
  · rw [sum_castLE (Q := Q) h]
    · by_cases hj : j.val < r
      · rw [cornerBlock_apply_inside (a * b) i j hi hj, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [cornerBlock_apply_inside a i _ hi l.isLt, cornerBlock_apply_inside b _ j l.isLt hj]
        rfl
      · rw [cornerBlock_apply_outside (a * b) i j (fun hh => hj hh.2), Matrix.one_apply_ne (fun (e : i = j) => hj (e ▸ hi))]
        refine (Finset.sum_eq_zero fun l _ => ?_).symm
        have hne : Fin.castLE h l ≠ j := fun e => hj (by rw [← e]; exact l.isLt)
        rw [cornerBlock_apply_outside b _ j (fun hh => hj hh.2), Matrix.one_apply_ne hne, mul_zero]
    · intro l hl
      have hne : i ≠ l := fun e => by rw [e] at hi; omega
      rw [cornerBlock_apply_outside a i l (fun hh => by omega), Matrix.one_apply_ne hne, zero_mul]
  · have : ∀ l : Fin n, Q.ul n a i l = (1 : Matrix (Fin n) (Fin n) Q.x.K) i l :=
      fun l => cornerBlock_apply_outside a _ _ (fun hh => hi hh.1)
    simp only [this]
    rw [← Matrix.mul_apply, Matrix.one_mul, cornerBlock_apply_outside (a * b) i j (fun hh => hi hh.1), cornerBlock_apply_outside b i j (fun hh => hi hh.1)]

def idx {n r : ℕ} (hr : r ≤ n - r) (k : Fin r) (t : OffBlockIndex n r) : OffBlockIndex n r :=
  ⟨(Fin.castLE (hr.trans (Nat.sub_le n r)) k, t.1.2), by
    have h1 := t.2.2.1
    refine ⟨?_, h1, ?_, ?_⟩
    · show k.val < t.1.2.val
      omega
    · show ¬ n - r ≤ k.val
      omega
    · show ¬ (r ≤ k.val ∧ _)
      omega⟩

def Tm {n r : ℕ} (hr : r ≤ n - r) (p : Matrix (Fin r) (Fin r) Q.x.K) (b : OffBlockIndex n r → Q.x.K) : OffBlockIndex n r → Q.x.K :=
  fun t => if h : t.1.1.val < r then ∑ l : Fin r, p ⟨t.1.1.val, h⟩ l * b (idx hr l t) else b t

end ArtinGaloisProofs.MirabolicCoordinates
