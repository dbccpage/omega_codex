import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitBoundedness.LeftFactor
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.OrbitBoundedCoordinates
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : QS G)

def SubIdentityEntry {K : Type} [Field K] {n : ℕ} (N : Matrix (Fin n) (Fin n) K) (c i : Fin n) : K := N c i - if c = i then 1 else 0

theorem solve {α : Type} {s : Set α} {n r j : ℕ} (hrn : r ≤ n) (hrj : r ≤ j) (hjn : j < n)
    (d : Q.x.K) (hd : d ≠ 0) (Gf Nf Hf : α → Matrix (Fin n) (Fin n) Q.x.K)
    (hGNH : ∀ x, Gf x = Nf x * Hf x) (hH : HasBoundedEntriesOn s Hf)
    (hN : ∀ x (c i : Fin n), (r ≤ c.val ∨ i.val ≤ j) → Nf x c i = if c = i then 1 else 0)
    (hpiv : ∀ x (i m : Fin n) (hi : j < i.val) (hb : n - r + (j + r - n) ≤ i.val), j < m.val →
      Gf x m ⟨i.val - (n - r), by omega⟩ = if m = i then -d else 0)
    (hpt : ∀ x (i c : Fin n) (hi : j < i.val) (hb : n - r + (j + r - n) ≤ i.val), c.val < r →
      Gf x c ⟨i.val - (n - r), by omega⟩ = if c.val = i.val - (n - r) then 1 else 0)
    (hmid : ∀ x (m i : Fin n), j ≤ m.val → m.val < n - r + (j + r - n) → r ≤ i.val → i.val < m.val → Gf x m i = 0)
    (hdiag : ∀ x (i : Fin n), j ≤ i.val → i.val < n - r + (j + r - n) → Gf x i i = 1)
    (hlow : ∀ x (c i : Fin n) (hc : c.val < r), j + r ≤ n → r ≤ i.val → i.val < n - r →
      Gf x ⟨c.val + (n - r), by omega⟩ i = -(d * Gf x c i)) :
    HasBoundedEntriesOn s Nf := by
  have hrow : ∀ x (m : Fin n), r ≤ m.val → ∀ col, Gf x m col = Hf x m col := by
    intro x m hm col
    rw [hGNH x, Matrix.mul_apply, Finset.sum_eq_single m]
    · rw [hN x m m (Or.inl hm), if_pos rfl, one_mul]
    · intro k _ hk
      rw [hN x m k (Or.inl hm), if_neg (Ne.symm hk), zero_mul]
    · simp
  have hGb : ∀ (m : Fin n), r ≤ m.val → ∀ col, Bd s (fun x => Gf x m col) :=
    fun m hm col => (hH m col).congr fun x _ => hrow x m hm col
  have hZ0 : ∀ x (c i : Fin n), (r ≤ c.val ∨ i.val ≤ j) → SubIdentityEntry (Nf x) c i = 0 := by
    intro x c i h
    rw [SubIdentityEntry, hN x c i h, sub_self]
  have hsum : ∀ x (c col : Fin n), Gf x c col - Hf x c col = ∑ k, SubIdentityEntry (Nf x) c k * Gf x k col := by
    intro x c col
    have e1 : Hf x c col = ∑ k, (if c = k then (1 : Q.x.K) else 0) * Hf x k col := by
      rw [Finset.sum_eq_single c]
      · simp
      · intro k _ hk
        rw [if_neg (Ne.symm hk), zero_mul]
      · simp
    rw [show Gf x c col = (Nf x * Hf x) c col by rw [hGNH x], Matrix.mul_apply, e1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_mul]
    by_cases hk : k.val ≤ j
    · have h0 := hZ0 x c k (Or.inr hk)
      rw [SubIdentityEntry] at h0
      rw [h0, zero_mul, SubIdentityEntry, h0, zero_mul]
    · rw [hrow x k (by omega) col, SubIdentityEntry]
  have hP : ∀ (c i : Fin n), c.val < r → j < i.val → n - r + (j + r - n) ≤ i.val →
      Bd s (fun x => SubIdentityEntry (Nf x) c i) := by
    intro c i hc hi hb
    have key : ∀ x, SubIdentityEntry (Nf x) c i * (-d) =
        Gf x c ⟨i.val - (n - r), by omega⟩ - Hf x c ⟨i.val - (n - r), by omega⟩ := by
      intro x
      rw [hsum x c, Finset.sum_eq_single i]
      · rw [hpiv x i i hi hb hi, if_pos rfl]
      · intro k _ hk
        by_cases hkj : k.val ≤ j
        · rw [hZ0 x c k (Or.inr hkj), zero_mul]
        · rw [hpiv x i k hi hb (by omega), if_neg hk, mul_zero]
      · simp
    refine Bd.of_mul_const (-d) ?_ (neg_ne_zero.2 hd)
    refine ((bd_const (if c.val = i.val - (n - r) then (1 : Q.x.K) else 0)).sub (hH c ⟨i.val - (n - r), by omega⟩)).congr fun x _ => ?_
    rw [key x, hpt x i c hi hb hc]
  have hM : ∀ (c : Fin n), c.val < r → ∀ m : ℕ, ∀ i : Fin n, i.val < m → j < i.val →
      i.val < n - r + (j + r - n) → Bd s (fun x => SubIdentityEntry (Nf x) c i) := by
    intro c hc m
    induction m with
    | zero => intro i h; omega
    | succ m ih =>
      intro i him hi hib
      have h0 : j + r ≤ n := by omega
      have hir : r ≤ i.val := by omega
      have hic : i.val < n - r := by omega
      have hL : Bd s (fun x => Gf x c i - Hf x c i) := by
        refine (((hGb ⟨c.val + (n - r), by omega⟩ (by (first | omega | (simp only [Fin.val_mk] at *; omega))) i).mul (bd_const (-d⁻¹))).sub
          (hH c i)).congr fun x _ => ?_
        have e : -(d * Gf x c i) * -d⁻¹ = Gf x c i := by field_simp
        rw [hlow x c i hc h0 hir hic, e]
      have hsplit : ∀ x, Gf x c i - Hf x c i =
          SubIdentityEntry (Nf x) c i + ∑ k ∈ Finset.univ.erase i, SubIdentityEntry (Nf x) c k * Gf x k i := by
        intro x
        rw [hsum x c i, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag x i (by omega) hib, mul_one]
      have hT : Bd s (fun x => ∑ k ∈ Finset.univ.erase i, SubIdentityEntry (Nf x) c k * Gf x k i) := by
        refine bounded_finset_sum _ (fun k x => SubIdentityEntry (Nf x) c k * Gf x k i) fun k hk => ?_
        have hki : k.val ≠ i.val := fun e => Finset.ne_of_mem_erase hk (Fin.ext e)
        by_cases hkj : k.val ≤ j
        · exact (bd_const 0).congr fun x _ => by rw [hZ0 x c k (Or.inr hkj), zero_mul]
        · by_cases hkb : n - r + (j + r - n) ≤ k.val
          · exact (hP c k hc (by omega) hkb).mul (hGb k (by omega) i)
          · by_cases hki' : k.val < i.val
            · exact (ih k (by omega) (by omega) (by omega)).mul (hGb k (by omega) i)
            · exact (bd_const 0).congr fun x _ => by
                rw [hmid x k i (by omega) (by omega) hir (by omega), mul_zero]
      exact (hL.sub hT).congr fun x _ => by rw [hsplit x]; ring
  intro c i
  have hz : Bd s (fun x => SubIdentityEntry (Nf x) c i) := by
    by_cases h : r ≤ c.val ∨ i.val ≤ j
    · exact (bd_const 0).congr fun x _ => hZ0 x c i h
    · simp only [not_or, not_le] at h
      by_cases hb : n - r + (j + r - n) ≤ i.val
      · exact hP c i h.1 h.2 hb
      · exact hM c h.1 (i.val + 1) i (by omega) h.2 (by omega)
  exact (hz.add (bd_const (if c = i then (1 : Q.x.K) else 0))).congr fun x _ => by rw [SubIdentityEntry]; ring

end ArtinGaloisProofs.OrbitBoundedCoordinates
