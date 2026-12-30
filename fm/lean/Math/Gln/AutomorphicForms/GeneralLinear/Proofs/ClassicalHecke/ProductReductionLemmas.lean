import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.HermiteNormalForms

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HermiteProductSurjection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalHecke

lemma tri_of_mul {n : ℕ} (X T D : Matrix (Fin n) (Fin n) ℤ) (hT : ∀ a b, b < a → T a b = 0) (hT0 : ∀ a, T a a ≠ 0)
    (hD : ∀ a b, b < a → D a b = 0) (h : X * T = D) : (∀ a b, b < a → X a b = 0) ∧ ∀ a, X a a * T a a = D a a := by
  have key : ∀ a b, (∀ k, k < b → X a k = 0) → X a b * T b b = D a b := by
    intro a b hk
    rw [← h, Matrix.mul_apply]
    symm
    apply Finset.sum_eq_single b
    · intro k _ hkb
      rcases lt_or_gt_of_ne hkb with h1 | h1
      · rw [hk k h1, zero_mul]
      · rw [hT k b h1, mul_zero]
    · simp
  have low : ∀ a b, b < a → X a b = 0 := by
    intro a b
    induction b using WellFoundedLT.induction with
    | ind b ih =>
      intro hb
      have := key a b (fun k hk => ih k hk (hk.trans hb))
      rw [hD a b hb] at this
      exact (mul_eq_zero.1 this).resolve_right (hT0 b)
  exact ⟨low, fun a => key a a (fun k hk => low a k hk)⟩

lemma prods {ι : Type} [Fintype ι] (d : ι → ℕ) (m m' : ℕ) (hc : m.Coprime m') (hd : ∏ a, d a = m * m') :
    (∀ a, d a = (d a).gcd m * (d a).gcd m') ∧ ∏ a, (d a).gcd m = m ∧ ∏ a, (d a).gcd m' = m' := by
  have h1 : ∀ a, d a = (d a).gcd m * (d a).gcd m' := by
    intro a
    rw [← Nat.Coprime.gcd_mul _ hc]
    exact (Nat.gcd_eq_left (hd ▸ Finset.dvd_prod_of_mem d (Finset.mem_univ a))).symm
  have h2 : (∏ a, (d a).gcd m) * ∏ a, (d a).gcd m' = m * m' := by
    rw [← Finset.prod_mul_distrib, ← hd]
    exact Finset.prod_congr rfl fun a _ => (h1 a).symm
  have c1 : (∏ a, (d a).gcd m).Coprime m' :=
    Nat.Coprime.prod_left fun a _ => Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) hc
  have c2 : (∏ a, (d a).gcd m').Coprime m :=
    Nat.Coprime.prod_left fun a _ => Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) hc.symm
  refine ⟨h1, Nat.dvd_antisymm ?_ ?_, Nat.dvd_antisymm ?_ ?_⟩
  · exact c1.dvd_of_dvd_mul_right (h2 ▸ Dvd.intro _ rfl)
  · exact c2.symm.dvd_of_dvd_mul_right (h2 ▸ Dvd.intro _ rfl)
  · exact c2.dvd_of_dvd_mul_left (h2 ▸ Dvd.intro_left _ rfl)
  · exact c1.symm.dvd_of_dvd_mul_left (h2 ▸ Dvd.intro_left _ rfl)

lemma exists_lt_dvd_sub_int (c : ℕ) (hc : 0 < c) (r : ℤ) : ∃ t : ℕ, t < c ∧ (c : ℤ) ∣ r - t := by
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  refine ⟨(r % c).toNat, ?_, ?_⟩
  · have := Int.emod_lt_of_pos r hc'
    have h0 := Int.emod_nonneg r hc'.ne'
    omega
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg r hc'.ne')]
    exact Int.dvd_self_sub_emod

lemma exists_lt_dvd_sub_zmod (N c : ℕ) [NeZero N] (hc : 0 < c) (r : ZMod N) : ∃ t : ℕ, t < c ∧ (c : ZMod N) ∣ r - t := by
  refine ⟨r.val % c, Nat.mod_lt _ hc, ⟨((r.val / c : ℕ) : ZMod N), ?_⟩⟩
  have h : ((c * (r.val / c) + r.val % c : ℕ) : ZMod N) = r := by
    rw [Nat.div_add_mod, ZMod.natCast_val, ZMod.cast_id', id]
  rw [← Nat.cast_mul, sub_eq_iff_eq_add, ← Nat.cast_add, h]

end GeneralLinearForms.Proofs₂.HermiteProductSurjection
