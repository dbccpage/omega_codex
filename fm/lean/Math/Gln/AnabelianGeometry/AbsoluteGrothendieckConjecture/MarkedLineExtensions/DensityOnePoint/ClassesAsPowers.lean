import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.Statement

namespace AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint
open NumberField IsDedekindDomain AbsoluteGrothendieck.DegreeOnePrimeRigidity
noncomputable section

variable {k : Type} [Field k] [NumberField k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {pr : E →* AbsGaloisGroup₂ k} {ε : ℕ+ → Kb k} {m : ℕ}
  {x : Fin (m + 3) → E} {K : Type} [Field K] [Algebra k K] {y : Fin (m + 2) → K}
  {d : Fin (m + 2) → Fin (m + 2) → Hat k}

theorem re_zero (hL : EigenbasisWeightCount) (he : Eps ε) (hM : Mark pr x) (hy : Function.Injective y) (hd : Dcl pr ε x d)
    (M : ℕ+) (h : ℕ) (hl : Line pr ε x K y M (h : ZMod M)) (j : Fin (m + 2)) (hj : 0 < j) :
    ∃ Z : K, Z ≠ 0 ∧ algebraMap k K ((d 0 j).1 M : k) = uu y 0 j ^ h * Z ^ (M : ℕ) :=
  hL k E pr ε m x K y M h 0 j 1 (d 0 j) he hM hy hl hj.ne' (by simp) (hd.1 j hj)

theorem re_pos (hL : EigenbasisWeightCount) (he : Eps ε) (hM : Mark pr x) (hy : Function.Injective y) (hd : Dcl pr ε x d)
    (M : ℕ+) (h : ℕ) (hl : Line pr ε x K y M (h : ZMod M)) (i j : Fin (m + 2)) (hi : 0 < i) (hij : i < j) :
    ∃ Z : K, Z ≠ 0 ∧ algebraMap k K ((d i j).1 M : k) = -(-1) ^ h * uu y i j ^ h * Z ^ (M : ℕ) := by
  obtain ⟨a, hc, hr⟩ := hd.2 i j hi hij
  obtain ⟨z, hz⟩ := hr M
  obtain ⟨Z1, h1, e1⟩ := hL k E pr ε m x K y M h i j 0 a he hM hy hl hij.ne' hi.ne hc
  obtain ⟨Z2, h2, e2⟩ := re_zero hL he hM hy hd M h hl i hi
  have hz0 : algebraMap k K (z : k) ≠ 0 := (map_ne_zero (algebraMap k K)).2 z.ne_zero
  refine ⟨Z1 * Z2 * algebraMap k K (z : k), mul_ne_zero (mul_ne_zero h1 h2) hz0, ?_⟩
  have h10 : y 1 - y 0 ≠ 0 := sub_ne_zero.2 (hy.ne (by simp))
  have h0i : y 0 - y i ≠ 0 := sub_ne_zero.2 (hy.ne hi.ne)
  have hr' : (y j - y i) / (y 0 - y i) * uu y 0 i = -uu y i j := by
    simp only [uu]; field_simp; ring
  rw [hz, Units.val_mul, Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val, map_mul, map_mul, map_neg,
    map_pow, e1, e2]
  calc -(((y j - y i) / (y 0 - y i)) ^ h * Z1 ^ (M : ℕ)) * (uu y 0 i ^ h * Z2 ^ (M : ℕ)) *
        algebraMap k K (z : k) ^ (M : ℕ)
      = -(((y j - y i) / (y 0 - y i) * uu y 0 i) ^ h) * (Z1 * Z2 * algebraMap k K (z : k)) ^ (M : ℕ) := by
        simp only [mul_pow]; ring
    _ = _ := by rw [hr', neg_pow]; ring

theorem re_all (hL : EigenbasisWeightCount) (he : Eps ε) (hM : Mark pr x) (hy : Function.Injective y) (hd : Dcl pr ε x d)
    (M : ℕ+) (h : ℕ) (hl : Line pr ε x K y M (h : ZMod M)) (i j : Fin (m + 2)) (hij : i < j) :
    ∃ Z : K, Z ≠ 0 ∧ ∃ s : K, s ^ 2 = 1 ∧ (h = 1 → s = 1) ∧ (i = 0 → s = 1) ∧
      algebraMap k K ((d i j).1 M : k) = s * uu y i j ^ h * Z ^ (M : ℕ) := by
  by_cases hi : i = 0
  · subst hi
    obtain ⟨Z, hZ, e⟩ := re_zero hL he hM hy hd M h hl j hij
    exact ⟨Z, hZ, 1, one_pow 2, fun _ => rfl, fun _ => rfl, by rw [e, one_mul]⟩
  · obtain ⟨Z, hZ, e⟩ := re_pos hL he hM hy hd M h hl i j (Fin.pos_iff_ne_zero.2 hi) hij
    refine ⟨Z, hZ, -(-1) ^ h, ?_, fun h1 => by subst h1; simp, fun h0 => absurd h0 hi, e⟩
    rw [neg_sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

end
end AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint
