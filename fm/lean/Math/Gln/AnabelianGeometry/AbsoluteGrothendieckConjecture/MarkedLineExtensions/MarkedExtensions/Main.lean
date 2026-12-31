import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.MarkedExtensions.CocycleRoots
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.MarkedExtensions.CuspNormalisers

namespace AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
open AbsoluteGrothendieck.DegreeOnePrimeRigidity
noncomputable section

section A
variable {k : Type} [Field k] [CharZero k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {pr : E →* AbsGaloisGroup₂ k} {ε : ℕ+ → Kb k} {m : ℕ} {x : Fin (m + 3) → E} {j i l : Fin (m + 2)}

omit [CharZero k] in
theorem root_ne {M : ℕ+} {r : Kb k} {u : kˣ} (h : r ^ (M : ℕ) = algebraMap k (Kb k) u) : r ≠ 0 := by
  rintro rfl
  rw [zero_pow M.ne_zero, eq_comm, map_eq_zero] at h
  exact u.ne_zero h

theorem exists_eq_mul_pow_of_cocycle_roots (hε : Eps ε) (hm : Mark pr x) {M : ℕ+} {r r' : Kb k} {u u' : kˣ}
    (h : r ^ (M : ℕ) = algebraMap k (Kb k) u) (h' : r' ^ (M : ℕ) = algebraMap k (Kb k) u')
    (hr : IsCuspCocycleRoot pr ε x j i l M r) (hr' : IsCuspCocycleRoot pr ε x j i l M r') : ∃ z : kˣ, u' = u * z ^ (M : ℕ) := by
  obtain ⟨z, hz⟩ := exists_cocycle_root_eq_mul hm hε (root_ne h) (root_ne h') hr hr'
  refine ⟨z, Units.ext ((algebraMap k (Kb k)).injective ?_)⟩
  rw [← h', hz, mul_pow, h, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, mul_comm]

theorem cls_exists [CompactSpace E] (hε : Eps ε) (hm : Mark pr x) (hi : i ≠ j) (hl : l ≠ j) :
    ∃ d : Hat k, Cls pr ε x j i l d := by
  choose r h0 hr using exists_cocycle_root hε hm hi hl
  choose u hu using fun M : ℕ+ => exists_cocycle_root_pow_eq_algebraMap hε hm (h0 M) (hr M)
  refine ⟨⟨u, fun M N h => ?_⟩, fun M => ⟨r M, hu M, hr M⟩⟩
  obtain ⟨K, rfl⟩ := h
  exact exists_eq_mul_pow_of_cocycle_roots hε hm (hu M) (by rw [← pow_mul, mul_comm, ← hu]; rfl) (hr M) (isCuspCocycleRoot_pow hε hm (hr (M * K)))

theorem cls_unique (hε : Eps ε) (hm : Mark pr x) {d d' : Hat k} (h : Cls pr ε x j i l d)
    (h' : Cls pr ε x j i l d') (M : ℕ+) : ∃ z : kˣ, d'.1 M = d.1 M * z ^ (M : ℕ) := by
  obtain ⟨r, h1, h2⟩ := h M
  obtain ⟨r', h1', h2'⟩ := h' M
  exact exists_eq_mul_pow_of_cocycle_roots hε hm h1 h1' h2 h2'

theorem cls_one (hε : Eps ε) (hm : Mark pr x) (hi : i ≠ j) {d : Hat k} (h : Cls pr ε x j i i d)
    (M : ℕ+) : ∃ z : kˣ, d.1 M = 1 * z ^ (M : ℕ) := by
  obtain ⟨r, h1, h2⟩ := h M
  exact exists_eq_mul_pow_of_cocycle_roots hε hm (by simp) h1 (isCuspCocycleRoot_one hm hi M) h2

def nmul (a b : Hat k) : Hat k := ⟨fun M => - a.1 M * b.1 M, fun M N h => by
  obtain ⟨z, hz⟩ := a.2 M N h
  obtain ⟨w, hw⟩ := b.2 M N h
  exact ⟨z * w, by
    change - a.1 N * b.1 N = - a.1 M * b.1 M * (z * w) ^ (M : ℕ)
    rw [hz, hw, mul_pow, neg_mul, neg_mul, neg_mul, mul_mul_mul_comm]⟩⟩
end A

theorem markedExtensionProperties_main : MarkedExtensionProperties := markedExtensionProperties_of_normalisers

theorem gr_ex : MarkedClassesExistUnique := by
  intro k _ _ E _ _ _ _ _ _ pr ε m x hε hm
  have h10 : (1 : Fin (m + 2)) ≠ 0 := by simp
  refine ⟨?_, fun d d' hd hd' => ⟨fun i j hij M => ?_, cls_one hε hm h10 (hd.1 1 (Fin.pos_iff_ne_zero.2 h10))⟩⟩
  · have hA : ∀ j i l : Fin (m + 2), ∃ a : Hat k, i ≠ j → l ≠ j → Cls pr ε x j i l a := by
      intro j i l
      by_cases h : i ≠ j ∧ l ≠ j
      · obtain ⟨a, ha⟩ := cls_exists hε hm h.1 h.2
        exact ⟨a, fun _ _ => ha⟩
      · exact ⟨⟨fun _ => 1, fun _ _ _ => ⟨1, by simp⟩⟩, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose A hA using hA
    refine ⟨fun i j => if i = 0 then A 0 j 1 else nmul (A i j 0) (A 0 i 1), fun j hj => ?_, fun i j hi hij => ?_⟩
    · simpa using hA 0 j 1 hj.ne' h10
    · exact ⟨A i j 0, hA i j 0 hij.ne' hi.ne, fun M => ⟨1, by simp [hi.ne', nmul]⟩⟩
  · rcases (Fin.zero_le i).eq_or_lt with rfl | hi
    · exact cls_unique hε hm (hd.1 j hij) (hd'.1 j hij) M
    · obtain ⟨a, ha, h1⟩ := hd.2 i j hi hij
      obtain ⟨a', ha', h1'⟩ := hd'.2 i j hi hij
      obtain ⟨z, hz⟩ := h1 M
      obtain ⟨z', hz'⟩ := h1' M
      obtain ⟨w, hw⟩ := cls_unique hε hm ha ha' M
      obtain ⟨v, hv⟩ := cls_unique hε hm (hd.1 i hi) (hd'.1 i hi) M
      refine ⟨w * v * z' * z⁻¹, ?_⟩
      rw [hz, hz', hw, hv]
      apply Units.ext
      simp only [mul_pow, inv_pow, Units.val_mul, Units.val_neg, Units.val_inv_eq_inv_val]
      have := (z ^ (M : ℕ)).ne_zero
      field_simp

end
end AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
