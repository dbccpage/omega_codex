import Mathlib
import Gln.Functoriality.Statements.Statements.Cuspidality.BasedRings
open scoped Classical
namespace TransferCuspidality.FirstSymContainingCharacter
open Based
variable {R : Type} [CommRing R] {B : Based R}

theorem based_eq_of_ip_pos {c y : R} (hc : c ∈ B.C) (hy : y ∈ B.C) (h : 0 < B.ip c y) : c = y := by
  by_contra hne
  rw [B.orth c hc y hy, if_neg hne] at h
  exact lt_irrefl _ h

theorem ip_char_eq_zero_of_one_lt_rk {χ x : R} (hχ : B.Char χ) (hx : x ∈ B.C) (hr : 1 < B.rk x) : B.ip χ x = 0 := by
  rw [B.orth χ hχ.1 x hx, if_neg]
  intro e
  rw [← e, hχ.2] at hr
  exact lt_irrefl _ hr

theorem noC {x : R} (hx : x ∈ B.C) (hr : 1 < B.rk x) : ¬ B.ContainsCharacter x := by
  rintro ⟨χ, hχ, h⟩
  rw [ip_char_eq_zero_of_one_lt_rk hχ hx hr] at h
  exact lt_irrefl _ h

theorem not_containsCharacter_add_of_one_lt_rank {x y : R} (hx : x ∈ B.C) (hy : y ∈ B.C) (rx : 1 < B.rk x) (ry : 1 < B.rk y) :
    ¬ B.ContainsCharacter (x + y) := by
  rintro ⟨χ, hχ, h⟩
  rw [map_add, ip_char_eq_zero_of_one_lt_rk hχ hx rx, ip_char_eq_zero_of_one_lt_rk hχ hy ry] at h
  exact lt_irrefl _ h

theorem zeroOf (L : B.Lem) {χ x : R} (hχ : B.Char χ) (hx : x ∈ B.Pos) (h : ¬ B.ContainsCharacter x) : B.ip χ x = 0 :=
  le_antisymm (not_lt.mp fun h' => h ⟨χ, hχ, h'⟩) (L.nonneg χ (L.ofC _ hχ.1) x hx)

theorem member {c x y : R} (hc : c ∈ B.C) (hx : x ∈ B.C) (hy : y ∈ B.C) (h : 0 < B.ip c (x + y)) :
    c = x ∨ c = y := by
  by_contra hne
  push Not at hne
  rw [map_add, B.orth c hc x hx, B.orth c hc y hy, if_neg hne.1, if_neg hne.2] at h
  simp at h

theorem hasThree (L : B.Lem) {x : R} (hx : x ∈ B.Pos) (hn : x ∉ B.C) (hr : B.rk x = 3) : B.ContainsCharacter x := by
  have h0 : x ≠ 0 := by
    rintro rfl
    simp at hr
  obtain ⟨c, hc, hp⟩ := L.ex x hx h0
  obtain ⟨hle, heq⟩ := L.rkLe c hc x hx hp
  have hpos := (B.dual c hc).2.2.2
  have hne : B.rk c ≠ 3 := fun e => hn (by rw [heq (by rw [e, hr])]; exact hc)
  have hcases : B.rk c = 1 ∨ B.rk c = 2 := by omega
  rcases hcases with h1 | h2
  · exact ⟨c, ⟨hc, h1⟩, hp⟩
  · have hd := (L.occ c hc x hx).1 hp
    have hrd : B.rk (x - c) = 1 := by rw [map_sub, hr, h2]; norm_num
    have hdC := (L.rk0 _ hd).2.2 hrd
    refine ⟨x - c, ⟨hdC, hrd⟩, ?_⟩
    have e : x = c + (x - c) := by ring
    have h3 : B.ip (x - c) x = B.ip (x - c) c + B.ip (x - c) (x - c) := by
      conv_lhs => rw [e]
      rw [map_add]
      simp
    have h4 := L.nonneg _ hd c (L.ofC c hc)
    have h5 : B.ip (x - c) (x - c) = 1 := by rw [B.orth _ hdC _ hdC, if_pos rfl]
    omega

section tower
variable {π ω : R} {S : ℕ → R}

theorem charω (T : B.Tow π ω S) : B.Char ω := ⟨T.2.1, T.2.2.2.1⟩

theorem rkS (W : B.SymmetricTowerIdentities ω S) {k : ℕ} (h : 0 < k) : 1 < B.rk (S k) := by
  rw [W.rank k]
  have : (0 : ℤ) < k := by exact_mod_cast h
  omega

theorem shareNo (W : B.SymmetricTowerIdentities ω S) {a b : ℕ} (ha : S a ∈ B.C) (hb : S b ∈ B.C) (hab : a ≠ b) :
    ¬ B.ContainsCharacter (S (a + b)) := by
  intro h
  obtain ⟨c, hc, d, hd, h1, h2, h3⟩ := W.share a b h
  rw [based_eq_of_ip_pos hc ha h1, based_eq_of_ip_pos hd hb h2, W.rank, W.rank] at h3
  exact hab (by exact_mod_cast (by omega : (a : ℤ) = b))

theorem partOne (L : B.Lem) (T : B.Tow π ω S) (W : B.SymmetricTowerIdentities ω S) (h : B.First S 2) :
    IsLeast {j | 0 < j ∧ B.ContainsCharacter (S j)} 2 := by
  refine ⟨⟨by norm_num, hasThree L (T.2.2.2.2.2.2.2.2 2) h.2 (by rw [W.rank]; norm_num)⟩, ?_⟩
  rintro j ⟨h0, hj⟩
  by_contra hlt
  have : j = 1 := by omega
  subst this
  exact noC (h.1 1 (by norm_num)) (rkS W (by norm_num)) hj

theorem partTwo (L : B.Lem) (T : B.Tow π ω S) (W : B.SymmetricTowerIdentities ω S) (h : B.First S 3) (d : B.TetrahedralDecomposition π ω S) :
    IsLeast {j | 0 < j ∧ B.ContainsCharacter (S j)} 4 := by
  obtain ⟨μ, hμ, -, -, -, h3, h4⟩ := d
  have hω := charω T
  have hπ : B.rk π = 2 := T.2.2.1
  have cM := (L.chr ω hω).2.2.2.1 μ hμ
  have cM2 := (L.chr ω hω).2.2.2.1 _ ((L.chr μ hμ).2.2.2.2.1 2)
  have cWW := (L.chr ω hω).2.2.2.2.1 2
  have c1 := (L.chr _ cWW).2.2.2.1 μ hμ
  have c2 := (L.chr _ cWW).2.2.2.1 _ ((L.chr μ hμ).2.2.2.2.1 2)
  have p2 : ω * S 2 ∈ B.C := (L.chr ω hω).2.2.1 _ (h.1 2 (by norm_num))
  refine ⟨⟨by norm_num, ω ^ 2 * μ, c1, ?_⟩, ?_⟩
  · rw [h4, map_add, map_add, B.orth _ c1.1 _ c1.1, if_pos rfl]
    have a1 := L.nonneg _ (L.ofC _ c1.1) _ (L.ofC _ p2)
    have a2 := L.nonneg _ (L.ofC _ c1.1) _ (L.ofC _ c2.1)
    omega
  · rintro j ⟨h0, hj⟩
    by_contra hlt
    have hc : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hc with rfl | rfl | rfl
    · exact noC (h.1 1 (by norm_num)) (rkS W (by norm_num)) hj
    · exact noC (h.1 2 (by norm_num)) (rkS W (by norm_num)) hj
    · rw [h3] at hj
      refine not_containsCharacter_add_of_one_lt_rank ((L.chr _ cM).2.2.1 _ T.1) ((L.chr _ cM2).2.2.1 _ T.1) ?_ ?_ hj
      · rw [map_mul, cM.2, hπ]; norm_num
      · rw [map_mul, cM2.2, hπ]; norm_num

theorem sixHas (L : B.Lem) (T : B.Tow π ω S) (W : B.SymmetricTowerIdentities ω S) {η : R} (hη : B.Char η) (hne : η ≠ 1)
    (h2 : S 2 ∈ B.C) (h3 : S 3 ∈ B.C) (hs : η * S 3 = S 3) (n4 : ¬ B.ContainsCharacter (S 4)) : B.ContainsCharacter (S 6) := by
  have hω := charω T
  have pw := (L.chr ω hω).2.2.2.2.1
  have hχ : B.Char (η * ω ^ 3) := (L.chr η hη).2.2.2.1 _ (pw 3)
  have key : B.ip (η * ω ^ 3) (S 3 * S 3) = 1 := by
    have e : η * ω ^ 3 * B.θ (S 3) = S 3 := by
      calc η * ω ^ 3 * B.θ (S 3) = η * (B.θ (S 3) * ω ^ 3) := by ring
        _ = η * S 3 := by rw [W.du 3]
        _ = S 3 := hs
    have a := B.adj (η * ω ^ 3) (B.θ (S 3)) (S 3)
    rw [e, L.θθ] at a
    rw [← a, B.orth _ h3 _ h3, if_pos rfl]
  have cgE : S 3 * S 3 = S 6 + ω * S 4 + ω ^ 2 * S 2 + ω ^ 3 * 1 := by
    have a := W.cg 3 3 le_rfl
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at a
    norm_num at a
    rw [a, T.2.2.2.2.2.1]
  have t1 : B.ip (η * ω ^ 3) (ω * S 4) = 0 := by
    have e : η * ω ^ 3 = ω * (η * ω ^ 2) := by ring
    rw [e, (L.chr ω hω).2.2.2.2.2]
    exact zeroOf L ((L.chr η hη).2.2.2.1 _ (pw 2)) (T.2.2.2.2.2.2.2.2 4) n4
  have t2 : B.ip (η * ω ^ 3) (ω ^ 2 * S 2) = 0 := by
    have e : η * ω ^ 3 = ω ^ 2 * (η * ω) := by ring
    rw [e, (L.chr _ (pw 2)).2.2.2.2.2]
    exact ip_char_eq_zero_of_one_lt_rk ((L.chr η hη).2.2.2.1 _ hω) h2 (rkS W (by norm_num))
  have t3 : B.ip (η * ω ^ 3) (ω ^ 3 * 1) = 0 := by
    have e : η * ω ^ 3 = ω ^ 3 * η := by ring
    rw [e, (L.chr _ (pw 3)).2.2.2.2.2, B.orth _ hη.1 _ B.one, if_neg hne]
  rw [cgE, map_add, map_add, map_add, t1, t2, t3] at key
  exact ⟨_, hχ, by omega⟩

theorem partThree (L : B.Lem) (T : B.Tow π ω S) (W : B.SymmetricTowerIdentities ω S) (h : B.First S 4) (d : B.OctahedralDecomposition ω S) :
    IsLeast {j | 0 < j ∧ B.ContainsCharacter (S j)} 6 := by
  obtain ⟨η, σ, hσ, hη, hne, -, hs, -, h4⟩ := d
  have hω := charω T
  have c0 := (L.chr ω hω).2.2.2.1 η hη
  have p2 : ω * η * S 2 ∈ B.C := (L.chr _ c0).2.2.1 _ (h.1 2 (by norm_num))
  have r2 : B.rk (ω * η * S 2) = 3 := by rw [map_mul, c0.2, W.rank]; norm_num
  have rσ : B.rk σ = 2 := by
    have a := W.rank 4
    rw [h4, map_add, r2] at a
    norm_num at a
    omega
  have n4 : ¬ B.ContainsCharacter (S 4) := by
    rw [h4]
    exact not_containsCharacter_add_of_one_lt_rank p2 hσ (by omega) (by omega)
  have n5 : ¬ B.ContainsCharacter (S 5) := shareNo W (a := 3) (b := 2) (h.1 3 (by norm_num)) (h.1 2 (by norm_num)) (by norm_num)
  refine ⟨⟨by norm_num, sixHas L T W hη hne (h.1 2 (by norm_num)) (h.1 3 (by norm_num)) hs n4⟩, ?_⟩
  rintro j ⟨h0, hj⟩
  by_contra hlt
  have hc : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact noC (h.1 1 (by norm_num)) (rkS W (by norm_num)) hj
  · exact noC (h.1 2 (by norm_num)) (rkS W (by norm_num)) hj
  · exact noC (h.1 3 (by norm_num)) (rkS W (by norm_num)) hj
  · exact n4 hj
  · exact n5 hj

theorem twelveHas (L : B.Lem) (T : B.Tow π ω S) (W : B.SymmetricTowerIdentities ω S) (h5 : S 5 ∈ B.C) {X X' : R} (hX : X ∈ B.C)
    (hX' : X' ∈ B.C) (hne : X ≠ X') (h6 : S 6 = X + X') : B.ContainsCharacter (S 12) := by
  have hω := charω T
  have nrm : B.ip (S 6) (S 6) = 2 := by
    rw [h6, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, B.orth _ hX _ hX, B.orth _ hX _ hX',
      B.orth _ hX' _ hX, B.orth _ hX' _ hX', if_pos rfl, if_pos rfl, if_neg hne, if_neg hne.symm]
    norm_num
  have g : B.ip (S 6) (S 6) = ∑ j ∈ Finset.range 7, B.ip (S (2 * j)) (ω ^ j) := by
    have a := W.gram 6 0
    have e : Finset.Icc 0 (6 + 0) = Finset.range 7 := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_range]
      omega
    rw [e] at a
    simpa using a
  have z := (W.crit 5).1 h5
  have z0 : B.ip (S (2 * 0)) (ω ^ 0) = 1 := by
    rw [Nat.mul_zero, pow_zero, T.2.2.2.2.2.1, B.orth _ B.one _ B.one, if_pos rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at g
  rw [z 1 (by norm_num) (by norm_num), z 2 (by norm_num) (by norm_num), z 3 (by norm_num) (by norm_num),
    z 4 (by norm_num) (by norm_num), z 5 (by norm_num) (by norm_num), z0, nrm] at g
  have g' : B.ip (S 12) (ω ^ 6) = 1 := by
    have a : B.ip (S (2 * 6)) (ω ^ 6) = 1 := by omega
    exact a
  refine ⟨ω ^ 6, (L.chr ω hω).2.2.2.2.1 6, ?_⟩
  rw [L.symm, g']
  norm_num

theorem shareSix (W : B.SymmetricTowerIdentities ω S) {X X' : R} (hX : X ∈ B.C) (hX' : X' ∈ B.C) (h6 : S 6 = X + X') {b : ℕ}
    (hb : S b ∈ B.C) (r1 : B.rk X ≠ (b : ℤ) + 1) (r2 : B.rk X' ≠ (b : ℤ) + 1) : ¬ B.ContainsCharacter (S (6 + b)) := by
  intro h
  obtain ⟨c, hc, d, hd, h1, h2, h3⟩ := W.share 6 b h
  rw [based_eq_of_ip_pos hd hb h2, W.rank] at h3
  rw [h6] at h1
  rcases member hc hX hX' h1 with rfl | rfl
  · exact r1 h3
  · exact r2 h3

theorem partFour (L : B.Lem) (T : B.Tow π ω S) (W : B.SymmetricTowerIdentities ω S) (h : B.First S 6) (s : B.Shape π ω S 6) :
    IsLeast {j | 0 < j ∧ B.ContainsCharacter (S j)} 12 := by
  rcases s with ⟨e, -⟩ | ⟨e, X, hX, X', hX', Y, -, h6, rX, rX', -⟩
  · omega
  have r3 : B.rk X = 3 := by omega
  have r4 : B.rk X' = 4 := by push_cast at rX'; omega
  have hne : X ≠ X' := by
    rintro rfl
    omega
  have hC : ∀ k, k < 6 → S k ∈ B.C := h.1
  refine ⟨⟨by norm_num, twelveHas L T W (hC 5 (by norm_num)) hX hX' hne h6⟩, ?_⟩
  rintro j ⟨h0, hj⟩
  by_contra hlt
  by_cases hj6 : j < 6
  · exact noC (hC j hj6) (rkS W h0) hj
  have hc : j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h6] at hj
    exact not_containsCharacter_add_of_one_lt_rank hX hX' (by omega) (by omega) hj
  · exact shareNo W (a := 4) (b := 3) (hC 4 (by norm_num)) (hC 3 (by norm_num)) (by norm_num) hj
  · exact shareNo W (a := 5) (b := 3) (hC 5 (by norm_num)) (hC 3 (by norm_num)) (by norm_num) hj
  · exact shareNo W (a := 5) (b := 4) (hC 5 (by norm_num)) (hC 4 (by norm_num)) (by norm_num) hj
  · exact shareSix W (b := 4) hX hX' h6 (hC 4 (by norm_num)) (by rw [r3]; norm_num) (by rw [r4]; norm_num) hj
  · exact shareSix W (b := 5) hX hX' h6 (hC 5 (by norm_num)) (by rw [r3]; norm_num) (by rw [r4]; norm_num) hj

end tower
end TransferCuspidality.FirstSymContainingCharacter

namespace TransferCuspidality

theorem firstPowerWithCharacter_holds : TransferCuspidality.FirstPowerWithCharacter := by
  intro R _ B L π ω S T W
  exact ⟨FirstSymContainingCharacter.partOne L T W, FirstSymContainingCharacter.partTwo L T W, FirstSymContainingCharacter.partThree L T W, FirstSymContainingCharacter.partFour L T W,
    fun h j hj => FirstSymContainingCharacter.noC (h j) (FirstSymContainingCharacter.rkS W hj)⟩

end TransferCuspidality
