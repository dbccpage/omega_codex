import Gln.Functoriality.Statements.Statements.Cuspidality.BasedRings
section
open scoped Classical

namespace TransferCuspidality.FirstReducibleSymShape
open TransferCuspidality TransferCuspidality.Based

variable {R : Type} [CommRing R] (B : Based R)

theorem occUp (hL : B.Lem) {x y c : R} (hx : x ∈ B.Pos) (hc : c ∈ B.C) (h : 0 < B.ip c (y - x)) :
    0 < B.ip c y := by
  have h1 := map_add (B.ip c) x (y - x)
  have e : x + (y - x) = y := by ring
  rw [e] at h1
  have h2 := hL.nonneg c (hL.ofC c hc) x hx
  omega

theorem eq_char_mul_dual_of_ip_pos (hL : B.Lem) {π X Z χ : R} (hπ : π ∈ B.C) (hX : X ∈ B.C) (hZ : Z ∈ B.Pos)
    (hχ : B.Char χ) (h : 0 < B.ip χ (π * X - Z)) : X = χ * B.θ π := by
  have h1 : 0 < B.ip χ (π * X) := occUp B hL hZ hχ.1 h
  have h2 : B.ip χ (π * X) = B.ip X (χ * B.θ π) := by
    rw [hL.symm, mul_comm, B.adj]
  have hc : χ * B.θ π ∈ B.C := (hL.chr χ hχ).2.2.1 _ (B.dual π hπ).1
  rw [h2, B.orth X hX _ hc] at h1
  by_contra hne
  rw [if_neg hne] at h1
  exact lt_irrefl _ h1

theorem twoParts (hL : B.Lem) {y : R} (hy : y ∈ B.Pos) (hyC : y ∉ B.C) (m : ℤ) (hm : 3 ≤ m)
    (hrk : B.rk y = m + 1) (hocc : ∀ c ∈ B.C, 0 < B.ip c y → m ≤ 2 * B.rk c) :
    ∃ X ∈ B.C, ∃ X' ∈ B.C, y = X + X' ∧ 0 < B.ip X y ∧ 0 < B.ip X' y := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hrk
    omega
  obtain ⟨X, hX, hXo⟩ := hL.ex y hy hy0
  have hr : y - X ∈ B.Pos := (hL.occ X hX y hy).1 hXo
  have hr0 : y - X ≠ 0 := by
    intro h
    apply hyC
    rw [sub_eq_zero] at h
    rw [h]
    exact hX
  obtain ⟨X', hX', hX'o⟩ := hL.ex _ hr hr0
  have hr' : y - X - X' ∈ B.Pos := (hL.occ X' hX' _ hr).1 hX'o
  have hX'y : 0 < B.ip X' y := occUp B hL (hL.ofC X hX) hX' hX'o
  by_cases h0 : y - X - X' = 0
  · refine ⟨X, hX, X', hX', ?_, hXo, hX'y⟩
    linear_combination h0
  · exfalso
    obtain ⟨X'', hX'', hX''o⟩ := hL.ex _ hr' h0
    have hr'' : y - X - X' - X'' ∈ B.Pos := (hL.occ X'' hX'' _ hr').1 hX''o
    have h1 : 0 < B.ip X'' (y - X) := occUp B hL (hL.ofC X' hX') hX'' hX''o
    have h2 : 0 < B.ip X'' y := occUp B hL (hL.ofC X hX) hX'' h1
    have a := hocc X hX hXo
    have b := hocc X' hX' hX'y
    have c := hocc X'' hX'' h2
    have d := (hL.rk0 _ hr'').1
    have e : B.rk y = B.rk X + B.rk X' + B.rk X'' + B.rk (y - X - X' - X'') := by
      simp only [map_sub]
      ring
    omega

theorem thetaPi (hL : B.Lem) {π ω : R} (hω : B.Char ω) (h : B.θ π * ω = π) :
    B.θ π = π * B.θ ω := by
  have h1 := (hL.chr ω hω).1
  calc B.θ π = B.θ π * (ω * B.θ ω) := by rw [h1, mul_one]
    _ = π * B.θ ω := by rw [← mul_assoc, h]

end TransferCuspidality.FirstReducibleSymShape
end
section
open scoped Classical

namespace TransferCuspidality

theorem firstReducibleHasShape_holds : TransferCuspidality.FirstReducibleHasShape := by
  intro R _ B hL π ω S hT hTL m hm hF
  obtain ⟨hπ, hω, hrπ, hrω, hθπ, hS0, hS1, hrec, hSpos⟩ := hT
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hk1 : S (k + 1) ∈ B.C := hF.1 (k + 1) (by omega)
  have hωC : B.Char ω := ⟨hω, hrω⟩
  have hωS : ω * S (k + 1) ∈ B.C := (hL.chr ω hωC).2.2.1 _ hk1
  have hωSP : ω * S (k + 1) ∈ B.Pos := hL.ofC _ hωS
  have key : ∀ X ∈ B.C, 0 < B.ip X (S (k + 2)) → π * X - ω * S (k + 1) ∈ B.Pos := by
    intro X hX hXo
    apply (hL.occ _ hωS _ (hL.posMul _ (hL.ofC _ hπ) _ (hL.ofC _ hX))).1
    have e1 : π * S (k + 1) = S (k + 2) + ω * S k := hrec k
    have h1 : 0 < B.ip X (π * S (k + 1)) := by
      rw [e1, map_add]
      have := hL.nonneg X (hL.ofC X hX) _ (hL.posMul _ (hL.ofC _ hω) _ (hSpos k))
      omega
    have e2 : B.ip (ω * S (k + 1)) (π * X) = B.ip X (π * S (k + 1)) := by
      calc B.ip (ω * S (k + 1)) (π * X) = B.ip (ω * S (k + 1)) (ω * (B.θ ω * π * X)) := by
            congr 1
            rw [← mul_assoc, ← mul_assoc, (hL.chr ω hωC).1, one_mul]
        _ = B.ip (S (k + 1)) (B.θ ω * π * X) := (hL.chr ω hωC).2.2.2.2.2 _ _
        _ = B.ip (S (k + 1)) (X * B.θ π) := by
            rw [FirstReducibleSymShape.thetaPi B hL hωC hθπ]
            congr 1
            ring
        _ = B.ip (S (k + 1) * π) X := (B.adj _ _ _).symm
        _ = B.ip X (π * S (k + 1)) := by rw [hL.symm, mul_comm]
    rw [e2]
    exact h1
  have rankAtPoint : ∀ X, B.rk (π * X - ω * S (k + 1)) = 2 * B.rk X - ((k : ℤ) + 2) := by
    intro X
    rw [map_sub, map_mul, map_mul, hrπ, hrω, hTL.rank]
    push_cast
    ring
  have hocc : ∀ c ∈ B.C, 0 < B.ip c (S (k + 2)) → (k : ℤ) + 2 ≤ 2 * B.rk c := by
    intro c hc h
    have := (hL.rk0 _ (key c hc h)).1
    rw [rankAtPoint] at this
    omega
  have hrkm : B.rk (S (k + 2)) = ((k : ℤ) + 2) + 1 := by
    rw [hTL.rank]
    push_cast
    ring
  obtain ⟨X, hX, X', hX', hsum, hXo, hX'o⟩ :=
    FirstReducibleSymShape.twoParts B hL (hSpos _) hF.2 ((k : ℤ) + 2) (by omega) hrkm hocc
  have rsum : B.rk X + B.rk X' = (k : ℤ) + 3 := by
    have := congrArg B.rk hsum
    rw [map_add, hrkm] at this
    omega
  have a1 := hocc X hX hXo
  have a2 := hocc X' hX' hX'o
  have hθπC : B.θ π ∈ B.C := (B.dual π hπ).1
  have hrθπ : B.rk (B.θ π) = 2 := by rw [(B.dual π hπ).2.2.1, hrπ]
  have hθωC : B.Char (B.θ ω) := (hL.chr ω hωC).2.1
  have ev : ∀ X ∈ B.C, ∀ X' ∈ B.C, S (k + 2) = X + X' → 0 < B.ip X (S (k + 2)) →
      0 < B.ip X' (S (k + 2)) → 2 * B.rk X = (k : ℤ) + 2 → 2 * B.rk X' = (k : ℤ) + 4 → Even k →
      B.Shape π ω S (k + 2) := by
    intro X hX X' hX' hs ho ho' r1 r2 hev
    have hk : 1 ≤ k := by omega
    have hY := key X hX ho
    have rY : B.rk (π * X - ω * S (k + 1)) = 0 := by rw [rankAtPoint]; omega
    have eqX : π * X = ω * S (k + 1) := sub_eq_zero.mp ((hL.rk0 _ hY).2.1 rY)
    have hY' := key X' hX' ho'
    have rY' : B.rk (π * X' - ω * S (k + 1)) = 2 := by rw [rankAtPoint]; omega
    have hY0 : π * X' - ω * S (k + 1) ≠ 0 := by
      intro h
      rw [h, map_zero] at rY'
      omega
    obtain ⟨c, hc, hco⟩ := hL.ex _ hY' hY0
    have hcpos := (B.dual c hc).2.2.2
    have hle := hL.rkLe c hc _ hY' hco
    have hc1 : B.rk c ≠ 1 := by
      intro h1
      have e := FirstReducibleSymShape.eq_char_mul_dual_of_ip_pos B hL hπ hX' hωSP ⟨hc, h1⟩ hco
      have : B.rk X' = 2 := by rw [e, map_mul, h1, hrθπ]; ring
      omega
    have hc2 : B.rk c = 2 := by omega
    have eY : π * X' - ω * S (k + 1) = c := (hle.2 (by omega))
    have hY'C : π * X' - ω * S (k + 1) ∈ B.C := by rw [eY]; exact hc
    have hpos : 0 < B.ip X' ((π * X' - ω * S (k + 1)) * B.θ π) := by
      rw [← B.adj, hL.symm, mul_comm X' π]
      have e4 : B.ip (π * X' - ω * S (k + 1)) (π * X') = B.ip (π * X' - ω * S (k + 1)) (ω * S (k + 1)) +
          B.ip (π * X' - ω * S (k + 1)) (π * X' - ω * S (k + 1)) := by
        rw [← map_add]
        congr 1
        ring
      rw [e4]
      have h4 := hL.nonneg _ hY' _ hωSP
      have h5 : B.ip (π * X' - ω * S (k + 1)) (π * X' - ω * S (k + 1)) = 1 := by
        rw [B.orth _ hY'C _ hY'C, if_pos rfl]
      omega
    have hb := (hL.rkLe X' hX' _ (hL.posMul _ hY' _ (hL.ofC _ hθπC)) hpos).1
    rw [map_mul, rY', hrθπ] at hb
    obtain ⟨n, hn⟩ := hev
    right
    refine ⟨by omega, ?_⟩
    rw [show k + 2 - 1 = k + 1 from rfl]
    refine ⟨X, hX, X', hX', _, hY'C, hs, by push_cast; omega, by push_cast; omega, rY', eqX, by ring⟩
  rcases Nat.even_or_odd k with hev | ⟨n, hn⟩
  · by_cases h : 2 * B.rk X = (k : ℤ) + 2
    · exact ev X hX X' hX' hsum hXo hX'o h (by omega) hev
    · obtain ⟨n, hn⟩ := hev
      have h' : 2 * B.rk X' = (k : ℤ) + 2 := by omega
      exact ev X' hX' X hX (by rw [hsum]; ring) hX'o hXo h' (by omega) ⟨n, hn⟩
  · have odd1 : ∀ Z ∈ B.C, 0 < B.ip Z (S (k + 2)) → 2 * B.rk Z = (k : ℤ) + 3 →
        ∃ χ, B.Char χ ∧ Z = χ * π ∧ k = 1 := by
      intro Z hZ hZo hr
      have hY := key Z hZ hZo
      have rY : B.rk (π * Z - ω * S (k + 1)) = 1 := by rw [rankAtPoint]; omega
      have hYC := (hL.rk0 _ hY).2.2 rY
      have hch : B.Char (π * Z - ω * S (k + 1)) := ⟨hYC, rY⟩
      have h5 : 0 < B.ip (π * Z - ω * S (k + 1)) (π * Z - ω * S (k + 1)) := by
        rw [B.orth _ hYC _ hYC, if_pos rfl]
        norm_num
      have e := FirstReducibleSymShape.eq_char_mul_dual_of_ip_pos B hL hπ hZ hωSP hch h5
      have : B.rk Z = 2 := by rw [e, map_mul, rY, hrθπ]; ring
      refine ⟨_ * B.θ ω, (hL.chr _ hch).2.2.2.1 _ hθωC, ?_, by omega⟩
      calc Z = (π * Z - ω * S (k + 1)) * B.θ π := e
        _ = (π * Z - ω * S (k + 1)) * B.θ ω * π := by
          rw [FirstReducibleSymShape.thetaPi B hL hωC hθπ]
          ring
    obtain ⟨χ, hχ, eX, hk⟩ := odd1 X hX hXo (by omega)
    obtain ⟨ψ, hψ, eX', -⟩ := odd1 X' hX' hX'o (by omega)
    subst hk
    left
    refine ⟨rfl, χ, ψ, hχ, hψ, ?_⟩
    rw [← eX, ← eX']
    exact hsum

end TransferCuspidality

end
