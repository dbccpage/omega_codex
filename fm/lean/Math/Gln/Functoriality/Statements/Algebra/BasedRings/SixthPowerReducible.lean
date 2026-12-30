import Gln.Functoriality.Statements.Statements.Cuspidality.BasedRings
open scoped Classical
namespace TransferCuspidality
namespace SymSixthDecomposition
variable {R : Type} [CommRing R] (B : Based R)

theorem eq_of_inner_ne_zero {x y : R} (hx : x ∈ B.C) (hy : y ∈ B.C) (h : B.ip x y ≠ 0) : x = y := by
  by_contra hne
  exact h (by rw [B.orth x hx y hy, if_neg hne])

theorem inner_self_basis_eq_one {x : R} (hx : x ∈ B.C) : B.ip x x = 1 := by
  rw [B.orth x hx x hx, if_pos rfl]

theorem ip_eq_zero_of_rk_ne {x y : R} (hx : x ∈ B.C) (hy : y ∈ B.C) (h : B.rk x ≠ B.rk y) : B.ip x y = 0 := by
  by_contra hne
  exact h (by rw [eq_of_inner_ne_zero B hx hy hne])

theorem ip_mul_self_eq_ip_mul_theta (L : B.Lem) (x y : R) : B.ip (x * y) (x * y) = B.ip (x * B.θ x) (y * B.θ y) := by
  rw [B.adj, B.adj x (B.θ x), L.θθ]
  congr 1
  ring

theorem noC (L : B.Lem) {s χ ψ : R} (hs : s ∈ B.Pos) (h : ¬ B.ContainsCharacter s) (hχ : B.Char χ) (hψ : B.Char ψ) :
    B.ip χ (ψ * s) = 0 := by
  have hc : B.Char (χ * B.θ ψ) := (L.chr χ hχ).2.2.2.1 _ (L.chr ψ hψ).2.1
  have e : B.ip (χ * B.θ ψ) s = B.ip χ (ψ * s) := by rw [B.adj, L.θθ, mul_comm]
  have h0 := L.nonneg _ (L.ofC _ hc.1) s hs
  have h1 : ¬ 0 < B.ip (χ * B.θ ψ) s := fun h' => h ⟨_, hc, h'⟩
  omega

theorem containsCharacter_of_rank_three (L : B.Lem) {A : R} (hA : A ∈ B.Pos) (hr : B.rk A = 3) (hn : A ∉ B.C) : B.ContainsCharacter A := by
  have hne : A ≠ 0 := by
    intro h
    rw [h, map_zero] at hr
    omega
  obtain ⟨c, hc, hcA⟩ := L.ex A hA hne
  obtain ⟨h1, h2⟩ := L.rkLe c hc A hA hcA
  have h3 := (B.dual c hc).2.2.2
  have h4 : B.rk c ≠ B.rk A := fun h => hn (by rw [h2 h]; exact hc)
  by_cases h5 : B.rk c = 1
  · exact ⟨c, ⟨hc, h5⟩, hcA⟩
  · have hd : A - c ∈ B.Pos := (L.occ c hc A hA).1 hcA
    have hr1 : B.rk (A - c) = 1 := by rw [map_sub]; omega
    have hdC := (L.rk0 _ hd).2.2 hr1
    refine ⟨A - c, ⟨hdC, hr1⟩, (L.occ _ hdC A hA).2 ?_⟩
    rw [sub_sub_cancel]
    exact L.ofC c hc

theorem cancel {ω u x y : R} (hu : ω * u = 1) (h : ω * x = ω * y) : x = y := by
  linear_combination u * h - (x - y) * hu

end SymSixthDecomposition
open SymSixthDecomposition in
theorem decompositionAtSymSixth_holds : DecompositionAtSymSixth := by
  intro R _ B L π ω S T TL hF hS hN
  obtain ⟨hπ, hω, rπ, rω, hθπ, hS0, hS1, hrec, hpos⟩ := T
  rcases hS with ⟨h, _⟩ | ⟨_, X, hX, X', hX', Y, hY, h6, rX, rX', rY, eX, eX'⟩
  · omega
  have cω : B.Char ω := ⟨hω, rω⟩
  obtain ⟨hu, cu, mω, -, pω, iω⟩ := L.chr ω cω
  have θu : B.θ (B.θ ω) = ω := L.θθ ω
  generalize hud : B.θ ω = u at hu cu θu
  obtain ⟨-, -, mu, -, pu, iu⟩ := L.chr u cu
  have mωp : ∀ n : ℕ, ∀ x ∈ B.C, ω ^ n * x ∈ B.C := fun n => (L.chr _ (pω n)).2.2.1
  have mup : ∀ n : ℕ, ∀ x ∈ B.C, u ^ n * x ∈ B.C := fun n => (L.chr _ (pu n)).2.2.1
  have hup : ∀ n : ℕ, ω ^ n * u ^ n = 1 := fun n => by rw [← mul_pow, hu, one_pow]
  have ru : B.rk u = 1 := cu.2
  have rX3 : B.rk X = 3 := by push_cast at rX; omega
  have rX4 : B.rk X' = 4 := by push_cast at rX'; omega
  have eX5 : π * X = ω * S 5 := eX
  have eX5' : π * X' = ω * S 5 + Y := eX'
  clear eX eX' rX rX'
  have θπ : B.θ π = u * π := by linear_combination u * hθπ - B.θ π * hu
  have θS : ∀ k, B.θ (S k) = u ^ k * S k := fun k => by
    linear_combination u ^ k * TL.du k - B.θ (S k) * hup k
  have SC : ∀ k < 6, S k ∈ B.C := hF.1
  have ππ : π * π = S 2 + ω := by
    have := hrec 0
    rw [zero_add, zero_add, hS1, hS0, mul_one] at this
    exact this
  have πS2 : π * S 2 = S 3 + ω * π := by
    have := hrec 1
    rw [hS1] at this
    exact this
  have πS5 : π * S 5 = S 6 + ω * S 4 := hrec 4
  have rS : ∀ k : ℕ, B.rk (S k) = k + 1 := TL.rank
  have c1 : B.Char 1 := ⟨B.one, map_one _⟩
  have nc : ∀ j, 0 < j → j < 12 → ∀ χ ψ, B.Char χ → B.Char ψ → B.ip χ (ψ * S j) = 0 :=
    fun j h1 h2 χ ψ hχ hψ => noC B L (hpos j) (hN j h1 h2) hχ hψ
  have s1 : Y * B.θ π = X' := by
    have hP : Y * B.θ π ∈ B.Pos := L.posMul _ (L.ofC _ hY) _ (L.posθ _ (L.ofC _ hπ))
    have h1 : 0 < B.ip X' (Y * B.θ π) := by
      rw [← B.adj, mul_comm X' π, eX5', map_add, AddMonoidHom.add_apply, inner_self_basis_eq_one B hY]
      have := L.nonneg _ (L.ofC _ (mω _ (SC 5 (by norm_num)))) _ (L.ofC _ hY)
      omega
    refine (L.rkLe X' hX' _ hP h1).2 ?_
    rw [map_mul, L.rkθ, rY, rπ, rX4]
    norm_num
  obtain ⟨p, hpd⟩ : ∃ p, p = u ^ 3 * Y := ⟨_, rfl⟩
  have hp : p ∈ B.C := by rw [hpd]; exact mup 3 Y hY
  have rp : B.rk p = 2 := by rw [hpd, map_mul, (pu 3).2, rY, one_mul]
  have hYp : Y = ω ^ 3 * p := by rw [hpd]; linear_combination (-Y) * hup 3
  have hX'p : X' = ω ^ 2 * (p * π) := by
    rw [← s1, θπ, hYp]
    linear_combination ω ^ 2 * p * π * hu
  have hpπ : p * π ∈ B.C := by
    have : p * π = u ^ 2 * X' := by rw [hX'p]; linear_combination (-(p * π)) * hup 2
    rw [this]
    exact mup 2 _ hX'
  have h5 : S 5 = ω * (p * S 2) := by
    apply cancel hu
    rw [hX'p, hYp] at eX5'
    linear_combination ω ^ 2 * p * ππ - eX5'
  have hpS2 : p * S 2 ∈ B.C := by
    have : p * S 2 = u * S 5 := by rw [h5]; linear_combination (-(p * S 2)) * hu
    rw [this]
    exact mu _ (SC 5 (by norm_num))
  have hpp : p * B.θ p ∈ B.Pos := L.posMul _ (L.ofC _ hp) _ (L.posθ _ (L.ofC _ hp))
  have i1 : B.ip 1 (p * B.θ p) = 1 := by rw [← B.adj, one_mul, inner_self_basis_eq_one B hp]
  obtain ⟨A, hAd⟩ : ∃ A, A = p * B.θ p - 1 := ⟨_, rfl⟩
  have eA : p * B.θ p = 1 + A := by rw [hAd]; ring
  have hAP : A ∈ B.Pos := by rw [hAd]; exact (L.occ 1 B.one _ hpp).1 (by omega)
  have rA : B.rk A = 3 := by rw [hAd, map_sub, map_mul, L.rkθ, rp, map_one]; norm_num
  have i11 : B.ip 1 1 = 1 := inner_self_basis_eq_one B B.one
  have iA : B.ip 1 A = 0 := by rw [hAd, map_sub, i1, i11]; norm_num
  have hA : A ∈ B.C := by
    by_contra hn
    obtain ⟨η, cη, hη⟩ := containsCharacter_of_rank_three B L hAP rA hn
    have ne1 : η ≠ 1 := by
      intro h
      rw [h] at hη
      omega
    have iη : B.ip η 1 = 0 := by
      by_contra h
      exact ne1 (eq_of_inner_ne_zero B cη.1 B.one h)
    have e1 : η * p = p := by
      apply eq_of_inner_ne_zero B ((L.chr η cη).2.2.1 p hp) hp
      rw [B.adj, eA, map_add]
      omega
    have e2 : η * S 5 = S 5 := by rw [h5]; linear_combination ω * S 2 * e1
    have e3 : B.ip η (S 5 * B.θ (S 5)) = 1 := by
      rw [← B.adj, e2, inner_self_basis_eq_one B (SC 5 (by norm_num))]
    have cg := TL.cg 5 5 le_rfl
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at cg
    norm_num at cg
    have e4 : S 5 * B.θ (S 5) = u ^ 5 * S 10 + u ^ 4 * S 8 + u ^ 3 * S 6 + u ^ 2 * S 4 + u ^ 1 * S 2 + 1 := by
      rw [θS]
      rw [hS0] at cg
      linear_combination u ^ 5 * cg + u ^ 4 * S 8 * hu + u ^ 3 * S 6 * hup 2 + u ^ 2 * S 4 * hup 3 + u * S 2 * hup 4 + hup 5
    rw [e4] at e3
    simp only [map_add] at e3
    rw [nc 10 (by norm_num) (by norm_num) _ _ cη (pu _), nc 8 (by norm_num) (by norm_num) _ _ cη (pu _),
      nc 6 (by norm_num) (by norm_num) _ _ cη (pu _), nc 4 (by norm_num) (by norm_num) _ _ cη (pu _),
      nc 2 (by norm_num) (by norm_num) _ _ cη (pu _), iη] at e3
    omega
  have d6 : ω ^ 6 * B.θ X' = X' := by
    have hc : ω ^ 6 * B.θ X' ∈ B.C := mωp 6 _ (B.dual _ hX').1
    have hd : ω ^ 6 * B.θ X ∈ B.C := mωp 6 _ (B.dual _ hX).1
    have rc : B.rk (ω ^ 6 * B.θ X') = 4 := by rw [map_mul, (pω 6).2, L.rkθ, rX4, one_mul]
    have e : X + X' = ω ^ 6 * B.θ X + ω ^ 6 * B.θ X' := by
      have := TL.du 6
      rw [h6, map_add] at this
      linear_combination -this
    have e' := congrArg (B.ip (ω ^ 6 * B.θ X')) e
    rw [map_add, map_add, inner_self_basis_eq_one B hc, ip_eq_zero_of_rk_ne B hc hX (by omega)] at e'
    have := L.nonneg _ (L.ofC _ hc) _ (L.ofC _ hd)
    exact eq_of_inner_ne_zero B hc hX' (by omega)
  have d1 : ω * B.θ p * π = p * π := by
    rw [hX'p, map_mul, map_mul, map_pow, hud, θπ] at d6
    apply cancel hu
    apply cancel hu
    linear_combination d6 - ω ^ 3 * B.θ p * π * hup 3
  have d2 : ω * p = ω * (ω * B.θ p) := by
    have hq : ω * B.θ p ∈ B.C := mω _ (B.dual _ hp).1
    have hqS : ω * B.θ p * S 2 ∈ B.C := by
      have : ω * B.θ p * S 2 = ω ^ 3 * B.θ (p * S 2) := by
        rw [map_mul, θS]
        linear_combination (-(ω * B.θ p * S 2)) * hup 2
      rw [this]
      exact mωp 3 _ (B.dual _ hpS2).1
    have e : ω * B.θ p * S 2 + ω * (ω * B.θ p) = p * S 2 + ω * p := by
      linear_combination π * d1 + (p - ω * B.θ p) * ππ
    have e' := congrArg (B.ip (ω * p)) e
    have r1 : B.rk (ω * p) ≠ B.rk (ω * B.θ p * S 2) := by
      simp only [map_mul, L.rkθ, rω, rp, rS]
      norm_num
    rw [map_add, map_add, inner_self_basis_eq_one B (mω p hp), ip_eq_zero_of_rk_ne B (mω p hp) hqS r1] at e'
    have := L.nonneg _ (L.ofC _ (mω p hp)) _ (L.ofC _ hpS2)
    exact eq_of_inner_ne_zero B (mω p hp) (mω _ hq) (by omega)
  have d3 : B.θ p * ω = p := by rw [mul_comm]; exact (cancel hu d2).symm
  have hωS4 : ω * S 4 ∈ B.C := mω _ (SC 4 (by norm_num))
  have f1 : ω * (S 3 * p) = X + ω * S 4 := by
    rw [h5, h6, hX'p] at πS5
    linear_combination πS5 - ω * p * πS2
  have r4 : B.rk X ≠ B.rk (ω * S 4) := by
    simp only [map_mul, rω, rS, rX3]
    norm_num
  have f2 : B.ip (S 3 * B.θ (S 3)) (p * B.θ p) = 2 := by
    rw [← ip_mul_self_eq_ip_mul_theta B L, ← iω, f1]
    simp only [map_add, AddMonoidHom.add_apply]
    rw [inner_self_basis_eq_one B hX, inner_self_basis_eq_one B hωS4, ip_eq_zero_of_rk_ne B hX hωS4 r4, ip_eq_zero_of_rk_ne B hωS4 hX r4.symm]
    norm_num
  have f3 : S 3 * B.θ (S 3) = u ^ 3 * S 6 + u ^ 2 * S 4 + u ^ 1 * S 2 + 1 := by
    have cg := TL.cg 3 3 le_rfl
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at cg
    norm_num at cg
    rw [θS]
    rw [hS0] at cg
    linear_combination u ^ 3 * cg + u ^ 2 * S 4 * hu + u * S 2 * hup 2 + hup 3
  have f4 : B.ip A (u ^ 1 * S 2) = 0 := by
    have h := inner_self_basis_eq_one B hpπ
    have e : π * B.θ π = u ^ 1 * S 2 + 1 := by
      rw [θπ]
      linear_combination u * ππ + hu
    rw [ip_mul_self_eq_ip_mul_theta B L, eA, e] at h
    simp only [map_add, AddMonoidHom.add_apply] at h
    rw [nc 2 (by norm_num) (by norm_num) _ _ c1 (pu _), i11, L.symm A 1, iA] at h
    omega
  have f5 : A = u ^ 3 * X := by
    apply eq_of_inner_ne_zero B hA (mup 3 X hX)
    rw [L.symm, eA, f3] at f2
    simp only [map_add, AddMonoidHom.add_apply] at f2
    rw [nc 6 (by norm_num) (by norm_num) _ _ c1 (pu _), nc 4 (by norm_num) (by norm_num) _ _ c1 (pu _),
      nc 2 (by norm_num) (by norm_num) _ _ c1 (pu _), i11, L.symm A 1, iA, f4, h6, mul_add, map_add] at f2
    have g1 : B.ip A (u ^ 2 * S 4) = 0 := by
      apply ip_eq_zero_of_rk_ne B hA (mup 2 _ (SC 4 (by norm_num)))
      rw [map_mul, (pu 2).2, rS, rA]
      norm_num
    have g2 : B.ip A (u ^ 3 * X') = 0 := by
      apply ip_eq_zero_of_rk_ne B hA (mup 3 _ hX')
      rw [map_mul, (pu 3).2, rX4, rA]
      norm_num
    omega
  have f6 : X = ω ^ 3 * A := by rw [f5]; linear_combination (-X) * hup 3
  refine ⟨p, hp, A, hA, rp, eA, hpπ, d3, ?_, ?_⟩
  · apply cancel hu
    rw [f6] at eX5
    linear_combination -eX5
  · rw [h6, ← hX'p, ← f6, add_comm]
end TransferCuspidality
