import Gln.Functoriality.Statements.Statements.Cuspidality.BasedRings
import Gln.ForMathlib.Compatibility.Lemmas
open scoped Classical
namespace TransferCuspidality.SymFourthDecomposition
variable {R : Type} [CommRing R] (B : Based R)

theorem ip_add_left_distrib (a b c : R) : B.ip (a + b) c = B.ip a c + B.ip b c := by
  rw [map_add, AddMonoidHom.add_apply]

theorem ip_add_right_distrib (a b c : R) : B.ip a (b + c) = B.ip a b + B.ip a c := map_add _ _ _

theorem eqOfPos {x y : R} (hx : x ∈ B.C) (hy : y ∈ B.C) (h : 0 < B.ip x y) : x = y := by
  by_contra hne
  have := B.orth x hx y hy
  rw [if_neg hne] at this
  omega

theorem ip_self_eq_one {x : R} (hx : x ∈ B.C) : B.ip x x = 1 := by
  have := B.orth x hx x hx
  rwa [if_pos rfl] at this

theorem main (L : B.Lem) (π ω : R) (S : ℕ → R) (T : B.Tow π ω S) (TL : B.SymmetricTowerIdentities ω S)
    (F : B.First S 4) (Sh : B.Shape π ω S 4) : B.OctahedralDecomposition ω S := by
  obtain ⟨hπ, hω, rπ, rω, hθ, S0, S1, rec, hS⟩ := T
  obtain ⟨hlt, -⟩ := F
  have S2C : S 2 ∈ B.C := hlt 2 (by norm_num)
  have S3C : S 3 ∈ B.C := hlt 3 (by norm_num)
  rcases Sh with ⟨h, -⟩ | ⟨-, X, hX, X', hX', Y, hY, hS4, rX, rX', rY, -, hπX'⟩
  · omega
  have hπX' : π * X' = ω * S 3 + Y := hπX'
  have rX1 : B.rk X = 2 := by push_cast at rX; omega
  have rX2 : B.rk X' = 3 := by push_cast at rX'; omega
  have cω : B.Char ω := ⟨hω, rω⟩
  obtain ⟨wθ, cω', mulC, -, -, -⟩ := L.chr ω cω
  set ω' := B.θ ω with hω'
  have hθπ : B.θ π = π * ω' := by linear_combination ω' * hθ - (B.θ π) * wθ
  have hππ : π * π = S 2 + ω := by
    have := rec 0
    simpa [S0, S1] using this
  have r3 : π * S 2 = S 3 + ω * π := by
    have := rec 1
    simpa [S1] using this
  have r4 : π * S 3 = S 4 + ω * S 2 := rec 2
  have ωS3C : ω * S 3 ∈ B.C := mulC _ S3C
  have ωS2C : ω * S 2 ∈ B.C := mulC _ S2C
  have occ1 : 0 < B.ip X' (Y * B.θ π) := by
    rw [← B.adj, mul_comm X' π, hπX', ip_add_left_distrib, ip_self_eq_one B hY]
    have := L.nonneg _ (L.ofC _ ωS3C) _ (L.ofC _ hY)
    omega
  have hYθ : Y * B.θ π ∈ B.Pos := L.posMul _ (L.ofC _ hY) _ (L.posθ _ (L.ofC _ hπ))
  have hd := (L.occ X' hX' _ hYθ).1 occ1
  obtain ⟨χ, hχ, hYχ⟩ : ∃ χ, χ = Y * B.θ π - X' ∧ Y * B.θ π = X' + χ := ⟨_, rfl, by ring⟩
  rw [← hχ] at hd
  have rχ : B.rk χ = 1 := by
    rw [hχ, map_sub, map_mul, L.rkθ, rY, rπ, rX2]; norm_num
  have cχ : B.Char χ := ⟨(L.rk0 χ hd).2.2 rχ, rχ⟩
  obtain ⟨-, -, χmulC, χmulCh, -, -⟩ := L.chr χ cχ
  have hχπ : χ * π ∈ B.C := χmulC π hπ
  have hYe : χ * π = Y := by
    apply eqOfPos B hχπ hY
    rw [B.adj, hYχ, ip_add_right_distrib, ip_self_eq_one B cχ.1]
    have := L.nonneg _ (L.ofC _ cχ.1) _ (L.ofC _ hX')
    omega
  have hX'e : X' = χ * ω' * S 2 := by
    linear_combination -hYχ + Y * hθπ - π * ω' * hYe + χ * ω' * hππ + χ * wθ
  obtain ⟨η, hη⟩ : ∃ η, η = χ * ω' ^ 2 := ⟨_, rfl⟩
  have cη : B.Char η := by
    rw [hη]
    exact χmulCh _ ((L.chr ω' cω').2.2.2.2.1 2)
  obtain ⟨-, -, ηmulC, -, ηpow, -⟩ := L.chr η cη
  have hX'η : X' = ω * η * S 2 := by
    linear_combination hX'e - ω * S 2 * hη - χ * ω' * S 2 * wθ
  have hYη : Y = η * ω ^ 2 * π := by
    linear_combination -hYe - ω ^ 2 * π * hη - χ * π * (ω * ω' + 1) * wθ
  have hne : η ≠ 1 := by
    intro h1
    have g : B.ip (S 4) (ω * S 2) = 0 := by
      have := TL.gram 2 1
      rw [Finset.sum_eq_zero (fun j hj => (TL.crit 3).1 S3C j
        (by simp only [Finset.mem_Icc] at hj; omega) (by simp only [Finset.mem_Icc] at hj; omega))] at this
      simpa using this
    have e : X' = ω * S 2 := by rw [hX'η, h1, mul_one]
    rw [← e, hS4, ip_add_left_distrib, ip_self_eq_one B hX'] at g
    have := L.nonneg _ (L.ofC _ hX) _ (L.ofC _ hX')
    omega
  have e1 : ω * (η * S 3) = ω * S 3 := by
    linear_combination hπX' - π * hX'η - ω * η * r3 + hYη
  have hηS3 : η * S 3 = S 3 := by
    linear_combination ω' * e1 - (η * S 3 - S 3) * wθ
  have e0 : π * S 3 = X + ω * η * S 2 + ω * S 2 := by
    linear_combination r4 + hS4 + hX'η
  have e2 : η * X + ω * η ^ 2 * S 2 = X + ω * S 2 := by
    linear_combination (1 - η) * e0 + π * hηS3
  have ηXC : η * X ∈ B.C := ηmulC X hX
  have rηX : B.rk (η * X) = 2 := by rw [map_mul, cη.2, rX1, one_mul]
  have rωS2 : B.rk (ω * S 2) = 3 := by
    rw [map_mul, rω, TL.rank]; norm_num
  have hpos2 : ω * η ^ 2 * S 2 ∈ B.Pos :=
    L.posMul _ (L.posMul _ (L.ofC _ hω) _ (L.ofC _ (ηpow 2).1)) _ (L.ofC _ S2C)
  have hηX : η * X = X := by
    apply eqOfPos B ηXC hX
    have h1 : B.ip (η * X) (X + ω * S 2) = 1 + B.ip (η * X) (ω * η ^ 2 * S 2) := by
      rw [← e2, ip_add_right_distrib, ip_self_eq_one B ηXC]
    have h2 : B.ip (η * X) (ω * S 2) = 0 := by
      have := B.orth _ ηXC _ ωS2C
      rwa [if_neg (fun h => by rw [h, rωS2] at rηX; omega)] at this
    rw [ip_add_right_distrib, h2] at h1
    have := L.nonneg _ (L.ofC _ ηXC) _ hpos2
    omega
  have e3 : η ^ 2 * S 2 = S 2 := by
    linear_combination ω' * e2 - ω' * hηX - (η ^ 2 * S 2 - S 2) * wθ
  have h4 : η ^ 4 = 1 := by
    have := B.tw η cη.1 (S 3) S3C cη.2 hηS3
    have k : (B.rk (S 3)).toNat = 4 := by rw [TL.rank]; norm_num; skip
    rwa [k] at this
  have h6 : (η ^ 2) ^ 3 = 1 := by
    have := B.tw (η ^ 2) (ηpow 2).1 (S 2) S2C (ηpow 2).2 e3
    have k : (B.rk (S 2)).toNat = 3 := by rw [TL.rank]; norm_num; skip
    rwa [k] at this
  have h2 : η ^ 2 = 1 := by linear_combination h6 - η ^ 2 * h4
  refine ⟨η, X, hX, cη, hne, h2, hηS3, hηX, ?_⟩
  rw [hS4, hX'η]; ring

end TransferCuspidality.SymFourthDecomposition

namespace TransferCuspidality

theorem decompositionAtSymFourth_holds : DecompositionAtSymFourth := by
  intro R _ B L π ω S T TL F Sh
  exact SymFourthDecomposition.main B L π ω S T TL F Sh

end TransferCuspidality
