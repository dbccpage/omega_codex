import Mathlib
import Gln.Functoriality.Statements.Statements.Cuspidality.BasedRings
open scoped Classical
namespace TransferCuspidality.SymCubeDecomposition
open TransferCuspidality TransferCuspidality.Based
variable {R : Type} [CommRing R] {B : Based R} {π ω : R} {S : ℕ → R}

theorem based_ip_add_right (B : Based R) (x y z : R) : B.ip x (y + z) = B.ip x y + B.ip x z := map_add _ _ _

theorem based_ip_add_left (B : Based R) (x y z : R) : B.ip (x + y) z = B.ip x z + B.ip y z := by
  rw [map_add]; rfl

theorem ip_eq_zero_of_rk_ne₂ (B : Based R) {x y : R} (hx : x ∈ B.C) (hy : y ∈ B.C) (h : B.rk x ≠ B.rk y) : B.ip x y = 0 := by
  rw [B.orth x hx y hy, if_neg (fun e => h (by rw [e]))]

theorem based_ip_self (B : Based R) {x : R} (hx : x ∈ B.C) : B.ip x x = 1 := by
  rw [B.orth x hx x hx, if_pos rfl]

theorem charOmega (T : B.Tow π ω S) : B.Char ω := ⟨T.2.1, T.2.2.2.1⟩

theorem rankTwo (L : B.SymmetricTowerIdentities ω S) : B.rk (S 2) = 3 := by
  have := L.rank 2; push_cast at this; omega

theorem rankThree (L : B.SymmetricTowerIdentities ω S) : B.rk (S 3) = 4 := by
  have := L.rank 3; push_cast at this; omega

theorem sqPi (T : B.Tow π ω S) : π * π = S 2 + ω := by
  obtain ⟨_, _, _, _, _, h0, h1, hr, _⟩ := T
  have := hr 0
  simpa [h0, h1] using this

theorem piTwo (T : B.Tow π ω S) : S 2 * π = S 3 + ω * π := by
  obtain ⟨_, _, _, _, _, _, h1, hr, _⟩ := T
  have := hr 1
  rw [h1] at this
  rw [mul_comm]; exact this

theorem piThree (T : B.Tow π ω S) : π * S 3 = S 4 + ω * S 2 := T.2.2.2.2.2.2.2.1 2

theorem piDual (hL : B.Lem) (T : B.Tow π ω S) : π * B.θ π = B.θ ω * S 2 + 1 := by
  have e1 : B.θ π * ω = π := T.2.2.2.2.1
  have e2 := sqPi T
  have e3 : ω * B.θ ω = 1 := (hL.chr ω (charOmega T)).1
  linear_combination (-π * B.θ π + 1) * e3 + π * B.θ ω * e1 + B.θ ω * e2

theorem dual_mul_tower_two_mem_basis (hL : B.Lem) (T : B.Tow π ω S) (h2 : S 2 ∈ B.C) : B.θ ω * S 2 ∈ B.C :=
  (hL.chr _ (hL.chr ω (charOmega T)).2.1).2.2.1 _ h2

theorem notFixed (hL : B.Lem) (T : B.Tow π ω S) (L : B.SymmetricTowerIdentities ω S) (h2 : S 2 ∈ B.C) {ν : R} (hν : B.Char ν)
    (h1 : ν ≠ 1) : ν * π ≠ π := by
  intro e
  have hπ : π ∈ B.C := T.1
  have hc := (hL.chr ω (charOmega T)).2.1
  have a := B.adj ν π π
  rw [e, based_ip_self B hπ, piDual hL T, based_ip_add_right, ip_eq_zero_of_rk_ne₂ B hν.1 (dual_mul_tower_two_mem_basis hL T h2)
    (by rw [map_mul, hν.2, hc.2, rankTwo L]; norm_num), B.orth ν hν.1 1 B.one, if_neg h1] at a
  omega

theorem occurs (hL : B.Lem) (T : B.Tow π ω S) (L : B.SymmetricTowerIdentities ω S) (h2 : S 2 ∈ B.C) {ν : R} (hν : B.Char ν)
    (h1 : ν ≠ 1) (hf : ν * S 2 = S 2) : B.ip (S 3) (ω * ν * π) = 1 := by
  have hω := charOmega T
  have hwν : B.Char (ω * ν) := (hL.chr ω hω).2.2.2.1 ν hν
  have a := B.adj (S 2) π (ω * ν * π)
  have e : ω * ν * π * B.θ π = S 2 + ω * ν := by
    have p := piDual hL T
    have e3 : ω * B.θ ω = 1 := (hL.chr ω hω).1
    linear_combination ω * ν * p + ν * S 2 * e3 + hf
  rw [e, piTwo T, based_ip_add_left, based_ip_add_right, based_ip_self B h2, ip_eq_zero_of_rk_ne₂ B h2 hwν.1 (by rw [hwν.2, rankTwo L]; norm_num)] at a
  have b : B.ip (ω * π) (ω * ν * π) = 0 := by
    rw [mul_assoc ω ν π, (hL.chr ω hω).2.2.2.2.2 π (ν * π),
      B.orth π T.1 (ν * π) ((hL.chr ν hν).2.2.1 π T.1), if_neg (Ne.symm (notFixed hL T L h2 hν h1))]
  omega

theorem twist (hL : B.Lem) (T : B.Tow π ω S) (L : B.SymmetricTowerIdentities ω S) (h2 : S 2 ∈ B.C) {χ : R} (hχ : B.Char χ)
    (h : 0 < B.ip (χ * π) (S 3)) : χ * B.θ ω * S 2 = S 2 := by
  have hω := charOmega T
  have hχπ : χ * π ∈ B.C := (hL.chr χ hχ).2.2.1 π T.1
  have hωπ : ω * π ∈ B.C := (hL.chr ω hω).2.2.1 π T.1
  have hnn : 0 ≤ B.ip (χ * π) (ω * π) := hL.nonneg _ (hL.ofC _ hχπ) _ (hL.ofC _ hωπ)
  have a := B.adj (S 2) π (χ * π)
  have e : χ * π * B.θ π = χ * B.θ ω * S 2 + χ := by
    have p := piDual hL T
    linear_combination χ * p
  rw [e, piTwo T, based_ip_add_left, based_ip_add_right, ip_eq_zero_of_rk_ne₂ B h2 hχ.1 (by rw [hχ.2, rankTwo L]; norm_num),
    hL.symm (S 3), hL.symm (ω * π)] at a
  have hμC : χ * B.θ ω * S 2 ∈ B.C :=
    (hL.chr _ ((hL.chr χ hχ).2.2.2.1 _ (hL.chr ω hω).2.1)).2.2.1 _ h2
  by_contra ne
  rw [B.orth _ h2 _ hμC, if_neg (Ne.symm ne)] at a
  omega

theorem noOmega (T : B.Tow π ω S) (L : B.SymmetricTowerIdentities ω S) (h2 : S 2 ∈ B.C) (hL : B.Lem) : B.ip (ω * π) (S 3) = 0 := by
  have g : B.ip (S 3) (ω ^ 1 * S 1) = ∑ j ∈ Finset.Icc 1 (1 + 1), B.ip (S (2 * j)) (ω ^ j) := L.gram 1 1
  rw [Finset.sum_eq_zero, pow_one, T.2.2.2.2.2.2.1] at g
  · rw [hL.symm]; exact g
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact (L.crit 2).1 h2 j (by omega) (by omega)

theorem dec (hL : B.Lem) (T : B.Tow π ω S) (L : B.SymmetricTowerIdentities ω S) (h2 : S 2 ∈ B.C) {χ ψ : R} (hχ : B.Char χ)
    (hψ : B.Char ψ) (h3 : S 3 = χ * π + ψ * π) : B.TetrahedralDecomposition π ω S := by
  have hω := charOmega T
  have e3 : ω * B.θ ω = 1 := (hL.chr ω hω).1
  have hχπ : χ * π ∈ B.C := (hL.chr χ hχ).2.2.1 π T.1
  have hψπ : ψ * π ∈ B.C := (hL.chr ψ hψ).2.2.1 π T.1
  have occ : 0 < B.ip (χ * π) (S 3) := by
    have := hL.nonneg _ (hL.ofC _ hχπ) _ (hL.ofC _ hψπ)
    rw [h3, based_ip_add_right, based_ip_self B hχπ]; omega
  have hf := twist hL T L h2 hχ occ
  obtain ⟨μ, hμd⟩ : ∃ μ, μ = χ * B.θ ω := ⟨_, rfl⟩
  rw [← hμd] at hf
  have hμ : B.Char μ := hμd ▸ (hL.chr χ hχ).2.2.2.1 _ (hL.chr ω hω).2.1
  have hχμ : χ = ω * μ := by rw [hμd]; linear_combination (-χ) * e3
  have hμ1 : μ ≠ 1 := by
    intro e
    rw [hχμ, e, mul_one, noOmega T L h2 hL] at occ
    omega
  have hμ3 : μ ^ 3 = 1 := by
    have := B.tw μ hμ.1 (S 2) h2 hμ.2 hf
    rw [rankTwo L] at this
    simpa using this
  have hμ2 : B.Char (μ ^ 2) := (hL.chr μ hμ).2.2.2.2.1 2
  have hμ21 : μ ^ 2 ≠ 1 := by
    intro e
    apply hμ1
    linear_combination hμ3 - μ * e
  have hf2 : μ ^ 2 * S 2 = S 2 := by linear_combination (μ + 1) * hf
  have o1 := occurs hL T L h2 hμ hμ1 hf
  have o2 := occurs hL T L h2 hμ2 hμ21 hf2
  have hne : ω * μ * π ≠ ω * μ ^ 2 * π := by
    intro e
    have hu : B.θ ω * μ ^ 2 * (ω * μ) = 1 := by linear_combination μ ^ 3 * e3 + hμ3
    apply notFixed hL T L h2 hμ hμ1
    linear_combination (-(B.θ ω * μ ^ 2)) * e + (π - μ * π) * hu
  have hc1 : ω * μ * π ∈ B.C := (hL.chr _ ((hL.chr ω hω).2.2.2.1 μ hμ)).2.2.1 π T.1
  have hc2 : ω * μ ^ 2 * π ∈ B.C := (hL.chr _ ((hL.chr ω hω).2.2.2.1 _ hμ2)).2.2.1 π T.1
  have hP3 : S 3 ∈ B.Pos := T.2.2.2.2.2.2.2.2 3
  have hY : S 3 - ω * μ * π ∈ B.Pos := (hL.occ _ hc1 _ hP3).1 (by rw [hL.symm, o1]; norm_num)
  have hy : B.ip (ω * μ ^ 2 * π) (S 3 - ω * μ * π) + B.ip (ω * μ ^ 2 * π) (ω * μ * π) = B.ip (ω * μ ^ 2 * π) (S 3) := by
    rw [← based_ip_add_right, sub_add_cancel]
  rw [B.orth _ hc2 _ hc1, if_neg (Ne.symm hne), hL.symm _ (S 3), o2] at hy
  have hZ : S 3 - ω * μ * π - ω * μ ^ 2 * π ∈ B.Pos := (hL.occ _ hc2 _ hY).1 (by omega)
  have hr : B.rk (S 3 - ω * μ * π - ω * μ ^ 2 * π) = 0 := by
    rw [map_sub, map_sub, rankThree L, map_mul, map_mul, map_mul, map_mul, hω.2, hμ.2, hμ2.2, T.2.2.1]
    norm_num
  have h0 := (hL.rk0 _ hZ).2.1 hr
  have h3' : S 3 = ω * μ * π + ω * μ ^ 2 * π := by linear_combination h0
  refine ⟨μ, hμ, hμ1, hμ3, hf, h3', ?_⟩
  have hp := piThree T
  have sq := sqPi T
  linear_combination (-1 : R) * hp + π * h3' + ω * (μ + μ ^ 2) * sq + ω * hf + ω * hf2

end TransferCuspidality.SymCubeDecomposition

namespace TransferCuspidality

theorem decompositionAtSymCube_holds : DecompositionAtSymCube := by
  intro R _ B hL π ω S T L hF hSh
  rcases hSh with ⟨-, χ, ψ, hχ, hψ, h3⟩ | ⟨h, -⟩
  · exact TransferCuspidality.SymCubeDecomposition.dec hL T L (hF.1 2 (by norm_num)) hχ hψ h3
  · omega

end TransferCuspidality
