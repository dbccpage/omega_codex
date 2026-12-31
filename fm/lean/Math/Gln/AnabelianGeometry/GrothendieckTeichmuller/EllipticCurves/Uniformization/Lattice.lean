import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Statement
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.LatticeDefs
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology PeriodPair

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem zz_add (τ : ℂ) (v w : V) : zz τ (v + w) = zz τ v + zz τ w := by
  simp only [zz, Pi.add_apply, Complex.ofReal_add]; ring

theorem zz_map_neg (τ : ℂ) (v : V) : zz τ (-v) = - zz τ v := by
  simp only [zz, Pi.neg_apply, Complex.ofReal_neg]; ring

theorem zz_map_sub (τ : ℂ) (v w : V) : zz τ (v - w) = zz τ v - zz τ w := by
  simp only [zz, Pi.sub_apply, Complex.ofReal_sub]; ring

theorem mem_Lt_iff (τ : ℍ) (z : ℂ) : z ∈ (DoubledPeriodPair τ).lattice ↔ ∃ m n : ℤ, z = 2 * ((τ : ℂ) * m + n) := by
  rw [PeriodPair.mem_lattice, Lt_ω₁, Lt_ω₂]
  constructor
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by rw [← h]; ring⟩
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by rw [h]; ring⟩

theorem zz_mem_lattice_iff (τ : ℍ) (v : V) : zz τ v ∈ (DoubledPeriodPair τ).lattice ↔ Lat 2 v := by
  rw [mem_Lt_iff]
  have hτ : 0 < τ.im := τ.im_pos
  constructor
  · rintro ⟨m, n, h⟩
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp [zz] at him hre
    have h0 : v 0 = 2 * m := by
      have h1 : τ.im * (v 0 - 2 * m) = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hτ.ne'
      · linarith
    have h1 : v 1 = 2 * n := by
      rw [h0] at hre; linarith
    intro k
    fin_cases k
    · exact ⟨m, by simp [h0]⟩
    · exact ⟨n, by simp [h1]⟩
  · intro h
    obtain ⟨m, hm⟩ := h 0
    obtain ⟨n, hn⟩ := h 1
    refine ⟨m, n, ?_⟩
    simp only [zz, hm, hn]
    push_cast
    ring

theorem zz_sub_one_mem_lattice_iff (τ : ℍ) (v : V) : zz τ v - 1 ∈ (DoubledPeriodPair τ).lattice ↔ Pole v := by
  have : zz τ v - 1 = zz τ (v - ![0, 1]) := by
    rw [zz_map_sub]; simp [zz]
  rw [this, zz_mem_lattice_iff]
  rfl

theorem zz_surjective (τ : ℍ) (z : ℂ) : ∃ v, zz τ v = z := by
  have hτ : τ.im ≠ 0 := τ.im_pos.ne'
  refine ⟨![z.im / τ.im, z.re - z.im / τ.im * τ.re], ?_⟩
  apply Complex.ext
  · simp [zz]; ring
  · simp [zz]
    field_simp

theorem wp_eq (τ : ℍ) (v : V) : wp τ v = ℘[DoubledPeriodPair τ] (zz τ v - 1) := by
  let e : (Fin 2 → ℤ) ≃ (DoubledPeriodPair τ).lattice :=
    (finTwoArrowEquiv ℤ).trans (DoubledPeriodPair τ).latticeEquivProd.symm.toEquiv
  have he : ∀ l : Fin 2 → ℤ, ((e l : (DoubledPeriodPair τ).lattice) : ℂ) = 2 * ((τ : ℂ) * l 0 + l 1) := by
    intro l
    simp only [e, Equiv.trans_apply, LinearEquiv.coe_toEquiv, latticeEquiv_symm_apply,
      finTwoArrowEquiv_apply, Lt_ω₁, Lt_ω₂, Equiv.toFun_as_coe, piFinTwoEquiv_apply]
    ring
  rw [weierstrassP, ← e.tsum_eq]
  simp only [wp, he]

end PadicSections.GrothendieckTeichmullerTheory.R
