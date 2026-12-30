import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.Basis

noncomputable section
open Classical

namespace PadicSections.G.ArtinSchreierPicard
open PadicSections.B

theorem exists_pow_prime_pow_eq_self_of_isIntegral {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (x : k)
    (hx : IsIntegral ℤ x) : ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x := by
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  have hx' : IsIntegral (ZMod p) x := hx.tower_top
  let E := IntermediateField.adjoin (ZMod p) {x}
  haveI : FiniteDimensional (ZMod p) E := IntermediateField.adjoin.finiteDimensional hx'
  haveI : Finite E := Module.finite_of_finite (ZMod p)
  letI : Fintype E := Fintype.ofFinite E
  haveI : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  obtain ⟨n, -, hn⟩ := FiniteField.card E p
  refine ⟨n, n.pos, ?_⟩
  have h := FiniteField.pow_card (⟨x, IntermediateField.mem_adjoin_simple_self (ZMod p) x⟩ : E)
  rw [hn] at h
  exact congrArg Subtype.val h

section
variable {l : ℕ} [hl : Fact l.Prime] {k F : Type} [Field k] [Field F] [Algebra k F]

theorem padic_norm_inv_prime : ‖((l : ℚ_[l]))⁻¹‖ = (l : ℝ) := by
  rw [norm_inv, Padic.norm_p, inv_inv]

theorem card_pic_torsion_eq_pow (T : PicardTorsionBasis l k F) : Nat.card {x : Pic k F // l • x = 0} = l ^ T.w := by
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast hl.out.ne_zero
  have hlpos : 0 < l := hl.out.pos
  let u : (Fin T.w → Fin l) → (Fin T.w → ℚ_[l]) := fun a i => ((a i : ℕ) : ℚ_[l]) * (l : ℚ_[l])⁻¹
  have hwd : ∀ a, l • T.b (u a) = 0 := by
    intro a
    rw [← map_nsmul]
    apply (T.ker _).2
    intro i
    simp only [u, Pi.smul_apply, nsmul_eq_mul]
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ hl0, mul_one]
    simpa using Padic.norm_int_le_one (p := l) ((a i : ℕ) : ℤ)
  let φ : (Fin T.w → Fin l) → {x : Pic k F // l • x = 0} := fun a => ⟨T.b (u a), hwd a⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro a a' h
      have h1 : T.b (u a - u a') = 0 := by
        rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h
      funext i
      have h2 := (T.ker _).1 h1 i
      simp only [u, Pi.sub_apply] at h2
      rw [← sub_mul, norm_mul, padic_norm_inv_prime] at h2
      have h3 : ‖(((((a i : ℕ) : ℤ) - ((a' i : ℕ) : ℤ) : ℤ)) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-((1 : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_natCast, pow_one]
        push_cast
        have hlr : (0 : ℝ) < l := by exact_mod_cast hlpos
        have h4 := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hlr.le)
        rwa [mul_assoc, mul_inv_cancel₀ hlr.ne', mul_one, one_mul] at h4
      obtain ⟨q, hq⟩ := (Padic.norm_int_le_pow_iff_dvd _ _).1 h3
      have ha := (a i).isLt
      have ha' := (a' i).isLt
      apply Fin.ext
      simp only [pow_one] at hq
      rcases lt_trichotomy q 0 with hq0 | hq0 | hq0
      · nlinarith
      · simp [hq0] at hq; omega
      · nlinarith
    · rintro ⟨x, hx⟩
      obtain ⟨v, rfl⟩ := T.rng x 1 (by simpa using hx)
      have hv : ∀ i, ‖(l : ℚ_[l]) * v i‖ ≤ 1 := by
        have := (T.ker (l • v)).1 (by rw [map_nsmul]; exact hx)
        simpa [nsmul_eq_mul] using this
      choose n hn using fun i => exists_nat_norm_sub_le_inv_pow _ (hv i) 1
      refine ⟨fun i => ⟨n i % l, Nat.mod_lt _ hlpos⟩, Subtype.ext ?_⟩
      show T.b (u _) = T.b v
      rw [← sub_eq_zero, ← map_sub]
      apply (T.ker _).2
      intro i
      simp only [u, Pi.sub_apply]
      have e1 : ((n i % l : ℕ) : ℚ_[l]) * (l : ℚ_[l])⁻¹ - v i =
          -(((l : ℚ_[l]) * v i - (n i : ℚ_[l])) * (l : ℚ_[l])⁻¹) + -(((n i / l : ℕ) : ℤ) : ℚ_[l]) := by
        have : ((n i : ℕ) : ℚ_[l]) = (l : ℚ_[l]) * ((n i / l : ℕ) : ℚ_[l]) + ((n i % l : ℕ) : ℚ_[l]) := by
          exact_mod_cast (Nat.div_add_mod (n i) l).symm
        rw [this, Int.cast_natCast]; field_simp; ring
      rw [e1]
      refine (padic_norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_neg, norm_mul, padic_norm_inv_prime]
        have h5 := hn i
        rw [pow_one] at h5
        have hlr : (0 : ℝ) < l := by exact_mod_cast hlpos
        calc _ ≤ (l : ℝ)⁻¹ * l := mul_le_mul_of_nonneg_right h5 hlr.le
          _ = 1 := inv_mul_cancel₀ hlr.ne'
      · rw [norm_neg]; exact Padic.norm_int_le_one _
  rw [← Nat.card_eq_of_bijective φ hbij, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_fin]

end

theorem torsionBasis_rank_eq_two_mul_genus {l : ℕ} [hl : Fact l.Prime] {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hDeg : PadicSections.V.PrincipalDivisorDegreeZero₄.{0}) (hCount : PadicSections.V.PicTorsionCardCharZeroOrAlgOverFinite) (hSc : PadicSections.V.IsCharZeroOrAlgOverFinite k)
    (hF : IsFunField k F) (g : ℕ) (hg : IsGenus k F g) (hl0 : (l : k) ≠ 0) (T : PicardTorsionBasis l k F) :
    T.w = 2 * g := by
  have hlne : l ≠ 0 := hl.out.ne_zero
  obtain ⟨-, hc⟩ := hCount k F hSc hF g hg l (Nat.one_le_iff_ne_zero.2 hlne) hl0
  let ψ : Pic0Tors k F l → {x : Pic k F // l • x = 0} := fun x0 =>
    ⟨picZeroInclusion k F x0.1, by rw [← map_nsmul]; rw [show l • x0.1 = 0 from x0.2, map_zero]⟩
  have hbij : Function.Bijective ψ := by
    constructor
    · intro a a' h
      exact Subtype.ext (picZeroInclusion_inj (congrArg Subtype.val h))
    · rintro ⟨x, hx⟩
      obtain ⟨x0, hx0⟩ := tors_range hDeg hF l hlne x 1 (by simpa using hx)
      refine ⟨⟨x0, ?_⟩, Subtype.ext hx0⟩
      show l • x0 = 0
      apply picZeroInclusion_inj
      rw [map_nsmul, hx0, hx, map_zero]
  have h1 := Nat.card_eq_of_bijective ψ hbij
  rw [card_pic_torsion_eq_pow T, hc] at h1
  exact Nat.pow_right_injective hl.out.two_le h1.symm

end PadicSections.G.ArtinSchreierPicard
