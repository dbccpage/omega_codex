import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.CharacterStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.FunctionsFixedByPower
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.TorsionFinitenessStatement
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.CommutingFrobeniusPower
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.AlgebraicOverPrimeField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionPerfectnessResidues
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.CommutingPowerFiniteField
import Gln.AnabelianGeometry.Foundations.Ordinarity.Torsion.CharTorsionFiniteField

namespace PadicSections
namespace O
open PadicSections.B

theorem frobeniusPowCommutesFixesTorsion_of_torsionFiniteAlgebraic (q : ℕ) (hTF : PadicSections.V.PicTorsionFiniteCharZeroOrAlgOverFinite) (hQ : Pic0CharTorsionFiniteAlgebraic) :
    FrobeniusPowCommutesFixesTorsion.{0} q := by
  classical
  intro k F _ _ _ _ _ hq hk hF g hg m0 r β κ hβ
  have hfin : {x : PicardZero k F | (2 * q) • x = 0}.Finite := by
    apply tors_mul 2 q _ (hQ q k F hq (isAlgebraicOverFiniteField_of_pow_eq_self q hq hk) hF)
    by_cases h2 : q = 2
    · subst h2; exact hQ 2 k F hq (isAlgebraicOverFiniteField_of_pow_eq_self 2 hq hk) hF
    · apply finite_setOf_nsmul_eq_zero_of_finite_pic0Tors
      apply hTF k F (isCharZeroOrAlgOverFinite_of_pow_eq_self q hq hk) hF 2 (by norm_num)
      intro h0
      have hd : q ∣ 2 := (CharP.cast_eq_zero_iff k q 2).1 h0
      exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 hd)
  let S : Set (PicardZero k F) := {x | (2 * q) • x = 0}
  have : Finite S := hfin.to_subtype
  let f : S → S := fun x => ⟨m0.piP x.1, by
    show (2 * q) • m0.piP x.1 = 0
    rw [← map_nsmul]
    have hx : (2 * q) • x.1 = 0 := x.2
    rw [hx, map_zero]⟩
  have hfinj : Function.Injective f := fun x y hxy =>
    Subtype.ext (piP_inj m0 (congrArg Subtype.val hxy))
  let e : Equiv.Perm S := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
  obtain ⟨n2, hn2, he⟩ := (isOfFinOrder_of_finite e).exists_pow_eq_one
  have hit : ∀ (n : ℕ) (y : S), ((⇑e)^[n] y).1 = (m0.piP)^[n] y.1 := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
  have hiterFixTorsion : ∀ x : PicardZero k F, (2 * q) • x = 0 → (m0.piP)^[n2] x = x := by
    intro x hx
    have h1 := congrArg (fun p : Equiv.Perm S => (p ⟨x, hx⟩).1) he
    simp only [Equiv.Perm.coe_pow, Equiv.Perm.coe_one, id] at h1
    exact (hit n2 ⟨x, hx⟩).symm.trans h1
  obtain ⟨S0, hS0⟩ := hF.1
  let T : Finset F := S0 ∪ Finset.univ.biUnion (fun i => S0.image (β i).σ)
  choose nf hnf0 hnf using fun x => exists_frobenius_pow_fixing_function q k F hq hk hF m0 x
  have hNpos : 0 < n2 * ∏ x ∈ T, nf x := Nat.mul_pos hn2 (Finset.prod_pos fun x _ => hnf0 x)
  have hTfix : ∀ x ∈ T, (ConstantPreservingAutPowers.pow m0.pi (n2 * ∏ x ∈ T, nf x)).σ x = x := by
    intro x hx
    obtain ⟨c, hc⟩ : nf x ∣ n2 * ∏ x ∈ T, nf x :=
      Dvd.dvd.mul_left (Finset.dvd_prod_of_mem nf hx) n2
    rw [hc]; exact autPow_mul_apply_eq_self m0.pi (nf x) x (hnf x) c
  refine ⟨n2 * ∏ x ∈ T, nf x, hNpos, fun i x => ?_, fun x hx => ?_⟩
  · let φ : F →+* F := (β i).σ.toRingHom.comp (ConstantPreservingAutPowers.pow m0.pi (n2 * ∏ x ∈ T, nf x)).σ.toRingHom
    let ψ : F →+* F := (ConstantPreservingAutPowers.pow m0.pi (n2 * ∏ x ∈ T, nf x)).σ.toRingHom.comp (β i).σ.toRingHom
    have hk' : ∀ c : k, algebraMap k F c ∈ RingHom.eqLocusField φ ψ := by
      intro c
      show (β i).σ ((ConstantPreservingAutPowers.pow m0.pi (n2 * ∏ x ∈ T, nf x)).σ (algebraMap k F c)) =
        (ConstantPreservingAutPowers.pow m0.pi (n2 * ∏ x ∈ T, nf x)).σ ((β i).σ (algebraMap k F c))
      rw [m0.pow_const, hβ, hβ, m0.pow_const, ← pow_mul, ← pow_mul, mul_comm (q ^ κ i)]
    let E := (RingHom.eqLocusField φ ψ).toIntermediateField hk'
    have hSE : (↑S0 : Set F) ⊆ E := by
      intro y hy
      show (β i).σ ((ConstantPreservingAutPowers.pow m0.pi (n2 * ∏ x ∈ T, nf x)).σ y) =
        (ConstantPreservingAutPowers.pow m0.pi (n2 * ∏ x ∈ T, nf x)).σ ((β i).σ y)
      rw [hTfix y (Finset.mem_union_left _ hy), hTfix _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hy⟩))]
    have hle := IntermediateField.adjoin_le_iff.2 hSE
    rw [hS0] at hle
    exact hle IntermediateField.mem_top
  · rw [frobeniusModel_pow_pic0_eq_iterate, Function.iterate_mul]
    exact Function.iterate_fixed (hiterFixTorsion x hx) _

end O
end PadicSections
