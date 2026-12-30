import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.PicardClassMap
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero

noncomputable section

namespace PadicSections
namespace G

open B PicardDivisibleDivisorFunctions

theorem exists_kummer_basis_picTorsion : KummerBasisPicTorsion := by
  intro hPA K F _ _ _ p l g hK hp hc hl hlp hF hg
  haveI := hK
  obtain ⟨-, hU, hdiv, hL, -, -, -⟩ := PadicSections.V.CBaseT_base K F hF
  have hdp : ∀ D ∈ Prin K F, HDiv.deg D = 0 := PadicSections.K.deg_principal_eq_zero K F hF
  have hcard := (hPA K F p l g hK hp hc hl hlp hF hg).2
  have hl0 : l ≠ 0 := hl.ne_zero
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hl0
  haveI : Fact (m + 1).Prime := ⟨hl⟩
  have htor : ∀ x : Pic0Tors K F (m + 1), (m + 1) • x = 0 := fun x => Subtype.ext x.2
  letI : Module (ZMod (m + 1)) (Pic0Tors K F (m + 1)) := AddCommGroup.zmodModule htor
  haveI : Finite (Pic0Tors K F (m + 1)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hl0)
  letI := Fintype.ofFinite (Pic0Tors K F (m + 1))
  haveI : Module.Finite (ZMod (m + 1)) (Pic0Tors K F (m + 1)) := Module.Finite.of_finite
  have hfr : Module.finrank (ZMod (m + 1)) (Pic0Tors K F (m + 1)) = 2 * g.toNat := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod (m + 1)) (V := Pic0Tors K F (m + 1))
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard] at h1
    exact (Nat.pow_right_injective hl.two_le h1).symm
  let b := Module.finBasisOfFinrankEq (ZMod (m + 1)) (Pic0Tors K F (m + 1)) hfr
  choose fU hfU using fun i => PicTorsionClassMap.picardTorsionClass_surjective hU hdp hl0 (b i)
  have hprod : ∀ c : Fin (2 * g.toNat) → ℕ,
      picardTorsionClass hdp hl0 (∏ i, fU i ^ c i) = ∑ i, (c i : ZMod (m + 1)) • b i := by
    intro c
    rw [← PicTorsionClassMap.rho_apply hU hdp hl0, map_prod, toAdd_prod]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, toAdd_pow, PicTorsionClassMap.rho_apply, hfU i, Nat.cast_smul_eq_nsmul]
  have hcoe : ∀ c : Fin (2 * g.toNat) → ℕ,
      (((∏ i, fU i ^ c i : U (F := F) K (m + 1))) : Fˣ) = ∏ i, (fU i : Fˣ) ^ c i := by
    intro c
    show (U (F := F) K (m + 1)).subtype _ = _
    rw [map_prod]
    simp
  refine ⟨fun i => (fU i : Fˣ), fun i => ⟨(m + 1) • E (fU i), E_spec (fU i), fun V =>
    ⟨E (fU i) V, by rw [Finsupp.smul_apply, nsmul_eq_mul]⟩⟩, ?_, ?_⟩
  · intro c hc0 i
    have h0 := PicTorsionClassMap.picardTorsionClass_pow hU hdp hl0 hdiv (∏ i, fU i ^ c i)
      (by rw [hcoe]; exact hc0)
    rw [hprod] at h0
    exact (ZMod.natCast_eq_zero_iff _ _).1
      ((Fintype.linearIndependent_iff.1 b.linearIndependent) _ h0 i)
  · rintro h ⟨D, hD, hdv⟩
    let E0 : HDiv K F := D.mapRange (fun z => z / ((m + 1) : ℤ)) (by simp)
    have hE0 : (m + 1) • E0 = D := by
      ext V
      rw [Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]
      exact Int.mul_ediv_cancel' (hdv V)
    let hh : U (F := F) K (m + 1) := ⟨h, E0, by rw [hE0]; exact hD⟩
    refine ⟨fun i => (-(b.repr (picardTorsionClass hdp hl0 hh)) i).val, ?_⟩
    have hm := PicTorsionClassMap.picardTorsionClass_ker hdp hl0 hL
      (hh * ∏ i, fU i ^ (-(b.repr (picardTorsionClass hdp hl0 hh)) i).val) ?_
    · simpa [hcoe, hh] using hm
    · rw [PicTorsionClassMap.picardTorsionClass_mul hU, hprod]
      simp only [ZMod.natCast_zmod_val, neg_smul,
        Finset.sum_neg_distrib, b.sum_repr]
      exact add_neg_cancel _

end G
end PadicSections
