import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Pointwise
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.AvoidingFiniteSetsStatement
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.PointwiseAndGeneric
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.SplittingOffFiniteSet
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.ReducedDivisors
import Gln.AnabelianGeometry.Foundations.Curves.LinearSystems.GeneralReducedMember
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.LargeReducedDivisor
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem natCast_ne_zero_of_eq_prime_pow {k : Type} [Field k] (p l n a : ℕ) (hch : CharP k p) (hp : p.Prime)
    (hl : l.Prime) (hlp : l ≠ p) (hn : n = l ^ a) : (n : k) ≠ 0 := by
  rw [hn, Nat.cast_pow]
  refine pow_ne_zero _ fun h => hlp ?_
  rw [CharP.cast_eq_zero_iff k p] at h
  exact ((Nat.prime_dvd_prime_iff_eq hp hl).1 h).symm

theorem movingPointPointwiseAvoiding_holds : MovingPointPointwiseAvoiding := by
  classical
  intro k F _ _ _ p l n hs y₀
  obtain ⟨hk, hFb, hch, hp, hp2, hF, hl, hlp, ⟨a, hna⟩, hpn⟩ := hs
  have := hk
  obtain ⟨⟨g, hg⟩, hunif, -, -, hinf, hdeg1, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hdegP := PadicSections.K.deg_principal_eq_zero k F hF
  have hn0 := natCast_ne_zero_of_eq_prime_pow p l n a hch hp hl hlp hna
  have hdiv : ∀ x : PicardZero k F, ∃ y : PicardZero k F, n • y = x := hFb.1 n (by omega)
  let N : ℕ := 2 * g + 1
  let W₁ : HDiv k F := (N : ℤ) • Finsupp.single y₀ 1
  have hW₁ : W₁.deg = N := by
    simp only [W₁]; rw [divisor_deg_zsmul₅, divisor_deg_single_one₃ y₀ (hdeg1 y₀), mul_one]
  let G₀ : HDiv k F := (n : ℤ) • W₁ + Finsupp.single y₀ 1
  have : FiniteDimensional k (LSp G₀) := (hg.1 G₀).1
  let b := Module.finBasis k (LSp G₀)
  refine ⟨N, Module.finrank k (LSp G₀), W₁, fun r => (b r : F), hW₁,
    b.linearIndependent.map' _ (Submodule.ker_subtype _), fun r => (b r).2, ?_⟩
  intro T
  refine ⟨∅, fun w _ => ?_⟩
  have hde : (Finsupp.single y₀ 1 - Finsupp.single w 1 : HDiv k F) ∈ DegreeZeroDivisors k F := by
    show degHom k F _ = 0
    show HDiv.deg _ = 0
    rw [divisor_deg_sub₈, divisor_deg_single_one₃ y₀ (hdeg1 y₀), divisor_deg_single_one₃ w (hdeg1 w), sub_self]
  obtain ⟨y, hy⟩ := hdiv (QuotientAddGroup.mk ⟨_, hde⟩)
  obtain ⟨E0', rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hy
  have hE0deg : HDiv.deg (E0' : HDiv k F) = 0 := E0'.2
  have hP0 : (n : ℤ) • (E0' : HDiv k F) + Finsupp.single w 1 - Finsupp.single y₀ 1 ∈ Prin k F := by
    have e : (n : ℤ) • (E0' : HDiv k F) + Finsupp.single w 1 - Finsupp.single y₀ 1 =
        -(((-(n • E0') + ⟨_, hde⟩ : DegreeZeroDivisors k F)) : HDiv k F) := by
      rw [natCast_zsmul]; push_cast; abel
    rw [e]; exact (Prin k F).neg_mem hy
  let G : HDiv k F := W₁ + E0'
  have hGdeg : G.deg = N := by simp only [G]; rw [divisor_deg_add₈, hW₁, hE0deg, add_zero]
  have hGg : 2 * (g : ℤ) + 1 ≤ G.deg := by rw [hGdeg]; simp [N]
  have : FiniteDimensional k (LSp G) := (hg.1 G).1
  have hM : 0 < Module.finrank k (LSp G) := by
    have := (hg.1 G).2; rw [hGdeg] at this; simp only [N] at this; push_cast at this; omega
  let bG := Module.finBasis k (LSp G)
  obtain ⟨x, E, -, hE, hred, hav⟩ := generalReducedMember_holds p k F ⟨hk, hch, hp, hp2, hF⟩ (g : ℤ) hg G hGg _ bG
    (MvPolynomial.X ⟨0, hM⟩) (MvPolynomial.X_ne_zero _) (insert w T)
  have hs0 : ((∑ i, x i • bG i : LSp G) : F) ≠ 0 := by
    intro h0
    obtain ⟨V⟩ := (inferInstance : Nonempty (HPlace k F))
    obtain ⟨t, ht⟩ := hunif V
    have := hE V t ht
    rw [h0, map_zero] at this
    exact zpow_ne_zero _ (Voc_unif_ne_zero V ht) this.symm
  have hEP : E ∈ Prin k F := ⟨_, hs0, hE⟩
  have hDdeg : (E + G).deg = N := by rw [divisor_deg_add₈, hdegP E hEP, hGdeg, zero_add]
  obtain ⟨Z, hZinj, hZ1, hZsum⟩ := exists_enumeration_of_reduced_divisor (E + G) hdeg1 hred N hDdeg
  have htot : (n : ℤ) • E + ((n : ℤ) • (E0' : HDiv k F) + Finsupp.single w 1 -
      Finsupp.single y₀ 1) ∈ Prin k F := (Prin k F).add_mem ((Prin k F).zsmul_mem hEP _) hP0
  obtain ⟨h, -, hhd⟩ := htot
  have keyeq : (n : ℤ) • ∑ j, Finsupp.single (Z j) (1 : ℤ) + Finsupp.single w 1 - (n : ℤ) • W₁ -
      Finsupp.single y₀ 1 = (n : ℤ) • E + ((n : ℤ) • (E0' : HDiv k F) + Finsupp.single w 1 -
      Finsupp.single y₀ 1) := by
    rw [hZsum]; simp only [G]; rw [smul_add, smul_add]; abel
  have hmem : h ∈ LSp G₀ := by
    refine mem_riemannRochSpace_of_div_add_nonneg h _ G₀ hhd fun V => ?_
    have e2 : (n : ℤ) • E + ((n : ℤ) • (E0' : HDiv k F) + Finsupp.single w 1 -
        Finsupp.single y₀ 1) + G₀ = (n : ℤ) • (E + G) + Finsupp.single w 1 := by
      simp only [G₀, G]; rw [smul_add, smul_add]; abel
    rw [← Finsupp.add_apply, e2]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have h1 : 0 ≤ (Finsupp.single w (1 : ℤ) : HDiv k F) V := by
      rw [Finsupp.single_apply]; split_ifs <;> norm_num
    rcases hred V with h2 | h2 <;> rw [Finsupp.add_apply] at h2 <;> rw [h2] <;> omega
  refine ⟨Z, fun r => b.repr ⟨h, hmem⟩ r, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have := hav (Z j) (Finset.mem_insert_of_mem hj)
    rw [hZ1 j] at this; exact one_ne_zero this
  · intro j hj
    have := hav (Z j) (by rw [hj]; exact Finset.mem_insert_self _ _)
    rw [hZ1 j] at this; exact one_ne_zero this
  · intro i j hij e; exact hij (hZinj e)
  · have hsum : ∑ r, b.repr ⟨h, hmem⟩ r • (b r : F) = h := by
      have := congrArg Subtype.val (b.sum_repr ⟨h, hmem⟩)
      rw [Submodule.coe_sum] at this
      simpa [Submodule.coe_smul] using this
    rw [hsum, keyeq]; exact hhd

end G
end PadicSections

end
