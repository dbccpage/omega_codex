import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.Equivariance
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B

theorem existsUniversalDomain_holds : ExistsUniversalDomain := by
  intro k _
  let R := MvPolynomial ℕ k
  let L := FractionRing R
  let Ω := AlgebraicClosure L
  let _ : Algebra k Ω := ((algebraMap L Ω).comp ((algebraMap R L).comp (algebraMap k R))).toAlgebra
  refine ⟨Ω, inferInstance, ‹_›, inferInstance, ?_⟩
  let f : R →ₐ[k] Ω :=
    { toRingHom := (algebraMap L Ω).comp (algebraMap R L)
      commutes' := fun _ => rfl }
  have hf : Function.Injective f := by
    intro x y hxy
    have h1 : Function.Injective (algebraMap L Ω) := (algebraMap L Ω).injective
    exact IsFractionRing.injective R L (h1 hxy)
  have h := trdeg_le_of_injective f hf
  rw [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_nat, Cardinal.lift_aleph0] at h
  exact h

theorem eq_zero_of_forall_nonneg_of_deg_eq_zero {k F : Type} [Field k] [Field F] [Algebra k F] (hd : ∀ V : HPlace k F, V.deg = 1)
    (P : HDiv k F) (hP : ∀ V, 0 ≤ P V) (h0 : HDiv.deg P = 0) : P = 0 := by
  have hs : HDiv.deg P = ∑ V ∈ P.support, P V := by
    unfold HDiv.deg Finsupp.sum
    refine Finset.sum_congr rfl fun V _ => ?_
    simp only [hd V]; simp
  rw [hs] at h0
  have := (Finset.sum_eq_zero_iff_of_nonneg fun V _ => hP V).1 h0
  ext V
  by_cases hV : V ∈ P.support
  · simpa using this V hV
  · simpa using hV

theorem zKOfGen0_holds : GenusZeroPicTorsionFree := by
  intro k F _ _ _ _ hF hg y m hm hy
  obtain ⟨-, hU, hDv, -, -, hd, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hdp : PadicSections.V.PrincipalDivisorDegreeZero₄.{0} := PadicSections.V.principalDegreeZeroOfBaseFacts_holds PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_by_repartitions
  induction y using QuotientAddGroup.induction_on with
  | H D =>
  have hmD : m • D ∈ Prin k F := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]; exact hy
  have hdeg : HDiv.deg D = 0 := by
    have h1 := hdp k F hF _ hmD
    have h2 : HDiv.deg (m • D) = (m : ℤ) * HDiv.deg D := by
      change degHom k F (m • D) = _
      rw [map_nsmul, nsmul_eq_mul]; rfl
    rw [h2] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h (by exact_mod_cast hm.ne')
    · exact h
  obtain ⟨hfd, hle⟩ := hg.1 D
  have hpos : 0 < Module.finrank k (LSp D) := by
    have : (1 : ℤ) ≤ Module.finrank k (LSp D) := by
      have := hle; omega
    exact_mod_cast this
  obtain ⟨f, hfL, hf0⟩ : ∃ f : F, InL D f ∧ f ≠ 0 := by
    by_contra hne
    push Not at hne
    have hbot : LSp D = ⊥ := by
      unfold LSp
      rw [Submodule.span_eq_bot]
      exact fun f hf => hne f hf
    rw [hbot, finrank_bot] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨E, hE⟩ := hDv f hf0
  have hEP : E ∈ Prin k F := ⟨f, hf0, hE⟩
  have hEdeg := hdp k F hF E hEP
  have hnn : ∀ V, 0 ≤ (E + D) V := by
    intro V
    obtain ⟨t, ht⟩ := hU V
    have h1 := hfL V t ht
    rw [hE V t ht] at h1
    have ht0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
    have h2 := (zpow_le_zpow_iff_right_of_lt_one₀ ht0 ht.1).1 h1
    simp only [Finsupp.add_apply]
    omega
  have hsum : HDiv.deg (E + D) = 0 := by
    change degHom k F (E + D) = 0
    rw [map_add]
    change HDiv.deg E + HDiv.deg D = 0
    rw [hEdeg, hdeg]; simp
  have h0 := eq_zero_of_forall_nonneg_of_deg_eq_zero hd _ hnn hsum
  have hD : D = -E := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
  rw [QuotientAddGroup.eq_zero_iff, hD]
  exact (Prin k F).neg_mem hEP

end PadicSections.G.ZarhinThetaJacobians
