import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Sublemmas.Reduction

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L.K
open PadicSections PadicSections.G PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels IntermediateField
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
section
variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
theorem d2_step (hF : IsFunField k L) {g : ℕ} (hg : IsGenus k L g) (A : HDiv k L) (P : HPlace k L) (hA : 2 * (g : ℤ) - 1 ≤ A.deg) :
    ∃ h ∈ LSp (A + Finsupp.single P 1), h ∉ LSp A := by
  by_contra H
  push Not at H
  have := (hg.1 A).1
  have le : LSp (A + Finsupp.single P 1) ≤ LSp A := fun h m => H h m
  have h1 := Submodule.finrank_mono le
  have d : (A + Finsupp.single P 1).deg = A.deg + 1 := by
    rw [divisor_deg_add₄, divisor_deg_single₃, (PadicSections.V.CBaseT_base k L hF).2.2.2.2.2.1 P]; norm_num
  have e1 := PadicSections.K.riemann_roch_large_degree k L hF g hg A hA
  have e2 := PadicSections.K.riemann_roch_large_degree k L hF g hg (A + Finsupp.single P 1) (by rw [d]; omega)
  rw [d] at e2
  omega
omit [IsAlgClosed k] in
theorem d2_out {A : HDiv k L} {P : HPlace k L} {h : L} (m : h ∈ LSp (A + Finsupp.single P 1)) (n : h ∉ LSp A) :
    ∃ t, IsUnif P t ∧ P.1.valuation h ≤ P.1.valuation t ^ (-(A P) - 1) ∧ ¬ P.1.valuation h ≤ P.1.valuation t ^ (-(A P)) := by
  classical
  rw [mem_riemannRochSpace_iff_inL₃] at m n
  unfold InL at n
  push Not at n
  obtain ⟨V, t, ht, hn⟩ := n
  have hm := m V t ht
  by_cases e : V = P
  · subst e
    refine ⟨t, ht, ?_, not_le.2 hn⟩
    rwa [Finsupp.add_apply, Finsupp.single_eq_same, neg_add'] at hm
  · rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (fun q => e q.symm), add_zero] at hm
    exact absurd hm (not_le.2 hn)
omit [IsAlgClosed k] in
theorem d2_unif {P : HPlace k L} {h t : L} (ht : IsUnif P t) (h1 : P.1.valuation h ≤ P.1.valuation t ^ (1 : ℤ)) (h2 : ¬ P.1.valuation h ≤ P.1.valuation t ^ (2 : ℤ)) : IsUnif P h := by
  rw [zpow_one] at h1
  have t0 := valuation_ne_zero_of_isUnif₄ ht
  have e : P.1.valuation h = P.1.valuation t := by
    refine le_antisymm h1 (not_lt.1 fun lt => h2 ?_)
    have h3 : P.1.valuation (h / t) < 1 := by rw [map_div₀]; exact (div_lt_one₀ (zero_lt_iff.2 t0)).2 lt
    have h4 := ht.2 _ h3
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 t0)] at h4
    rwa [zpow_two]
  exact ⟨e ▸ ht.1, fun a ha => e ▸ ht.2 a ha⟩
omit [IsAlgClosed k] in
theorem d2_mono {A : HDiv k L} {P : HPlace k L} {h : L} (n : ℕ) (m : h ∈ LSp (A - Finsupp.single P (n : ℤ))) : h ∈ LSp A := by
  classical
  rw [mem_riemannRochSpace_iff_inL₃] at m ⊢
  intro V t ht
  refine (m V t ht).trans ((valuation_zpow_le_zpow_iff_of_isUnif₂ ht _ _).2 ?_)
  rw [Finsupp.sub_apply, Finsupp.single_apply]
  split_ifs <;> omega
end
end ProPGrothendieck.PlaceModelReduction.L.K
