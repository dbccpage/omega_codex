import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.BasisStatement
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.Approximation
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem residueDegreeSumLeRank_of_prolongation (h0 : M0) : ResidueDegreeSumLeRank := by
  intro l _ Ω κ F _ _ _ _ b M N e _ _ hSp
  have hy : ∀ i, ∃ y : Fin (Module.finrank κ⟮M.red i M.t⟯ (M.Fb i)) → M.Fb i,
      LinearIndependent κ⟮M.red i M.t⟯ y := by
    intro i
    by_cases hfin : Module.Finite κ⟮M.red i M.t⟯ (M.Fb i)
    · exact ⟨fun k => Module.finBasis κ⟮M.red i M.t⟯ (M.Fb i) k, (Module.finBasis _ _).linearIndependent⟩
    · rw [Module.finrank_of_not_finite hfin]; exact ⟨Fin.elim0, linearIndependent_empty_type⟩
  choose y hyl using hy
  have ha := fun p : (Σ i, Fin (Module.finrank κ⟮M.red i M.t⟯ (M.Fb i))) => exists_integral_red_eq_and_red_eq_zero h0 M p.1 (y p.1 p.2)
  choose a haI h hh hai haj using ha
  choose q hq using fun p => hSp (a p) (haI p)
  have hli : LinearIndependent (Polynomial κ) q := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have hcs : ∀ s, ∑ p, c p * q p s = 0 := fun s => by simpa [Finset.sum_apply] using congrFun hc s
    have hred : ∀ j, ∑ p, aeval (M.red j M.t) (c p) * M.red j (a p) = 0 := by
      intro j
      simp_rw [hq _ j, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s _ => ?_
      have : ∑ p, aeval (M.red j M.t) (c p) * (aeval (M.red j M.t) (q p s) * M.red j (e s)) =
          aeval (M.red j M.t) (∑ p, c p * q p s) * M.red j (e s) := by
        rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_; rw [map_mul, mul_assoc]
      rw [this, hcs s, map_zero, zero_mul]
    obtain ⟨j, k⟩ := p
    have hj := hred j
    rw [Fintype.sum_sigma, Finset.sum_eq_single j (fun i _ hij => Finset.sum_eq_zero fun k _ => by
      rw [haj ⟨i, k⟩ j (Ne.symm hij), mul_zero]) (fun h => absurd (Finset.mem_univ j) h)] at hj
    let g : Fin (Module.finrank κ⟮M.red j M.t⟯ (M.Fb j)) → κ⟮M.red j M.t⟯ := fun k =>
      aeval (AdjoinSimple.gen κ (M.red j M.t)) (c ⟨j, k⟩ * (h ⟨j, k⟩).map b.r)
    have hsum : ∑ k, g k • y j k = 0 := by
      rw [← hj]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hai ⟨j, k⟩, IntermediateField.smul_def, AdjoinSimple.coe_aeval_gen_apply, map_mul, smul_eq_mul, mul_assoc]
    have hg := Fintype.linearIndependent_iff.1 (hyl j) g hsum k
    have hg' : aeval (M.red j M.t) (c ⟨j, k⟩ * (h ⟨j, k⟩).map b.r) = 0 := by
      have := congrArg (fun z : κ⟮M.red j M.t⟯ => (z : M.Fb j)) hg
      simpa [g, AdjoinSimple.coe_aeval_gen_apply] using this
    have hz : c ⟨j, k⟩ * (h ⟨j, k⟩).map b.r = 0 := by
      by_contra hne
      exact transcendental_reduction_coordinate₂ M j ⟨_, hne, hg'⟩
    exact (mul_eq_zero.1 hz).resolve_right (hh ⟨j, k⟩)
  have hc := hli.fintype_card_le_finrank
  rw [Module.finrank_fin_fun, Fintype.card_sigma] at hc
  simpa using hc

end PadicSections.G.LocalCurveModels
