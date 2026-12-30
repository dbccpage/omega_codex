import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ProjectorExtension.KoszulLowDegrees
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ProjectorExtension.AugmentationIdeal

namespace AbsoluteGrothendieck.WeightTowerSplitting.Ext
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.DeterminantFactorization MvPowerSeries Matrix
open AbsoluteGrothendieck.L0 (dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ex_rho_gen (A : ChainFormData p) (hA : A.Ok) :
    ∀ k : Fin A.h, ∃ g : Fin A.R → padicIntMvPowerSeries p A.h, ∑ r, g r * A.ρ r = X k := by
  obtain ⟨hsp, hB, h1, h2, -, -, -⟩ := hA
  obtain ⟨R, hR⟩ := exists_algHom_eq_inv (p := p) A.h
  have hD := ex_X_mem A.δ hsp
  have hds : ∀ r, A.d (Pi.single r 1) = th p (A.δ r) - 1 := by
    intro r; simp [ChainFormData.d, dZ, Pi.single_apply]
  have hDmem : ∀ r, th p (A.δ r) - 1 ∈ Ideal.span (Set.range fun j => inv p A.h (A.ρ j)) := by
    intro r
    have := h2 (Pi.single r 1)
    rw [hds] at this
    rw [← neg_neg (th p (A.δ r) - 1), ← this]
    simp only [ChainFormData.b, dotProduct]
    exact (Ideal.neg_mem_iff _).2 (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩))
  have hρ : ∀ k, (X k : padicIntMvPowerSeries p A.h) ∈ Ideal.span (Set.range A.ρ) := by
    intro k
    have h' := ex_span_inv (fun j => inv p A.h (A.ρ j))
      (fun k => Ideal.span_le.2 (by rintro _ ⟨r, rfl⟩; exact hDmem r) (hD k)) k
    simpa [ex_inv_inv] using h'
  exact fun k => Ideal.mem_span_range_iff_exists_fun.1 (hρ k)

theorem ex_Kos : Kos_Cut p := by
  intro A hA h3
  have hgρ := ex_rho_gen p A hA
  obtain ⟨hsp, hB, h1, h2, -, -, -⟩ := hA
  have hab : (⟨0, by omega⟩ : Fin A.h) ≠ ⟨1, by omega⟩ := by simp
  have hca : (⟨2, by omega⟩ : Fin A.h) ≠ ⟨0, by omega⟩ := by simp
  have hcb : (⟨2, by omega⟩ : Fin A.h) ≠ ⟨1, by omega⟩ := by simp
  obtain ⟨R, hR⟩ := exists_algHom_eq_inv (p := p) A.h
  have hD := ex_X_mem A.δ hsp
  have hds : ∀ r, A.d (Pi.single r 1) = th p (A.δ r) - 1 := by
    intro r; simp [ChainFormData.d, dZ, Pi.single_apply]
  have hinvs : ∀ j l : Fin A.R, inv p A.h ((Pi.single j (1 : padicIntMvPowerSeries p A.h) : Fin A.R → padicIntMvPowerSeries p A.h) l) = if l = j then 1 else 0 := by
    intro j l; rw [← hR, Pi.single_apply, apply_ite R, map_one, map_zero]
  refine ⟨?_, fun x hx => koszul_exact_degree_one A.ρ hab hgρ x hx, ?_, fun w _ hw => koszul_exact_degree_two A.ρ hab hca hcb hgρ w hw⟩
  · intro π hπ
    by_contra hc
    push Not at hc
    choose y hy using hc
    obtain ⟨e, he⟩ := koszul_exact_degree_one A.ρ hab hgρ y (fun i j => by rw [hy i, hy j]; ring)
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
      by_contra hc
      push Not at hc
      obtain ⟨g, hg⟩ := hgρ ⟨0, by omega⟩
      apply ex_X_ne (K := ℤ_[p]) (⟨0, by omega⟩ : Fin A.h)
      rw [← hg]; simp [hy, hc]
    have hyi : y i = e * A.ρ i := by simpa using congrFun he i
    rw [hy i] at hyi
    have hu : y i * (e * π) = y i * 1 := by linear_combination -hyi
    exact hπ.not_isUnit (IsUnit.of_mul_eq_one e (by rw [mul_comm]; exact mul_left_cancel₀ hi hu))
  · intro x hx
    have hu : ∀ j, (A.B *ᵥ A.ρ) j = inv p A.h (th p (A.δ j) - 1) := by
      intro j
      have := h1 (Pi.single j 1)
      rw [hds] at this
      rw [← this]
      simp [ChainFormData.b, dotProduct, hinvs]
    have hyx : ∀ i j, inv p A.h (th p (A.δ i) - 1) * (A.B *ᵥ x) j =
        inv p A.h (th p (A.δ j) - 1) * (A.B *ᵥ x) i := by
      intro i j
      have := hx (fun l => (if l = j then th p (A.δ i) - 1 else 0) - (if l = i then th p (A.δ j) - 1 else 0))
        (by simp [ChainFormData.d, dZ, sub_mul, ite_mul, Finset.sum_sub_distrib]; ring)
      simp only [ChainFormData.b, dotProduct] at this
      rw [← sub_eq_zero, ← this]
      simp [← hR, apply_ite R, sub_mul, ite_mul, Finset.sum_sub_distrib]
    obtain ⟨e, he⟩ := koszul_exact_degree_one (fun r => inv p A.h (th p (A.δ r) - 1)) hab
      (fun k => Ideal.mem_span_range_iff_exists_fun.1 (ex_span_inv _ hD k)) (A.B *ᵥ x) hyx
    refine ⟨e, ?_⟩
    have hBx : A.B *ᵥ x = A.B *ᵥ (e • A.ρ) := by
      rw [Matrix.mulVec_smul, he]; congr 1; funext j; exact (hu j).symm
    have := congrArg (fun v => A.B⁻¹ *ᵥ v) hBx
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB] using this

end
end AbsoluteGrothendieck.WeightTowerSplitting.Ext
