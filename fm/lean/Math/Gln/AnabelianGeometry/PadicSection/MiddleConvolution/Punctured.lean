import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Geometric

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

variable {p : ℕ} [Fact p.Prime] (X : Curve p)

def puncturedKernel (η : ValuationSubring X.Ω) : Subgroup X.Galois :=
  (Subgroup.closure {σ | ∃ w : ValuationSubring X.Ω, IsPlace X.k w ∧ w ∉ X.fibre X.geometric η ∧
    Inertial w σ}).topologicalClosure

variable {X} {η : ValuationSubring X.Ω}

theorem puncturedKernel_le_iff {H : Subgroup X.Galois} (hH : IsClosed (H : Set X.Galois)) :
    puncturedKernel X η ≤ H ↔ ∀ (w : ValuationSubring X.Ω) (σ : X.Galois), IsPlace X.k w →
      w ∉ X.fibre X.geometric η → Inertial w σ → σ ∈ H :=
  ⟨fun h w _ hw hη hσ => h (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨w, hw, hη, hσ⟩)),
    fun h => Subgroup.topologicalClosure_minimal _
      ((Subgroup.closure_le _).2 fun σ ⟨w, hw, hη, hσ⟩ => h w σ hw hη hσ) hH⟩

theorem mem_puncturedKernel {w : ValuationSubring X.Ω} {σ : X.Galois} (hw : IsPlace X.k w)
    (hη : w ∉ X.fibre X.geometric η) (hσ : Inertial w σ) : σ ∈ puncturedKernel X η :=
  (puncturedKernel_le_iff (Subgroup.isClosed_topologicalClosure _)).1 le_rfl w σ hw hη hσ

theorem unramifiedKernel_geometric (η : ValuationSubring X.Ω) :
    unramifiedKernel X.constants X.geometric {η.comap (algebraMap X.geometric X.Ω)} =
      puncturedKernel X η := by
  refine congrArg (fun s => (Subgroup.closure s).topologicalClosure) (Set.ext fun σ => ?_)
  simp only [isPlace_comap_constants, Set.mem_singleton_iff, ← mem_fibre_iff_comap]
  exact and_iff_right_of_imp fun ⟨w, hw, _, hσ⟩ => ((inertial_iff hw).1 hσ).2

private theorem eq_one_of_central {A B : Type} [Group A] [Group B] (π : A →* B)
    (hπ : Function.Surjective π) (hc : Subgroup.center B = ⊥) (γ : A)
    (h : ∀ σ, π (γ * σ * γ⁻¹ * σ⁻¹) = 1) : π γ = 1 := by
  rw [← Subgroup.mem_bot, ← hc, Subgroup.mem_center_iff, hπ.forall]
  exact fun σ => Eq.symm <| by simpa [mul_inv_eq_iff_eq_mul] using h σ

theorem mem_puncturedKernel_of_central [CurveTheory] (hη : IsPlace X.k η) {γ : X.Galois}
    (hγ : γ ∈ X.geometric.fixingSubgroup)
    (h : ∀ σ ∈ X.geometric.fixingSubgroup, γ * σ * γ⁻¹ * σ⁻¹ ∈ puncturedKernel X η) :
    γ ∈ puncturedKernel X η := by
  obtain ⟨L, π, hL, -, hπ, -, hker⟩ :=
    exists_isUnr X.constants X.geometric {η.comap (algebraMap X.geometric X.Ω)}
  rw [unramifiedKernel_geometric] at hker
  have hc := CurveTheory.surfaceGroups.centre X.constants X.geometric L
    ⟨_, (isPlace_comap_constants _).2 hη⟩ (card_constants_le X) (isCurve_geometric X)
    (one_le_two.trans (two_le_genus_geometric X)) hL
  exact (hker ⟨γ, hγ⟩).1 (eq_one_of_central π hπ hc _ fun σ => (hker _).2 (h σ σ.2))

end MainClauses.AnabelianReciprocity.PadicSection.Convolution
