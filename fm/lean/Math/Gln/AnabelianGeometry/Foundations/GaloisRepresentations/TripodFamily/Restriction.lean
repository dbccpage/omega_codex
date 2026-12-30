import Gln.AnabelianGeometry.Foundations.Statements.Places.Part02

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ) [Fact l.Prime]

theorem group_le_of_field_le {Y Z : Cv K} (h : Y.F ≤ Z.F) : Z.G ≤ Y.G :=
  IntermediateField.fixingSubgroup_antitone h

def RestrictRepresentation {Y Z : Cv K} (h : Y.F ≤ Z.F) {m : Type} [Fintype m] [DecidableEq m]
    (ρ : Y.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) : Z.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l) :=
  ρ.comp (Subgroup.inclusion (group_le_of_field_le h))

theorem restrictRepresentation_apply {Y Z : Cv K} (h : Y.F ≤ Z.F) {m : Type} [Fintype m] [DecidableEq m]
    (ρ : Y.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (g : Z.G) :
    RestrictRepresentation l h ρ g = ρ ⟨g.1, group_le_of_field_le h g.2⟩ := rfl

theorem rp_restrictRepresentation {Y Z : Cv K} (h : Y.F ≤ Z.F) (hN : GeometricProLKernelSet p l Z ⊆ GeometricProLKernelSet p l Y) {m : Type} [Fintype m] [DecidableEq m]
    (ρ : Y.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (hρ : Rp p l Y ρ) : Rp p l Z (RestrictRepresentation l h ρ) := by
  obtain ⟨h1, ⟨L, hL, h2⟩, h3⟩ := hρ
  refine ⟨fun i k => ?_, ⟨L, hL, fun g i k => h2 _ i k⟩, fun g hg => h3 _ (hN hg)⟩
  exact (h1 i k).comp (Continuous.subtype_mk continuous_subtype_val _)

theorem rx_restrict_of_le {Y Z : Cv K} (h : Y.F ≤ Z.F) (hN : GeometricProLKernelSet p l Z ⊆ GeometricProLKernelSet p l Y) (hgd : ∀ w, Gd Z.F Z.S w → Gd Y.F Y.S w)
    {y : HE.Cl K} {θ : kF (K := K) p →*₀ EllAdicAlgClosure l} {N x₁ x₂ : ℕ} {ρ : Y.G →* Matrix.GeneralLinearGroup (Fin 2) (EllAdicAlgClosure l)}
    (hρ : Rx p l Y y θ N x₁ x₂ ρ) : Rx p l Z y θ N x₁ x₂ (RestrictRepresentation l h ρ) :=
  ⟨rp_restrictRepresentation p l h hN ρ hρ.1, fun w g n y₀ hw hg hy => hρ.2 w ⟨g.1, group_le_of_field_le h g.2⟩ n y₀ (hgd w hw) hg hy⟩

theorem uy_of_le {Y Z : Cv K} (h : Y.F ≤ Z.F) (hgd : ∀ w, Gd Z.F Z.S w → Gd Y.F Y.S w) {y : HE.Cl K}
    (hy : IsNonconstantExceptionalUnit p Y y) : IsNonconstantExceptionalUnit p Z y :=
  ⟨h hy.1, hy.2.1, fun w hw => hy.2.2 w (hgd w hw)⟩

theorem trace_eq_of_common_cover (hFz1 : FrobeniusElementsExist₃) {p l : ℕ} [Fact p.Prime] [Fact l.Prime] (hpl : p ≠ l) {ka K : Type} [Field ka] [Finite ka]
    [Field K] [CharP K p] [Algebra ka K] (hK : IsFunField ka K) {Y Y' Z : Cv K} {a : ℕ} (hZ : Z.IsAdmissibleCurve p a) (hYZ : Y.F ≤ Z.F)
    (hY'Z : Y'.F ≤ Z.F) (hgd : ∀ w, Gd Z.F Z.S w → Gd Y.F Y.S w ∧ Gd Y'.F Y'.S w) {y : HE.Cl K} {θ : kF (K := K) p →*₀ EllAdicAlgClosure l}
    {N x₁ x₂ : ℕ} {ρ : Y.G →* G2 l} {ρ' : Y'.G →* G2 l} (hρ : Rx p l Y y θ N x₁ x₂ ρ) (hρ' : Rx p l Y' y θ N x₁ x₂ ρ')
    (hres : ∀ w, Gd Z.F Z.S w → ∃ y₀ : kF (K := K) p, w.valuation (y - (y₀ : HE.Cl K)) < 1) :
    ∀ g ∈ Z.G, tr l ρ g = tr l ρ' g := by
  intro g₀ hg₀
  by_contra hne
  have hZY : Z.G ≤ Y.G := group_le_of_field_le hYZ
  have hZY' : Z.G ≤ Y'.G := group_le_of_field_le hY'Z
  haveI : FiniteDimensional K Z.F := hZ.1
  have hopen : IsOpen (Z.G : Set (HE.GK K)) := IntermediateField.fixingSubgroup_isOpen Z.F
  let F : Z.G → EllAdicAlgClosure l := fun g => (ρ ⟨g.1, hZY g.2⟩).val.trace - (ρ' ⟨g.1, hZY' g.2⟩).val.trace
  have hF : Continuous F := by
    have hc1 : ∀ i k, Continuous fun g : Z.G => (ρ ⟨g.1, hZY g.2⟩).val i k := fun i k =>
      (hρ.1.1 i k).comp (Continuous.subtype_mk continuous_subtype_val _)
    have hc2 : ∀ i k, Continuous fun g : Z.G => (ρ' ⟨g.1, hZY' g.2⟩).val i k := fun i k =>
      (hρ'.1.1 i k).comp (Continuous.subtype_mk continuous_subtype_val _)
    simp only [F, Matrix.trace, Matrix.diag]
    exact (continuous_finsetSum _ fun i _ => hc1 i i).sub (continuous_finsetSum _ fun i _ => hc2 i i)
  let U : Set (HE.GK K) := Subtype.val '' (F ⁻¹' {0}ᶜ)
  have hU : IsOpen U := hopen.isOpenMap_subtype_val _ (hF.isOpen_preimage _ isOpen_compl_singleton)
  have hne' : F ⟨g₀, hg₀⟩ ≠ 0 := by
    intro h0
    apply hne
    simp only [tr, dif_pos (hZY hg₀), dif_pos (hZY' hg₀)]
    exact sub_eq_zero.mp h0
  have hex : ∃ g ∈ U, g ∈ Z.G := ⟨g₀, ⟨⟨g₀, hg₀⟩, hne', rfl⟩, hg₀⟩
  obtain ⟨g, ⟨g1, hg1, rfl⟩, hgZ, w, n, hw, hFr⟩ := ((hFz1 p l hpl ka K hK) Z a hZ).2.2 U hU hex
  obtain ⟨y₀, hy₀⟩ := hres w hw
  have e1 := (hρ.2 w ⟨g1.1, hZY g1.2⟩ n y₀ (hgd w hw).1 hFr hy₀).1
  have e2 := (hρ'.2 w ⟨g1.1, hZY' g1.2⟩ n y₀ (hgd w hw).2 hFr hy₀).1
  apply hg1
  show F g1 = 0
  simp only [F]
  rw [e1, e2, sub_self]

end AffineCurveCorrespondences
end G
end PadicSections
