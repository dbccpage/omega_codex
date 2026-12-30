import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.PointJets
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.RingPointExistence
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem exists_point_of_solution_at_place (hF : IsFunField k F) {q N m n : ℕ} (b : Fin q → F)
    (PrescribedPlaces : Finset (HPlace k F)) (hreg : ∀ Q : HPlace k F, Q ∉ PrescribedPlaces → ∀ a ∈ GeneratedSubalgebra k b, a ∈ Q.1)
    (t : F) (hunifP : ∀ Q : HPlace k F, Q ∉ PrescribedPlaces → ∃ c : k, IsUnif Q (t - algebraMap k F c))
    (J : Fin n → (F →ₗ[k] F))
    (hJ : ∀ (Q : HPlace k F) (c : k), IsUnif Q (t - algebraMap k F c) → ∀ g : F, g ∈ Q.1 →
      (∀ i, J i g ∈ Q.1) ∧ ∃ a : Fin n → k,
        (∀ i, Q.1.valuation (J i g - algebraMap k F (a i)) < 1) ∧
        Q.1.valuation (g - ∑ i, algebraMap k F (a i) * (t - algebraMap k F c) ^ (i : ℕ)) ≤
          Q.1.valuation (t - algebraMap k F c) ^ n)
    (ph : Fin m → GeneratedSubalgebra k b) (jp : Fin n → Fin m → GeneratedSubalgebra k b)
    (hjp : ∀ i r, (jp i r : F) = J i (ph r))
    (G₀ : HDiv k F) (hG₀ : ∀ Q : HPlace k F, Q ∉ PrescribedPlaces → G₀ Q = 0)
    (w : HPlace k F) (hw : w ∉ PrescribedPlaces) (Z : Fin N → HPlace k F) (hZ : ∀ j, Z j ∉ PrescribedPlaces)
    (hZw : ∀ j, Z j ≠ w) (hZZ : ∀ i j, i ≠ j → Z i ≠ Z j) (a : Fin m → k)
    (hdiv : IsDivOf k F (∑ r, a r • (ph r : F))
      ((n : ℤ) • ∑ j, Finsupp.single (Z j) (1 : ℤ) + Finsupp.single w 1 - G₀))
    (r0 : Fin m) (hr0 : a r0 ≠ 0) (σw : Fin N → Fin q) (σp : Fin N → Fin N → Fin q)
    (hσw : ∀ j, ValueAtPlace₂ hF (Z j) (b (σw j)) ≠ ValueAtPlace₂ hF w (b (σw j)))
    (hσp : ∀ i j, i < j → ValueAtPlace₂ hF (Z i) (b (σp i j)) ≠ ValueAtPlace₂ hF (Z j) (b (σp i j))) :
    ∃ χ : JetRelationRing k b ph jp r0 σw σp →+* k, ∀ s : GeneratedSubalgebra k b,
      χ (algebraMap (GeneratedSubalgebra k b) (JetRelationRing k b ph jp r0 σw σp) s) = ValueAtPlace₂ hF w s := by
  classical
  obtain ⟨-, hunif, -, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  let ε : GeneratedSubalgebra k b →ₐ[k] k := ValueAtPlaceAlgHom hF w (GeneratedSubalgebra k b) (hreg w hw)
  let εj : Fin N → (GeneratedSubalgebra k b →ₐ[k] k) := fun j => ValueAtPlaceAlgHom hF (Z j) (GeneratedSubalgebra k b) (hreg (Z j) (hZ j))
  let α : Fin m → k := fun r => a r / a r0
  set X : k := (∏ j, (εj j ⟨b (σw j), Algebra.subset_adjoin ⟨σw j, rfl⟩⟩ -
        ε ⟨b (σw j), Algebra.subset_adjoin ⟨σw j, rfl⟩⟩)) *
      ∏ i, ∏ j, (if i < j then εj i ⟨b (σp i j), Algebra.subset_adjoin ⟨σp i j, rfl⟩⟩ -
        εj j ⟨b (σp i j), Algebra.subset_adjoin ⟨σp i j, rfl⟩⟩ else 1) with hX
  have hX0 : X ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (hσw j))
      (Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => ?_)
    split_ifs with h
    · exact sub_ne_zero.2 (hσp i j h)
    · exact one_ne_zero
  set f : F := ∑ r, a r • (ph r : F)
  set g : F := ∑ r, α r • (ph r : F)
  have hgf : g = (a r0)⁻¹ • f := by
    simp only [g, f, Finset.smul_sum, smul_smul, α, div_eq_inv_mul]
  have hvg : ∀ Q : HPlace k F, Q.1.valuation g = Q.1.valuation f := by
    intro Q
    rw [hgf, Algebra.smul_def, map_mul, PadicSections.V.CPDeg1_vconst Q (inv_ne_zero hr0), one_mul]
  have hgA : ∀ Q : HPlace k F, Q ∉ PrescribedPlaces → g ∈ Q.1 := fun Q hQ =>
    hreg Q hQ g (Subalgebra.sum_mem _ fun r _ => Subalgebra.smul_mem _ (ph r).2 _)
  have h2 : ∀ j i, ∑ r, α r * εj j (jp i r) = 0 := by
    intro j i
    obtain ⟨c, hc⟩ := hunifP (Z j) (hZ j)
    have hv : (Z j).1.valuation g ≤ (Z j).1.valuation (t - algebraMap k F c) ^ n := by
      rw [hvg, hdiv (Z j) _ hc, moving_divisor_apply_point Z w G₀ hZZ hZw j (hG₀ _ (hZ j)), zpow_natCast]
    have h0 := valueAtPlace_jet_eq_zero_of_high_order hF (Z j) t c hc J (hJ (Z j) c hc) (hgA _ (hZ j)) hv i
    have e1 : ∑ r, α r * εj j (jp i r) = εj j (∑ r, α r • jp i r) := by
      rw [map_sum]; simp [map_smul]
    have e2 : ((∑ r, α r • jp i r : GeneratedSubalgebra k b) : F) = J i g := by
      simp only [g, map_sum, map_smul, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, hjp]
    rw [e1]
    change ValueAtPlace₂ hF (Z j) ((∑ r, α r • jp i r : GeneratedSubalgebra k b) : F) = 0
    rw [e2, h0]
  have h3 : ∑ r, α r * ε (ph r) = 0 := by
    have e1 : ∑ r, α r * ε (ph r) = ε (∑ r, α r • ph r) := by
      rw [map_sum]; simp [map_smul]
    rw [e1]
    change ValueAtPlace₂ hF w ((∑ r, α r • ph r : GeneratedSubalgebra k b) : F) = 0
    have e2 : ((∑ r, α r • ph r : GeneratedSubalgebra k b) : F) = g := by
      simp only [g, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul]
    rw [e2]
    apply valueAtPlace₂_eq hF w
    obtain ⟨u, hu⟩ := hunif w
    rw [map_zero, sub_zero, hvg, hdiv w u hu, moving_divisor_apply_extra_point Z w G₀ hZw (hG₀ w hw), zpow_one]
    exact hu.1
  exact exists_jetRelationRing_point_extending ε εj α X⁻¹ ph jp r0 σw σp
    (copiesEvaluationHom_kill ε εj α X⁻¹ ph jp r0 σw σp (by simp [α, hr0]) h2 h3 (by rw [inv_mul_cancel₀ hX0]))

end G
end PadicSections

end
