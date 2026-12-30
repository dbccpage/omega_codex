import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.ZetaIntegral.ProductEvaluation
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CharacterLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetTestFunctions
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem component_det_eq_det_component₂ (v : Pl k) (g : G k n) : pv v (GeneralLinearGroup.det g).val = ((gv v g).val).det := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]; rfl

def io (l : Pl k) (t : (l.adicCompletion k)ˣ) : (Ad k)ˣ := GeneralLinearGroup.det (finitePlaceEmbedding l (blockScalarDiagonal 1 t) : G k 1)

theorem component_localIdele_same (hc : St_cmp) (l : Pl k) (t : (l.adicCompletion k)ˣ) : pv l (io l t).val = t.val := by
  rw [io, component_det_eq_det_component₂, ((hc k 1).jF l _).2.1]
  simp [blockScalarDiagonal]

theorem component_localIdele_eq_one (hc : St_cmp) (l u : Pl k) (h : u ≠ l) (t : (l.adicCompletion k)ˣ) : pv u (io l t).val = 1 := by
  rw [io, component_det_eq_det_component₂, ((hc k 1).jF l _).2.2 u h]
  simp

theorem component_prod (hc : St_cmp) (T : Finset (Pl k)) (t : ∀ l : Pl k, (l.adicCompletion k)ˣ) (u : Pl k) :
    pv u (∏ l ∈ T, (io l (t l))⁻¹ : (Ad k)ˣ).val = if u ∈ T then ((t u)⁻¹).val else 1 := by
  have key : Units.map (pv u).toMonoidHom (∏ l ∈ T, (io l (t l))⁻¹) = if u ∈ T then (t u)⁻¹ else 1 := by
    rw [map_prod]
    have hs : Units.map (pv u).toMonoidHom (io u (t u))⁻¹ = (t u)⁻¹ := by
      rw [map_inv]; congr 1; exact Units.ext (component_localIdele_same hc u (t u))
    have hn : ∀ l, l ≠ u → Units.map (pv u).toMonoidHom (io l (t l))⁻¹ = 1 := by
      intro l hl
      rw [map_inv, inv_eq_one]; exact Units.ext (component_localIdele_eq_one hc l u (Ne.symm hl) (t l))
    by_cases h : u ∈ T
    · rw [if_pos h, Finset.prod_eq_single u (fun l _ hl => hn l hl) (fun h' => absurd h h'), hs]
    · rw [if_neg h]
      exact Finset.prod_eq_one fun l hl => hn l (fun e => h (e ▸ hl))
  have := congrArg Units.val key
  rw [apply_ite Units.val] at this
  exact this

theorem chi_one (hb : AdeleComponentProperties k) (hc : St_cmp) (hP : CharacterTrivialOnUnitIdeles) (v : Pl k) (S T : Finset (Pl k)) (χ : (Ad k)ˣ →* ℂ) (e : Pl k → ℂ) (ζ : ℂ) (hχ : IsChar χ)
    (htr : IsTrivialAtInfinityAndOn₂ (S.erase v) χ) (hv : IsUnramifiedWithValueAt χ v ζ) (hun : ∀ u ∉ S ∪ T, IsUnramifiedWithValueAt χ u (e u)) (y : G k n) (hK : ∀ u ∉ S.erase v, gv u y ∈ KO u n) :
    χ (GeneralLinearGroup.det y) * ∏ l ∈ T, (cu χ l (GeneralLinearGroup.det (gv l y)))⁻¹ = 1 := by
  have e1 : χ (GeneralLinearGroup.det y * ∏ l ∈ T, (io l (GeneralLinearGroup.det (gv l y)))⁻¹) = χ (GeneralLinearGroup.det y) * ∏ l ∈ T, (cu χ l (GeneralLinearGroup.det (gv l y)))⁻¹ := by
    rw [map_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [map_inv]; rfl
  rw [← e1]
  refine hP k χ (S.erase v) (Function.update e v ζ) hχ htr _ fun u hu => ?_
  have hz : pv u (GeneralLinearGroup.det y * ∏ l ∈ T, (io l (GeneralLinearGroup.det (gv l y)))⁻¹ : (Ad k)ˣ).val =
      (gv u y).val.det * if u ∈ T then ((GeneralLinearGroup.det (gv u y))⁻¹).val else 1 := by
    rw [Units.val_mul, map_mul, component_det_eq_det_component₂, component_prod hc T (fun l => GeneralLinearGroup.det (gv l y))]
  rw [hz]
  by_cases hT : u ∈ T
  · rw [if_pos hT]
    have : (gv u y).val.det * ((GeneralLinearGroup.det (gv u y))⁻¹).val = 1 := (GeneralLinearGroup.det (gv u y)).mul_inv
    rw [this]
    exact ⟨norm_one, Or.inr rfl⟩
  · rw [if_neg hT, mul_one]
    refine ⟨GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting.norm_det_integralGL₂ hb u _ (hK u hu), Or.inl ?_⟩
    by_cases huv : u = v
    · subst huv; rw [Function.update_self]; exact hv
    · rw [Function.update_of_ne huv]
      refine hun u fun h => ?_
      rcases Finset.mem_union.1 h with h | h
      · exact hu (Finset.mem_erase.2 ⟨huv, h⟩)
      · exact hT h

end GeneralLinearForms.Proofs₂.GodementJacquetTestFunctions
