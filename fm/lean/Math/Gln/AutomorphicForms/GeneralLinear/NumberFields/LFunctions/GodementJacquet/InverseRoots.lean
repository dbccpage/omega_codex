import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.InverseRoots

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.GodementJacquet GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Main.Top
open GeneralLinearForms.SpinorDefinitions (TranslatedInnerProduct)
open GeneralLinearForms.Local GeneralLinearForms.EpsilonFactors₂.Loc
namespace Roots
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {f : Form K}

theorem small {z : ℂ} (h : Ray v f z) : z ≠ 0 ∧ ‖z‖ ^ 2 < q v := ⟨h.1, by
  have := s_WhittakerRays_St_half K v f z h
  rw [SatakeSystemBackground.ht, div_lt_iff₀ (Real.log_pos (q1 v))] at this
  rw [← Real.log_lt_log_iff (pow_pos (norm_pos_iff.2 h.1) 2) (one_pos.trans (q1 v)), Real.log_pow]
  push_cast; linarith⟩

theorem of_poles (hf : Eigen f) {o β} (ho : HasRationalZetaIntegral v f o) (p : Poles v o β) : lr (FunctorialLifts₂.sat f) v = β :=
  LocalInverseRoots.eq ⟨_, fun _ => o, has hf, fun _ => ho, by simpa using p⟩

theorem poles (v : Pl K) (hf : Eigen f) : ∃ o, HasRationalZetaIntegral v f o ∧ Poles v o (lr (FunctorialLifts₂.sat f) v) := by
  obtain ⟨o, β, ho, p, -⟩ := LocalInverseRoots.form (v := v) hf
  exact ⟨o, ho, of_poles hf ho p ▸ p⟩

theorem gamma (hf : Eigen f) (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure] : ∃ j, ∃ C ≠ 0, HasGamma μ f j C := by
  obtain ⟨c, P, Q, β, C, j, hG, hR, -, -, ray, hC, h⟩ := s_SelbergMembership_St_loc K v μ f hf
  have h : Rel v P Q β j C := h
  obtain ⟨φ, hφ⟩ := s_LocalZetaFunction_eigenformClassNonempty K f hf
  obtain ⟨o, ho⟩ := s_WhittakerRays_St_o0 K v f hf
  obtain ⟨P', Q', σ, hP, hQ, o', hS⟩ := s_LocalZetaFunction_seriesQuotientWithOrders K v μ f o c φ hφ ho hG
  have h' := h
  rw [← neg_neg j, ← div_one C, ← localEquation_iff_rel hG hR hφ one_ne_zero, localEquation_iff_rel hG ⟨hQ, σ, hS⟩ hφ one_ne_zero] at h'
  obtain rfl := of_poles hf ho (h'.poles hP (fun z hz => small (ray z hz)) o')
  exact ⟨j, C, hC, c, P, Q, hG, hR, h⟩

end Roots
open Roots

theorem s_roots (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] : St_roots K := fun v => ⟨fun Y γ h => by
  choose o ho p using fun i => poles v (LocalInverseRoots.eigen h i)
  exact LocalInverseRoots.eq ⟨Y, o, h, ho, LocalInverseRoots.poles_sum p⟩, fun f hf => by
  obtain ⟨o, ho, p⟩ := poles v hf
  refine ⟨fun z hz => by_contra fun n => ?_, ⟨o, ho, fun z z0 => ?_⟩, fun μ _ => gamma hf μ⟩
  · have := p z
    rw [ite_eq_right n] at this
    exact (Multiset.count_pos.2 hz).ne' (by exact_mod_cast this)
  · rw [p z]
    split_ifs with h
    · exact le_rfl
    · exact not_lt.1 fun h0 => h (small ((s_WhittakerRays_St_o1 K v f o hf ho z z0).1.1 h0))⟩

end GeneralLinearForms.GodementJacquetLocalFactors
