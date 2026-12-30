import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.InnerProductOnSpan
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.TestVector.ColumnAverageEquivariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalSpanRieszRepresentation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ClassAdmissibility
open GeneralLinearForms.Proofs₂.ClassAdmissibilityAction (exists_eq_act_of_mem_spn)
open GeneralLinearForms.Proofs₂.AdjointIdempotent (ad_ad translate_mem_span act_mem_spn)

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] {v : Pl k} {f : Form k} {φ : G k f.n → ℂ}
open GeneralLinearForms.Proofs₂.TestVectorFinitePlaces (archComponent_eq_one_of_near_zero₃ near_on near_mono)

theorem act_eq (ε : G k f.n →₀ ℂ) (u : G k f.n → ℂ) : act ε u = ∑ y ∈ ε.support, ε y • fun g => u (g * y) := by
  funext g
  simp [act, Finsupp.sum, Finset.sum_apply]

theorem main : WhittakerRays.LevelVectorsFiniteDimensional → ClassAdmissibility.St_eM → ClassAdmissibility.ClassInnerProductProperties → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductAdjoint → AdelicAnalysis.St_cmp → LocalIntertwining.RieszRepresentationOnTranslates := by
  intro adm1 eM ipT clA ipA cmp k _ _ _ _ v f φ ℓ t hφ ht hl hK
  have C := cmp k f.n
  obtain ⟨M, hM⟩ := GeneralLinearForms.Proofs₂.GammaIwahoriVectors.exists_idele_eq_at_place (cmp k 1) (Units.mk0 t ht)
  have hM' : pv v M.val = t := hM
  have : FiniteDimensional ℂ (W v φ M) := adm1 k f φ {v} M hφ
  obtain ⟨ξ, hξ⟩ := GeneralLinearForms.Proofs₂.IwahoriRieszTheory.riesz (bf ipT clA hφ M) (eq_zero_of_bf_self_eq_zero ipT clA hφ M) (lf hl M)
  have hp := mem_W ξ.2
  refine ⟨ξ.1, hp.1, fun u hu => ?_⟩
  by_cases h0 : u = 0
  · subst h0; rw [l_zero hl]; simp [ip]
  have cu := cl_of clA hφ hu h0
  obtain ⟨-, -, M', -, hM1⟩ := cu
  have hL' : Lev (({v} : Finset (Pl k)) : Set (Pl k)) M' u := fun y g hy =>
    hM1 y g (near_mono hy (Set.subset_univ _) fun _ => le_rfl)
  obtain ⟨ε, h1, h2, h3⟩ := eM k f.n {v} M M'
  have hu1 : act ε u ∈ W v φ M := Submodule.subset_span ⟨act_mem_spn (fun y hy => near_on (h1 y hy)) hu, (h2 u hL').1⟩
  have s1 : ∑ y ∈ ε.support, ε y = 1 := by
    have := congrFun (h3 (fun _ => 1) fun _ _ _ => rfl) 1
    simpa [act, Finsupp.sum] using this
  have e1 : ℓ (act ε u) = ℓ u := by
    rw [act_eq, (l_sum hl _ _ _ fun y hy => translate_mem_span (near_on (h1 y hy)) hu).2, ← one_mul (ℓ u), ← s1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hn := h1 y hy
    have ey : y = finitePlaceEmbedding v (gv v y) := C.ext _ _ (by rw [archComponent_eq_one_of_near_zero₃ hn, (C.jF _ _).1]) fun w => by
      by_cases hw : w = v
      · subst hw; rw [(C.jF _ _).2.1]
      · rw [(C.jF _ _).2.2 w hw, hn.2.1 w (by simpa using hw)]
    rw [ey, hK u hu _ ⟨(hn.2.2 v).1, fun a b => by rw [← hM']; exact (hn.2.2 v).2 a b⟩]
  have e2 : ip (act ε u) ξ.1 = ℓ (act ε u) := (hξ ⟨_, hu1⟩).symm
  rw [← e1, ← e2]
  by_cases h4 : ξ.1 = 0
  · rw [h4]; simp [ip]
  have := ipA k f u ξ.1 (ad ε) (cl_of clA hφ hu h0) (cl_of clA hφ hp.1 h4)
  rw [ad_ad, h3 _ hp.2, (h2 u hL').2] at this
  exact this.symm

end GeneralLinearForms.Proofs₂.LocalSpanRieszRepresentation
