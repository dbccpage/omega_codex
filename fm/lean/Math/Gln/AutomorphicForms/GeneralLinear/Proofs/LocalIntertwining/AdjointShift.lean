import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.LocalEmbeddingSupport

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntertwiningProjection
open GeneralLinearForms GeneralLinearForms.LocalIntertwining GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ClassAdmissibility GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.AdjointIdempotent

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem near_j (C : AdelicGLComponentProperties k n) (v : Pl k) (M : (Ad k)ˣ) (κ : GL (Fin n) (v.adicCompletion k)) (h : κ ∈ PrincipalCongruenceSubgroup₉ v n (pv v M.val)) :
    Near Set.univ 0 M (finitePlaceEmbedding v κ) := by
  refine ⟨by rw [(C.jF v κ).1]; simp, fun u hu => absurd (Set.mem_univ u) hu, fun u => ?_⟩
  by_cases hu : u = v
  · subst hu
    rw [(C.jF u κ).2.1]
    exact h
  · rw [(C.jF v κ).2.2 u hu]
    exact ⟨one_mem _, fun a b => by simp⟩

theorem shift {H : Type} [Group H] (N : H →₀ ℂ) (x' : H) (F : H → ℂ) :
    (fun g => act N F (g * x')) = act (N.mapDomain (x' * ·)) F := by
  funext g
  unfold act
  rw [Finsupp.sum_mapDomain_index (by intros; ring) (by intros; ring)]
  simp only [mul_assoc]

theorem shift_ad {H : Type} [Group H] (N : H →₀ ℂ) (x' : H) (F : H → ℂ) :
    act (ad ((ad N).mapDomain (x' * ·))) F = act N fun g => F (g * x'⁻¹) := by
  funext g
  rw [act_ad, Finsupp.sum_mapDomain_index (by intros; simp) (by intros; simp [add_mul])]
  have h := act_ad (ad N) (fun g => F (g * x'⁻¹)) g
  rw [ad_ad] at h
  rw [h]
  simp only [_root_.mul_inv_rev, mul_assoc]

end GeneralLinearForms.Proofs₂.LocalIntertwiningProjection
