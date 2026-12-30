import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IntertwiningMaps.Invariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConvolutionCommutation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {T : Finset (Pl k)} {𝒲 : Set (G k n → ℂ)}
  {Θ : (G k n → ℂ) → G k n → ℂ}

theorem map_finset_sum_of_ph (hP : Ph T 𝒲 Θ) {ι : Type} (s : Finset ι) (A : ι → G k n → ℂ) (hA : ∀ r ∈ s, A r ∈ 𝒲) :
    Θ (∑ r ∈ s, A r) = ∑ r ∈ s, Θ (A r) := by
  have := hP.lin ι s (fun _ => 1) A hA
  simpa only [one_smul] using this

theorem intertwiner_map_smul (hP : Ph T 𝒲 Θ) (c : ℂ) (A : G k n → ℂ) (hA : A ∈ 𝒲) : Θ (c • A) = c • Θ A := by
  have := hP.lin Unit Finset.univ (fun _ => c) (fun _ => A) (fun _ _ => hA)
  simpa only [Finset.univ_unique, Finset.sum_singleton] using this

theorem intertwiner_map_add (hP : Ph T 𝒲 Θ) (A B : G k n → ℂ) (hA : A ∈ 𝒲) (hB : B ∈ 𝒲) : Θ (A + B) = Θ A + Θ B := by
  have := hP.lin Bool Finset.univ (fun _ => 1) (fun b => if b then A else B) (fun b _ => by cases b <;> simpa)
  simpa only [one_smul, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] using this

theorem sat_Θ (hcos : St_cos) (Cm : AdelicGLComponentProperties k n) (hP : Ph T 𝒲 Θ) (v : Pl k) (hv : v ∉ T) (a : Multiset ℂ)
    (A : G k n → ℂ) (hA : A ∈ 𝒲) (hs : Sat v A a) : Sat v (Θ A) a := by
  have hT : ∀ h, ∀ w ∈ T, gv w (finitePlaceEmbedding v h : G k n) = 1 := fun h w hw =>
    (Cm.jF v h).2.2 w (fun e => hv (e ▸ hw))
  refine ⟨hs.1, fun x hx g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · rw [← congrFun (hP.rt A (finitePlaceEmbedding v x) (hT x) hA).2 g]
    congr 1
    funext g'
    exact hs.2.1 x hx g'
  · rw [GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan.hecke_sum hcos v i ϖ hϖ hi]
    have e1 : ∀ h : GL (Fin n) (v.adicCompletion k) ⧸ KO v n,
        Θ A (g * finitePlaceEmbedding v h.out) = Θ (fun g' => A (g' * finitePlaceEmbedding v h.out)) g := fun h =>
      (congrFun (hP.rt A (finitePlaceEmbedding v h.out) (hT _) hA).2 g).symm
    simp only [e1]
    rw [← Finset.sum_apply, ← map_finset_sum_of_ph hP _ _ fun h _ => (hP.rt A (finitePlaceEmbedding v h.out) (hT _) hA).1]
    have e2 : (∑ h ∈ (GeneralLinearForms.Proofs₂.PureFormTranslates.orbit_fin hcos v i ϖ hϖ hi).toFinset, fun g' => A (g' * finitePlaceEmbedding v h.out)) =
        (√(q v) ^ (i * (n - i)) * a.esymm i) • A := by
      funext g'
      rw [Finset.sum_apply, ← GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan.hecke_sum hcos v i ϖ hϖ hi, hs.2.2 ϖ hϖ i hi, Pi.smul_apply, smul_eq_mul]
    rw [e2, intertwiner_map_smul hP _ A hA, Pi.smul_apply, smul_eq_mul]

end GeneralLinearForms.GodementJacquet.ConvolutionCommutation
