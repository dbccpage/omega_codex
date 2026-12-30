import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.RankInduction

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularCoordinateBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

abbrev TriangularSuccIndex (r : ℕ) : Type := Unit ⊕ (Fin r ⊕ Tri r)

def toF {r : ℕ} : TriangularSuccIndex r → Tri (r + 1)
  | .inl _ => ⟨(0, 0), le_rfl⟩
  | .inr (.inl a) => ⟨(0, a.succ), Fin.zero_le _⟩
  | .inr (.inr p) => ⟨(p.1.1.succ, p.1.2.succ), Fin.succ_le_succ_iff.2 p.2⟩

theorem bijective_triangularSuccIndex_to_tri {r : ℕ} : Function.Bijective (toF : TriangularSuccIndex r → Tri (r + 1)) := by
  constructor
  · rintro (_ | a | ⟨⟨a, c⟩, h⟩) (_ | a' | ⟨⟨a', c'⟩, h'⟩) hh <;>
      simp [toF, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff] at hh ⊢
    · exact hh
    · exact hh
  · rintro ⟨⟨a, c⟩, h⟩
    induction a using Fin.cases with
    | zero =>
      induction c using Fin.cases with
      | zero => exact ⟨.inl (), rfl⟩
      | succ c => exact ⟨.inr (.inl c), rfl⟩
    | succ a =>
      induction c using Fin.cases with
      | zero => exact absurd h (by simp)
      | succ c => exact ⟨.inr (.inr ⟨(a, c), Fin.succ_le_succ_iff.1 h⟩), rfl⟩

def eF (r : ℕ) : TriangularSuccIndex r ≃ Tri (r + 1) := Equiv.ofBijective toF bijective_triangularSuccIndex_to_tri

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜]

def E1 (𝕜 : Type) [MeasurableSpace 𝕜] (r : ℕ) : 𝕜 × (Fin r → 𝕜) × (Tri r → 𝕜) ≃ᵐ (TriangularSuccIndex r → 𝕜) :=
  ((MeasurableEquiv.funUnique Unit 𝕜).symm.prodCongr (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin r ⊕ Tri r => 𝕜)).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : TriangularSuccIndex r => 𝕜)).symm

def TriangularSuccEquiv (𝕜 : Type) [MeasurableSpace 𝕜] (r : ℕ) : 𝕜 × (Fin r → 𝕜) × (Tri r → 𝕜) ≃ᵐ (Tri (r + 1) → 𝕜) :=
  (E1 𝕜 r).trans (MeasurableEquiv.piCongrLeft (fun _ => 𝕜) (eF r))

theorem jt_eq_triangularSuccEquiv (r : ℕ) : (fun p : 𝕜 × (Fin r → 𝕜) × (Tri r → 𝕜) => jt p.1 p.2.1 p.2.2) = TriangularSuccEquiv 𝕜 r := by
  funext p
  funext q
  obtain ⟨i, rfl⟩ := (eF r).surjective q
  have : TriangularSuccEquiv 𝕜 r p (eF r i) = E1 𝕜 r p i := by
    simp only [TriangularSuccEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft]
    exact Equiv.piCongrLeft_apply_apply (fun _ => 𝕜) (eF r) _ i
  rw [this]
  rcases i with (_ | a | ⟨⟨a, c⟩, h⟩)
  · show jt p.1 p.2.1 p.2.2 ⟨(0, 0), _⟩ = p.1
    simp [jt]
  · show jt p.1 p.2.1 p.2.2 ⟨(0, a.succ), _⟩ = p.2.1 a
    simp [jt]
  · show jt p.1 p.2.1 p.2.2 ⟨(a.succ, c.succ), _⟩ = p.2.2 ⟨(a, c), h⟩
    simp [jt]

theorem main : St_v2 := by
  intro 𝕜 _ _ _ μ hμ r
  have := hμ
  have : SigmaFinite μ := inferInstance
  rw [jt_eq_triangularSuccEquiv]
  refine ⟨(TriangularSuccEquiv 𝕜 r).measurableEmbedding, ?_⟩
  have h1 : MeasurePreserving (MeasurableEquiv.funUnique Unit 𝕜).symm μ (Measure.pi fun _ : Unit => μ) :=
    (measurePreserving_funUnique μ Unit).symm _
  have h2 := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin r ⊕ Tri r => μ)
  have h3 := measurePreserving_sumPiEquivProdPi_symm (fun _ : TriangularSuccIndex r => μ)
  have h4 := measurePreserving_piCongrLeft (fun _ : Tri (r + 1) => μ) (eF r)
  exact h4.comp (h3.comp (h1.prod h2))

end GeneralLinearForms.Proofs₂.TriangularCoordinateBijection
