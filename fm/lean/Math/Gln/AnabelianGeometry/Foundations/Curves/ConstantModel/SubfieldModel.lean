import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.ModelFromFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.Freeness

noncomputable section

open Classical

namespace PadicSections.G.GeneratedSubfieldModel

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def Phi {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (K₁ : Type) [Field K₁]
    (C : Cv k Ω) [Algebra K₁ C.F] (J : Finset C.F) : IntermediateField K₁ C.F :=
  IntermediateField.adjoin K₁ (J : Set C.F)

def UmP : Prop := ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], IsUniversalDomain p k k Ω →
  ∀ (K₁ : Type) [Field K₁] [IsAlgClosed K₁] [Algebra K₁ k] [Algebra K₁ Ω] [IsScalarTower K₁ k Ω],
    CharP K₁ p → IsUniversalDomain p K₁ K₁ Ω

def SubfieldModelExistence : Prop := ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
  ∀ J : Finset C.F,
    Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (J : Set C.F)) = C.FunctionSubfieldOver (k0 k k Ω) →
    (∀ x ∈ J, ∀ y ∈ J, ¬ AlgebraicIndependent (⊥ : Subfield C.F) ![x, y]) →
  ∀ (K₁ : Type) [Field K₁] [IsAlgClosed K₁] [Algebra K₁ Ω] [Algebra K₁ C.F] [IsScalarTower K₁ Ω C.F],
    (∀ r ∈ (⊥ : Subfield C.F), r ∈ Set.range (algebraMap K₁ C.F)) →
    B.IsFunField K₁ (Phi K₁ C J)

def G1P : Prop := ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
  ∀ J : Finset C.F,
    Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (J : Set C.F)) = C.FunctionSubfieldOver (k0 k k Ω) →
    (∀ x ∈ J, ∀ y ∈ J, ¬ AlgebraicIndependent (⊥ : Subfield C.F) ![x, y]) →
  ∀ (K₁ : Type) [Field K₁] [IsAlgClosed K₁] [Algebra K₁ Ω] [Algebra K₁ C.F] [IsScalarTower K₁ Ω C.F],
    (∀ r ∈ (⊥ : Subfield C.F), r ∈ Set.range (algebraMap K₁ C.F)) →
    ∃ g : ℕ, 1 ≤ g ∧ B.IsGenus K₁ (Phi K₁ C J) g

def FrP : Prop := ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
  ∀ J : Finset C.F,
    Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (J : Set C.F)) = C.FunctionSubfieldOver (k0 k k Ω) →
    (∀ x ∈ J, ∀ y ∈ J, ¬ AlgebraicIndependent (⊥ : Subfield C.F) ![x, y]) →
  ∀ (K₁ : Type) [Field K₁] [IsAlgClosed K₁] [Algebra K₁ Ω] [Algebra K₁ C.F] [IsScalarTower K₁ Ω C.F],
    (∀ r ∈ (⊥ : Subfield C.F), r ∈ Set.range (algebraMap K₁ C.F)) →
    ∀ (n : ℕ) (x : Fin n → Phi K₁ C J), LinearIndependent K₁ x →
      LinearIndependent Ω (fun i => ((x i : Phi K₁ C J) : C.F))

def TopP : Prop := ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
  ∀ J : Finset C.F,
    Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (J : Set C.F)) = C.FunctionSubfieldOver (k0 k k Ω) →
    (∀ x ∈ J, ∀ y ∈ J, ¬ AlgebraicIndependent (⊥ : Subfield C.F) ![x, y]) →
  ∀ (K₁ : Type) [Field K₁] [IsAlgClosed K₁] [Algebra K₁ Ω] [Algebra K₁ C.F] [IsScalarTower K₁ Ω C.F],
    (∀ r ∈ (⊥ : Subfield C.F), r ∈ Set.range (algebraMap K₁ C.F)) →
    Subfield.closure (Set.range (algebraMap Ω C.F) ∪ (Phi K₁ C J : Set C.F)) = ⊤

theorem mod_of (hU' : UmP) (hF : SubfieldModelExistence) (hG : G1P) (hFr : FrP) (hT : TopP) :
    PadicSections.G.LocalBaseChangeOfModel.Mod := by
  intro p k Ω _ _ _ hp hU C hC L hSL J hJg hJd
  have : Fact p.Prime := ⟨hp⟩
  have hk : CharP k p := hU.1
  have : IsAlgClosed k := hU.2.1.isAlgClosed
  have : IsAlgClosed Ω := hU.2.2.1
  have : IsSepClosed L := hSL.1
  let L0 := AlgebraicClosure (ZMod p)
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  let κ : L0 →ₐ[ZMod p] k := IsAlgClosed.lift
  letI : Algebra L0 k := κ.toRingHom.toAlgebra
  letI : Algebra L0 Ω := ((algebraMap k Ω).comp (algebraMap L0 k)).toAlgebra
  have : IsScalarTower L0 k Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra L0 C.F := ((algebraMap Ω C.F).comp (algebraMap L0 Ω)).toAlgebra
  have : IsScalarTower L0 Ω C.F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hcL0 : CharP L0 p := inferInstance
  have h5 : ∀ z : L0, algebraMap L0 C.F z ∈ iF C L := by
    intro z
    obtain ⟨m, hm, hzm⟩ := PadicSections.G.FinitePowerFreeness.fin_pow (p := p) z
    have hcp : κ z ^ p ^ m = κ z := by rw [← map_pow, hzm]
    have hcL := PadicSections.G.FinitePowerFreeness.mem_L hp L (κ z) m hm hcp
    refine ⟨κ z, hcL, ?_⟩
    show algebraMap k C.F (κ z) = algebraMap Ω C.F (algebraMap k Ω (κ z))
    rw [IsScalarTower.algebraMap_apply k Ω C.F]
  have h6 : ∀ z : L0, algebraMap L0 C.F z ∈ C.FunctionSubfieldOver (k0 k k Ω) := by
    intro z
    show algebraMap Ω C.F (algebraMap k Ω (κ z)) ∈ _
    exact Subfield.subset_closure (Or.inr ⟨_, ⟨κ z, rfl⟩, rfl⟩)
  have hbot : ∀ r ∈ (⊥ : Subfield C.F), r ∈ Set.range (algebraMap L0 C.F) := by
    intro r hr
    exact (bot_le : (⊥ : Subfield C.F) ≤ (algebraMap L0 C.F).fieldRange) hr
  have hJFL : ∀ x ∈ J, x ∈ C.FunctionSubfieldOver (k0 k k Ω) := fun x hx => by
    rw [← hJg]
    exact Subfield.subset_closure (Or.inr hx)
  have hI : ∀ f ∈ Phi L0 C J, f ∈ PadicSections.G.ConstantModelFreeness.F1 C L J ∧ f ∈ C.FunctionSubfieldOver (k0 k k Ω) := by
    intro f hf
    have hle : (Phi L0 C J).toSubfield ≤ PadicSections.G.ConstantModelFreeness.F1 C L J ⊓ C.FunctionSubfieldOver (k0 k k Ω) := by
      unfold Phi
      rw [IntermediateField.adjoin_toSubfield]
      apply Subfield.closure_le.2
      rintro z (⟨w, rfl⟩ | hz)
      · exact ⟨Subfield.subset_closure (Or.inl (h5 w)), h6 w⟩
      · exact ⟨Subfield.subset_closure (Or.inr hz), hJFL z hz⟩
    exact hle hf
  obtain ⟨g, hg1, hg⟩ := hG p k Ω hp hU C hC J hJg hJd L0 hbot
  obtain ⟨C₁, Θ, hC₁, hΘ⟩ := PadicSections.G.SingleDegreeAssembly.assemble p hp (hU' p k Ω hU L0 hcL0) (Phi L0 C J)
    (hF p k Ω hp hU C hC J hJg hJd L0 hbot) g hg hg1 (hFr p k Ω hp hU C hC J hJg hJd L0 hbot)
    (hT p k Ω hp hU C hC J hJg hJd L0 hbot)
  exact ⟨L0, inferInstance, inferInstance, C₁, Θ, hU' p k Ω hU L0 hcL0, hC₁,
    fun f hf => hI _ (hΘ f hf)⟩

theorem localQuotient_of_subfieldModelExistence (hU' : UmP) (hF : SubfieldModelExistence) (hG : G1P) (hFr : FrP) (hT : TopP) :
    PadicSections.G.LocalBaseChange₂.RegularFunctionLocalQuotient :=
  PadicSections.G.LocalBaseChangeOfModel.localQuotient_of_model (mod_of hU' hF hG hFr hT)

end PadicSections.G.GeneratedSubfieldModel
