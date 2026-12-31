import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.LatticeAndPointsDefs
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Filter Topology
namespace ArtinGalois.SmallHeckeOperators
open ArtinGalois.UGrp ArtinGalois.UGrpF

section gen
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]

def l2 (μ : Measure H) (D : Set H) (u : H → ℂ) : ℝ := (eLpNorm u 2 (μ.restrict D)).toReal

def opN (nrm : (H → ℂ) → ℝ) (V : Set (H → ℂ)) (T : (H → ℂ) → H → ℂ) : ℝ :=
  ⨆ u : {u // u ∈ V ∧ nrm u ≠ 0}, nrm (T u.1) / nrm u.1

def subgroupRightConvolution (I : Subgroup H) (ν : Measure I) (a : I → ℂ) (φ : H → ℂ) (g : H) : ℂ := ∫ y, a y * φ (g * y.1) ∂ν

def convAdjoint (I : Subgroup H) (a : I → ℂ) : I → ℂ := fun y => star (a y⁻¹)

def Present {X F : Type} (nrm : (H → ℂ) → ℝ) (V : Set (H → ℂ)) (act : F → (H → ℂ) → H → ℂ) (ev : F → X → ℂ)
    (I : Subgroup H) (ν : Measure I) (Tst : (I → ℂ) → Prop) (x : X) : Prop :=
  ∃ a, Tst a ∧ ∃ lam : ℝ, 0 < lam ∧ ∃ u : ℕ → H → ℂ, (∀ i, u i ∈ V ∧ nrm (u i) = 1) ∧
    (∀ h, Tendsto (fun i => nrm (act h (u i) - ev h x • u i)) atTop (𝓝 0)) ∧
    Tendsto (fun i => nrm (subgroupRightConvolution I ν (convAdjoint I a) (subgroupRightConvolution I ν a (u i)) - (lam : ℂ) • u i)) atTop (𝓝 0)

def EisRep {X F : Type} (nrm : (H → ℂ) → ℝ) (V : Set (H → ℂ)) (act : F → (H → ℂ) → H → ℂ) (ev : F → X → ℂ)
    (I : Subgroup H) (ν : Measure I) (Tst : (I → ℂ) → Prop) (IsE : X → Prop) : Prop :=
  ∀ x, Present nrm V act ev I ν Tst x → IsE x

def Vnc (Γ : Subgroup H) (𝒩 : Set (Subgroup H)) (μ : Measure H) (D : Set H) : Set (H → ℂ) :=
  {u | (∀ γ ∈ Γ, ∀ g, u (γ * g) = u g) ∧ MemLp u 2 (μ.restrict D) ∧
    ∀ φ ∈ SymplecticTransfer.C2 Γ 𝒩 μ D, ∫ x in D, u x * star (φ x) ∂μ = 0}

def UnipotentParabolicJoin (Γ U : Subgroup H) : Subgroup H := U ⊔ (Γ ⊓ Subgroup.normalizer (U : Set H))

def ParabolicQuotientL2 (Q : Subgroup H) [MeasurableSpace (H ⧸ Q)] (ρ : Measure (H ⧸ Q)) : Set (H → ℂ) :=
  {u | (∀ q ∈ Q, ∀ g, u (q * g) = u g) ∧ MemLp (fun z : H ⧸ Q => u (z.out)⁻¹) 2 ρ}
def quotientL2Norm (Q : Subgroup H) [MeasurableSpace (H ⧸ Q)] (ρ : Measure (H ⧸ Q)) (u : H → ℂ) : ℝ :=
  (eLpNorm (fun z : H ⧸ Q => u (z.out)⁻¹) 2 ρ).toReal
def IsInvariantQuotientMeasure (Q : Subgroup H) [MeasurableSpace (H ⧸ Q)] (ρ : Measure (H ⧸ Q)) : Prop :=
  ρ ≠ 0 ∧ ∀ (g : H) (E : Set (H ⧸ Q)), MeasurableSet E → ρ ((fun z => g • z) ⁻¹' E) = ρ E
end gen

section gl
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
def jSet (h : SphericalHeckeElement K N) (y : ∀ w : h.S, GL (Fin N) (w.1.adicCompletion K)) : AutomorphicRepresentationsGL.GA K (Fin N) :=
  Classical.epsilon fun g : AutomorphicRepresentationsGL.GA K (Fin N) => g.1 = 1 ∧ (∀ w : RamanujanSelberg.Pl K, w ∉ h.S → SimpleTraceFormula.cp w g.2 = 1) ∧
    ∀ w : RamanujanSelberg.Pl K, ∀ hw : w ∈ h.S, (SimpleTraceFormula.cp w g.2).val = (y ⟨w, hw⟩).val
def heckeActionGL (h : SphericalHeckeElement K N) (φ : AutomorphicRepresentationsGL.GA K (Fin N) → ℂ) (g : AutomorphicRepresentationsGL.GA K (Fin N)) : ℂ :=
  ∑ᶠ y : (∀ w : h.S, GL (Fin N) (w.1.adicCompletion K)) ⧸ h.MaximalCompactAtPlaces, h.f y.out * φ (g * jSet h y.out)
variable (K N) in
def ArchimedeanGL : Subgroup (AutomorphicRepresentationsGL.GA K (Fin N)) := (MonoidHom.inl (SimpleTraceFormula.ArchimedeanGL₄ K N) (SimpleTraceFormula.GF K N)).range
def IsArchTestFunctionGL (a : ArchimedeanGL K N → ℂ) : Prop := SimpleTraceFormula.SmI fun y : SimpleTraceFormula.ArchimedeanGL₄ K N => a ⟨(y, 1), ⟨y, rfl⟩⟩
end gl

section u
variable {Kp : Type} [Field Kp] [NumberField Kp] {n : ℕ} (D : Datum Kp (Fin n))
def splitPlacesElementUnitary (h : SphericalHeckeElement Kp n) (y : ∀ v : h.S, GL (Fin n) (v.1.adicCompletion Kp)) : (ud D).H :=
  Classical.epsilon fun g : UnitaryAdelicPoints₂ D => locInf D g = 1 ∧ (∀ v, v ∉ h.S → loc D v g = 1) ∧
    ∀ v : RamanujanSelberg.Pl Kp, ∀ hv : v ∈ h.S, prS D v (loc D v g) = (y ⟨v, hv⟩).val
def heckeActionUnitary (h : SphericalHeckeElement Kp n) (φ : (ud D).H → ℂ) (g : (ud D).H) : ℂ :=
  ∑ᶠ y : (∀ v : h.S, GL (Fin n) (v.1.adicCompletion Kp)) ⧸ h.MaximalCompactAtPlaces, h.f y.out * φ (g * splitPlacesElementUnitary D h y.out)
def ArchimedeanSubgroup₂ : Subgroup (ud D).H := Subgroup.closure {g : UnitaryAdelicPoints₂ D | ∀ v, loc D v g = 1}
def IsArchTestFunctionUnitary (a : ArchimedeanSubgroup₂ D → ℂ) : Prop := HasCompactSupport a ∧
  ∃ Φ : (InfinitePlace Kp → Fin n → Fin n → ℂ × ℂ) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ ∧ ∀ y : ArchimedeanSubgroup₂ D,
    a y = Φ fun w i j => (InfinitePlace.Completion.extensionEmbedding w (entInf D y.1 w i j).1,
      InfinitePlace.Completion.extensionEmbedding w (entInf D y.1 w i j).2)
variable {K : Type} [Field K] [NumberField K] [Algebra Kp K] (E : Ext D K)
def wOf (v : RamanujanSelberg.Pl Kp) : RamanujanSelberg.Pl K := Classical.epsilon (IsPlaceOfRoot D E v (sOf D v))
def pointOverRealSubfield (x : Pt K) : Pt Kp := fun v => x (wOf D E v)
def evU (h : SphericalHeckeElement Kp n) (x : Pt K) : ℂ := h.ev (pointOverRealSubfield D E x)
end u
end ArtinGalois.SmallHeckeOperators
