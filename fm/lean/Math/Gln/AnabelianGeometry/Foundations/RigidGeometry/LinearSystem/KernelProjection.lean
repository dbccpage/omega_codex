import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TwoVariableSeries.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
def ProjectedKernel {Rg L : Type} [CommRing Rg] [Field L] (φ : Rg →+* L) {n n₁ : ℕ} (ι : Fin n₁ → Fin n) (E : Set (Fin n → Rg)) : Set (Fin n₁ → L) :=
  {y | ∃ a : Fin n → L, (∀ e ∈ E, ∑ i, φ (e i) * a i = 0) ∧ y = a ∘ ι}
def BoundedPoleSpaceFiniteBasis : Prop := ∀ (l f r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (m : ℕ),
  ∃ (p : ℕ) (g : Fin p → F'), LinearIndependent Ω g ∧ ∀ x, ExpansionIsSectionAtLevel X' m x ↔ x ∈ Submodule.span Ω (Set.range g)
def ProjectedKernelSpannedBySubring : Prop := ∀ (Ph : Type) [Field Ph] (Rg : Subring Ph) (n n₁ : ℕ) (ι : Fin n₁ → Fin n) (E : Set (Fin n → Rg)),
  ∃ (p : ℕ) (c : Fin p → Fin n₁ → Rg), LinearIndependent Ph (fun i q => (c i q : Ph)) ∧
    (Submodule.span Ph (Set.range fun i q => (c i q : Ph)) : Set (Fin n₁ → Ph)) = ProjectedKernel Rg.subtype ι E
def SpanByPointsOverSubfieldMeet : Prop := ∀ (Ph : Type) [Field Ph] (k₁ k₂ : Subfield Ph) (n : ℕ) (V : Submodule Ph (Fin n → Ph)),
  V ≤ Submodule.span Ph {y | y ∈ V ∧ ∀ q, y q ∈ k₁} → V ≤ Submodule.span Ph {y | y ∈ V ∧ ∀ q, y q ∈ k₂} →
    V ≤ Submodule.span Ph {y | y ∈ V ∧ ∀ q, y q ∈ k₁ ⊓ k₂}
def BasisSpecializesOffFiniteSet : Prop := ∀ (Ph L T : Type) [Field Ph] [Field L] (Rg : Subring Ph) (ev : T → Rg →+* L), (∀ x ≠ 0, {t | ev t x = 0}.Finite) →
  ∀ (n n₁ : ℕ) (ι : Fin n₁ → Fin n) (E : Set (Fin n → Rg)) (p : ℕ) (c : Fin p → Fin n₁ → Rg), LinearIndependent Ph (fun i q => (c i q : Ph)) →
    (Submodule.span Ph (Set.range fun i q => (c i q : Ph)) : Set (Fin n₁ → Ph)) = ProjectedKernel Rg.subtype ι E →
    ∃ Z : Set T, Z.Finite ∧ ∀ t ∉ Z, LinearIndependent L (fun i q => ev t (c i q)) ∧
      (Submodule.span L (Set.range fun i q => ev t (c i q)) : Set (Fin n₁ → L)) = ProjectedKernel (ev t) ι E
def DiscSystemsTransport : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) (τ : Au l → ConstantPreservingAut₃ Ω F) (X : ModelInDiscsAtInfinity M τ S.C) (W : DoubleSeries S S') (d d' n n' m : ℕ)
    (t₁ : Fin (d + 1) → W.K) (t₂ : Fin (d' + 1) → W.K) u₁ u₂ ν (Si : Fin (r + 1) → Ω → ℕ → F' → Prop), IsJoinedLineData W t₁ t₂ u₁ u₂ ν →
  (∀ j z q s, Si j z q s ↔ IsTwistedSectionAtLevel S'.C (fun i => PT_ev W (t₂ i) j (b.j z)) (PT_ev W u₂ j (b.j z)) q (X'.ex s)) → (∀ j z, ‖b.j z‖ < 1 → ∃ s ≠ 0, Si j z n s) →
  ∃ (p p' : ℕ) (c : Fin p → Fin p' → F) (g : Fin p' → F') (o : Fin (r + 1) → Fin (r' + 1) → ℤ), ∀ j, ∃ (Ph : Type) (_ : Field Ph) (Rg : Subring Ph)
    (ev : {z : Ω // ‖b.j z‖ < 1} → Rg →+* Ω) (w : ℕ) (nn n₁ pp : Fin w → ℕ) (ι : ∀ t, Fin (n₁ t) → Fin (nn t)) (E : ∀ t, Set (Fin (nn t) → Rg))
    (cc : ∀ t, Fin (pp t) → Fin (n₁ t) → Rg) (Z₀ : Set Ω), (∀ x ≠ 0, {z | ev z x = 0}.Finite) ∧ Z₀.Finite ∧
    (∀ t, LinearIndependent Ph (fun i q => (cc t i q : Ph)) ∧ (Submodule.span Ph (Set.range fun i q => (cc t i q : Ph)) : Set (Fin (n₁ t) → Ph)) = ProjectedKernel Rg.subtype (ι t) (E t)) ∧
    ∀ z : {z : Ω // ‖b.j z‖ < 1}, z.1 ∉ Z₀ → (∀ t, LinearIndependent Ω (fun i q => ev z (cc t i q)) ∧
        (Submodule.span Ω (Set.range fun i q => ev z (cc t i q)) : Set (Fin (n₁ t) → Ω)) = ProjectedKernel (ev z) (ι t) (E t)) →
      ∃ (s : F') (v : Fin p → Fin p' → Ω), s ≠ 0 ∧ Si j z.1 n s ∧ (∀ j', HasOrderAt₄ S'.C (X'.ex s * PT_ev W u₂ j (b.j z.1)) j' (o j j')) ∧ (∀ i q, Val (X.Q j z.1) (c i q) (v i q)) ∧
        (∀ i, ∑ q, v i q • g q ≠ 0) ∧ ∀ x, x ∈ Submodule.span Ω (Set.range fun i => ∑ q, v i q • g q) ↔ ExpansionIsSectionAtLevel X' m x ∧ ∀ s', Si j z.1 n' s' → ∃ q, ExpansionIsSectionAtLevel X' q (x * s' / s)
end PadicSections.G.LocalCurveModels.Q
