import Gln.AnabelianGeometry.Foundations.Statements.Tripod.Hypotheses

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusConnectionModule

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots AffineCurveCorrespondences

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p] (E : Polynomial ℤ) (a : ℕ) {A : FrobeniusPsiRing} (ι : A.Γ →+* RamifiedWittVector p E (HE.Cl K))
structure FrobeniusConnection (A : FrobeniusPsiRing) where
  j : ℕ
  Φ : A.M
  N : A.M
def FrobeniusConnection.IsHorizontal₂ (d : A.Γ →+ A.Γ) (o : FrobeniusConnection A) : Prop := A.π ^ o.j • o.Φ.map d + o.N * o.Φ = ((A.Q : A.Γ) * A.y ^ (A.Q - 1)) • (o.Φ * o.N.map A.φ)
def FrobeniusConnection.IsDefinedOverLocalization (o : FrobeniusConnection A) (R : Set A.Γ) : Prop := ∃ (Ψ : A.M) (k : ℕ), o.Φ * Ψ = A.π ^ k • (1 : A.M) ∧ ∀ u v, o.Φ u v ∈ R ∧ o.N u v ∈ R ∧ Ψ u v ∈ R
def FrobeniusConnection.IsChangeOfBasis (d : A.Γ →+ A.Γ) (o o' : FrobeniusConnection A) (P : A.M) : Prop := P.det ≠ 0 ∧ A.π ^ o'.j • (o.Φ * P.map A.φ) = A.π ^ o.j • (P * o'.Φ) ∧
  A.π ^ o'.j • (A.π ^ o.j • P.map d + o.N * P) = A.π ^ o.j • (P * o'.N)
def WittCochainLevelCondition {H : Subgroup (HE.GK K)} (j : ℕ) (F₁ : IntermediateField K (HE.Cl K)) (Φ : A.M) (w : ValuationSubring (HE.Cl K)) (τ δ : H → RamifiedWittVector p E (kF (K := K) p)) : Prop :=
  ∃ Φw : Matrix (Fin 2) (Fin 2) (RamifiedWittVector p E w), Φw.map (wm p E w.subtype) = Φ.map ι ∧ ∀ rs : w →+* kF (K := K) p, (∀ x : w, w.valuation ((x : HE.Cl K) - (rs x : HE.Cl K)) < 1) →
    ∀ (g : H) (n : ℕ), g.1 ∈ F₁.fixingSubgroup → HE.Fr p g.1 w (a * n) →
      (((List.range n).map fun i => Φw.map ((fr p E _ (a * i)).comp (wm p E rs))).prod).trace = pw p E _ ^ (j * n) * τ g ∧
      (((List.range n).map fun i => Φw.map ((fr p E _ (a * i)).comp (wm p E rs))).prod).det = pw p E _ ^ (2 * j * n) * δ g
def OverconvergentSpan (y : HE.Cl K) (Y : Finset (kF (K := K) p)) {r : ℕ} (m : Fin r → A.Γ) : Set A.Γ := {x | ∃ (C : ℕ) (β : Fin r → A.Γ), (∀ t, IsOverconvergentRational p E a ι y Y C (β t)) ∧ x = ∑ t, β t * m t}
def Iso {H : Subgroup (HE.GK K)} (F₁ : IntermediateField K (HE.Cl K)) (S₁ : Set (ValuationSubring F₁)) (y : HE.Cl K) (Y : Finset (kF (K := K) p)) {r : ℕ} (m : Fin r → A.Γ)
    (d : A.Γ →+ A.Γ) (τ δ : H → RamifiedWittVector p E (kF (K := K) p)) (o : FrobeniusConnection A) : Prop := o.IsHorizontal₂ d ∧ o.IsDefinedOverLocalization (OverconvergentSpan p E a ι y Y m) ∧ (∀ w, Off p y Y w → WittCochainLevelCondition p E a ι o.j F₁ o.Φ w τ δ) ∧
  ∀ w, Gd F₁ S₁ w → ∃ o' P, o.IsChangeOfBasis d o' P ∧ o'.IsDefinedOverLocalization (DigitsInValuationSubring p E ι w) ∧ WittCochainLevelCondition p E a ι o'.j F₁ o'.Φ w τ δ
def Out3 (F : IntermediateField K (HE.Cl K)) (S : Set (ValuationSubring F)) {s : ℕ} (tr dt : Fin s → F.fixingSubgroup → EllAdicAlgClosure l)
    (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (Fd : Subfield (EllAdicAlgClosure l)) (em : EllAdicAlgClosure l → RamifiedWittVector p E (kF (K := K) p)) : Prop :=
  Eis p E ∧ FiniteDimensional ℚ Fd ∧ 1 ≤ a ∧ IsEmbeddingOverResidueMap p l E a 𝒪 r₀ Fd em ∧
  (∀ i w (g : F.fixingSubgroup) (n : ℕ), Gd F S w → HE.Fr p g.1 w n → tr i g ∈ 𝒪 ∧ tr i g ∈ Fd ∧ dt i g ∈ Fd) ∧
  ∀ (F₁ : IntermediateField K (HE.Cl K)) (S₁ : Set (ValuationSubring F₁)) (y : HE.Cl K), FiniteDimensional K F₁ → F ≤ F₁ → S₁.Finite →
    IsPBasis₂ p F₁.toSubfield y → (∀ w, Gd F₁ S₁ w → Gd F S w ∧ IsIntegralPBasis p F₁.toSubfield y w) → ∃ a₀ : ℕ, 1 ≤ a₀ ∧ a ∣ a₀ ∧ (∀ c ∈ HE.kSet (K := K) p, c ∈ F₁ → c ^ p ^ a₀ = c) ∧
    ∀ (A : FrobeniusPsiRing) (ι : A.Γ →+* RamifiedWittVector p E (HE.Cl K)) (d : A.Γ →+ A.Γ), IsWittFrame p E (SubfieldWithFiniteConstants p (F₁ : Set (HE.Cl K)) a₀) y a₀ A ι → IsFrobeniusCompatibleDerivation A d →
      ∃ (Y : Finset (kF (K := K) p)) (C r : ℕ) (m : Fin r → A.Γ), IsFiniteEtaleModel p E a₀ ι y Y C m ∧ (∀ w, Off p y Y w → Gd F₁ S₁ w) ∧
        ∀ i, ∃ o : FrobeniusConnection A, Iso p E a₀ ι F₁ S₁ y Y m d (fun g => em (tr i g)) (fun g => em (dt i g)) o
def FrobeniusConnectionInput : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], p ≠ l → ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [CharP K p] [Algebra ka K],
  IsFunField ka K → ∀ (F : IntermediateField K (HE.Cl K)) (S : Set (ValuationSubring F)), FiniteDimensional K F → S.Finite →
  ∀ (L : Type) [Field L] [Algebra ℚ_[l] L] [FiniteDimensional ℚ_[l] L] [TopologicalSpace L] [IsModuleTopology ℚ_[l] L] (j : L →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (s : ℕ) (W : Fin s → (F.fixingSubgroup →* Matrix.GeneralLinearGroup (Fin 2) L)), (∀ i, Sys p l j F S (W i)) →
  ∀ (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p), IsLocalHom r₀ → ∀ T : Finset (EllAdicAlgClosure l), (∀ x ∈ T, IsAlgebraic ℚ x) →
  ∃ (E : Polynomial ℤ) (a : ℕ) (Fd : Subfield (EllAdicAlgClosure l)) (em : EllAdicAlgClosure l → RamifiedWittVector p E (kF (K := K) p)), (∀ x ∈ T, x ∈ Fd) ∧
    Out3 p l E a F S (fun i g => j (W i g).val.trace) (fun i g => j (W i g).val.det) 𝒪 r₀ Fd em
def AB3Of : Prop := FrobeniusConnectionInput → AB2M


end FrobeniusConnectionModule
end G
end PadicSections
