import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.Lemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.LabelledModel
import Gln.GaussianModel.Foundations.CompactLieGroups.SimpleFactors

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open ModelCorollaries.Statement (HasMean Equidistributed Rep Corresponds)
open Subgroup (connectedComponentOfOne)
open GaussianFoundations.Motives (Qbar GalQ)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.SatoTateComponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.Link.ST (UnitaryGroupProduct₂ Irr)

section
variable (K : Type) [Field K] [NumberField K] (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
def coeffs : Subalgebra ℂ (Γ → ℂ) := Algebra.adjoin ℂ {f | ∃ (d : ℕ) (ρ : Rep Γ d) (a b : Fin d), f = fun x => (ρ x).1 a b}
variable {Γ} in
def LieIrr {d : ℕ} (ρ : Rep Γ d) : Prop := ModelCorollaries.Statement.IsIrreducible fun y : connectedComponentOfOne Γ => (ρ y).1
def St_zero : Prop := ∀ (g : Pl K → Γ), Equidistributed g → ∀ F ∈ coeffs Γ, IsClassFun F →
  Density (fun v => F (g v) = 0) (Nat.card {c : Γ ⧸ connectedComponentOfOne Γ // ∀ x : Γ, ↑x = c → F x = 0} / Nat.card (Γ ⧸ connectedComponentOfOne Γ))
def BurnsideZeros : Prop := ∀ d (ρ : Rep Γ d), Irr ρ → (LieIrr ρ ↔ ∀ x : Γ, ∃ y ∈ connectedComponent x, (ρ y).1.trace ≠ 0)
end

def ForLie (P : ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ], Prop) : Prop :=
  ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TopologicalSpace.MetrizableSpace Γ] [GaussianFoundations.Lie.IsLie Γ], P Γ
def LacunaryIffNotLieIrreducible (K : Type) [Field K] [NumberField K] : Prop := ForLie fun Γ _ _ _ => ∀ (g : Pl K → Γ) d (ρ : Rep Γ d) (a : Sys K), Equidistributed g → Irr ρ →
  (∀ᶠ v in cofinite, (ρ (g v)).1.charpoly.roots = a v) → (LieIrr ρ ↔ ¬Lacunary a)

def St_ann : Prop := ∀ (X : Type) [Fintype X] (H : Subgroup (X → Circle)), IsClosed (H : Set (X → Circle)) → cutOut {k | ∀ c ∈ H, ∏ b, c b ^ k b = 1} = H

section
variable {K : Type} [Field K] [NumberField K] {L : GaussianFoundations.Lin} [GaussianFoundations.World L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} (Λ : LanglandsGroupTheory.Labels N K)
def Usual {M : Type} [Field M] [NumberField M] [Algebra K M] (γ : Λ.group →ₜ* Gal(M/K)) : Prop := ∀ᶠ v in cofinite, ∀ w, Λ.IsFrob v w → ModelCorollaries.Statement.IsArtin v (γ w)
def St_field : Prop := ∀ (B : Type) [Group B] [Finite B] [TopologicalSpace B] [DiscreteTopology B] (ψ : Λ.group →ₜ* B),
  ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (_ : IsGalois K M), ∀ γ : Λ.group →ₜ* Gal(M/K), Usual Λ γ → Function.Surjective γ ∧ ∀ w, γ w = 1 ↔ ψ w = 1
def St_data : Prop := ∀ (γ : ∀ (M : Type) [Field M] [NumberField M] [Algebra K M] [IsGalois K M], {γ : Λ.group →ₜ* Gal(M/K) // Usual Λ γ})
  (J : Type) [Fintype J] (n : J → ℕ) (α : J → Sys K) (σ : ∀ i, Rep Λ.group (n i)), (∀ i, ST.NoFlow Λ (σ i) ∧ Corresponds Λ (σ i) (α i)) →
    ∃ (D : Data n α) (φ : Λ.group →ₜ* D.G), D.Laws ∧ Function.Surjective φ ∧ (∀ w i, (φ w).1 i = σ i w) ∧ ∀ w, D.κ (φ w) = (γ D.M).1 w
def St_hodge (ι : QuaternionForms.WeilReal →ₜ* Z) : Prop := InfinitePlacesLabelled Λ ι → ∃ h : (K →+* ℂ) → Multiplicative ℂ →ₜ* Λ.group,
  (∀ d (ρ : Rep Λ.group d) a l, Corresponds Λ ρ a → ExactTransfers.HasIsobaricInfinitesimalCharacter₂ a l → ∀ τ ζ, (ρ (h τ (.ofAdd ζ))).1.charpoly.roots = (l τ).map (LanglandsGroupStatements.ex · ζ)) ∧
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [GaussianFoundations.Lie.IsLie G] (φ : Λ.group →ₜ* G), Function.Surjective φ →
    (Subgroup.normalClosure (⋃ τ, Set.range (φ ∘ h τ))).topologicalClosure = connectedComponentOfOne G

def Place (gal : Λ.group →ₜ* GalQ) (ε : K →+* Qbar) (v : Pl K) : Prop := ∃ (I : Set Λ.group) (w : Λ.group),
    (∀ d (ρ : Rep Λ.group d) a Y b, Corresponds Λ ρ a → Has Y a → Y.HasIsobaricSatakeParameters v b → (∀ x ∈ I, ρ x = 1) ∧ (ρ w).1.charpoly.roots = b) ∧
    ∀ (M : Type) [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (j : M →+* Qbar), j.comp (algebraMap K M) = ε → (∀ x ∈ I, ∀ m, gal x (j m) = j m) →
      ∀ (Q : Pl M) (σ : Gal(M/K)), Q.under (𝓞 K) = v → IsFr Q 1 σ → σ = 1
structure Rich (gal : Λ.group →ₜ* GalQ) (ε : K →+* Qbar) : Prop where
  galois (M : Type) [Field M] [NumberField M] [Algebra K M] [IsGalois K M] : ∃ (j : M →+* Qbar) (γ : Λ.group →ₜ* Gal(M/K)),
    j.comp (algebraMap K M) = ε ∧ Usual Λ γ ∧ ∀ w m, j (γ w m) = gal w (j m)
  res (E : Type) [Field E] [NumberField E] [Algebra K E] : ∃ (Λ' : LanglandsGroupTheory.Labels N E) (c : Λ'.group →ₜ* Λ.group) (y : Z) (e : E →+* Qbar), (∀ w, (c w).1 = y⁻¹ * w * y) ∧
    e.comp (algebraMap K E) = ε ∧ (∀ s : GalQ, (∃ w, gal (c w) = s) ↔ ∀ x, s (e x) = e x) ∧ ∀ d (ρ : Rep Λ.group d) a, Corresponds Λ ρ a → Corresponds Λ' (ρ.comp c) (SatakeSystemBackground.res E a)
  place (v : Pl K) : Place Λ gal ε v

def Res {E : Type} [Field E] [NumberField E] [Algebra K E] (Λ' : LanglandsGroupTheory.Labels N E) (c : Λ'.group →ₜ* Λ.group) : Prop :=
  ∀ d (ρ : Rep Λ.group d) a, Corresponds Λ ρ a → Corresponds Λ' (ρ.comp c) (SatakeSystemBackground.res E a)
variable {J : Type} [Fintype J] {n : J → ℕ} {α : J → Sys K} (σ : ∀ i, Rep Λ.group (n i)) (D : Data n α)
structure Scene (φ : Λ.group →ₜ* D.G) : Prop where
  cor : ∀ i, Corresponds Λ (σ i) (α i)
  onto : Function.Surjective φ
  val : ∀ w i, (φ w).1 i = σ i w
  ext (E : Type) [Field E] [NumberField E] [Algebra K E] : ∃ (Λ' : LanglandsGroupTheory.Labels N E) (c : Λ'.group →ₜ* Λ.group), Res Λ Λ' c ∧ connectedComponentOfOne D.G ≤ (φ.comp c).1.range
  top : ∃ (Λ' : LanglandsGroupTheory.Labels N D.M) (c : Λ'.group →ₜ* Λ.group), Res Λ Λ' c ∧ (φ.comp c).1.range = connectedComponentOfOne D.G
def Multiplication : Prop := (∀ (E : Type) [Field E] [NumberField E] [Algebra K E] χ, Data.Abelian n α E χ → D.IsCM) ∧
  (D.IsCM → ∃ (χ : _) (z : _ → (D.M →+* ℂ) → ℂ) (c : connectedComponentOfOne D.G →ₜ* ((Σ i, Fin (n i)) → Circle)), Data.Abelian n α D.M χ ∧
    (∀ b, ExactTransfers.HasIsobaricInfinitesimalCharacter₂ (fun w => {χ b w}) fun τ => {z b τ}) ∧ Function.Injective c ∧ (∀ y i, spec y.1.1 i = Finset.univ.val.map fun a => (c y ⟨i, a⟩ : ℂ)) ∧
    Set.range c = cutOut {k | ∀ τ, ∑ b, k b * z b τ = 0})
end

def ForLabels (P : ∀ {K : Type} [Field K] [NumberField K] {L : GaussianFoundations.Lin} [GaussianFoundations.World L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z},
    LanglandsGroupTheory.Labels N K → (QuaternionForms.WeilReal →ₜ* Z) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], FiniteCoverTheory.Statement.Always fun _ N ι => ∀ Λ : LanglandsGroupTheory.Labels N K, P Λ ι

def St_place : Prop := ∀ (K : Type) [Field K] [NumberField K] (M : Model) (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L) (N : GaussianFoundations.Integers.Cover Θ M.Z)
  (Λ : LanglandsGroupTheory.Labels N K) (c : Λ.group ≃ₜ* M.H K) (gal : Λ.group →ₜ* GalQ), (∀ w, (c w).1 = w.1) → (∀ v w, Λ.IsFrob v w ↔ M.Fr K v (c w)) → (∀ w, gal w = M.gal w.1) →
    ∀ v, Place Λ gal (M.ε K) v
def SatoTateAuxiliaryProperty : Prop := AdelicTransferComparison.Transfers → ∀ (K : Type) [Field K] [NumberField K], ∃ (L : GaussianFoundations.Lin) (_ : GaussianFoundations.World L) (_ : GaussianFoundations.Integers.Large L) (Θ : GaussianFoundations.Integers.Theta L) (Z : GaussianFoundations.Flow)
  (N : GaussianFoundations.Integers.Cover Θ Z) (Λ : LanglandsGroupTheory.Labels N K) (gal : _) (ε : _), LanglandsGroupTheory.Equipped L ∧ LanglandsGroupTheory.IsAbsolute N ∧ Rich Λ gal ε
def SettingExists : Prop := AdelicTransferComparison.Transfers → ∀ (K : Type) [Field K] [NumberField K], ∃ (L : GaussianFoundations.Lin) (_ : GaussianFoundations.World L) (_ : GaussianFoundations.Integers.Large L) (Θ : GaussianFoundations.Integers.Theta L) (Z : GaussianFoundations.Flow)
  (N : GaussianFoundations.Integers.Cover Θ Z) (Λ : LanglandsGroupTheory.Labels N K), LanglandsGroupTheory.Equipped L ∧ LanglandsGroupTheory.IsAbsolute N ∧ ∀ (J : Type) [Fintype J] (n : J → ℕ) (α : J → Sys K) (σ : ∀ i, Rep Λ.group (n i)),
    (∀ i, ST.NoFlow Λ (σ i) ∧ Corresponds Λ (σ i) (α i)) → ∃ (D : Data n α) (φ : Λ.group →ₜ* D.G), D.Laws ∧ Scene Λ σ D φ ∧ (Multiplication D → D.Exact)
def St_mult : Prop := AdelicTransferComparison.Transfers → ForLabels fun {K} _ _ _ _ _ _ _ Λ _ => ∀ (J : Type) [Fintype J] (n : J → ℕ) (α : J → Sys K) (σ : ∀ i, Rep Λ.group (n i)) (D : Data n α) φ,
  Scene Λ σ D φ → Multiplication D

end GeneralLinearForms.Link.SatoTateComponents
