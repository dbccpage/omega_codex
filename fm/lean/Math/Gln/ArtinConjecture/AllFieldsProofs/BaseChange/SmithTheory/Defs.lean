import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SmithTheoryCounting
open CategoryTheory Limits Opposite Simplicial

variable {κ : Type} [Field κ]

def ModFin (C : ChainComplex (ModuleCat.{0} κ) ℕ) : Prop :=
  (∀ i, Module.Finite κ (C.homology i)) ∧ ∃ d, ∀ i, d ≤ i → C.ExactAt i

def SmithPair (C D : ChainComplex (ModuleCat.{0} κ) ℕ) : Prop :=
  ∃ (S T : ChainComplex (ModuleCat.{0} κ) ℕ) (d : ℕ),
    (∀ i, d ≤ i → S.ExactAt i) ∧ (∀ i, d ≤ i → T.ExactAt i) ∧
    (∃ (f : T ⊞ D ⟶ C) (g : C ⟶ S) (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact) ∧
    (∃ (f : S ⊞ D ⟶ C) (g : C ⟶ T) (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact)

abbrev K (κ : Type) [Field κ] : SimplicialObject (ModuleCat.{0} κ) ⥤ ChainComplex (ModuleCat.{0} κ) ℕ :=
  AlgebraicTopology.alternatingFaceMapComplex _

def sig {M : SimplicialObject (ModuleCat.{0} κ)} (g : M ⟶ M) : M ⟶ M := 𝟙 M - g

def tau (p : ℕ) {M : SimplicialObject (ModuleCat.{0} κ)} (g : M ⟶ M) : M ⟶ M :=
  ∑ i ∈ Finset.range p, (End.of g ^ i : End M)

structure Decomp (p : ℕ) (M : SimplicialObject (ModuleCat.{0} κ)) (g : M ⟶ M)
    (D : ChainComplex (ModuleCat.{0} κ) ℕ) (ι : D ⟶ (K κ).obj M) : Prop where
  pow : End.of g ^ p = (1 : End M)
  mono : ∀ n, Function.Injective (ι.f n).hom
  fixed : ι ≫ (K κ).map g = ι
  ker_sig : ∀ n (x : ((K κ).obj M).X n), (((K κ).map (sig g)).f n).hom x = 0 →
    ∃ (y : ((K κ).obj M).X n) (z : D.X n), x = (((K κ).map (tau p g)).f n).hom y + (ι.f n).hom z
  ker_tau : ∀ n (x : ((K κ).obj M).X n), (((K κ).map (tau p g)).f n).hom x = 0 →
    ∃ (y : ((K κ).obj M).X n) (z : D.X n), x = (((K κ).map (sig g)).f n).hom y + (ι.f n).hom z
  sig_inf : ∀ n (y : ((K κ).obj M).X n) (z : D.X n),
    (((K κ).map (sig g)).f n).hom y = (ι.f n).hom z → (ι.f n).hom z = 0
  tau_inf : ∀ n (y : ((K κ).obj M).X n) (z : D.X n),
    (((K κ).map (tau p g)).f n).hom y = (ι.f n).hom z → (ι.f n).hom z = 0

def DegAbove (M : SimplicialObject (ModuleCat.{0} κ)) : Prop :=
  ∃ d, ∀ n, d ≤ n → ∀ x : M _⦋n + 1⦌, x ∈ ⨆ i : Fin (n + 1), LinearMap.range (M.σ i).hom

abbrev chainsP (κ : Type) [Field κ] : ArtinAllFields.Tr.Space κˣ ⥤ ChainComplex (ModuleCat.{0} κ) ℕ :=
  ArtinAllFields.Tr.chains (Units.coeHom κ)

end ArtinAllFieldsProofs.SmithTheoryCounting
