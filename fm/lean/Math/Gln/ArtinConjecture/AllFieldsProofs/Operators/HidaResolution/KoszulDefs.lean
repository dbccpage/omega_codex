import Gln.ArtinConjecture.AllFields.EveryField.Operators.BlockPoles.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockConjugationInduction
open CategoryTheory ArtinAllFields.EF.Sh

variable {R G : Type} [CommRing R] [Group G]

def piRep (ι' : Type) (M : Rep.{0} R G) : Representation R G (ι' → M) where
  toFun g := LinearMap.piMap fun _ => M.ρ g
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

variable (M : Rep.{0} R G) {ι : Type} [Fintype ι] [LinearOrder ι]

abbrev koszulChains (ι : Type) (i : ℕ) : Rep.{0} R G := Rep.of (piRep {S : Finset ι // S.card = i} M)

def sgn (R : Type) [CommRing R] (k : ι) (S : Finset ι) : R := (-1) ^ (S.filter (· < k)).card

def koszulDifferential (e : ι → (M ⟶ M)) (i : ℕ) : koszulChains M ι (i + 1) ⟶ koszulChains M ι i :=
  lin _ _ fun x S => ∑ T : {T : Finset ι // T.card = i + 1}, if S.1 ⊆ T.1 then ∑ k ∈ T.1 \ S.1, sgn R k S.1 • (e k).hom (x T) else 0

def koszulAugmentation₂ (ι : Type) {V : Rep.{0} R G} (a : M ⟶ V) : koszulChains M ι 0 ⟶ V :=
  lin _ _ fun x => a.hom (x ⟨∅, Finset.card_empty⟩)

def endomorphismMonomial {M : Rep.{0} R G} {ι : Type} [Fintype ι] (u : ι → (M ⟶ M)) (m : ℕ) : Module.End R M :=
  ((Finset.univ : Finset ι).toList.map fun k => ((u k).hom : M →ₗ[R] M) ^ m).prod

def KosExact {ι : Type} [Fintype ι] [LinearOrder ι] (M : Rep.{0} R G) (e : ι → (M ⟶ M)) {V : Rep.{0} R G} (a : M ⟶ V) : Prop :=
  (∀ i (x : koszulChains M ι (i + 1)), (koszulDifferential M e i).hom x = 0 → ∃ y, (koszulDifferential M e (i + 1)).hom y = x) ∧
  (∀ x : koszulChains M ι 0, (koszulAugmentation₂ M ι a).hom x = 0 → ∃ y, (koszulDifferential M e 0).hom y = x) ∧ Function.Surjective (koszulAugmentation₂ M ι a).hom

def KosContr {ι : Type} [Fintype ι] [LinearOrder ι] (M : Rep.{0} R G) (e : ι → (M ⟶ M)) {V : Rep.{0} R G} (a : M ⟶ V) : Prop :=
  ∃ (s : ∀ i, koszulChains M ι i →ₗ[R] koszulChains M ι (i + 1)) (s₀ : V →ₗ[R] koszulChains M ι 0), (∀ v, (koszulAugmentation₂ M ι a).hom (s₀ v) = v) ∧
    (∀ x, s₀ ((koszulAugmentation₂ M ι a).hom x) + (koszulDifferential M e 0).hom (s 0 x) = x) ∧ ∀ i x, s i ((koszulDifferential M e i).hom x) + (koszulDifferential M e (i + 1)).hom (s (i + 1) x) = x

end ArtinAllFieldsProofs.BlockConjugationInduction
