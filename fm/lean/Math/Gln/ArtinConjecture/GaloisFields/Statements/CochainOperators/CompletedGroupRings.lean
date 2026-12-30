import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.CompletedGroupRing
import Gln.ArtinConjecture.SolubleLayers.Algebra.Analysis.Ultrapower
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
section maps
variable {O O' : Type} [CommRing O] [CommRing O']
  {G G' : Type} [CommGroup G] [TopologicalSpace G] [CommGroup G'] [TopologicalSpace G']
def iwasawaAlgebraMap (f : O →+* O') (φ : G →* G') (hφ : Continuous φ) : ArtinSoluble.Iwasawa O G →+* ArtinSoluble.Iwasawa O' G' :=
  (ArtinSoluble.Iwasawa.push O' ⟨φ, hφ⟩).toRingHom.comp (ArtinSoluble.Iwasawa.mapCoeff G f)
def IsIwasawaUltralimit (p : ℕ) (x : ℕ → ArtinSoluble.Iwasawa O G) (y : ArtinSoluble.Iwasawa O G) : Prop :=
  ∀ (U : OpenSubgroup G) (k : ℕ), ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
    ArtinSoluble.Iwasawa.proj U (x n - y) ∈ Ideal.span {((p : ArtinSoluble.Iwasawa.Level O U)) ^ k}
end maps

section rings
variable (p : ℕ) [Fact p.Prime]
abbrev PadicComplexUltrapower : Type := ArtinSoluble.Ultra ℂ_[p]
def cstQ : PadicAlgCl p →+* PadicComplexUltrapower p := (algebraMap ℂ_[p] (PadicComplexUltrapower p)).comp (algebraMap (PadicAlgCl p) ℂ_[p])
variable {p}
def Obr (O : Subring (PadicAlgCl p)) : Subring ℂ_[p] :=
  (Subring.closure ((algebraMap (PadicAlgCl p) ℂ_[p] '' O) ∪
    {z | ∃ m : ℕ, Nat.Coprime m p ∧ z ^ m = 1})).topologicalClosure
def WW (O : Subring (PadicAlgCl p)) : Subring (PadicComplexUltrapower p) where
  carrier := {z | ∃ a : ℕ → ℂ_[p], (∀ m, a m ∈ Obr O) ∧ ArtinSoluble.Ultra.HasLim a z}
  mul_mem' := fun ⟨_, h, k⟩ ⟨_, h', k'⟩ => ⟨_, fun m => mul_mem (h m) (h' m), k.mul k'⟩
  add_mem' := fun ⟨_, h, k⟩ ⟨_, h', k'⟩ => ⟨_, fun m => add_mem (h m) (h' m), k.add k'⟩
  neg_mem' := fun ⟨_, h, k⟩ => ⟨_, fun m => neg_mem (h m), k.neg⟩
  one_mem' := ⟨_, fun _ => one_mem _, .one⟩
  zero_mem' := ⟨_, fun _ => zero_mem _, .zero⟩
end rings
end ArtinGalois.Fam
