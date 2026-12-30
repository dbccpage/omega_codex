import Mathlib
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.SeriesQuotients

noncomputable section

namespace PadicSections
namespace G
namespace FixedPointSeriesCongruence
open HR Function Classical

structure AmbientData where
  I : Type
  Pl : I → Type
  St : I → Type
  pw : ∀ {i}, St i → ℕ → St i
  ac : ∀ {i}, St i → Equiv.Perm (Pl i)
  Ty : Type 1
  lev : Ty → ℕ
  sz : Ty → ℕ
  A : Ty → Type
  inn : ∀ τ, Set (A τ)
  Fm : Ty → I → Type
  sm : ∀ {τ i}, A τ → Fm τ i → Fm τ i
  pt : ∀ {τ i}, Fm τ i → Fin (sz τ) → Pl i
  mv : ∀ {τ i}, St i → Fm τ i → Fm τ i
def AmbientData.IsValidAmbient (Α : AmbientData) : Prop := ∀ i, (∀ ξ : Α.St i, {x | Α.ac ξ x = x}.Finite ∧ (∀ x, ∃ a, 1 ≤ a ∧ (Α.ac ξ ^ a) x = x) ∧
    ∀ a, 1 ≤ a → Α.ac (Α.pw ξ a) = Α.ac ξ ^ a ∧ ∀ τ (m : Α.Fm τ i), Α.mv (Α.pw ξ a) m = (Α.mv ξ)^[a] m) ∧
  (∀ τ (m : Α.Fm τ i), Function.Injective (Α.pt m) ∧ (∀ ξ a, Α.pt (Α.mv ξ m) a = Α.ac ξ (Α.pt m a)) ∧
    ∀ h, ∃ σ : Equiv.Perm (Fin (Α.sz τ)), (h ∈ Α.inn τ → σ = 1) ∧ ∀ i' (m' : Α.Fm τ i'), Α.pt (Α.sm h m') = Α.pt m' ∘ σ) ∧
  ∀ (D : Finset (Α.Pl i)) j, ∃ τ, ∃ m : Α.Fm τ i, j ≤ Α.lev τ ∧ Set.range (Α.pt m) = D
structure Sp (Α : AmbientData) where
  Y : Α.I → Type
  supp : ∀ {i}, Y i → Set (Α.Pl i)
  fr : ∀ {i}, Α.St i → Equiv.Perm (Y i)
  E : Α.Ty → Type
  cd : ∀ {τ i}, Α.Fm τ i → Y i → E τ
variable {Α : AmbientData} (S T : Sp Α)
def Sp.IsSupportedIn₂ {τ i} (m : Α.Fm τ i) (y : S.Y i) : Prop := S.supp y ⊆ Set.range (Α.pt m)
def Sp.HaveSameCode {τ i i'} (m : Α.Fm τ i) (y : S.Y i) (m' : Α.Fm τ i') (y' : S.Y i') : Prop := S.IsSupportedIn₂ m y ∧ S.IsSupportedIn₂ m' y' ∧ S.cd m y = S.cd m' y'
def Sp.IsValidSpace : Prop := ∃ k j : ℕ, (∀ i (y : S.Y i), (S.supp y).encard ≤ k ∧ ∀ ξ, S.supp (S.fr ξ y) = Α.ac ξ '' S.supp y) ∧
  (∀ i (D : Set (Α.Pl i)), D.Finite → {y : S.Y i | S.supp y ⊆ D}.Finite) ∧
  ∀ τ, j ≤ Α.lev τ → ∀ i (m : Α.Fm τ i) y, S.IsSupportedIn₂ m y → (∀ y', S.HaveSameCode m y m y' → y = y') ∧
    (∀ h ∈ Α.inn τ, S.cd (Α.sm h m) y = S.cd m y) ∧ (∀ ξ, S.cd (Α.mv ξ m) (S.fr ξ y) = S.cd m y) ∧
    ∀ i' (m' : Α.Fm τ i'), (∃ y', S.HaveSameCode m y m' y') ∧ ∀ y', S.HaveSameCode m y m' y' →
      (∀ a, Α.pt m a ∈ S.supp y ↔ Α.pt m' a ∈ S.supp y') ∧ ∀ h, S.cd (Α.sm h m) y = S.cd (Α.sm h m') y'
def IsCodeCocycleWeight {N : ℕ} (w : ∀ i, Α.St i → S.Y i → ZMod N) : Prop := ∃ (la : ∀ τ i, Α.Fm τ i → S.Y i → ZMod N) (j : ℕ),
  ∀ τ, j ≤ Α.lev τ → ∀ i (m : Α.Fm τ i) y, S.IsSupportedIn₂ m y → (∀ h ∈ Α.inn τ, la τ i (Α.sm h m) y = la τ i m y) ∧
    (∀ ξ, la τ i m y = la τ i (Α.mv ξ m) (S.fr ξ y) + w i ξ y) ∧ ∀ i' (m' : Α.Fm τ i') y', S.HaveSameCode m y m' y' →
      ∀ h, la τ i (Α.sm h m) y - la τ i m y = la τ i' (Α.sm h m') y' - la τ i' m' y'
def Hom (π : ∀ i, T.Y i → S.Y i) : Prop := (∀ i t, S.supp (π i t) ⊆ T.supp t ∧ ∀ ξ, π i (T.fr ξ t) = S.fr ξ (π i t)) ∧
  ∃ j, ∀ τ, j ≤ Α.lev τ → ∀ i i' (m : Α.Fm τ i) t (m' : Α.Fm τ i') t', T.HaveSameCode m t m' t' → S.cd m (π i t) = S.cd m' (π i' t')
def Inv (Z : ∀ i, Set (S.Y i)) : Prop :=
  ∃ j, ∀ τ, j ≤ Α.lev τ → ∀ i i' (m : Α.Fm τ i) y (m' : Α.Fm τ i') y', S.HaveSameCode m y m' y' → y ∈ Z i → y' ∈ Z i'
def IsFibreCountDifference (f : ∀ i, Α.St i → ℕ → S.Y i → ℤ) : Prop := ∃ (A B : Sp Α) (a : _) (b : _), A.IsValidSpace ∧ B.IsValidSpace ∧ Hom S A a ∧ Hom S B b ∧
  ∀ i ξ j y, 1 ≤ j → (S.fr ξ ^ j) y = y → f i ξ j y = fb (A.fr ξ) (a i) j y - fb (B.fr ξ) (b i) j y
open Classical in
def Ind (p : ℕ) (Z : ∀ i, Set (S.Y i)) : Prop :=
  ∃ f, IsFibreCountDifference S f ∧ ∀ i ξ y, S.fr ξ y = y → DworkCongruentTo p (fun j => f i ξ j y) (if y ∈ Z i then 1 else 0)
def Sp.pl (Α : AmbientData) (n : ℕ) : Sp Α := ⟨fun i => Fin n ⊕ Α.Pl i, Sum.elim (fun _ => ∅) fun x => {x}, fun ξ => Equiv.sumCongr 1 (Α.ac ξ),
  fun τ => Fin n ⊕ Set (Fin (Α.sz τ)), fun m => Sum.map id fun x => Α.pt m ⁻¹' {x}⟩
def Sp.prod : Sp Α := ⟨fun i => S.Y i × T.Y i, fun y => S.supp y.1 ∪ T.supp y.2, fun ξ => (S.fr ξ).prodCongr (T.fr ξ),
  fun τ => S.E τ × T.E τ, fun m y => (S.cd m y.1, T.cd m y.2)⟩
def Sp.pi (M : ℕ) : Sp Α := ⟨fun i => Fin M → S.Y i, fun y => ⋃ a, S.supp (y a), fun ξ => Equiv.piCongrRight fun _ => S.fr ξ,
  fun τ => Fin M → S.E τ, fun m y a => S.cd m (y a)⟩
def Sp.sym (d : ℕ) : Sp Α := ⟨fun i => Sym (S.Y i) d, fun y => ⋃ x ∈ y, S.supp x, fun ξ => Sym.equivCongr (S.fr ξ),
  fun τ => Sym (S.E τ) d, fun m y => y.map (S.cd m)⟩


end FixedPointSeriesCongruence
end G
end PadicSections
