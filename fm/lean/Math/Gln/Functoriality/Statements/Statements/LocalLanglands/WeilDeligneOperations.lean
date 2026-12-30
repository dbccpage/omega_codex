import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
open LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace WeilDeligneDictionary
def OneClass {x : LF} {n : ℕ} (Q : WD x n → Prop) : Prop := ∃ U : WD x n, ∀ U', Q U' ↔ U.Iso U'
def Operations : Prop := ∀ x : LF,
  (∀ (ι : Type) [Fintype ι] (d : ι → ℕ) (V : ∀ i, WD x (d i)) (s : ι → ℂ), OneClass fun U : WD x (∑ i, d i) => WD.IsSum V s U) ∧
  (∀ n m (V : WD x n) (V' : WD x m), OneClass fun U : WD x (n * m) => V.IsTensorProductWD V' U) ∧
  (∀ k (V : WD x 2), OneClass fun U : WD x (k + 1) => V.IsSym k U) ∧
  (∀ n (V : WD x n), OneClass V.IsDual) ∧
  (∀ m k (V : WD x m), V.Irr → OneClass fun U : WD x ((k + 1) * m) => V.IsSpecialTwist k U) ∧
  (∀ y (e : Ext x y) n (V : WD x n), OneClass (WD.IsRes e V)) ∧
  ∀ (ι : Type) [Fintype ι] (y : ι → LF) (e : ∀ i, Ext x (y i)) m (V : ∀ i, WD (y i) m),
    OneClass fun U : WD x (∑ i, (e i).deg * m) => WD.IsInd e V U
end WeilDeligneDictionary
