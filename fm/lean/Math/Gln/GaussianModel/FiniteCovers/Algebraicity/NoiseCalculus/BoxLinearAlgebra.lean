import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.FreeAbelianGroups

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier

structure Model (I : Index) extends Elements I where
  Noise : Carrier I → Type 1
  [setLike : ∀ A, SetLike (Noise A) (E A)]
  [subgroup : ∀ A, AddSubgroupClass (Noise A) (E A)]
  [plots : ∀ A, Plots I (Noise A)]
  sup {A} : Noise A → Noise A → Noise A
  map {A B : Carrier I} : A.Hom B → Noise A → Noise B
  pull {A B : Carrier I} : A.Hom B → Noise A → Noise B → Noise A
  iSup {A} (n : I.N) : (I.N → Noise A) → Noise A
  mem_sup {A} {Y Z : Noise A} {x} : x ∈ sup Y Z ↔ ∃ y ∈ Y, ∃ z ∈ Z, y + z = x
  mem_map {A B : Carrier I} {f : A.Hom B} {Y} {x} : x ∈ map f Y ↔ ∃ y ∈ Y, hom f y = x
  mem_pull {A B : Carrier I} {f : A.Hom B} {Y Z} {x} : x ∈ pull f Y Z ↔ x ∈ Y ∧ hom f x ∈ Z
  iSup_le {A n} {Y : I.N → Noise A} {Z : Noise A} : Internal Y → ((∀ x ∈ iSup n Y, x ∈ Z) ↔ ∀ j < n, ∀ x ∈ Y j, x ∈ Z)
  mem_pi {A : Carrier I} {n} {Y : I.N → Noise A} {x} : Internal Y → (∀ j < n, hom (.eval A n j) x ∈ Y j) →
    x ∈ iSup n fun j => map (.single A n j) (Y j)
  internal_sup {A} : Internal fun x : Noise A × Noise A => sup x.1 x.2
  internal_map {A B : Carrier I} : Internal fun x : A.Hom B × Noise A => map x.1 x.2
  internal_pull {A B : Carrier I} : Internal fun x : A.Hom B × Noise A × Noise B => pull x.1 x.2.1 x.2.2
  internal_iSup {A J} (n) {Y : I.Seq J → I.N → Noise A} : (Internal fun x : I.Seq J × I.N => Y x.1 x.2) →
    IsPlot fun j => iSup n (Y j)
  β : I.K → Noise (int I)
  box {A : Carrier I} (w : A.Widths) (t : I.K) : Noise A
  mem_box {A : Carrier I} {w : A.Widths} {t x} : x ∈ box w t ↔ ∀ j, hom (.proj A j) x ∈ β (w.val j + t)
  internal_box {A : Carrier I} (w : A.Widths) : Internal (box w)
  le_box {A : Carrier I} (Y : Noise A) : ∃ t, ∀ x ∈ Y, x ∈ box (0 : A.Widths) t
  β_zero {x} : x ∈ β 0 → x = 0
  hom_mem {N : I.Z} {w w' x} : x ∈ β w → w + N.size ≤ w' → hom (N • .id _) x ∈ β w'
  hom_divide {N : I.Z} {w x} : N ≠ 0 → x ∈ β (w + N.size) → ∃ y ∈ β w, ∃ z ∈ β N.size, x = hom (N • .id _) y + z
  hom_cancel {N : I.Z} {w x} : N ≠ 0 → hom (N • .id _) x ∈ β (w + N.size) → x ∈ β w

attribute [instance] Model.setLike Model.subgroup Model.plots

namespace Model
variable {I : Index} {M : Model I} {A B : Carrier I}

namespace Noise

instance : PartialOrder (M.Noise A) := .ofSetLike (M.Noise A) (M.E A)

def map (Y : M.Noise A) (f : A.Hom B) : M.Noise B := M.map f Y

def pull (Y : M.Noise A) (f : A.Hom B) (Z : M.Noise B) : M.Noise A := M.pull f Y Z

instance : Lattice (M.Noise A) where
  sup := M.sup
  inf := M.pull (.id A)
  le_sup_left _ Z x h := M.mem_sup.2 ⟨x, h, 0, zero_mem Z, add_zero x⟩
  le_sup_right Y _ x h := M.mem_sup.2 ⟨0, zero_mem Y, x, h, zero_add x⟩
  sup_le _ _ _ h k _ m := let ⟨_, a, _, b, e⟩ := M.mem_sup.1 m; e ▸ add_mem (h a) (k b)
  inf_le_left _ _ _ m := (M.mem_pull.1 m).1
  inf_le_right _ _ x m := M.hom_id x ▸ (M.mem_pull.1 m).2
  le_inf _ _ _ h k x m := M.mem_pull.2 ⟨h m, (M.hom_id x).symm ▸ k m⟩

instance : OrderBot (M.Noise A) where
  bot := (M.β 0).map 0
  bot_le Y x m := by
    obtain ⟨y, h, rfl⟩ := M.mem_map.1 m
    rw [M.β_zero h, map_zero]
    exact zero_mem Y

instance : SMul I.Z (M.Noise A) := ⟨fun N Y => Y.map (N • .id A)⟩

def pi (n : I.N) (Y : I.N → M.Noise A) : M.Noise (A.pow n) := M.iSup n fun j => (Y j).map (.single A n j)

end Noise

structure Rank (M : Model I) where
  dim {A : Carrier I} : M.Noise A → I.K
  mono {A : Carrier I} {Y Z : M.Noise A} : Y ≤ Z → dim Y ≤ dim Z
  dim_map {A B : Carrier I} (Y : M.Noise A) (f : A.Hom B) : dim (Y.map f) + dim (Y.pull f ⊥) = dim Y
  dim_β {w} : 0 ≤ w → dim (M.β w) = w
  internal {A : Carrier I} : Internal (dim (A := A))

def Rank.gap (r : M.Rank) (Y Z : M.Noise A) : I.K := r.dim (Y ⊔ Z) - r.dim Z

end Model
end FiniteCoverTheory.DivisibilityMarkings
