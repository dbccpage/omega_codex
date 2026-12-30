import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Gln.ForMathlib.Lie.RootSystem.Defs

noncomputable section

namespace Science.SplitGroups

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)

variable {P} in
theorem aut_coweightMap_root (g : P.flip.Aut) (a : ι) : g.coweightMap (P.root (g • a)) = P.root a :=
  (RootPairing.Hom.coroot_coweightMap_apply _ _ _ g.toHom).trans
    (congrArg P.root (g.indexEquiv.symm_apply_apply a))

variable {P} in
theorem aut_pairing_smul (g : P.flip.Aut) (χ : X) (y : Y) :
    P.toLinearMap χ (g • y) = P.toLinearMap (g.coweightMap χ) y :=
  LinearMap.congr_fun (RootPairing.Hom.weight_coweight_transpose_apply _ _ χ g.toHom) y

abbrev neg (a : ι) : ι := P.reflectionPerm a a

abbrev refl (a : ι) : P.flip.weylGroup := RootPairing.weylGroup.ofIdx P.flip a

variable {P} (b : P.Base)

def IsDominant (l : Y) : Prop := ∀ a ∈ b.support, 0 ≤ P.toLinearMap (P.root a) l

export RootSystem (posRoots mem_posRoots)

section
variable [Fintype ι] {G : Type*} [Group G] [MulAction G ι]

open scoped Classical in
def inversions (w : G) : Finset ι := (posRoots b).filter fun a => ¬b.IsPos (w⁻¹ • a)

variable {b}

@[simp] theorem mem_inversions {w : G} {a : ι} : a ∈ inversions b w ↔ b.IsPos a ∧ ¬b.IsPos (w⁻¹ • a) := by
  simp [inversions]

theorem inversions_subset (w : G) : inversions b w ⊆ posRoots b :=
  fun _ h => mem_posRoots.2 (mem_inversions.1 h).1

@[simp] theorem inversions_one : inversions b (1 : G) = ∅ := by
  ext a; simp

theorem inversions_refl [P.IsReduced] {a : ι} (ha : a ∈ b.support) : inversions b (refl P a) = {a} := by
  ext c
  rw [mem_inversions, Finset.mem_singleton,
    show (refl P a)⁻¹ • c = P.reflectionPerm a c from DFunLike.congr_fun (P.reflectionPerm_inv a) c]
  exact ⟨fun h => by_contra fun ne => h.2 (h.1.reflectionPerm ha ne), by
    rintro rfl
    have := RootPairing.Base.isPos_of_mem_support ha
    exact ⟨this, fun h => (RootPairing.Base.IsPos.neg_iff_not b c).1 h this⟩⟩

end

end Science.SplitGroups
