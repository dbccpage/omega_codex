import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Endomorphisms
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.Lattice
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.CoordinateSums
later_mathlib

open Function Discrete CatZeroCone EuclideanCone Matrix ValuedModule MetricLattice
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP

open CenteredFamily IsSelfAbsorbing

variable {X : Type 1} [CatZeroCone X] [MulAction LocalPerm X] [EntropyCone X] {m : ℕ} [NeZero m]
  {σ τ : Type} [Fintype σ] [Fintype τ] {v : CenteredFamily X (ZMod m)} [v.IsSelfAbsorbing]

local notation "R" => ZMod m

theorem pi_leAlong_pi (M : Matrix τ σ R) :
    LeAlong M.vecMulLinear (pi fun _ => v) (pi fun _ => v) :=
  (pi_leAlong_pi_of_entries fun _ _ _ => leAlong_const_mul_of_le le_self _).congr
    M.mulVec_transpose

instance : (pi fun _ : σ => v).IsSelfAbsorbing :=
  ⟨pi_le_pi fun _ => le_self, exists_le.imp fun _ le => .pi_left fun _ => leAlong_smul_one le _⟩

variable (v σ) in
@[ext] structure FamilyBelow where
  family : CenteredFamily X (σ → R)
  [isSelfAbsorbing : family.IsSelfAbsorbing]
  le : family ≤ pi fun _ => v

attribute [instance] FamilyBelow.isSelfAbsorbing

variable (v) in
def characterModule : ValuedModule R where
  Obj ι _ := FamilyBelow ι v
  hom x y := AddSubgroup.toZModSubmodule _
    { carrier := {M | LeAlong M.vecMulLinear x.family y.family}
      zero_mem' := LeAlong.zero.congr (by simp)
      add_mem' h h' := (LeAlong.add h h').congr (by simp)
      neg_mem' h := (LeAlong.neg h).congr (by simp) }
  mapSup x M y := ⟨x.family.joinAlong y.family M.vecMulLinear.toAddMonoidHom,
    joinAlong_leAlong (.of_le_left x.le (pi_leAlong_pi M)) y.le⟩
  infComap x M y := ⟨x.family.meetAlong y.family M.vecMulLinear.toAddMonoidHom, meetAlong_le x.le⟩
  val x := ⟪1, x.family⟫
  nonempty _ _ := ⟨⟨0, zero_le _⟩⟩
  one_mem x := LeAlong.congr le_self (by simp)
  mul_mem {_ _ _ _ _ _ _ _ _ _ t} h h' :=
    (LeAlong.trans (g := t.vecMulLinear.toAddMonoidHom) h' h).congr (by simp)
  mem_mapSup := by
    refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨left, right⟩ => joinAlong_leAlong (left.congr (by simp)) right⟩
    · exact (leAlong_joinAlong_left.trans h).congr (by simp)
    · exact .of_le_left le_joinAlong_right h
  mem_infComap {_ _ _ _ _ _ _ _ _ s _} := by
    let f := s.vecMulLinear.toAddMonoidHom
    refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨left, right⟩ =>
      leAlong_meetAlong (f := f) left (right.congr (by simp [f]))⟩
    · exact LeAlong.trans (g := f) h (meetAlong_le le_self)
    · exact (LeAlong.trans (g := f) h (meetAlong_leAlong_right le_self)).congr (by simp [f])
  val_mono h := inner_le_inner (LeAlong.congr h (by simp))
  modular x M y := (add_comm ..).trans (inner_one_meetAlong_add x.family y.family _)
  eq_of_val_le h le := FamilyBelow.ext (eq_of_le_of_inner_one_le (LeAlong.congr h (by simp)) le)

variable {x x' : (characterModule v).Sub σ} {y : (characterModule v).Sub τ}
  {M : Matrix τ σ (ZMod m)}

variable (x) in
def _root_.ValuedModule.Sub.family : CenteredFamily X (σ → R) := FamilyBelow.family x

instance : x.family.IsSelfAbsorbing := FamilyBelow.isSelfAbsorbing x

theorem family_le : x.family ≤ pi fun _ => v := FamilyBelow.le x

theorem family_injective : Injective (Sub.family : (characterModule v).Sub σ → _) :=
  fun _ _ => FamilyBelow.ext

theorem exists_family_eq {u : CenteredFamily X (σ → R)} [u.IsSelfAbsorbing]
    (le : u ≤ pi fun _ => v) :
    ∃ x : (characterModule v).Sub σ, x.family = u := ⟨FamilyBelow.mk u le, rfl⟩

theorem mem_hom_iff_leAlong : M ∈ x.hom y ↔ LeAlong M.vecMulLinear x.family y.family := by
  rw [Sub.hom, Submodule.copy_eq]
  rfl

theorem le_iff_family_le : x ≤ x' ↔ x.family ≤ x'.family := by
  classical
  rw [← Sub.one_mem_hom_iff_le, mem_hom_iff_leAlong]
  exact ⟨(·.congr (by simp)), (·.congr (by simp))⟩

instance (ι) [Fintype ι] : BoundedOrder ((characterModule v).Sub ι) where
  top := FamilyBelow.mk _ le_self
  le_top _ := le_iff_family_le.2 family_le
  bot := FamilyBelow.mk 0 (zero_le _)
  bot_le _ := le_iff_family_le.2 (zero_le _)

theorem val_eq : val x = ⟪1, x.family⟫ := rfl

theorem family_bot : (⊥ : (characterModule v).Sub σ).family = 0 := rfl

theorem family_top : (⊤ : (characterModule v).Sub σ).family = pi fun _ => v := rfl

theorem family_map_eq_comap (hM : IsBalanced M.vecMulLinear.toAddMonoidHom) :
    (x.map M).family = x.family.comap _ hM :=
  restrict_eq_comap (x := x.family) hM

attribute [irreducible] Sub.family characterModule

end ModP
