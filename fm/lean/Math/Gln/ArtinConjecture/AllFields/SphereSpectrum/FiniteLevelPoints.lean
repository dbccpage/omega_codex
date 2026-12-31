import Gln.ArtinConjecture.AllFields.SphereSpectrum.StageDefs
import Gln.ArtinConjecture.AllFields.GammaSpaces.CyclicTower.Defs
noncomputable section
namespace ArtinAllFields.SphereSpectrum
open Multiplicative
variable (p : ℕ) {Q B C : Type} [CommGroup Q] [Preorder C] (g : MulAut Q)

variable (C) in
structure Levels where
  U : C → Subgroup Q
  anti : Antitone U
  stable : ∀ c, ∀ x ∈ U c, g x ∈ U c

variable {g} (U : Levels C g) (k : ℕ) (c : C)

def Levels.act (j : ℕ) : Q ⧸ U.U c →* Q ⧸ U.U c := QuotientGroup.map _ _ (g ^ j).toMonoidHom fun x h => by
  induction j with
  | zero => exact h
  | succ j e => rw [pow_succ']; exact U.stable c _ e

@[simp] theorem Levels.act_mk (j) (x : Q) : U.act c j x = (g ^ j) x := rfl

def Pts : Subgroup (Q ⧸ U.U c) := (U.act c (p ^ k)).eqLocus (.id _)

variable {p U k c}

theorem mem_pts {x : Q ⧸ U.U c} : x ∈ Pts p U k c ↔ U.act c (p ^ k) x = x := .rfl

theorem mk_mem_pts {x : Q} (h : (g ^ p ^ k) x = x) : (x : Q ⧸ U.U c) ∈ Pts p U k c := congrArg QuotientGroup.mk h

namespace Levels

@[simp] theorem act_zero (x) : U.act c 0 x = x := by obtain ⟨x⟩ := x; rfl

theorem act_add (i j : ℕ) (x) : U.act c i (U.act c j x) = U.act c (i + j) x := QuotientGroup.induction_on x fun x => by simp [pow_add]

theorem act_mod {x} (h : x ∈ Pts p U k c) (j : ℕ) : U.act c (j % p ^ k) x = U.act c j x := by
  conv_rhs => rw [← j.mod_add_div (p ^ k)]
  induction j / p ^ k with
  | zero => rfl
  | succ n e => rw [Nat.mul_succ, ← add_assoc, ← act_add, mem_pts.1 h, e]

def proj {c'} (l : c ≤ c') : Q ⧸ U.U c' →* Q ⧸ U.U c := QuotientGroup.map _ _ (.id _) (U.anti l)

@[simp] theorem proj_mk {c'} (l : c ≤ c') (x : Q) : U.proj l x = (x : Q ⧸ U.U c) := rfl

theorem proj_act {c'} (l : c ≤ c') (j x) : U.proj l (U.act c' j x) = U.act c j (U.proj l x) := by obtain ⟨x⟩ := x; rfl

end Levels
open Levels

theorem pts_mono {k'} (l : k ≤ k') : Pts p U k c ≤ Pts p U k' c := fun x h => by
  rw [mem_pts, ← act_mod h, Nat.mod_eq_zero_of_dvd (pow_dvd_pow p l), act_zero]

def Pts.proj {c'} (l : c ≤ c') : Pts p U k c' →* Pts p U k c :=
  ((U.proj l).comp (Subgroup.subtype _)).codRestrict _ fun x => (proj_act l _ _).symm.trans (congrArg _ x.2)

@[simp] theorem Pts.coe_proj {c'} (l : c ≤ c') (x : Pts p U k c') : (Pts.proj l x).1 = U.proj l x.1 := rfl
@[simp] theorem Pts.proj_self (x : Pts p U k c) : Pts.proj le_rfl x = x := by obtain ⟨⟨x⟩, _⟩ := x; rfl
@[simp] theorem Pts.proj_proj {c' c''} (l : c ≤ c') (l' : c' ≤ c'') (x : Pts p U k c'') : Pts.proj l (Pts.proj l' x) = Pts.proj (l.trans l') x := by
  obtain ⟨⟨x⟩, _⟩ := x; rfl

variable [Fact p.Prime]

instance : MulDistribMulAction (Cyc p k) (Pts p U k c) where
  smul σ x := ⟨U.act c σ.toAdd.val x, by rw [mem_pts, act_add, add_comm, ← act_add, mem_pts.1 x.2]⟩
  one_smul x := Subtype.ext (show U.act c _ x = _ by simp)
  mul_smul σ τ x := Subtype.ext (show U.act c _ x = U.act c _ (U.act c _ x) by rw [act_add, toAdd_mul, ZMod.val_add, act_mod x.2])
  smul_one _ := Subtype.ext (map_one (U.act c _))
  smul_mul _ x y := Subtype.ext (map_mul (U.act c _) x.1 y.1)

theorem Pts.coe_smul (j : ℕ) (x : Pts p U k c) : ((ofAdd j : Cyc p k) • x).1 = U.act c j x := by
  rw [← act_mod x.2, ← ZMod.val_natCast]; rfl

theorem Cyc.exists_nat (σ : Cyc p k) : ∃ j : ℕ, (ofAdd j : Cyc p k) = σ := ZMod.natCast_zmod_surjective σ.toAdd

variable (p g k B) in
structure LatMap where
  ν : GammaSpaceModel.Lat B (p ^ k) →* Q
  rot : ∀ t, ν (GammaSpaceModel.Lat.rot _ _ (ofAdd 1) t) = g (ν t)

namespace LatMap
variable (V : LatMap p B g k)

theorem rot_nat (j : ℕ) (t) : V.ν (GammaSpaceModel.Lat.rot _ _ (ofAdd j) t) = (g ^ j) (V.ν t) := by
  induction j generalizing t with
  | zero => simp
  | succ j h => rw [Nat.cast_succ, ofAdd_add, map_mul, MulAut.mul_apply, h, V.rot]; rfl

def lower {k'} (l : k' ≤ k) : LatMap p B g k' := ⟨V.ν.comp (GammaSpaceModel.Lat.incl B (pow_dvd_pow p l)), fun t =>
  .trans (congrArg V.ν (by exact funext fun x => congrArg t (by simp only [toAdd_ofAdd, map_sub, map_one]))) (V.rot _)⟩

variable (U c) in
def pts : GammaSpaceModel.Lat B (p ^ k) →* Pts p U k c :=
  ((QuotientGroup.mk' _).comp V.ν).codRestrict _ fun t => mk_mem_pts (by rw [← rot_nat, ZMod.natCast_self]; simp)

theorem pts_rot (σ t) : V.pts U c (GammaSpaceModel.Lat.rot _ _ σ t) = σ • V.pts U c t := by
  obtain ⟨j, rfl⟩ := Cyc.exists_nat σ
  exact Subtype.ext (by rw [Pts.coe_smul]; exact congrArg QuotientGroup.mk (V.rot_nat j t))

variable (U c) in
def perm : GammaSpaceModel.LayerGroup B (p ^ k) →* Equiv.Perm (Pts p U k c) :=
  .mk' (fun w => Equiv.mulLeft (V.pts U c w.left)⁻¹ * MulAction.toPerm w.right) fun a b => Equiv.ext fun x => by
    simp [pts_rot, mul_smul, smul_mul', smul_inv', mul_assoc, mul_left_comm]

theorem perm_apply (w x) : V.perm U c w x = (V.pts U c w.left)⁻¹ * w.right • x := rfl

theorem proj_perm {c'} (l : c ≤ c') (w x) : Pts.proj l (V.perm U c' w x) = V.perm U c w (Pts.proj l x) := by obtain ⟨⟨x⟩, _⟩ := x; rfl

end ArtinAllFields.SphereSpectrum.LatMap
