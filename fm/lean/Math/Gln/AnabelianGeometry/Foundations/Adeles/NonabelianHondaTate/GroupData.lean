import Mathlib
import Gln.AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.Defs

noncomputable section

namespace PadicSections
namespace G

open Classical

structure FrobeniusGroupData (k Ga XX : Type) [Field k] [Group Ga] [TopologicalSpace Ga]
    [IsTopologicalGroup Ga] [MulAction Ga XX] where
  p : ℕ
  f : ℕ
  p_prime : p.Prime
  one_le_f : 1 ≤ f
  closed : IsAlgClosed k
  charP : CharP k p
  algFin : ∀ x : k, ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x
  ze : ℕ → k
  root_isPrimitiveRoot : ∀ n : ℕ, 0 < n → ¬ p ∣ n → IsPrimitiveRoot (ze n) n
  zeta_pow₂ : ∀ m n : ℕ, ¬ p ∣ m * n → ze (m * n) ^ m = ze n
  compact : CompactSpace Ga
  t2 : T2Space Ga
  totDisc : TotallyDisconnectedSpace Ga
  index : ∀ N : Subgroup Ga, IsOpen (N : Set Ga) → N.Normal → ¬ p ∣ N.index
  ph : Ga ≃ₜ* Ga
  frobenius_periodic : ∀ N : Subgroup Ga, IsOpen (N : Set Ga) → ∃ m : ℕ, 1 ≤ m ∧
    N.map (ph.toMulEquiv ^ m : MulAut Ga).toMonoidHom = N
  Ph : Equiv.Perm XX
  FrobeniusSmul₂ : ∀ (g : Ga) (x : XX), Ph (g • x) = ph g • Ph x
  c : XX → Ga
  stab : ∀ x : XX, MulAction.stabilizer Ga x = (Subgroup.zpowers (c x)).topologicalClosure
  c_smul : ∀ (g : Ga) (x : XX), c (g • x) = g * c x * g⁻¹
  auxiliary_map_property : ∀ x : XX, ph (c x) = c (Ph x) ^ (p ^ f)
  finRam : ∀ N : Subgroup Ga, IsOpen (N : Set Ga) → N.Normal → ∃ S : Finset XX,
    ∀ x : XX, (∀ s ∈ S, x ∉ MulAction.orbit Ga s) → c x ∈ N
  Frobenius_pow_mem_orbit : ∀ x : XX, ∃ m : ℕ, 1 ≤ m ∧ (Ph ^ m) x ∈ MulAction.orbit Ga x

namespace FrobeniusGroupData

variable {k Ga XX : Type} [Field k] [Group Ga] [TopologicalSpace Ga] [IsTopologicalGroup Ga]
  [MulAction Ga XX] (V : FrobeniusGroupData k Ga XX)

def q : ℕ := V.p ^ V.f

noncomputable def frobeniusZpowersHom : Multiplicative ℤ →* MulAut Ga := zpowersHom (MulAut Ga) V.ph.toMulEquiv

abbrev FrobeniusSemidirectProduct : Type := Ga ⋊[V.frobeniusZpowersHom] Multiplicative ℤ

def dg (s : V.FrobeniusSemidirectProduct) : ℤ := Multiplicative.toAdd s.right

def act (s : V.FrobeniusSemidirectProduct) (x : XX) : XX := s.left • (V.Ph ^ (Multiplicative.toAdd s.right)) x

theorem Ph_zpow_apply_smul (n : ℤ) (g : Ga) (x : XX) :
    (V.Ph ^ n) (g • x) = ((V.ph.toMulEquiv ^ n : MulAut Ga) g) • (V.Ph ^ n) x := by
  induction n using Int.induction_on generalizing g x with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, MulAut.mul_apply, Equiv.Perm.mul_apply,
      V.FrobeniusSmul₂]
    exact ih _ _
  | pred n ih =>
    have h1 : V.Ph⁻¹ (g • x) = (V.ph.toMulEquiv⁻¹ : MulAut Ga) g • V.Ph⁻¹ x := by
      apply V.Ph.injective
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, V.FrobeniusSmul₂, Equiv.apply_symm_apply]
      congr 1
      show g = V.ph (V.ph.toMulEquiv.symm g)
      exact (V.ph.toMulEquiv.apply_symm_apply g).symm
    rw [sub_eq_add_neg, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one, Equiv.Perm.mul_apply,
      MulAut.mul_apply, Equiv.Perm.mul_apply, h1]
    exact ih _ _

theorem frobeniusZpowersHom_apply (n : Multiplicative ℤ) (g : Ga) :
    V.frobeniusZpowersHom n g = (V.ph.toMulEquiv ^ Multiplicative.toAdd n : MulAut Ga) g := rfl

instance instMulActionGp : MulAction V.FrobeniusSemidirectProduct XX where
  smul := V.act
  one_smul x := by
    show (1 : V.FrobeniusSemidirectProduct).left • (V.Ph ^ (Multiplicative.toAdd (1 : V.FrobeniusSemidirectProduct).right)) x = x
    simp
  mul_smul s t x := by
    show (s * t).left • (V.Ph ^ (Multiplicative.toAdd (s * t).right)) x =
      s.left • (V.Ph ^ (Multiplicative.toAdd s.right)) (t.left • (V.Ph ^ (Multiplicative.toAdd t.right)) x)
    rw [V.Ph_zpow_apply_smul, SemidirectProduct.mul_left, SemidirectProduct.mul_right, toAdd_mul, zpow_add,
      Equiv.Perm.mul_apply, mul_smul, frobeniusZpowersHom_apply]

theorem smul_eq_act (s : V.FrobeniusSemidirectProduct) (x : XX) : s • x = V.act s x := rfl

structure Lev (N : Subgroup Ga) (j : ℕ) : Prop where
  isOpen : IsOpen (N : Set Ga)
  normal : N.Normal
  one_le : 1 ≤ j
  twist : ∀ g : Ga, (V.ph.toMulEquiv ^ j : MulAut Ga) g * g⁻¹ ∈ N
  keep : N.map V.ph.toMulEquiv.toMonoidHom = N

def levelSubgroup₃ (N : Subgroup Ga) (j : ℕ) : Subgroup V.FrobeniusSemidirectProduct :=
  Subgroup.closure {s | s.left ∈ N ∧ (j : ℤ) ∣ V.dg s}

def orbRel (H : Subgroup V.FrobeniusSemidirectProduct) (x y : XX) : Prop := ∃ h ∈ H, V.act h x = y

variable {V} in
theorem Lev.frobeniusZpowersHom_mem_of_level {N : Subgroup Ga} {j : ℕ} (hL : V.Lev N j) (n : Multiplicative ℤ) {g : Ga}
    (hg : g ∈ N) : V.frobeniusZpowersHom n g ∈ N := by
  have h1 : ∀ g ∈ N, V.ph g ∈ N := fun g hg => by
    rw [← hL.keep]; exact Subgroup.mem_map_of_mem _ hg
  have h2 : ∀ g ∈ N, V.ph.toMulEquiv.symm g ∈ N := fun g hg => by
    rw [← hL.keep] at hg
    obtain ⟨h, hh, rfl⟩ := hg
    simpa using hh
  rw [frobeniusZpowersHom_apply]
  induction (Multiplicative.toAdd n) using Int.induction_on generalizing g with
  | zero => simpa using hg
  | succ n ih =>
    rw [zpow_add_one, MulAut.mul_apply]; exact ih (h1 g hg)
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, MulAut.mul_apply]
    exact ih (h2 g hg)

variable {V} in
theorem Lev.mem_levelSubgroup {N : Subgroup Ga} {j : ℕ} (hL : V.Lev N j) (s : V.FrobeniusSemidirectProduct) :
    s ∈ V.levelSubgroup₃ N j ↔ s.left ∈ N ∧ (j : ℤ) ∣ V.dg s := by
  let S0 : Subgroup V.FrobeniusSemidirectProduct :=
    { carrier := {s | s.left ∈ N ∧ (j : ℤ) ∣ V.dg s}
      one_mem' := ⟨by simp, by simp [dg]⟩
      mul_mem' := fun {a b} ha hb => ⟨by
          rw [SemidirectProduct.mul_left]; exact N.mul_mem ha.1 (hL.frobeniusZpowersHom_mem_of_level _ hb.1),
        by simpa [dg] using dvd_add ha.2 hb.2⟩
      inv_mem' := fun {a} ha => ⟨by
          rw [SemidirectProduct.inv_left]; exact hL.frobeniusZpowersHom_mem_of_level _ (N.inv_mem ha.1),
        by simpa [dg] using ha.2⟩ }
  constructor
  · intro hs
    exact (Subgroup.closure_le S0).mpr (fun _ h => h) hs
  · intro hs
    exact Subgroup.subset_closure hs

def orbitPlaces (H : Subgroup V.FrobeniusSemidirectProduct) : Type := Quot (V.orbRel H)

noncomputable def levelRamificationIndex (N : Subgroup Ga) (x : XX) : ℕ := sInf {n : ℕ | 1 ≤ n ∧ V.c x ^ n ∈ N}

def levelFiniteOrderCharacters (N : Subgroup Ga) (j : ℕ) (Om : Type) [Field Om] : Set (V.levelSubgroup₃ N j →* Omˣ) :=
  {ch | IsOfFinOrder ch ∧ IsOpen {n : Ga | n ∈ N ∧
    ∀ h : V.levelSubgroup₃ N j, (h : V.FrobeniusSemidirectProduct) = SemidirectProduct.inl n → ch h = 1}}

def levelIdeleCorrespondence {N : Subgroup Ga} {j : ℕ} {Om : Type} [Field Om] {R : V.orbitPlaces (V.levelSubgroup₃ N j) → Type}
    [∀ y, Field (R y)] (rp : V.orbitPlaces (V.levelSubgroup₃ N j) → XX) (Fy : V.orbitPlaces (V.levelSubgroup₃ N j) → V.levelSubgroup₃ N j)
    (zy : ∀ y, (R y)ˣ) (ch : V.levelSubgroup₃ N j →* Omˣ) (ch' : DivisorUnitIdele (V.orbitPlaces (V.levelSubgroup₃ N j)) R →* Omˣ) : Prop :=
  ∀ y, ch' (Multiplicative.ofAdd (Finsupp.single y 1), 1) = ch (Fy y) ∧
    ∀ h : V.levelSubgroup₃ N j, (h : V.FrobeniusSemidirectProduct) = SemidirectProduct.inl (V.c (rp y) ^ V.levelRamificationIndex N (rp y)) →
      ideleCharLocalComponent ch' y (zy y) = (ch h)⁻¹

structure LevelResidueFieldData (N : Subgroup Ga) (j : ℕ) (Om : Type) [Field Om] where
  F : Type
  [fF : Field F]
  [tF : Fintype F]
  R : V.orbitPlaces (V.levelSubgroup₃ N j) → Type
  [fR : ∀ y, Field (R y)]
  [tR : ∀ y, Fintype (R y)]
  [aR : ∀ y, Algebra F (R y)]
  jF : F →+* k
  jR : ∀ y, R y →+* k
  residueEmbedding_comp : ∀ y, (jR y).comp (algebraMap F (R y)) = jF
  card : Fintype.card F = V.q ^ j
  rp : V.orbitPlaces (V.levelSubgroup₃ N j) → XX
  mkRepresentative : ∀ y, Quot.mk _ (rp y) = y
  Fy : V.orbitPlaces (V.levelSubgroup₃ N j) → V.levelSubgroup₃ N j
  StabilizerElement_fixes : ∀ y, V.act (Fy y : V.FrobeniusSemidirectProduct) (rp y) = rp y
  StabilizerElement_degree : ∀ y, V.dg (Fy y : V.FrobeniusSemidirectProduct) = ((j * Module.finrank F (R y) : ℕ) : ℤ)
  StabilizerElement_minimal : ∀ y (s : V.levelSubgroup₃ N j), V.act (s : V.FrobeniusSemidirectProduct) (rp y) = rp y →
    ((j * Module.finrank F (R y) : ℕ) : ℤ) ∣ V.dg (s : V.FrobeniusSemidirectProduct)
  zy : ∀ y, (R y)ˣ
  zy_eq : ∀ y, jR y (zy y) = V.ze (Fintype.card (R y) - 1)
  A : IdeleCharacterData F Om (V.orbitPlaces (V.levelSubgroup₃ N j)) R
  toCC : ∀ ch ∈ V.levelFiniteOrderCharacters N j Om, ∃ ch' ∈ A.CC, V.levelIdeleCorrespondence rp Fy zy ch ch'
  ofCC : ∀ ch' ∈ A.CC, ∃ ch ∈ V.levelFiniteOrderCharacters N j Om, V.levelIdeleCorrespondence rp Fy zy ch ch'

attribute [instance] LevelResidueFieldData.fF LevelResidueFieldData.tF LevelResidueFieldData.fR LevelResidueFieldData.tR LevelResidueFieldData.aR

structure LevelCoreData (N : Subgroup Ga) (j : ℕ) (Om : Type) [Field Om] extends V.LevelResidueFieldData N j Om where
  ok : IsWeaklyAdmissibleCharData toLevelResidueFieldData.A

def EveryLevelHasCoreData (Om : Type) [Field Om] : Prop := ∀ (N : Subgroup Ga) (j : ℕ), V.Lev N j → Nonempty (V.LevelCoreData N j Om)

end FrobeniusGroupData
end G
end PadicSections
