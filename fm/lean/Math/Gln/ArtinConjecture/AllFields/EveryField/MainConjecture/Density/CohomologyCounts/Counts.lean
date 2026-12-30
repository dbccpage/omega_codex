import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Defs
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.GreenbergWiles.Count
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.GreenbergWiles.MinusPart
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.MC.ParallelDensity.CMFieldCohomologyBounds
open ArtinSoluble ArtinSoluble.CA Module
variable {p : ℕ} [Fact p.Prime]

def Homs (D : Setting p) (T : Set (Place p)) : Submodule (ZMod p) (↥(D.k : Subgroup (𝔾 p)) → ZMod p) where
  carrier := {η | (∀ a b, η (a * b) = η a + η b) ∧ IsLocallyConstant η ∧ ∀ w ∉ T, ∀ a : ↥(D.k : Subgroup (𝔾 p)), ↑a ∈ w.I → η a = 0}
  add_mem' := fun {x y} hx hy => ⟨fun a b => by simp only [Pi.add_apply, hx.1, hy.1]; abel, hx.2.1.add hy.2.1,
    fun w hw a ha => by simp [hx.2.2 w hw a ha, hy.2.2 w hw a ha]⟩
  zero_mem' := ⟨fun _ _ => by simp, IsLocallyConstant.const 0, fun _ _ _ _ => rfl⟩
  smul_mem' := fun c {x} hx => ⟨fun a b => by simp [hx.1, mul_add], hx.2.1.comp (c • ·),
    fun w hw a ha => by simp [hx.2.2 w hw a ha]⟩

def Odd (D : Setting p) : Submodule (ZMod p) (↥(D.k : Subgroup (𝔾 p)) → ZMod p) where
  carrier := {η | ∀ a b : ↥(D.k : Subgroup (𝔾 p)), (b : 𝔾 p) = complexConjugation p * a * (complexConjugation p)⁻¹ → η b = -η a}
  add_mem' := fun {x y} hx hy a b e => by simp only [Pi.add_apply, hx a b e, hy a b e]; abel
  zero_mem' := fun _ _ _ => by simp
  smul_mem' := fun c {x} hx a b e => by simp [hx a b e]

def Minus (D : Setting p) (T : Set (Place p)) : Submodule (ZMod p) (↥(D.k : Subgroup (𝔾 p)) → ZMod p) := Homs D T ⊓ Odd D

variable {D : Setting p} {S : D.K.Lev} {A : D.Cls}

theorem card_le (lev : D.IsLevel A.set S) (h : S.L1) (M : Mark D S) :
    1 + Fintype.card M.U + 2 * (Fintype.card M.V + Fintype.card M.Q) ≤ finrank (ZMod p) (Homs D S.set) := by
  have e : Homs D S.set = Dual.Z1S (GreenbergWilesCount.triv (D.k : Subgroup (𝔾 p))) S.set := by
    ext η; exact (GreenbergWilesCount.mem_cocycles_trivial_iff η).symm
  rw [e]; exact GreenbergWilesCount.card_le_finrank_cocycles_trivial lev M

theorem minus_le (lev : D.IsLevel A.set S) (h : S.L1) (M : Mark D S) :
    Fintype.card M.U + Fintype.card M.V + Fintype.card M.Q ≤ finrank (ZMod p) (Minus D S.set) := by
  have : Finite (Minus D S.set) := by
    have := Dual.finite_Z1S (GreenbergWilesCount.isDual (D.k : Subgroup (𝔾 p))).left (GreenbergWilesCount.isLevel_k M).toIsPrimeSet (S := S.set)
    exact Finite.of_injective (fun η : Minus D S.set =>
      (⟨η.1, (GreenbergWilesCount.mem_cocycles_trivial_iff η.1).2 η.2.1⟩ : Dual.Z1S (GreenbergWilesCount.triv (D.k : Subgroup (𝔾 p))) S.set))
      fun a b e => Subtype.ext (by simpa using congrArg Subtype.val e)
  have : Module.Finite (ZMod p) (Minus D S.set) := Module.Finite.of_finite
  have e : Nat.card (Minus D S.set) = Nat.card {η // GreenbergWilesCount.IsMinus D S.set η} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun η => Iff.rfl)
  have h := GreenbergWilesCount.card_minus_ge lev M
  rw [← e, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at h
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 h

end ArtinAllFields.EF.MC.ParallelDensity.CMFieldCohomologyBounds
