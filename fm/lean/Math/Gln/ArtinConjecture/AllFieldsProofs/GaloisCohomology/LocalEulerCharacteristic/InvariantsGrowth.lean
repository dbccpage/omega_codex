import Gln.ArtinConjecture.AllFieldsProofs.Statements.LocalEulerCharacteristic.IntegralRepresentation
set_option autoImplicit false
set_option maxHeartbeats 800000

open ArtinSoluble.P PadicHodge Matrix
open scoped Classical

namespace ArtinGaloisProofs.IntegralLimitGrowth
open ArtinGalois.TateEulerIntegralRep
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def annSub {S : Type} [CommRing S] (f : ℤ_[p] →+* S) {m : ℕ} (x : Fin m → S) :
    Submodule ℤ_[p] (Matrix (Fin m) (Fin m) ℤ_[p]) where
  carrier := {N | (N.map f) *ᵥ x = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *
    have e : (a + b).map f = a.map f + b.map f := by ext i j; simp
    rw [e, Matrix.add_mulVec, ha, hb, add_zero]
  smul_mem' c N hN := by
    simp only [Set.mem_setOf_eq] at *
    have e : (c • N).map f = f c • N.map f := by ext i j; simp
    rw [e, Matrix.smul_mulVec, hN, smul_zero]

variable {H : Subgroup (Γ p)} {m : ℕ} {R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]}

theorem fixed_iff {S : Type} [CommRing S] (f : ℤ_[p] →+* S) {r : ℕ} (B : Fin r → Matrix (Fin m) (Fin m) ℤ_[p])
    (hB : Submodule.span ℤ_[p] (Set.range B) = Submodule.span ℤ_[p] (Set.range fun g : H => R g - 1))
    (x : Fin m → S) : (∀ g ∈ H, (R g).map f *ᵥ x = x) ↔ ∀ j, (B j).map f *ᵥ x = 0 := by
  have key : (∀ g ∈ H, (R g).map f *ᵥ x = x) ↔ Set.range (fun g : H => R g - 1) ⊆ annSub f x := by
    constructor
    · rintro h _ ⟨g, rfl⟩
      show ((R g - 1).map f) *ᵥ x = 0
      have e : (R g - 1).map f = (R g).map f - 1 := by
        rw [Matrix.map_sub _ (map_sub f), Matrix.map_one _ (map_zero f) (map_one f)]
      rw [e, Matrix.sub_mulVec, Matrix.one_mulVec, h g g.2, sub_self]
    · intro h g hg
      have h1 : ((R g - 1).map f) *ᵥ x = 0 := h ⟨⟨g, hg⟩, rfl⟩
      have e : (R g - 1).map f = (R g).map f - 1 := by
        rw [Matrix.map_sub _ (map_sub f), Matrix.map_one _ (map_zero f) (map_one f)]
      rw [e, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
      exact h1
  rw [key, ← Submodule.span_le, ← hB, Submodule.span_le]
  constructor
  · intro h j; exact h ⟨j, rfl⟩
  · rintro h _ ⟨j, rfl⟩; exact h j

theorem h0Grow_of (hLC : LinCount p) : H0Grow p := by
  intro H m R hI
  have hfg : (Submodule.span ℤ_[p] (Set.range fun g : H => R g - 1)).FG := IsNoetherian.noetherian _
  obtain ⟨r, B, hB⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hfg
  let A : Matrix (Fin r × Fin m) (Fin m) ℤ_[p] := Matrix.of fun ji l => B ji.1 ji.2 l
  have hA : ∀ {S : Type} [CommRing S] (f : ℤ_[p] →+* S) (x : Fin m → S),
      A.map f *ᵥ x = 0 ↔ ∀ j, (B j).map f *ᵥ x = 0 := by
    intro S _ f x
    constructor
    · intro h j; funext i; exact congrFun h (j, i)
    · intro h; funext ji; exact congrFun (h ji.1) ji.2
  have h0e : (fun k => h0 p k H R) =
      fun k => Nat.card {x : Fin m → ZMod (p ^ k) // (A.map (PadicInt.toZModPow k)) *ᵥ x = 0} := by
    funext k
    unfold h0
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    rw [hA, ← fixed_iff _ B hB]
    show (∀ a ∈ H, modPrimePowAction p k H R a x = x) ↔ _
    refine forall₂_congr fun a ha => ?_
    simp only [modPrimePowAction, if_pos ha]
    rfl
  have hinv : ArtinGalois.TateEulerLimit.galoisInvariantsSpan H (ArtinGalois.TateEulerLimit.integralMatrixRep p R) = LinearMap.ker (Matrix.toLin' (A.map (algebraMap ℤ_[p] ℚ_[p]))) := by
    have hset : {v | ∀ g ∈ H, ArtinGalois.TateEulerLimit.integralMatrixRep p R g v = v} =
        (LinearMap.ker (Matrix.toLin' (A.map (algebraMap ℤ_[p] ℚ_[p]))) : Set (Fin m → ℚ_[p])) := by
      ext v
      simp only [Set.mem_setOf_eq, SetLike.mem_coe, LinearMap.mem_ker, Matrix.toLin'_apply]
      rw [hA, ← fixed_iff _ B hB]
      rfl
    unfold ArtinGalois.TateEulerLimit.galoisInvariantsSpan
    rw [hset, Submodule.span_eq]
  rw [h0e, hinv]
  exact hLC (Fin r × Fin m) m A

end
end ArtinGaloisProofs.IntegralLimitGrowth
