import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaKernelShuffle.PermutationProducts
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
set_option autoImplicit false
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGaloisProofs.OmegaSignIdentity
open Equiv

section shuf
theorem sum_sign_bridge {α : Type} (d1 d2 : DecidableEq α) (f1 f2 : Fintype α) (g : Perm α → ℂ) :
    (@Finset.sum (Perm α) ℂ _ (@Finset.univ _ (@Equiv.instFintype α α d1 d1 f1 f1))
      fun τ => ((@Perm.sign α d1 f1 τ : ℤ) : ℂ) * g τ) =
    (@Finset.sum (Perm α) ℂ _ (@Finset.univ _ (@Equiv.instFintype α α d2 d2 f2 f2))
      fun τ => ((@Perm.sign α d2 f2 τ : ℤ) : ℂ) * g τ) := by
  cases Subsingleton.elim d1 d2; cases Subsingleton.elim f1 f2; rfl

variable {U Q I : Type} [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

abbrev ShuffleSlots (U Q I : Type) : Type := Unit ⊕ U ⊕ I ⊕ Q
abbrev TT (U Q : Type) : Type := Unit ⊕ U ⊕ Q
abbrev RemainingSlots (Q I : Type) : Type := I ⊕ Q

def isT : ShuffleSlots U Q I → Prop
  | .inr (.inr (.inl _)) => False
  | _ => True
def isR : ShuffleSlots U Q I → Prop
  | .inr (.inr _) => True
  | _ => False

def tS : TT U Q → ShuffleSlots U Q I
  | .inl u => .inl u
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr j) => .inr (.inr (.inr j))

def eT : {s : ShuffleSlots U Q I // isT s} ≃ TT U Q where
  toFun s := match s with
    | ⟨.inl u, _⟩ => .inl u
    | ⟨.inr (.inl i), _⟩ => .inr (.inl i)
    | ⟨.inr (.inr (.inl _)), h⟩ => h.elim
    | ⟨.inr (.inr (.inr j)), _⟩ => .inr (.inr j)
  invFun t := ⟨tS t, by rcases t with _ | _ | _ <;> trivial⟩
  left_inv s := by
    obtain ⟨s, hs⟩ := s
    rcases s with _ | _ | _ | _
    · rfl
    · rfl
    · exact hs.elim
    · rfl
  right_inv t := by rcases t with _ | _ | _ <;> rfl

def eR : {s : ShuffleSlots U Q I // isR s} ≃ RemainingSlots Q I where
  toFun s := match s with
    | ⟨.inl _, h⟩ => h.elim
    | ⟨.inr (.inl _), h⟩ => h.elim
    | ⟨.inr (.inr r), _⟩ => r
  invFun r := ⟨.inr (.inr r), trivial⟩
  left_inv s := by
    obtain ⟨s, hs⟩ := s
    rcases s with _ | _ | _
    · exact hs.elim
    · exact hs.elim
    · rfl
  right_inv r := rfl

def eQ : {s : ShuffleSlots U Q I // isT s ∧ isR s} ≃ Q where
  toFun s := match s with
    | ⟨.inl _, h⟩ => h.2.elim
    | ⟨.inr (.inl _), h⟩ => h.2.elim
    | ⟨.inr (.inr (.inl _)), h⟩ => h.1.elim
    | ⟨.inr (.inr (.inr j)), _⟩ => j
  invFun j := ⟨.inr (.inr (.inr j)), trivial, trivial⟩
  left_inv s := by
    obtain ⟨s, hs⟩ := s
    rcases s with _ | _ | _ | _
    · exact hs.2.elim
    · exact hs.2.elim
    · exact hs.1.elim
    · rfl
  right_inv j := rfl

theorem cov (s : ShuffleSlots U Q I) : isT s ∨ isR s := by
  rcases s with _ | _ | _ | _
  · exact Or.inl trivial
  · exact Or.inl trivial
  · exact Or.inr trivial
  · exact Or.inr trivial

variable (b₀ : TT U Q ≃ I) (b₂ : ShuffleSlots U Q I ≃ I ⊕ I)

def P0f : ShuffleSlots U Q I → I ⊕ I
  | .inl u => .inl (b₀ (.inl u))
  | .inr (.inl i) => .inl (b₀ (.inr (.inl i)))
  | .inr (.inr (.inl k)) => .inr k
  | .inr (.inr (.inr j)) => .inl (b₀ (.inr (.inr j)))

theorem baseSlotMap_slotInclusion (t : TT U Q) : P0f (I := I) b₀ (tS t) = .inl (b₀ t) := by
  rcases t with _ | _ | _ <;> rfl

def P0 : ShuffleSlots U Q I ≃ I ⊕ I where
  toFun := P0f b₀
  invFun b := match b with
    | .inl i => tS (b₀.symm i)
    | .inr k => .inr (.inr (.inl k))
  left_inv s := by
    rcases s with _ | _ | _ | _ <;> simp [P0f, tS]
  right_inv b := by
    rcases b with i | k
    · simp only [baseSlotMap_slotInclusion, apply_symm_apply]
    · rfl

def ShuffleRemainderMap (ρ : Perm (TT U Q)) : RemainingSlots Q I → I ⊕ I
  | .inl i => .inr i
  | .inr j => .inl (b₀ (ρ (.inr (.inr j))))
def ShuffleAssignment (ρ : Perm (TT U Q)) (τ : Perm (RemainingSlots Q I)) : ShuffleSlots U Q I → I ⊕ I
  | .inl u => .inl (b₀ (ρ (.inl u)))
  | .inr (.inl i) => .inl (b₀ (ρ (.inr (.inl i))))
  | .inr (.inr r) => ShuffleRemainderMap b₀ ρ (τ r)

def hT (ρ : Perm (TT U Q)) : Perm (ShuffleSlots U Q I) := Perm.ofSubtype (permCongr (eT (I := I)).symm ρ)
def hR (τ : Perm (RemainingSlots Q I)) : Perm (ShuffleSlots U Q I) := Perm.ofSubtype (permCongr (eR (U := U)).symm τ)

theorem hT_fix (ρ : Perm (TT U Q)) : ∀ a, ¬isT a → hT (I := I) ρ a = a :=
  fun _ ha => Perm.ofSubtype_apply_of_not_mem _ ha
theorem hR_apply_of_not_isR (τ : Perm (RemainingSlots Q I)) : ∀ a, ¬isR a → hR (U := U) τ a = a :=
  fun _ ha => Perm.ofSubtype_apply_of_not_mem _ ha

theorem extendFirstPerm_slotInclusion (ρ : Perm (TT U Q)) (t : TT U Q) : hT (I := I) ρ (tS t) = tS (ρ t) := by
  have ht : isT (tS (I := I) t) := by rcases t with _ | _ | _ <;> trivial
  rw [hT, Perm.ofSubtype_apply_of_mem _ ht, permCongr_apply]
  have : (eT (I := I)) ⟨tS t, ht⟩ = t := (eT (I := I)).apply_symm_apply t
  simp only [symm_symm, this]
  rfl

theorem extendRemainingPerm_apply (τ : Perm (RemainingSlots Q I)) (r : RemainingSlots Q I) : hR (U := U) τ (.inr (.inr r)) = .inr (.inr (τ r)) := by
  rw [hR, Perm.ofSubtype_apply_of_mem _ trivial, permCongr_apply]
  rfl

theorem shuffleAssignment_eq (ρ : Perm (TT U Q)) (τ : Perm (RemainingSlots Q I)) (s : ShuffleSlots U Q I) :
    ShuffleAssignment b₀ ρ τ s = P0 b₀ (hT ρ (hR τ s)) := by
  rcases s with u | i | r
  · have e1 : hT ρ (Sum.inl u : ShuffleSlots U Q I) = tS (ρ (.inl u)) := extendFirstPerm_slotInclusion ρ (.inl u)
    rw [hR_apply_of_not_isR τ _ id, e1]
    exact (baseSlotMap_slotInclusion b₀ _).symm
  · have e1 : hT ρ (Sum.inr (Sum.inl i) : ShuffleSlots U Q I) = tS (ρ (.inr (.inl i))) := extendFirstPerm_slotInclusion ρ (.inr (.inl i))
    rw [hR_apply_of_not_isR τ _ id, e1]
    exact (baseSlotMap_slotInclusion b₀ _).symm
  · rw [extendRemainingPerm_apply]
    rcases h : τ r with k | j
    · rw [hT_fix ρ _ id]
      show ShuffleRemainderMap b₀ ρ (τ r) = _
      rw [h]; rfl
    · rw [show (Sum.inr (Sum.inr (Sum.inr j)) : ShuffleSlots U Q I) = tS (.inr (.inr j)) from rfl, extendFirstPerm_slotInclusion]
      show ShuffleRemainderMap b₀ ρ (τ r) = _
      rw [h]; exact (baseSlotMap_slotInclusion b₀ _).symm

theorem sign_hT (ρ : Perm (TT U Q)) : Perm.sign (hT (I := I) ρ) = Perm.sign ρ := by
  rw [hT, Perm.sign_ofSubtype, Perm.sign_permCongr]
theorem sign_extendRemainingPerm (τ : Perm (RemainingSlots Q I)) : Perm.sign (hR (U := U) τ) = Perm.sign τ := by
  rw [hR, Perm.sign_ofSubtype, Perm.sign_permCongr]

def eqT : Perm (TT U Q) ≃ PermFixingOutside (isT (U := U) (Q := Q) (I := I)) :=
  (permCongr (eT (I := I)).symm).trans (Perm.subtypeEquivSubtypePerm _)
def eqR : Perm (RemainingSlots Q I) ≃ PermFixingOutside (isR (U := U) (Q := Q) (I := I)) :=
  (permCongr (eR (U := U)).symm).trans (Perm.subtypeEquivSubtypePerm _)
theorem eqT_val (ρ : Perm (TT U Q)) : (eqT (I := I) ρ).1 = hT ρ := rfl
theorem eqR_val (τ : Perm (RemainingSlots Q I)) : (eqR (U := U) τ).1 = hR τ := rfl

def baseShufflePerm : Perm (ShuffleSlots U Q I) := (P0 b₀).trans b₂.symm

def shuffleSign : ℤˣ := Perm.sign (baseShufflePerm b₀ b₂)

def kS (F : (ShuffleSlots U Q I → I ⊕ I) → ℂ) : ℂ := ∑ τ : Perm (ShuffleSlots U Q I), ((Perm.sign τ : ℤ) : ℂ) * F (fun s => b₂ (τ s))

theorem shuffle (F : (ShuffleSlots U Q I → I ⊕ I) → ℂ)
    (hF : ∀ π : ShuffleSlots U Q I → I ⊕ I, F π ≠ 0 → (∃ i, π (.inl ()) = .inl i) ∧ ∀ j, ∃ i, π (.inr (.inl j)) = .inl i) :
    ∑ ρ : Perm (TT U Q), ∑ τ : Perm (RemainingSlots Q I), ((Perm.sign ρ : ℤ) : ℂ) * ((Perm.sign τ : ℤ) : ℂ) * F (ShuffleAssignment b₀ ρ τ) =
      ((Fintype.card Q).factorial : ℂ) * ((shuffleSign b₀ b₂ : ℤ) : ℂ) * kS b₂ F := by
  classical
  unfold kS
  set G : Perm (ShuffleSlots U Q I) → ℂ := fun y => ((Perm.sign y : ℤ) : ℂ) * F (fun s => P0 b₀ (y s)) with hGdef
  have hP0T : ∀ s i, P0 b₀ s = .inl i → isT s := by
    intro s i h
    rcases s with _ | _ | _ | _
    · trivial
    · trivial
    · exact absurd h (by simp [P0, P0f])
    · trivial
  have hG : ∀ y, G y ≠ 0 → ∀ a, ¬isR a → isT (y a) := by
    intro y hy a ha
    have hF' := hF _ (right_ne_zero_of_mul hy)
    rcases a with u | j | r
    · obtain ⟨i, hi⟩ := hF'.1
      exact hP0T _ i (by simpa using hi)
    · obtain ⟨i, hi⟩ := hF'.2 j
      exact hP0T _ i hi
    · exact absurd trivial ha
  have hL : ∀ ρ τ, ((Perm.sign ρ : ℤ) : ℂ) * ((Perm.sign τ : ℤ) : ℂ) * F (ShuffleAssignment b₀ ρ τ) =
      G ((eqT (I := I) ρ).1 * (eqR (U := U) τ).1) := by
    intro ρ τ
    rw [eqT_val, eqR_val]
    show _ = ((Perm.sign (hT ρ * hR τ) : ℤ) : ℂ) * F (fun s => P0 b₀ ((hT ρ * hR τ : Perm (ShuffleSlots U Q I)) s))
    rw [Perm.sign_mul, sign_hT, sign_extendRemainingPerm]
    have : ShuffleAssignment b₀ ρ τ = fun s => P0 b₀ ((hT ρ * hR τ : Perm (ShuffleSlots U Q I)) s) := funext fun s => shuffleAssignment_eq b₀ ρ τ s
    rw [this]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ => hL ρ τ]
  rw [← Fintype.sum_prod_type' (f := fun ρ τ => G ((eqT (I := I) ρ).1 * (eqR (U := U) τ).1)),
    Fintype.sum_equiv ((eqT (I := I)).prodCongr (eqR (U := U)))
      (fun x => G ((eqT (I := I) x.1).1 * (eqR (U := U) x.2).1)) (fun hk : PermFixingOutside (isT (U := U) (Q := Q) (I := I)) × PermFixingOutside (isR (U := U) (Q := Q) (I := I)) =>
        G (hk.1.1 * hk.2.1)) (fun _ => rfl)]
  rw [sum_prod_fx_eq_factorial_mul_sum _ _ cov G hG, Fintype.card_congr (eQ (U := U) (Q := Q) (I := I))]
  have hR' : ∑ τ : Perm (ShuffleSlots U Q I), ((Perm.sign τ : ℤ) : ℂ) * F (fun s => b₂ (τ s)) =
      ((Perm.sign (baseShufflePerm b₀ b₂) : ℤ) : ℂ) * ∑ y, G y := by
    rw [← Fintype.sum_equiv (Equiv.mulLeft (baseShufflePerm b₀ b₂)) (fun y => ((Perm.sign (baseShufflePerm b₀ b₂ * y) : ℤ) : ℂ) *
      F (fun s => b₂ ((baseShufflePerm b₀ b₂ * y) s))) _ (fun _ => rfl), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e1 : (fun s => b₂ ((baseShufflePerm b₀ b₂ * y) s)) = fun s => P0 b₀ (y s) := by
      funext s; simp [baseShufflePerm]
    rw [e1, hGdef, Perm.sign_mul]
    push_cast; ring
  rw [hR', ← mul_assoc, mul_assoc ((Fintype.card Q).factorial : ℂ)]
  have hsq : ((Perm.sign (baseShufflePerm b₀ b₂) : ℤ) : ℂ) * ((Perm.sign (baseShufflePerm b₀ b₂) : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  rw [show shuffleSign b₀ b₂ = Perm.sign (baseShufflePerm b₀ b₂) from rfl, hsq, mul_one]

end shuf
end ArtinGaloisProofs.OmegaSignIdentity
