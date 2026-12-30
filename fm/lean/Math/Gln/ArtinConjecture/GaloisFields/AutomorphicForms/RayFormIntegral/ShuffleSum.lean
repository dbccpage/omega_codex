import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaKernelShuffle.PermutationProducts
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.RayFormEdgeVectors
open Equiv Finset Function ArtinGaloisProofs.OmegaSignIdentity
open scoped Classical

section shuf
variable {I U Qt V : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U] [Fintype Qt] [DecidableEq Qt]
variable (b : I ≃ Qt ⊕ U ⊕ Unit) (b₀ : Unit ⊕ U ⊕ Qt ≃ I)

def R0 : (Unit ⊕ U ⊕ Qt) ⊕ Qt ≃ (Qt ⊕ U ⊕ Unit) ⊕ Qt where
  toFun x := match x with
    | .inl (.inl u₀) => .inl (.inr (.inr u₀))
    | .inl (.inr (.inl u)) => .inl (.inr (.inl u))
    | .inl (.inr (.inr j)) => .inr j
    | .inr j => .inl (.inl j)
  invFun x := match x with
    | .inl (.inl j) => .inr j
    | .inl (.inr (.inl u)) => .inl (.inr (.inl u))
    | .inl (.inr (.inr u₀)) => .inl (.inl u₀)
    | .inr j => .inl (.inr (.inr j))
  left_inv x := by rcases x with (_ | _ | _) | _ <;> rfl
  right_inv x := by rcases x with (_ | _ | _) | _ <;> rfl

def D0 : (Unit ⊕ U ⊕ Qt) ⊕ Qt ≃ I ⊕ Qt := R0.trans (b.symm.sumCongr (Equiv.refl Qt))

def cQ : Perm (I ⊕ Qt) := (D0 b).symm.trans (b₀.sumCongr (Equiv.refl Qt))

theorem cQ_D0_inl (t : Unit ⊕ U ⊕ Qt) : cQ b b₀ (D0 b (.inl t)) = .inl (b₀ t) := by simp [cQ]
theorem cQ_D0_inr (j : Qt) : cQ b b₀ (D0 b (.inr j)) = .inr j := by simp [cQ]
theorem D0_e (j : Qt) : D0 b (.inr j) = .inl (b.symm (.inl j)) := rfl
theorem D0_q (j : Qt) : D0 b (.inl (.inr (.inr j))) = .inr j := rfl
theorem D0_u (u : U) : D0 b (.inl (.inr (.inl u))) = .inl (b.symm (.inr (.inl u))) := rfl
theorem D0_r (u₀ : Unit) : D0 b (.inl (.inl u₀)) = .inl (b.symm (.inr (.inr u₀))) := rfl

def pT : I ⊕ Qt → Prop := fun a => a ∈ Set.range (fun t => D0 b (.inl t))
def pR : I ⊕ Qt → Prop
  | .inl _ => True
  | .inr _ => False

theorem injD : Injective (fun t : Unit ⊕ U ⊕ Qt => D0 b (.inl t)) := fun _ _ h => Sum.inl_injective ((D0 b).injective h)

def eT : {a // pT b a} ≃ Unit ⊕ U ⊕ Qt := (Equiv.ofInjective _ (injD b)).symm

def eR : {a : I ⊕ Qt // pR a} ≃ I where
  toFun s := match s with
    | ⟨.inl i, _⟩ => i
    | ⟨.inr _, h⟩ => h.elim
  invFun i := ⟨.inl i, trivial⟩
  left_inv s := by
    obtain ⟨s, hs⟩ := s
    rcases s with _ | _
    · rfl
    · exact hs.elim
  right_inv i := rfl

def hT (τ : Perm (Unit ⊕ U ⊕ Qt)) : Perm (I ⊕ Qt) := Perm.ofSubtype (permCongr (eT b).symm τ)
def hR (k : Perm I) : Perm (I ⊕ Qt) := Perm.ofSubtype (permCongr eR.symm k)

theorem hT_pos (τ : Perm (Unit ⊕ U ⊕ Qt)) (t : Unit ⊕ U ⊕ Qt) : hT b τ (D0 b (.inl t)) = D0 b (.inl (τ t)) := by
  have hm : pT b (D0 b (.inl t)) := ⟨t, rfl⟩
  rw [hT, Perm.ofSubtype_apply_of_mem _ hm, permCongr_apply]
  have : (eT b) ⟨D0 b (.inl t), hm⟩ = t := by
    show (Equiv.ofInjective _ (injD b)).symm ⟨(fun t => D0 b (.inl t)) t, hm⟩ = t
    exact Equiv.ofInjective_symm_apply (injD b) t
  simp only [symm_symm, this]
  rfl

theorem not_pT (j : Qt) : ¬ pT b (D0 b (.inr j)) := by
  rintro ⟨t, ht⟩
  exact Sum.inl_ne_inr ((D0 b).injective ht)

theorem hT_e (τ : Perm (Unit ⊕ U ⊕ Qt)) (j : Qt) : hT b τ (D0 b (.inr j)) = D0 b (.inr j) :=
  Perm.ofSubtype_apply_of_not_mem _ (not_pT b j)

theorem hR_inl (k : Perm I) (i : I) : hR k (.inl i : I ⊕ Qt) = .inl (k i) := by
  rw [hR, Perm.ofSubtype_apply_of_mem _ (trivial : pR (.inl i : I ⊕ Qt)), permCongr_apply]
  rfl

theorem extendPerm_apply_inr (k : Perm I) (j : Qt) : hR k (.inr j : I ⊕ Qt) = .inr j :=
  Perm.ofSubtype_apply_of_not_mem _ (fun h => h)

theorem sign_hT (τ : Perm (Unit ⊕ U ⊕ Qt)) : Perm.sign (hT b τ) = Perm.sign τ := by
  rw [hT, Perm.sign_ofSubtype, Perm.sign_permCongr]
theorem sign_extendPerm (k : Perm I) : Perm.sign (hR (Qt := Qt) k) = Perm.sign k := by
  rw [hR, Perm.sign_ofSubtype, Perm.sign_permCongr]

def eqT : Perm (Unit ⊕ U ⊕ Qt) ≃ PermFixingOutside (pT b) := (permCongr (eT b).symm).trans (Perm.subtypeEquivSubtypePerm _)
def eqR : Perm I ≃ PermFixingOutside (pR (I := I) (Qt := Qt)) := (permCongr eR.symm).trans (Perm.subtypeEquivSubtypePerm _)
theorem eqT_val (τ : Perm (Unit ⊕ U ⊕ Qt)) : (eqT b τ).1 = hT b τ := rfl
theorem eqR_val (k : Perm I) : (eqR (Qt := Qt) k).1 = hR k := rfl

theorem card_TR : Fintype.card {a // pT b a ∧ pR a} = Fintype.card U + 1 := by
  let g : Unit ⊕ U → {a // pT b a ∧ pR a} := fun s => ⟨D0 b (.inl (s.elim (fun u₀ => .inl u₀) (fun u => .inr (.inl u)))),
    ⟨_, rfl⟩, by rcases s with u₀ | u <;> trivial⟩
  have hg : Bijective g := by
    constructor
    · intro s s' h
      have h' := Sum.inl_injective ((D0 b).injective (congrArg Subtype.val h))
      rcases s with _ | u <;> rcases s' with _ | u' <;> simp_all
    · rintro ⟨a, ⟨t, rfl⟩, hR⟩
      rcases t with u₀ | u | j
      · exact ⟨.inl u₀, rfl⟩
      · exact ⟨.inr u, rfl⟩
      · exact hR.elim
  rw [← Fintype.card_congr (Equiv.ofBijective g hg), Fintype.card_sum, Fintype.card_unit, add_comm]

theorem shuffle2 (W : I ⊕ Qt → V) (DetF : (I → V) → ℂ) (EF : (Qt → V) → ℂ)
    (hDet : ∀ (g : I → V) (p : Perm I), DetF (fun i => g (p i)) = ((Perm.sign p : ℤ) : ℂ) * DetF g)
    (hEF : ∀ g : Qt → I ⊕ Qt, (∃ j j', g j = .inr j') → EF (fun j => W (g j)) = 0) :
    (((Fintype.card U + 1).factorial : ℕ) : ℂ) * ((Perm.sign (cQ b b₀) : ℤ) : ℂ) *
      ∑ σ : Perm (I ⊕ Qt), ((Perm.sign σ : ℤ) : ℂ) * (DetF (fun i => W (σ (.inl i))) * EF (fun j => W (σ (.inr j)))) =
    (((Fintype.card I).factorial : ℕ) : ℂ) * ∑ τ : Perm (Unit ⊕ U ⊕ Qt), ((Perm.sign τ : ℤ) : ℂ) *
      (DetF (fun i => W (cQ b b₀ (hT b τ (.inl i)))) * EF (fun j => W (cQ b b₀ (hT b τ (.inr j))))) := by
  set c := cQ b b₀ with hc
  set Gs : Perm (I ⊕ Qt) → ℂ := fun σ => DetF (fun i => W (σ (.inl i))) * EF (fun j => W (σ (.inr j))) with hGs
  set G' : Perm (I ⊕ Qt) → ℂ := fun y => ((Perm.sign y : ℤ) : ℂ) * Gs (c * y) with hG'
  have hsc : ((Perm.sign c : ℤ) : ℂ) * ((Perm.sign c : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  have h1 : ∑ σ : Perm (I ⊕ Qt), ((Perm.sign σ : ℤ) : ℂ) * Gs σ = ((Perm.sign c : ℤ) : ℂ) * ∑ y, G' y := by
    rw [← Equiv.sum_comp (Equiv.mulLeft c), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Equiv.coe_mulLeft, Perm.sign_mul, hG']
    push_cast; ring
  have cov : ∀ a, pT b a ∨ pR a := by
    rintro (i | j)
    · exact Or.inr trivial
    · exact Or.inl ⟨.inr (.inr j), rfl⟩
  have hG0 : ∀ y, G' y ≠ 0 → ∀ a, ¬pR a → pT b (y a) := by
    intro y hy a ha
    rcases a with i | j
    · exact (ha trivial).elim
    by_contra hT'
    apply hy
    obtain ⟨x, hx⟩ := (D0 b).surjective (y (.inr j))
    rcases x with t | j'
    · exact (hT' ⟨t, hx⟩).elim
    have hE0 : EF (fun j => W (c (y (.inr j)))) = 0 :=
      hEF (fun j => c (y (.inr j))) ⟨j, j', by show c (y (.inr j)) = .inr j'; rw [← hx, hc, cQ_D0_inr]⟩
    simp only [hG', hGs, Perm.coe_mul, comp_apply, hE0, mul_zero]
  have h2 := sum_prod_fx_eq_factorial_mul_sum (pT b) pR cov G' hG0
  rw [card_TR] at h2
  have h3 : ∑ hk : PermFixingOutside (pT b) × PermFixingOutside pR, G' (hk.1.1 * hk.2.1) =
      (((Fintype.card I).factorial : ℕ) : ℂ) * ∑ τ : Perm (Unit ⊕ U ⊕ Qt), ((Perm.sign τ : ℤ) : ℂ) *
        (DetF (fun i => W (c (hT b τ (.inl i)))) * EF (fun j => W (c (hT b τ (.inr j))))) := by
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp (eqT b)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Equiv.sum_comp (eqR (Qt := Qt))]
    simp only [eqT_val, eqR_val]
    have e : ∀ k : Perm I, G' (hT b τ * hR k) = ((Perm.sign τ : ℤ) : ℂ) *
        (DetF (fun i => W (c (hT b τ (.inl i)))) * EF (fun j => W (c (hT b τ (.inr j))))) := by
      intro k
      simp only [hG', hGs, Perm.sign_mul, sign_hT, sign_extendPerm, Perm.coe_mul, comp_apply, hR_inl, extendPerm_apply_inr]
      rw [hDet (fun i => W (c (hT b τ (.inl i)))) k]
      have hk : ((Perm.sign k : ℤ) : ℂ) * ((Perm.sign k : ℤ) : ℂ) = 1 := by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
      push_cast
      linear_combination (((Perm.sign τ : ℤ) : ℂ) * (DetF fun i => W (c (hT b τ (.inl i)))) *
        EF (fun j => W (c (hT b τ (.inr j))))) * hk
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
  rw [h3] at h2
  rw [h1]
  linear_combination (((Fintype.card U + 1).factorial : ℕ) : ℂ) * (∑ y, G' y) * hsc - h2
end shuf
end ArtinGaloisProofs.RayFormEdgeVectors
