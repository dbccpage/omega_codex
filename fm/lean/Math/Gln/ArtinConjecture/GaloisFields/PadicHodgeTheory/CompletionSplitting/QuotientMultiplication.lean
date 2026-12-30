import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CompletionSplitting.QuotientBasis
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus Module
open scoped TensorProduct
namespace ArtinGaloisProofs.CircleQuotientSplitting
noncomputable section

section Cside
variable {p : ℕ} [Fact p.Prime]

def UniformiserPowSubgroup (z : Fl p) (n : ℕ) : AddSubgroup (ArtinGalois.FrobeniusAnnulusCircle.Circ p) where
  carrier := {x | ∀ j, ArtinGalois.FrobeniusAnnulusCircle.varpi z ^ n ∣ x j}
  add_mem' := fun ha hb j => by rw [Finsupp.add_apply]; exact dvd_add (ha j) (hb j)
  zero_mem' := fun j => by simp
  neg_mem' := fun ha j => by rw [Finsupp.neg_apply]; exact (ha j).neg_right

def CircleQuotientByPow (z : Fl p) (n : ℕ) : Type := ArtinGalois.FrobeniusAnnulusCircle.Circ p ⧸ UniformiserPowSubgroup z n

instance addCommGroup_Cn (z : Fl p) (n : ℕ) : AddCommGroup (CircleQuotientByPow z n) := inferInstanceAs (AddCommGroup (ArtinGalois.FrobeniusAnnulusCircle.Circ p ⧸ UniformiserPowSubgroup z n))

def mkC (z : Fl p) (n : ℕ) : ArtinGalois.FrobeniusAnnulusCircle.Circ p →+ CircleQuotientByPow z n := QuotientAddGroup.mk' _

theorem circleQuotientMk_eq_iff_cong (z : Fl p) (n : ℕ) (x y : ArtinGalois.FrobeniusAnnulusCircle.Circ p) : mkC z n x = mkC z n y ↔ ArtinGalois.FrobeniusAnnulusCircle.Cong z n x y := by
  change (QuotientAddGroup.mk' (UniformiserPowSubgroup z n) x : ArtinGalois.FrobeniusAnnulusCircle.Circ p ⧸ UniformiserPowSubgroup z n) = QuotientAddGroup.mk' (UniformiserPowSubgroup z n) y ↔ _
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
  unfold ArtinGalois.FrobeniusAnnulusCircle.Cong
  constructor
  · intro h j; have := (h j).neg_right; rwa [Finsupp.add_apply, Finsupp.neg_apply, neg_add, neg_neg, ← sub_eq_add_neg] at this
  · intro h j; have := (h j).neg_right; rw [Finsupp.add_apply, Finsupp.neg_apply]; rwa [Finsupp.sub_apply, neg_sub, sub_eq_neg_add] at this

theorem p_smul_Circ (x : ArtinGalois.FrobeniusAnnulusCircle.Circ p) : p • x = 0 := by
  ext j
  rw [Finsupp.smul_apply, Finsupp.zero_apply, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

theorem circleQuotientMk_surjective (z : Fl p) (n : ℕ) : Function.Surjective (mkC z n) := QuotientAddGroup.mk'_surjective _

theorem p_smul_circleQuotientByPow (z : Fl p) (n : ℕ) (v : CircleQuotientByPow z n) : p • v = 0 := by
  obtain ⟨x, rfl⟩ := circleQuotientMk_surjective z n v
  rw [← map_nsmul, p_smul_Circ, map_zero]

instance module_zmod_Cn (z : Fl p) (n : ℕ) : Module (ZMod p) (CircleQuotientByPow z n) := AddCommGroup.zmodModule (p_smul_circleQuotientByPow z n)

def mulXAddHom (z : Fl p) (k : ℕ) : ArtinGalois.FrobeniusAnnulusCircle.Circ p →+ ArtinGalois.FrobeniusAnnulusCircle.Circ p where
  toFun := ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z k
  map_zero' := by simp [ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow]
  map_add' := fun x y => by simp only [ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow, smul_add, Finsupp.mapDomain_add]

theorem mulX_apply (z : Fl p) (k : ℕ) (x : ArtinGalois.FrobeniusAnnulusCircle.Circ p) (j : ℤ) :
    ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z k x j = ArtinGalois.FrobeniusAnnulusCircle.varpi z ^ k * x (j - k) := by
  have : j = (j - k) + k := by ring
  conv_lhs => rw [this]
  rw [ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow, Finsupp.mapDomain_apply_of_injective (add_left_injective (k : ℤ)), Finsupp.smul_apply, smul_eq_mul]

theorem mulX_mulX (z : Fl p) (k l : ℕ) (x : ArtinGalois.FrobeniusAnnulusCircle.Circ p) :
    ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z k (ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z l x) = ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z (k + l) x := by
  ext j
  rw [mulX_apply, mulX_apply, mulX_apply, pow_add, mul_assoc]
  congr 3
  push_cast; ring

theorem mulX_zero (z : Fl p) (x : ArtinGalois.FrobeniusAnnulusCircle.Circ p) : ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z 0 x = x := by
  ext j; rw [mulX_apply]; simp

theorem mulX_mem_uniformiserPowSubgroup (z : Fl p) (n : ℕ) (x : ArtinGalois.FrobeniusAnnulusCircle.Circ p) : ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z n x ∈ UniformiserPowSubgroup z n :=
  fun j => by rw [mulX_apply]; exact dvd_mul_right _ _

theorem mulX_mem_uniformiserPowSubgroup_of_mem (z : Fl p) (n k : ℕ) (x : ArtinGalois.FrobeniusAnnulusCircle.Circ p) (hx : x ∈ UniformiserPowSubgroup z n) : ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z k x ∈ UniformiserPowSubgroup z n :=
  fun j => by rw [mulX_apply]; exact dvd_mul_of_dvd_right (hx _) _

theorem exists_mulX_eq_of_mem (z : Fl p) (m : ℕ) (x : ArtinGalois.FrobeniusAnnulusCircle.Circ p) (hx : x ∈ UniformiserPowSubgroup z m) : ∃ x', ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z m x' = x := by
  classical
  let dq : Fl p → Fl p := fun a => if a = 0 then 0 else if h : ArtinGalois.FrobeniusAnnulusCircle.varpi z ^ m ∣ a then Classical.choose h else 0
  have hdq : ∀ j, ArtinGalois.FrobeniusAnnulusCircle.varpi z ^ m * dq (x j) = x j := by
    intro j
    by_cases h0 : x j = 0
    · simp [dq, h0]
    · simp only [dq, if_neg h0, dif_pos (hx j)]
      exact (Classical.choose_spec (hx j)).symm
  refine ⟨Finsupp.mapDomain (fun j => j - (m : ℤ)) (x.mapRange dq (by simp [dq])), ?_⟩
  ext j
  rw [mulX_apply, Finsupp.mapDomain_apply_of_injective (sub_left_injective), Finsupp.mapRange_apply, hdq]

def mulXQuotient (z : Fl p) (n k : ℕ) : CircleQuotientByPow z n →+ CircleQuotientByPow z n :=
  QuotientAddGroup.map _ _ (mulXAddHom z k) (fun x hx => mulX_mem_uniformiserPowSubgroup_of_mem z n k x hx)

theorem mulXQuotient_mk (z : Fl p) (n k : ℕ) (x : ArtinGalois.FrobeniusAnnulusCircle.Circ p) : mulXQuotient z n k (mkC z n x) = mkC z n (ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z k x) := rfl

end Cside
end
end ArtinGaloisProofs.CircleQuotientSplitting
