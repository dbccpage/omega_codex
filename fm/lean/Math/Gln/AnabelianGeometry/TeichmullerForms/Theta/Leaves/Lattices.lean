import Gln.AnabelianGeometry.TeichmullerForms.Theta.LagrangianHalf.Power
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.SymplecticForm

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Leaves
open Matrix Siegel Siegel.Theta

variable {d r : Type} {R : Type*}

def glue (x : r → d ⊕ d → R) : d × r ⊕ d × r → R :=
  Sum.elim (fun i => x i.2 (.inl i.1)) fun i => x i.2 (.inr i.1)

@[simp] theorem glue_comp (x : r → d ⊕ d → R) (l : r) : glue x ∘ Sum.map (·, l) (·, l) = x l := by
  ext (i | i) <;> rfl

theorem glue_eta (y : d × r ⊕ d × r → R) : glue (fun l => y ∘ Sum.map (·, l) (·, l)) = y := by
  ext (i | i) <;> rfl

theorem glue_surjective : Function.Surjective (glue (d := d) (r := r) (R := R)) := fun y => ⟨_, glue_eta y⟩

theorem comp_glue {S : Type*} (f : R → S) (x : r → d ⊕ d → R) : f ∘ glue x = glue fun l => f ∘ x l := by
  ext (i | i) <;> rfl

variable [Fintype d] [Fintype r]

section ring
variable [CommRing R]

theorem pairing_glue (x y : r → d ⊕ d → R) : pairing (glue x) (glue y) = ∑ l, pairing (x l) (y l) :=
  Fintype.sum_prod_type_right _

theorem splitForm_glue (x : r → d ⊕ d → R) : splitForm (glue x) = ∑ l, splitForm (x l) :=
  Fintype.sum_prod_type_right _

theorem pairing_smul (c : R) (x y : d ⊕ d → R) : pairing (c • x) y = c * pairing x y := by
  simp [pairing, Finset.mul_sum, mul_sub, mul_assoc]

@[simp] theorem pairing_zero (x : d ⊕ d → R) : pairing x 0 = 0 := by simp [pairing]

@[simp] theorem zero_pairing (x : d ⊕ d → R) : pairing 0 x = 0 := by simp [pairing]

@[simp] theorem splitForm_zero : splitForm (0 : d ⊕ d → R) = 0 := by simp [splitForm]

theorem powerMatrix_glue [DecidableEq r] (u : Matrix (d ⊕ d) (d ⊕ d) R) (x : r → d ⊕ d → R) :
    Half.powerMatrix r u *ᵥ glue x = glue fun l => u *ᵥ x l := by
  rw [← glue_eta (_ *ᵥ glue x)]
  simp only [Half.powerMatrix_mulVec_comp, glue_comp]

omit [Fintype d] [Fintype r] in
theorem map_powerMatrix [DecidableEq r] {S : Type*} [CommRing S] (f : R →+* S) (u : Matrix (d ⊕ d) (d ⊕ d) R) :
    (Half.powerMatrix r u).map f = Half.powerMatrix r (u.map f) := by
  ext (i | i) (j | j) <;> simp [Half.powerMatrix, one_apply, apply_ite f, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]

variable [DecidableEq d]

variable (R) in
theorem exists_pairing_eq_apply (k : d ⊕ d) : ∃ v : d ⊕ d → ℤ, ∀ x : d ⊕ d → R, pairing x (Int.cast ∘ v) = x k := by
  obtain k | k := k
  · exact ⟨Pi.single (.inr k) 1, by simp [pairing, Pi.single_apply]⟩
  · exact ⟨-Pi.single (.inl k) 1, by simp [pairing, Pi.single_apply]⟩

theorem mem_symplecticGroup_iff {u : Matrix (d ⊕ d) (d ⊕ d) R} :
    u ∈ symplecticGroup d R ↔ ∀ y z, pairing (u *ᵥ y) (u *ᵥ z) = pairing y z := by
  refine .trans ⟨fun h => ?_, fun h => SymplecticGroup.mem_iff'.2 ?_⟩
    ((adjoint_mul_self_iff (u := u) (ν := 1)).trans (by simp))
  · simpa [adjoint] using SymplecticGroup.inv_left_mul_aux h
  · simpa [adjoint, ← Matrix.mul_assoc, J_squared] using congrArg (J d R * ·) h

end ring

variable [DecidableEq d] [DecidableEq r]

section field
variable [Field R] [CharZero R] (β γ : symplecticGroup d ℚ) (x y : d ⊕ d → R)

def ratAct : (d ⊕ d → R) →ₗ[R] d ⊕ d → R := (β.1.map (Rat.castHom R)).mulVecLin

theorem ratAct_apply (k : d ⊕ d) : ratAct β x k = ∑ l, β.1 k l * x l := rfl

@[simp] theorem ratAct_one : ratAct 1 x = x := by simp [ratAct]

@[simp] theorem ratAct_ratAct : ratAct β (ratAct γ x) = ratAct (β * γ) x := by
  simp only [ratAct, mulVecLin_apply, mulVec_mulVec, Submonoid.coe_mul, Matrix.map_mul]

@[simp] theorem pairing_ratAct : pairing (ratAct β x) (ratAct β y) = pairing x y :=
  mem_symplecticGroup_iff.1 (SymplecticGroup.map_mem β.2 _) x y

theorem pairing_ratAct_right : pairing x (ratAct β y) = pairing (ratAct β⁻¹ x) y := by
  simpa using pairing_ratAct β (ratAct β⁻¹ x) y

theorem ratAct_ratCast (v : d ⊕ d → ℚ) : ratAct β (Rat.cast ∘ v : d ⊕ d → R) = Rat.cast ∘ (β.1 *ᵥ v) :=
  (comp_mulVec (Rat.castHom R) β.1 v).symm

variable {β} in
theorem ratAct_intCast {u : Matrix (d ⊕ d) (d ⊕ d) ℤ} (h : β.1 = u.map (↑)) (v : d ⊕ d → ℤ) :
    ratAct β (Int.cast ∘ v : d ⊕ d → R) = Int.cast ∘ (u *ᵥ v) := by
  ext k
  simp [ratAct_apply, h, mulVec, dotProduct]

variable (r) in
def diagonalHom : symplecticGroup d ℚ →* symplecticGroup (d × r) ℚ :=
  .mk' (fun β => ⟨Half.powerMatrix r β.1, mem_symplecticGroup_iff.2 (glue_surjective.forall₂.2 fun x y => by
      simp only [powerMatrix_glue, pairing_glue, mem_symplecticGroup_iff.1 β.2])⟩)
    fun β γ => Subtype.ext (ext_iff_mulVec.2 (glue_surjective.forall.2 fun x => by
      simp only [Submonoid.coe_mul, ← mulVec_mulVec, powerMatrix_glue]))

theorem ratAct_glue (x : r → d ⊕ d → R) : ratAct (diagonalHom r β) (glue x) = glue fun l => ratAct β (x l) :=
  (congrArg (· *ᵥ glue x) (map_powerMatrix (Rat.castHom R) β.1)).trans (powerMatrix_glue _ x)

end field

theorem coe_inv_eq_adjoint (β : symplecticGroup d ℚ) : (β⁻¹).1 = adjoint β.1 := by
  simp [SymplecticGroup.coe_inv, adjoint]

variable (d) in
def thetaGroup : Subgroup (symplecticGroup d ℚ) where
  carrier := {β | ∃ u : Matrix (d ⊕ d) (d ⊕ d) ℤ, IsSimilitude 1 u ∧ β.1 = u.map (↑)}
  one_mem' := ⟨1, .one, by simp⟩
  mul_mem' := fun ⟨u, hu, h⟩ ⟨v, hv, h'⟩ => ⟨u * v, by simpa using hu.mul hv, by
    rw [Submonoid.coe_mul, h, h']
    exact (Matrix.map_mul (f := Int.castRingHom ℚ)).symm⟩
  inv_mem' := fun ⟨u, hu, h⟩ => ⟨u⁻¹, by simpa using hu.inv, by
    rw [coe_inv_eq_adjoint, h, inv_eq_left_inv (adjoint_mul_self hu)]
    exact adjoint_map (Int.castRingHom ℚ) u⟩

variable (d) in
abbrev Leaf : Type := symplecticGroup d ℚ ⧸ thetaGroup d

instance instCountableLeaf : Countable (Leaf d) :=
  have : Countable (Matrix (d ⊕ d) (d ⊕ d) ℚ) := inferInstanceAs (Countable (d ⊕ d → d ⊕ d → ℚ))
  QuotientGroup.mk_surjective.countable

variable {β γ : symplecticGroup d ℚ} {N : ℕ}

theorem diagonalHom_mem (h : β ∈ thetaGroup d) : diagonalHom r β ∈ thetaGroup (d × r) :=
  let ⟨u, hu, h⟩ := h
  ⟨_, Half.isSimilitude_powerMatrix r hu,
    (congrArg (Half.powerMatrix r) h).trans (map_powerMatrix (Int.castRingHom ℚ) u).symm⟩

theorem mem_thetaGroup {u : Matrix (d ⊕ d) (d ⊕ d) ℤ} (h : β.1 = u.map (↑))
    (h2 : ∀ v, 2 ∣ splitForm (u *ᵥ v) - splitForm v) : β ∈ thetaGroup d := by
  refine ⟨u, ⟨fun y z => (Int.castRingHom ℚ).injective_int ?_, by simpa⟩, h⟩
  simp only [Units.val_one, one_mul, map_pairing]
  simp only [Int.coe_castRingHom, ← ratAct_intCast h]
  exact pairing_ratAct β _ _

def HasDenominator (N : ℕ) (β : symplecticGroup d ℚ) : Prop := ∀ k l, ∃ z : ℤ, N * β.1 k l = z

theorem HasDenominator.exists_eq (h : HasDenominator N β) :
    ∃ u : Matrix (d ⊕ d) (d ⊕ d) ℤ, (N : ℚ) • β.1 = u.map (↑) := by
  choose u hu using h
  exact ⟨of u, Matrix.ext hu⟩

def denominator (β : symplecticGroup d ℚ) : ℕ := ∏ k : (d ⊕ d) × (d ⊕ d), (β.1 k.1 k.2).den

theorem denominator_pos (β : symplecticGroup d ℚ) : 0 < denominator β := Finset.prod_pos fun _ _ => Rat.den_pos _

theorem hasDenominator (β : symplecticGroup d ℚ) : HasDenominator (denominator β) β := fun k l => by
  obtain ⟨c, hc⟩ : (β.1 k l).den ∣ denominator β := Finset.dvd_prod_of_mem _ (Finset.mem_univ (k, l))
  exact ⟨(β.1 k l).num * c, by simp [hc, mul_right_comm _ (c : ℚ)]⟩

theorem card_le_of_hasDenominator (γ : symplecticGroup d ℚ) (hN : 0 < N) {s : Finset (Leaf d)}
    (h : ∀ l ∈ s, HasDenominator N (γ * l.out)) :
    s.card ≤ (2 * N ^ 2) ^ Fintype.card ((d ⊕ d) × (d ⊕ d)) := by
  have : NeZero N := ⟨hN.ne'⟩
  choose! A hA using fun l hl => (h l hl).exists_eq
  refine (Finset.card_le_card_of_injOn (t := .univ)
    (fun l (k : (d ⊕ d) × (d ⊕ d)) => (A l k.1 k.2 : ZMod (2 * N ^ 2))) (by simp) fun l hl l' hl' e => ?_).trans
    (by simp)
  choose C hC using fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun e (i, j))
  have h1 : (γ * l'.out).1 = (γ * l.out).1 + (2 * N : ℚ) • (of C).map (Int.castRingHom ℚ) := by
    refine smul_right_injective _ (NeZero.ne (N : ℚ)) ?_
    simp only [smul_add, hA l hl, hA l' hl']
    ext i j
    simp [eq_add_of_sub_eq' (hC i j)]
    ring
  have h2 : (adjoint (A l)).map (Int.castRingHom ℚ) = (N : ℚ) • ((γ * l.out)⁻¹).1 := by
    rw [← adjoint_map, coe_inv_eq_adjoint]
    exact (congrArg adjoint (hA l hl)).symm.trans (by simp only [adjoint, transpose_smul, Matrix.mul_smul,
      Matrix.smul_mul, smul_neg])
  rw [← l.out_eq', ← l'.out_eq', QuotientGroup.eq,
    show l.out⁻¹ * l'.out = (γ * l.out)⁻¹ * (γ * l'.out) by group]
  refine mem_thetaGroup (u := 1 + 2 • (adjoint (A l) * of C)) ?_ fun v => ?_
  · change _ = (Int.castRingHom ℚ).mapMatrix _
    rw [Submonoid.coe_mul, h1, mul_add, ← Submonoid.coe_mul, inv_mul_cancel, map_add, map_one, map_nsmul, map_mul]
    simp only [RingHom.mapMatrix_apply, h2, Matrix.mul_smul, Matrix.smul_mul, Submonoid.coe_one]
    module
  · rw [add_mulVec, one_mulVec, smul_mulVec]
    generalize (adjoint (A l) * of C) *ᵥ v = w
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 ?_
    simp [splitForm, show (2 : ZMod 2) = 0 from rfl]

theorem finite_hasDenominator (hN : 0 < N) : {l : Leaf d | HasDenominator N l.out}.Finite := by
  by_contra h
  obtain ⟨s, hs, e⟩ := Set.Infinite.exists_subset_card_eq h ((2 * N ^ 2) ^ Fintype.card ((d ⊕ d) × (d ⊕ d)) + 1)
  have := card_le_of_hasDenominator 1 hN (s := s) fun l hl => by simpa using hs hl
  omega

variable (d) in
def exponent : ℕ := 3 * Fintype.card ((d ⊕ d) × (d ⊕ d)) + 3

theorem sum_inv_denominator_le (γ : symplecticGroup d ℚ) {s : Finset (Leaf d)}
    (h : ∀ l ∈ s, 1 < denominator (γ * l.out)) : ∑ l ∈ s, ((denominator (γ * l.out) : ℝ) ^ exponent d)⁻¹ ≤ 2⁻¹ := by
  rw [← Finset.sum_fiberwise_of_maps_to' (g := fun l : Leaf d => denominator (γ * l.out))
    (t := .Ioo 1 (s.sup (fun l => denominator (γ * l.out)) + 1))
    (fun l hl => Finset.mem_Ioo.2 ⟨h l hl, Nat.lt_succ_of_le (s.le_sup (f := fun l => denominator (γ * l.out)) hl)⟩)
    fun N => ((N : ℝ) ^ exponent d)⁻¹]
  refine (Finset.sum_le_sum (g := fun N : ℕ => 2⁻¹ * ((N : ℝ) ^ 2)⁻¹) fun N hN => ?_).trans ?_
  · have h2 : 2 ≤ N := (Finset.mem_Ioo.1 hN).1
    have := card_le_of_hasDenominator (N := N) γ (by omega) (s := {l ∈ s | denominator (γ * l.out) = N})
      fun l hl => (Finset.mem_filter.1 hl).2 ▸ hasDenominator _
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_inv, mul_inv_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity)]
    norm_cast
    have h3 : 2 * N ^ 2 ≤ N ^ 3 := pow_succ' N 2 ▸ Nat.mul_le_mul_right _ h2
    rw [exponent, pow_add N _ 3, pow_mul, mul_comm]
    exact Nat.mul_le_mul (this.trans (Nat.pow_le_pow_left h3 _)) h3
  · grw [← Finset.mul_sum, sum_Ioo_inv_sq_le]
    norm_num

end MainClauses.AnabelianReciprocity.Forms.Theta.Leaves
