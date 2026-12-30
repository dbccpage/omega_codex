import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.PermutationCharpoly

set_option autoImplicit false

open Polynomial Matrix DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.InducedRepresentationReduction

variable {p : ℕ} [Fact p.Prime]

def integersQl (p : ℕ) [Fact p.Prime] : Subring (Ql p) where
  carrier := {x | ‖x‖ ≤ 1}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simpa using ha

def smallI (p : ℕ) [Fact p.Prime] : Ideal (integersQl p) where
  carrier := {x | ‖(x : Ql p)‖ < 1}
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, norm_mul] at *
    exact mul_lt_one_of_nonneg_of_lt_one_right c.2 (norm_nonneg _) hx

theorem norm_int_lt (k : ℤ) (hk : (p : ℤ) ∣ k) : ‖(k : Ql p)‖ < 1 := by
  rw [show (k : Ql p) = ((k : ℚ_[p]) : Ql p) by simp, PadicAlgCl.norm_extends]
  exact (Padic.norm_intCast_lt_one_iff).2 hk

theorem red_main {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n (Ql p)) (P : Matrix n n ℤ)
    (hP : IsUnit P.det) (h : ∀ x y, ‖A x y - (P x y : Ql p)‖ < 1) :
    IsUnit A ∧ ∀ i, ‖A.charpoly.coeff i‖ ≤ 1 ∧ ‖(A.charpoly - P.charpoly.map (Int.castRingHom (Ql p))).coeff i‖ < 1 := by
  have hint : ∀ k : ℤ, ‖(k : Ql p)‖ ≤ 1 := fun k => intCast_mem (integersQl p) k
  have hA : ∀ x y, A x y ∈ integersQl p := fun x y => by
    have : A x y = (A x y - (P x y : Ql p)) + (P x y : Ql p) := by ring
    rw [this]; exact add_mem (le_of_lt (h x y) : _ ≤ _) (hint _)
  let B : Matrix n n (integersQl p) := fun x y => ⟨A x y, hA x y⟩
  have hBA : B.map (integersQl p).subtype = A := by ext x y; rfl
  let φ := Ideal.Quotient.mk (smallI p)
  have hq : B.map φ = P.map (Int.castRingHom _) := by
    ext x y
    simp only [Matrix.map_apply, eq_intCast]
    rw [← map_intCast φ, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact h x y
  constructor
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    have h1 : B.det = 0 := by
      apply Subtype.ext
      have := (integersQl p).subtype.map_det B
      rw [RingHom.mapMatrix_apply, hBA, h0] at this
      exact this
    have h2 := φ.map_det B
    rw [h1, map_zero, RingHom.mapMatrix_apply, hq, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h2
    have h3 := hP.map (Int.castRingHom (integersQl p ⧸ smallI p))
    rw [← h2, isUnit_zero_iff, ← map_zero φ, ← map_one φ, Ideal.Quotient.mk_eq_mk_iff_sub_mem] at h3
    have h4 : ‖((0 - 1 : integersQl p) : Ql p)‖ < 1 := h3
    simp at h4
  · intro i
    rw [← hBA, Matrix.charpoly_map]
    have hm : B.charpoly.coeff i - ((P.charpoly.coeff i : ℤ) : integersQl p) ∈ smallI p := by
      rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
      change φ _ = φ _
      rw [map_intCast, ← Polynomial.coeff_map, ← Matrix.charpoly_map, hq, Matrix.charpoly_map, Polynomial.coeff_map, eq_intCast]
    refine ⟨?_, ?_⟩
    · rw [Polynomial.coeff_map]; exact (B.charpoly.coeff i).2
    · simp only [coeff_sub, Polynomial.coeff_map, eq_intCast]
      simpa using (show ‖((B.charpoly.coeff i - ((P.charpoly.coeff i : ℤ) : integersQl p) : integersQl p) : Ql p)‖ < 1 from hm)

theorem gal_sup (F F' : Fld) (g : AbsGaloisRat) : g ∈ Gal (F ⊔ F') ↔ g ∈ Gal F ∧ g ∈ Gal F' := by
  change g ∈ (F ⊔ F').fixingSubgroup ↔ _
  rw [IntermediateField.fixingSubgroup_sup]; exact Iff.rfl

theorem gal_anti {F F' : Fld} (h : F ≤ F') {g : AbsGaloisRat} (hg : g ∈ Gal F') : g ∈ Gal F :=
  IntermediateField.fixingSubgroup_antitone h hg

end ArtinGaloisProofs.InducedRepresentationReduction

open ArtinGaloisProofs.InducedRepresentationReduction in
theorem ArtinGalois.BNodes.seedRed_holds : ArtinGalois.BNodes.SeedRed := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 g hg
  classical
  have hkp : ∀ x ∈ Gal d7.kk, x ∈ Gal d2.kp := fun x hx =>
    gal_anti ((d7.st2.1.1.trans le_sup_left).trans le_sup_right : d2.kp ≤ d7.kk) hx
  have hω : ∀ x, d2.ω x = 1 ∨ d2.ω x = -1 := fun x => by
    unfold I2.ω quad; split <;> simp
  have hωz : ∀ x, ((d2.ω x : ZMod p)) * (d2.ω x : ZMod p) = 1 := fun x => by
    rcases hω x with h | h <;> simp [h]
  have hcos := d8.cos
  obtain ⟨hs, hinj, -⟩ := hcos
  have key : ∀ h ∈ Gal d7.kk, ∀ a, (d8.s a)⁻¹ * h ∈ Gal d7.frakKCompositumM ↔ d6.c h = d6.c (d8.s a) := by
    intro h hh a
    have hm : (d8.s a)⁻¹ * h ∈ Gal d7.kk := mul_mem (inv_mem (hs a)) hh
    have hc := d6.cocyc _ (hkp _ (hs a)) _ (hkp _ hm)
    rw [mul_inv_cancel_left] at hc
    simp only [I7.frakKCompositumM, gal_sup, d6.hM, hm, hkp _ hm, true_and]
    constructor
    · intro h0; simpa [h0] using hc
    · intro h0
      rw [h0, left_eq_add] at hc
      exact (IsUnit.of_mul_eq_one _ (hωz _)).mul_right_eq_zero.1 hc
  have cinj : Function.Injective fun a => d6.c (d8.s a) := fun a a' haa =>
    hinj a a' ((key _ (hs a') a).2 haa.symm)
  let E : Fin p ≃ ZMod p := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨cinj, by simp⟩)
  let A : Matrix (Fin p) (Fin p) (Ql p) := fun a b =>
    if (d8.s a)⁻¹ * g * d8.s b ∈ Gal d7.frakKCompositumM then (d8.ψ ((d8.s a)⁻¹ * g * d8.s b)).val 0 0 else 0
  let A' := Matrix.reindex E E A
  let e : ZMod p := (d2.ω g : ZMod p)
  have hclose : ∀ x y, ‖A' x y - ((pm ℤ e (d6.c g)) x y : Ql p)‖ < 1 := by
    intro x y
    obtain ⟨a, rfl⟩ := E.surjective x
    obtain ⟨b, rfl⟩ := E.surjective y
    have hc : d6.c (g * d8.s b) = d6.c g + e * d6.c (d8.s b) := d6.cocyc _ (hkp _ hg) _ (hkp _ (hs b))
    have hiff : (d8.s a)⁻¹ * g * d8.s b ∈ Gal d7.frakKCompositumM ↔ E a = d6.c g + e * E b := by
      rw [mul_assoc, key _ (mul_mem hg (hs b)) a, hc]
      exact eq_comm
    change ‖A (E.symm (E a)) (E.symm (E b)) - ((if E a = d6.c g + e * E b then (1 : ℤ) else 0 : ℤ) : Ql p)‖ < 1
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simp only [A]
    by_cases hx : E a = d6.c g + e * E b
    · rw [if_pos hx, if_pos (hiff.2 hx), Int.cast_one]
      exact d8.hψ.2.1 _ (hiff.2 hx)
    · rw [if_neg hx, if_neg (mt hiff.1 hx)]; simp
  obtain ⟨hu, hco⟩ := red_main A' (pm ℤ e (d6.c g)) (isUnit_det_pm _ _ (hωz g)) hclose
  have huA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢
    rwa [Matrix.det_reindex_self] at hu
  have hr : (d8.r0 g).val = A := by
    unfold I8.r0 IndRep
    simp only
    rw [dif_pos]
    · exact huA.unit_spec
  intro i
  rw [hr, ← Matrix.charpoly_reindex E A]
  refine ⟨(hco i).1, ?_⟩
  have hq : d3.residualCharpoly g = ((X - 1) ^ (d3.b + 1) * (X - C (d2.ω g)) ^ d3.b : ℤ[X]).map (Int.castRingHom (Ql p)) := by
    simp [I3.residualCharpoly]
  have h2 : p ≠ 2 := by have := d3.ge7; omega
  have hk := norm_int_lt (p := p) _ (charpoly_key d3.b d3.hb h2 (d2.ω g) (hω g) (d6.c g) i)
  have he : (A'.charpoly - d3.residualCharpoly g).coeff i =
      (A'.charpoly - (pm ℤ e (d6.c g)).charpoly.map (Int.castRingHom (Ql p))).coeff i +
      ((((pm ℤ e (d6.c g)).charpoly - (X - 1) ^ (d3.b + 1) * (X - C (d2.ω g)) ^ d3.b).coeff i : ℤ) : Ql p) := by
    rw [hq]; simp only [coeff_sub, Polynomial.coeff_map, eq_intCast, Int.cast_sub]; ring
  change ‖(A'.charpoly - d3.residualCharpoly g).coeff i‖ < 1
  rw [he]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hco i).2 hk)
