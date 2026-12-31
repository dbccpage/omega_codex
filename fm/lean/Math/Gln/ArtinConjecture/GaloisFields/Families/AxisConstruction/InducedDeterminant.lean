import Gln.ArtinConjecture.GaloisFields.Families.AxisConstruction.Statements
import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.FiniteOrderCharacters
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Matrix ArtinGalois.Fam
open scoped Classical
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open ArtinGalois.Data (IndRep Cosets)
noncomputable section
namespace ArtinGaloisProofs.CentralCharacterResidue

section ultra
variable {p : ℕ} [Fact p.Prime]

theorem add_lt_one {a b : Ql p} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

theorem prod_near {ι : Type} (s : Finset ι) (u : ι → Ql p) (hu : ∀ i ∈ s, ‖u i - 1‖ < 1) :
    ‖∏ i ∈ s, u i - 1‖ < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := hu i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hu j (Finset.mem_insert_of_mem hj)
    have h3 : ‖u i‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max (u i - 1) 1
      rw [sub_add_cancel, norm_one] at this
      exact this.trans (max_le h1.le le_rfl)
    rw [Finset.prod_insert hi, show u i * ∏ j ∈ s, u j - 1 = u i * (∏ j ∈ s, u j - 1) + (u i - 1) by ring]
    refine add_lt_one ?_ h1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h3).trans_lt h2

end ultra

theorem units_odd {u : ℤˣ} {p : ℕ} (hp : Odd p) (h : u ^ p = 1) : u = 1 := by
  rcases Int.units_eq_one_or u with e | e
  · exact e
  · rw [e, hp.neg_one_pow] at h; exact absurd h (by decide)

theorem sign_add {p : ℕ} [NeZero p] (hp : Odd p) (a : ZMod p) : Equiv.Perm.sign (Equiv.addLeft a) = 1 := by
  refine units_odd hp ?_
  have h : ∀ (n : ℕ) (x : ZMod p), (Equiv.addLeft a ^ n) x = (n : ZMod p) * a + x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      rw [pow_succ, Equiv.Perm.mul_apply, ih, Equiv.coe_addLeft]
      push_cast; ring
  have e : Equiv.addLeft a ^ p = 1 := Equiv.ext fun x => by simp [h]
  rw [← map_pow, e, map_one]

theorem sign_neg {p b : ℕ} [hp : Fact p.Prime] (hb : p = 2 * b + 1) (h2 : p ≠ 2) :
    Equiv.Perm.sign (Equiv.neg (ZMod p)) = (-1) ^ b := by
  set τ := Equiv.neg (ZMod p)
  have hsq : τ ^ 2 = 1 := Equiv.ext fun x => by simp [τ, sq, Equiv.Perm.mul_apply]
  have hall : ∀ n ∈ τ.cycleType, n = 2 := fun n hn => by
    have h1 := (Equiv.Perm.dvd_of_mem_cycleType hn).trans (orderOf_dvd_of_pow_eq_one hsq)
    exact le_antisymm (Nat.le_of_dvd two_pos h1) (Equiv.Perm.two_le_of_mem_cycleType hn)
  have hc : τ.cycleType.sum = 2 * τ.cycleType.card := by
    conv_lhs => rw [Multiset.eq_replicate_of_mem hall]
    rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
  have hs : τ.support = Finset.univ.erase 0 := by
    ext x
    rw [Equiv.Perm.mem_support]
    simp only [τ, Equiv.neg_apply, Finset.mem_erase, Finset.mem_univ, and_true]
    refine not_congr ⟨fun h => ?_, fun h => by simp [h]⟩
    rw [neg_eq_iff_add_eq_zero, ← two_mul, mul_eq_zero] at h
    refine h.resolve_left fun h' => h2 ?_
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h'
    exact (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff _ _).1 this)
  have hn : τ.cycleType.sum = 2 * b := by
    rw [Equiv.Perm.sum_cycleType, hs, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  rw [Equiv.Perm.sign_of_cycleType, hn, show τ.cycleType.card = b by omega, pow_add, pow_mul]
  simp

variable {B : Base} {D : Datum B} (A : F0 D)

theorem mem_gal_base_of_mem_gal₂ {g : AbsGaloisRat} (hg : g ∈ Gal D.K) : g ∈ Gal D.F :=
  IntermediateField.fixingSubgroup_antitone D.hFK hg

theorem cc_one : A.cc 1 = 0 := ((A.hM 1).1 (one_mem _)).2

theorem omega_one : A.ω 1 = 1 := by
  have h := A.ωmul 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h
  rcases A.ωpm 1 with e | e
  · exact e
  · rw [e] at h; norm_num at h

theorem cc_eq {x y : AbsGaloisRat} (hx : x ∈ Gal D.K) (hy : y ∈ Gal D.K) :
    x⁻¹ * y ∈ Gal (D.kF ⊔ A.M) ↔ A.cc x = A.cc y := by
  have hz : x⁻¹ * y ∈ Gal D.K := mul_mem (inv_mem hx) hy
  rw [ArtinGaloisProofs.DescentMatchAlmostAll.gal_sup, A.hM]
  simp only [ArtinGaloisProofs.DescentMatchAlmostAll.mem_gal_kF_of_mem_gal_K hz, mem_gal_base_of_mem_gal₂ hz, true_and]
  have h := A.cocyc x (mem_gal_base_of_mem_gal₂ hx) (x⁻¹ * y) (mem_gal_base_of_mem_gal₂ hz)
  rw [mul_inv_cancel_left] at h
  have hne : (A.ω x : ZMod B.p) ≠ 0 := by
    rcases A.ωpm x with e | e <;> simp [e]
  rw [h, eq_comm (a := A.cc x)]
  simp [hne]

theorem det_near {g : AbsGaloisRat} (hg : g ∈ Gal D.K) :
    ‖(IndRep A.t (D.kF ⊔ A.M) (A.psiEta 1) g).val.det - (A.ω g : Ql B.p) ^ B.b‖ < 1 := by
  obtain ⟨h1, h2, h3⟩ := ArtinGaloisProofs.DescentMatchAlmostAll.cos' A
  have hinj : Function.Injective fun a => A.cc (A.t a) := fun a a' h =>
    h2 a a' ((cc_eq A (h1 a) (h1 a')).2 h)
  have hbij : Function.Bijective fun a => A.cc (A.t a) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩
  let e : Fin B.p ≃ ZMod B.p := Equiv.ofBijective _ hbij
  let π : Equiv.Perm (ZMod B.p) :=
    if A.ω g = 1 then Equiv.addLeft (A.cc g) else Equiv.addLeft (A.cc g) * Equiv.neg (ZMod B.p)
  have hπ : ∀ x, π x = A.cc g + (A.ω g : ZMod B.p) * x := fun x => by
    rcases A.ωpm g with h | h <;> simp [π, h, Equiv.Perm.mul_apply]
  let σ : Equiv.Perm (Fin B.p) := e.symm.permCongr π
  have hσ : ∀ a b, ((A.t a)⁻¹ * g * A.t b ∈ Gal (D.kF ⊔ A.M) ↔ a = σ b) := fun a b => by
    rw [mul_assoc, cc_eq A (h1 a) (mul_mem hg (h1 b)), A.cocyc g (mem_gal_base_of_mem_gal₂ hg) _ (mem_gal_base_of_mem_gal₂ (h1 b))]
    show e a = A.cc g + (A.ω g : ZMod B.p) * e b ↔ _
    rw [← hπ, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.eq_symm_apply]
  let u : Fin B.p → Ql B.p := fun b => (A.psiEta 1 ((A.t (σ b))⁻¹ * g * A.t b)).val 0 0
  have hu : ∀ b, ‖u b - 1‖ < 1 := fun b => by
    have := A.prop _ ((hσ (σ b) b).2 rfl)
    simpa [u, F0.psiEta, Matrix.mul_apply] using this
  let m : Matrix (Fin B.p) (Fin B.p) (Ql B.p) := fun a b =>
    if (A.t a)⁻¹ * g * A.t b ∈ Gal (D.kF ⊔ A.M) then (A.psiEta 1 ((A.t a)⁻¹ * g * A.t b)).val 0 0 else 0
  have hm : m = (Matrix.diagonal u).submatrix σ.symm id := by
    ext a b
    simp only [m, hσ, Matrix.submatrix_apply, id, Matrix.diagonal_apply]
    by_cases h : a = σ b
    · subst h; simp [u]
    · rw [if_neg h, if_neg fun h' => h (by rw [← h', Equiv.apply_symm_apply])]
  have hdet : m.det = ((Equiv.Perm.sign σ : ℤ) : Ql B.p) * ∏ b, u b := by
    rw [hm, Matrix.det_permute, Matrix.det_diagonal, Equiv.Perm.sign_symm]
  have hne : IsUnit m := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdet]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun b _ h => ?_)
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    · have := hu b
      simp [h] at this
  have hval : (IndRep A.t (D.kF ⊔ A.M) (A.psiEta 1) g).val = m := by
    show (if h : IsUnit m then h.unit else 1).val = m
    rw [dif_pos hne, IsUnit.unit_spec]
  have hodd : Odd B.p := ⟨B.b, B.hp⟩
  have hsign : ((Equiv.Perm.sign σ : ℤ) : Ql B.p) = (A.ω g : Ql B.p) ^ B.b := by
    rw [Equiv.Perm.sign_permCongr]
    have h2' : B.p ≠ 2 := by have := B.h7; omega
    rcases A.ωpm g with h | h
    · simp [π, h, sign_add hodd]
    · simp [π, h, sign_add hodd, sign_neg B.hp h2']
  rw [hval, hdet, hsign, ← mul_sub_one, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans_lt (prod_near _ u fun b _ => hu b)
  rcases A.ωpm g with h | h <;> simp [h]

end ArtinGaloisProofs.CentralCharacterResidue
