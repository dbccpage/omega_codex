import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.F8T_tower
open ArtinGalois.Fam

theorem coeff_rev {R : Type} [CommRing R] (b : Multiset R) :
    ∀ j, ((b.map fun y => 1 - C y * X).prod).coeff j = (-1) ^ j * b.esymm j := by
  induction b using Multiset.induction with
  | empty =>
    intro j
    cases j <;> simp [Multiset.esymm, coeff_one, Multiset.powersetCard_zero_right]
  | cons y b ih =>
    intro j
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul]
    cases j with
    | zero => rw [ih]; simp [Multiset.esymm]
    | succ j =>
      rw [coeff_X_mul, ih, ih]
      simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
        Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]
      ring

theorem esymm_map {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (b : Multiset R) (j : ℕ) :
    (b.map g).esymm j = g (b.esymm j) := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, map_multiset_sum]
  exact congrArg _ (Multiset.map_congr rfl fun s _ => (map_multiset_prod g s).symm)

theorem esymm_smul {R : Type} [CommRing R] (b : Multiset R) (c : R) (j : ℕ) :
    (b.map (· * c)).esymm j = b.esymm j * c ^ j := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, ← Multiset.sum_map_mul_right]
  refine congrArg _ (Multiset.map_congr rfl fun s hs => ?_)
  rw [Function.comp_apply, Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate,
    (Multiset.mem_powersetCard.1 hs).2]

theorem power_poly (n d i : ℕ) : ∃ Q : MvPolynomial ℕ ℤ, ∀ {R : Type} [CommRing R] (b : Multiset R),
    b.card = n → MvPolynomial.aeval (fun j => ((b.map fun y => 1 - C y * X).prod).coeff j) Q = (b.map (· ^ d)).esymm i := by
  let p : MvPolynomial (Fin n) ℤ := MvPolynomial.aeval (fun j => MvPolynomial.X j ^ d) (MvPolynomial.esymm (Fin n) ℤ i)
  have hp : p.IsSymmetric := fun e => by
    have h1 : ((MvPolynomial.rename e).comp (MvPolynomial.aeval fun j => MvPolynomial.X j ^ d) :
        MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ) =
        (MvPolynomial.aeval fun j => MvPolynomial.X j ^ d).comp (MvPolynomial.rename e) :=
      MvPolynomial.algHom_ext fun j => by simp
    simp only [p]
    rw [← AlgHom.comp_apply, h1, AlgHom.comp_apply, MvPolynomial.esymm_isSymmetric (Fin n) ℤ i e]
  obtain ⟨Q0, hQ0⟩ := MvPolynomial.esymmAlgHom_fin_surjective ℤ (le_refl n) ⟨p, hp⟩
  refine ⟨MvPolynomial.aeval (fun j : Fin n => MvPolynomial.C ((-1) ^ ((j : ℕ) + 1)) * MvPolynomial.X ((j : ℕ) + 1)) Q0,
    fun {R} _ b hb => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : Fin n → R, b = (Finset.univ : Finset (Fin n)).val.map y := by
    obtain ⟨l, rfl⟩ : ∃ l : List R, (l : Multiset R) = b := ⟨_, b.coe_toList⟩
    rw [Multiset.coe_card] at hb
    exact ⟨fun j => l.get (j.cast hb.symm), by subst hb; rw [Fin.univ_val_map]; simp⟩
  have hQ : MvPolynomial.aeval y p =
      MvPolynomial.aeval (fun j : Fin n => ((Finset.univ : Finset (Fin n)).val.map y).esymm ((j : ℕ) + 1)) Q0 := by
    have e0 : (MvPolynomial.esymmAlgHom (Fin n) ℤ n Q0).1 = p := congrArg Subtype.val hQ0
    rw [← e0, MvPolynomial.esymmAlgHom_apply, MvPolynomial.comp_aeval_apply]
    simp only [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  rw [MvPolynomial.comp_aeval_apply]
  simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, coeff_rev, map_pow, map_neg, map_one, ← mul_assoc,
    ← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [← hQ, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_esymm_eq_multiset_esymm, Multiset.map_map]
  simp [Function.comp_def]

theorem test_poly (B : Base) (n d i : ℕ) : ∃ Q : MvPolynomial ℕ ℤ, ∀ a : Multiset ℂ, a.card = n →
    (MvPolynomial.aeval (fun j => (hp B a).coeff j) Q ≠ 0 ↔ (a.map (· ^ d)).esymm i ≠ 0) := by
  obtain ⟨Q, hQ⟩ := power_poly n d i
  refine ⟨Q, fun a ha => ?_⟩
  have h := hQ (a.map B.iC.symm.toRingHom) (by simpa using ha)
  have e : (a.map B.iC.symm.toRingHom).map (· ^ d) = (a.map (· ^ d)).map B.iC.symm.toRingHom := by
    simp [Multiset.map_map, Function.comp_def]
  rw [e, esymm_map] at h
  have e2 : hp B a = ((a.map B.iC.symm.toRingHom).map fun y => 1 - C y * X).prod := by
    simp [hp, Multiset.map_map, Function.comp_def]
  rw [e2]
  have h' : ∀ z : DworkFamily.St.Ql B.p, z = B.iC.symm.toRingHom ((a.map (· ^ d)).esymm i) → (z ≠ 0 ↔ (a.map (· ^ d)).esymm i ≠ 0) := fun z hz => hz ▸ map_ne_zero_iff _ B.iC.symm.injective
  apply h'
  convert h using 4
  simp only [MvPolynomial.aeval_def]
  congr 1

end ArtinGaloisProofs.F8T_tower
end
