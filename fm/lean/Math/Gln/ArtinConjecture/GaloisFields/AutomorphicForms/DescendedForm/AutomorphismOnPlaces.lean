import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescendedForm.ConjugateInverse

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.DescentDualInvariance
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob qN)
open ArtinGalois.Fam

theorem reverse_X_sub {R : Type*} [Field R] (x : R) : (X - C x).reverse = 1 - C x * X := by
  rw [sub_eq_add_neg, ← C_neg, Polynomial.reverse, natDegree_X_add_C, reflect_add, reflect_C,
    show (X : R[X]) = X ^ 1 from (pow_one X).symm, reflect_monomial]
  simp [revAt_le, sub_eq_add_neg]

theorem rev_prod {R : Type*} [Field R] (t : Multiset R) :
    ((t.map fun x => X - C x).prod).reverse = (t.map fun x => 1 - C x * X).prod := by
  induction t using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.map_zero, Multiset.prod_zero, ← C_1, reverse_C]
  | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, reverse_X_sub, ih,
      Multiset.map_cons, Multiset.prod_cons]

theorem prod_inv {R : Type*} [Field R] (t : Multiset R) (h : (0 : R) ∉ t) :
    (t.map fun x => 1 - C x * X).prod =
      C ((t.map fun x => -x).prod) * ((t.map (·⁻¹)).map fun x => X - C x).prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.mem_cons, not_or] at h
    have ha : a ≠ 0 := fun e => h.1 e.symm
    have e : (1 : R[X]) - C a * X = C (-a) * (X - C a⁻¹) := by
      rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ ha, C_neg, C_neg, C_1]; ring
    simp only [Multiset.map_cons, Multiset.prod_cons, ih h.2, C_mul, e]
    ring

theorem hp_inv {B : Base} {n : ℕ} {s : Multiset ℂ} (h0 : (0 : ℂ) ∉ s) (M : GL (Fin n) (Ql B.p))
    (h : hp B s = M.val.charpolyRev) : hp B (s.map (·⁻¹)) = (M⁻¹).val.charpolyRev := by
  have h0' : (0 : Ql B.p) ∉ s.map B.iC.symm := fun hh => by
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 hh
    exact h0 (by rwa [(map_eq_zero _).1 e] at hx)
  set t := s.map B.iC.symm with ht
  have hs : hp B s = (t.map fun x => 1 - C x * X).prod := by simp [hp, ht, Multiset.map_map]
  have hs' : hp B (s.map (·⁻¹)) = ((t.map (·⁻¹)).map fun x => 1 - C x * X).prod := by
    simp [hp, ht, Multiset.map_map, map_inv₀]
  have key : (M.val⁻¹).charpoly = ((t.map (·⁻¹)).map fun x => X - C x).prod := by
    have e := Matrix.charpoly_inv M.val M.isUnit
    rw [← h, hs, prod_inv t h0', show ((-1 : (Ql B.p)[X]) ^ Fintype.card (Fin n)) = C ((-1) ^ Fintype.card (Fin n)) by simp,
      ← mul_assoc, ← C_mul, ← C_mul] at e
    have hm : (((t.map (·⁻¹)).map fun x => X - C x).prod).Monic :=
      monic_multiset_prod_of_monic _ _ fun x _ => monic_X_sub_C x
    have l := congrArg Polynomial.leadingCoeff e
    rw [(Matrix.charpoly_monic _).leadingCoeff, leadingCoeff_mul, leadingCoeff_C, hm.leadingCoeff, mul_one] at l
    rw [e, ← l, C_1, one_mul]
  rw [hs', Matrix.coe_units_inv, ← Matrix.reverse_charpoly, key, rev_prod]

theorem det_eq {p n : ℕ} [Fact p.Prime] {M N : Matrix (Fin n) (Fin n) (Ql p)} (h : M.charpoly = N.charpoly) :
    M.det = N.det := by rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff, h]

theorem charpolyRev_eq_of_charpoly_eq {p n : ℕ} [Fact p.Prime] {M N : Matrix (Fin n) (Fin n) (Ql p)} (h : M.charpoly = N.charpoly) :
    M.charpolyRev = N.charpolyRev := by rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, h]

def PreservesSubfield (K : Fld) (g : AbsGaloisRat) : Prop := (∀ x ∈ K, g x ∈ K) ∧ ∀ x ∈ K, g⁻¹ x ∈ K

variable {K : Fld} [NumberField K] {g : AbsGaloisRat}

theorem PreservesSubfield.inv (h : PreservesSubfield K g) : PreservesSubfield K g⁻¹ := ⟨h.2, by simpa using h.1⟩

omit [NumberField K] in
theorem app_inv (g : AbsGaloisRat) (x : Qb) : g (g⁻¹ x) = x := by rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl

def PreservesSubfield.res (h : PreservesSubfield K g) : K ≃+* K where
  toFun x := ⟨g x, h.1 x x.2⟩
  invFun x := ⟨g⁻¹ x, h.2 x x.2⟩
  left_inv x := Subtype.ext (by simpa using app_inv g⁻¹ (x : Qb))
  right_inv x := Subtype.ext (app_inv g x)
  map_mul' x y := Subtype.ext (map_mul g (x : Qb) y)
  map_add' x y := Subtype.ext (map_add g (x : Qb) y)

def PreservesSubfield.restrictToRingOfIntegers (h : PreservesSubfield K g) : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv h.res

theorem PreservesSubfield.algebraMap_restrictToRingOfIntegers (h : PreservesSubfield K g) (a : 𝓞 K) : algebraMap (𝓞 K) Zb (h.restrictToRingOfIntegers a) = g • algebraMap (𝓞 K) Zb a :=
  Subtype.ext rfl

theorem PreservesSubfield.under_map (h : PreservesSubfield K g) (P : Ideal Zb) : (g • P).under (𝓞 K) = (P.under (𝓞 K)).map h.restrictToRingOfIntegers := by
  rw [← Ideal.comap_symm]
  ext a
  rw [Ideal.mem_under, Ideal.mem_comap, Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  conv_lhs => rw [← h.restrictToRingOfIntegers.apply_symm_apply a, h.algebraMap_restrictToRingOfIntegers, inv_smul_smul]

omit [NumberField K] in
theorem max_smul (g : AbsGaloisRat) {P : Ideal Zb} (hP : P.IsMaximal) : (g • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)

theorem PreservesSubfield.frob (h : PreservesSubfield K g) {P : Ideal Zb} {f : AbsGaloisRat} (hf : IsFrob K P f) : IsFrob K (g • P) (g * f * g⁻¹) := by
  refine ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_, fun x => ?_⟩
  · show g (f (g⁻¹ x)) = x
    rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 hf.1 _ (h.2 x hx), app_inv]
  · have e : qN K (g • P) = qN K P :=
      Nat.card_congr (Ideal.quotientEquiv _ _ h.restrictToRingOfIntegers (h.under_map P)).toEquiv.symm
    rw [e, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', ← mul_smul,
      show g⁻¹ * (g * f * g⁻¹) = f * g⁻¹ by group, mul_smul]
    exact hf.2 (g⁻¹ • x)

def PreservesSubfield.mv (_h : PreservesSubfield K g) (w : RamanujanSelberg.Pl K) : RamanujanSelberg.Pl K :=
  haveI := max_smul g (ArtinGaloisProofs.DescentsExistUnique.exists_lies w).choose_spec.1
  ArtinGaloisProofs.DescentsExistUnique.plU K (g • (ArtinGaloisProofs.DescentsExistUnique.exists_lies w).choose)

theorem PreservesSubfield.mv_lies (h : PreservesSubfield K g) {P : Ideal Zb} {w : RamanujanSelberg.Pl K} (hP : Lies P w) : Lies (g • P) (h.mv w) := by
  refine ⟨max_smul g hP.1, ?_⟩
  show _ = (g • (ArtinGaloisProofs.DescentsExistUnique.exists_lies w).choose).under (𝓞 K)
  rw [h.under_map, h.under_map, hP.2, (ArtinGaloisProofs.DescentsExistUnique.exists_lies w).choose_spec.2]

theorem PreservesSubfield.ev_mv (h : PreservesSubfield K g) {Q : RamanujanSelberg.Pl K → Prop} (hQ : ∀ᶠ w in cofinite, Q w) :
    ∀ᶠ w' : RamanujanSelberg.Pl K in cofinite, ∀ P, Lies P w' → ∀ w, Lies (g⁻¹ • P) w → Q w := by
  refine eventually_cofinite.2 (((eventually_cofinite.1 hQ).image h.mv).subset ?_)
  intro w' hw'
  by_contra hn
  refine hw' fun P hP w hw => ?_
  by_contra hq
  have l := h.mv_lies hw
  rw [smul_inv_smul] at l
  exact hn ⟨w, hq, (ArtinGaloisProofs.DescentsExistUnique.lies_unique hP l).symm⟩

end ArtinGaloisProofs.DescentDualInvariance
