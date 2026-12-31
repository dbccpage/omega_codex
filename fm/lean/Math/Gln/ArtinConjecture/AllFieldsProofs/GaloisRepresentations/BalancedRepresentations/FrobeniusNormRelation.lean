import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.RelativeCharacterStatements
set_option autoImplicit false
open Polynomial
noncomputable section
namespace ArtinAllFieldsLemmas.HeckeAvatarWeights

theorem rev_X_sub_C {F : Type} [Field F] (a : F) (ha : a ≠ 0) :
    (X - C a : F[X]).reverse = C (-a) * (X - C a⁻¹) := by
  have h1 : (X - C a : F[X]) = X * 1 + C (-a) := by rw [C_neg]; ring
  rw [h1, reverse_add_C, reverse_X_mul, show (1 : F[X]) = C 1 from C_1.symm, reverse_C, natDegree_X_mul (by simp)]
  rw [natDegree_C, zero_add, pow_one, mul_sub, ← C_mul, show -a * a⁻¹ = -1 by field_simp]
  simp only [C_1, C_neg, map_one]
  ring

theorem rev_prod {F : Type} [Field F] (t : Multiset F) (ht : (0 : F) ∉ t) :
    (t.map fun a => X - C a).prod.reverse = C ((t.map fun a => -a).prod) * (t.map fun a => X - C a⁻¹).prod := by
  induction t using Multiset.induction_on with
  | empty => simpa using (reverse_C (1 : F))
  | cons b t ih =>
    have hb : b ≠ 0 := fun h => ht (h ▸ Multiset.mem_cons_self _ _)
    have ht' : (0 : F) ∉ t := fun h => ht (Multiset.mem_cons_of_mem h)
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [reverse_mul_of_domain, rev_X_sub_C b hb, ih ht', C_mul]
    ring

theorem roots_inv {F : Type} [Field F] [IsAlgClosed F] {N : ℕ} (M : GL (Fin N) F) :
    (M⁻¹ : GL (Fin N) F).val.charpoly.roots = M.val.charpoly.roots.map (·⁻¹) := by
  set A := M.val
  have hu : IsUnit A := M.isUnit
  have hd : A.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det A).1 hu |>.ne_zero
  have e0 : (M⁻¹ : GL (Fin N) F).val = A⁻¹ := Matrix.coe_units_inv M
  set s := A.charpoly.roots
  have hs : (s.map fun a => X - C a).prod = A.charpoly :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic A) IsAlgClosed.card_roots_eq_natDegree
  have h0 : (0 : F) ∉ s := by
    intro h
    have hr := (mem_roots (Matrix.charpoly_monic A).ne_zero).1 h
    apply hd
    rw [Matrix.det_eq_sign_charpoly_coeff, coeff_zero_eq_eval_zero, hr.eq_zero, mul_zero]
  have hp : (s.map fun a => -a).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨a, ha, e⟩ := Multiset.mem_map.1 h
    exact h0 (by rw [neg_eq_zero] at e; exact e ▸ ha)
  rw [e0, Matrix.charpoly_inv A hu, ← Matrix.reverse_charpoly, ← hs, rev_prod s h0,
    show ((-1 : F[X]) ^ Fintype.card (Fin N) * C (Ring.inverse A.det) * (C ((s.map fun a => -a).prod) *
      (s.map fun a => X - C a⁻¹).prod)) = C ((-1) ^ Fintype.card (Fin N) * Ring.inverse A.det * (s.map fun a => -a).prod) *
      (s.map fun a => X - C a⁻¹).prod by simp only [C_mul, C_pow, C_neg, C_1]; ring]
  rw [roots_C_mul _ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (by rw [Ring.inverse_eq_inv']; exact inv_ne_zero hd)) hp)]
  rw [show (s.map fun a => X - C a⁻¹) = ((s.map (·⁻¹)).map fun a => X - C a) by rw [Multiset.map_map]; rfl,
    roots_multiset_prod_X_sub_C]

open ArtinAllFieldsProofs.Top DworkFamily.St ArtinAllFieldsProofs.P3_11

theorem hp_roots {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {K : Fld} [NumberField K] (k : ℤ) (v : RamanujanSelberg.Pl K)
    (A : Multiset ℂ) : ((RegularReciprocity.St.heckePoly k v A).map ι.symm.toRingHom).roots =
      A.map (fun z => ι.symm ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ k * z)) := by
  rw [RegularReciprocity.St.heckePoly, Polynomial.map_multiset_prod, Multiset.map_map]
  have e : (Polynomial.map ι.symm.toRingHom ∘ fun z => X - C ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ k * z)) =
      (fun b => X - C b) ∘ (fun z => ι.symm ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ k * z)) := by
    funext z; simp
  rw [e, ← Multiset.map_map, roots_multiset_prod_X_sub_C]

theorem sq_pow (q : ℝ) (hq : 0 ≤ q) (N a : ℕ) :
    ((Real.sqrt q : ℂ) ^ ((N : ℤ) - 1 - 0)) ^ a = (q : ℂ) ^ ((a : ℂ) * ((N : ℂ) - 1) / 2) := by
  have e1 : (Real.sqrt q : ℂ) = (q : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hq]
  rw [e1, ← Complex.cpow_int_mul, ← Complex.cpow_nat_mul]
  congr 1
  push_cast; ring

theorem rep_one {p N : ℕ} [Fact p.Prime] {K : Fld} {r : Rep p N} (hr : IsRep K r) : r 1 = 1 := by
  have h := hr.1 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at h
  exact (mul_eq_left.1 h.symm)

theorem rep_inv {p N : ℕ} [Fact p.Prime] {K : Fld} {r : Rep p N} (hr : IsRep K r) {f : AbsGaloisRat} (hf : f ∈ Gal K) :
    r f = (r f⁻¹)⁻¹ := by
  have h := hr.1 f hf f⁻¹ (inv_mem hf)
  rw [mul_inv_cancel, rep_one hr] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem chr_inv {p : ℕ} [Fact p.Prime] {K : Fld} {ψ : AbsGaloisRat → (Ql p)ˣ}
    (hψ : ∀ a ∈ Gal K, ∀ b ∈ Gal K, ψ (a * b) = ψ a * ψ b) {f : AbsGaloisRat} (hf : f ∈ Gal K) : ψ f = (ψ f⁻¹)⁻¹ := by
  have h1 := hψ 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at h1
  have o : ψ 1 = 1 := mul_eq_left.1 h1.symm
  have h := hψ f hf f⁻¹ (inv_mem hf)
  rw [mul_inv_cancel, o] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem prod_smul (s : ℂ) (B : Multiset ℂ) : (B.map (fun z => s * z)).prod = s ^ B.card * B.prod := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons b t ih => simp only [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.card_cons]; ring

theorem eig_at {p N : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {K : Fld} [NumberField K] {r : Rep p N} (hr : IsRep K r)
    {ψ : AbsGaloisRat → (Ql p)ˣ} (hψ : ∀ a ∈ Gal K, ∀ b ∈ Gal K, ψ (a * b) = ψ a * ψ b) {P : Ideal Zb} {v : RamanujanSelberg.Pl K}
    {A : Multiset ℂ} (hM : RegularReciprocity.St.MatchAt ι 0 r P v A) {f : AbsGaloisRat} (hf : IsFrob K P f) {a : ℕ} {B : Multiset ℂ}
    (hB : B ≤ A) (hBc : B.card = a)
    (hx : ι (ψ f⁻¹ : Ql p) = (RamanujanSelberg.q v : ℂ) ^ ((a : ℂ) * ((N : ℂ) - 1) / 2) * B.prod) : EigProdK r ψ a f := by
  have hm := hM f hf
  have hroots : (r f).val.charpoly.roots =
      (A.map (fun z => ι.symm ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ ((N : ℤ) - 1 - 0) * z))).map (·⁻¹) := by
    rw [rep_inv hr hf.1, roots_inv, hm, hp_roots]
  refine ⟨(B.map (fun z => ι.symm ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ ((N : ℤ) - 1 - 0) * z))).map (·⁻¹), ?_, ?_, ?_⟩
  · rw [hroots]; exact Multiset.map_le_map (Multiset.map_le_map hB)
  · simp [hBc]
  · rw [Multiset.prod_map_inv', show (fun z => ι.symm ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ ((N : ℤ) - 1 - 0) * z)) =
      ι.symm ∘ (fun z => (Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ ((N : ℤ) - 1 - 0) * z) from rfl, ← Multiset.map_map,
      ← map_multiset_prod ι.symm, prod_smul, hBc, sq_pow _ (by unfold RamanujanSelberg.q; positivity), ← hx, RingEquiv.symm_apply_apply,
      chr_inv hψ hf.1, Units.val_inv_eq_inv_val]

theorem card_at {p N : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {K : Fld} [NumberField K] {r : Rep p N}
    {P : Ideal Zb} {v : RamanujanSelberg.Pl K} {A : Multiset ℂ} (hM : RegularReciprocity.St.MatchAt ι 0 r P v A) {f : AbsGaloisRat} (hf : IsFrob K P f) :
    A.card = N := by
  have h := congrArg Multiset.card (congrArg Polynomial.roots (hM f hf))
  rw [hp_roots, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin] at h
  exact h.symm

theorem det_at {p N : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {K : Fld} [NumberField K] {r : Rep p N}
    {P : Ideal Zb} {v : RamanujanSelberg.Pl K} {A : Multiset ℂ} (hM : RegularReciprocity.St.MatchAt ι 0 r P v A) {f : AbsGaloisRat} (hf : IsFrob K P f) :
    ι (r f⁻¹).val.det = ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ ((N : ℤ) - 1 - 0)) ^ N * A.prod := by
  rw [Matrix.det_eq_prod_roots_charpoly, hM f hf, hp_roots, show (fun z => ι.symm ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ ((N : ℤ) - 1 - 0) * z)) =
      ι.symm ∘ (fun z => (Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ ((N : ℤ) - 1 - 0) * z) from rfl, ← Multiset.map_map,
      ← map_multiset_prod ι.symm, RingEquiv.apply_symm_apply, prod_smul, card_at ι hM hf]

theorem norm_at {p N : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {K : Fld} [NumberField K] {r : Rep p N}
    {ψ : AbsGaloisRat → (Ql p)ˣ} {P : Ideal Zb} {v : RamanujanSelberg.Pl K} {A : Multiset ℂ} (hM : RegularReciprocity.St.MatchAt ι 0 r P v A) {f : AbsGaloisRat}
    (hf : IsFrob K P f) {a m : ℕ} (hm : 0 < m)
    (hpow : (ψ f⁻¹ : Ql p) ^ (N * m) = (r f⁻¹ : Matrix (Fin N) (Fin N) (Ql p)).det ^ (a * m)) :
    ‖ι (ψ f⁻¹ : Ql p)‖ ^ N = (‖(Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ ((N : ℤ) - 1 - 0)‖ ^ N * ‖A.prod‖) ^ a := by
  have h := congrArg (fun x => ‖ι x‖) hpow
  simp only [map_pow, norm_pow] at h
  rw [det_at ι hM hf, norm_mul, norm_pow, pow_mul, pow_mul] at h
  exact (pow_left_inj₀ (by positivity) (by positivity) hm.ne').1 h

end ArtinAllFieldsLemmas.HeckeAvatarWeights
