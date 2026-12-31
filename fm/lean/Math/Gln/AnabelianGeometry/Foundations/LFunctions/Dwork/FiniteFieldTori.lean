import Gln.AnabelianGeometry.Foundations.Statements.UnramifiedCorrespondence.ArtinHasseSeries
noncomputable section
open Classical Polynomial Fintype
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory.TorusFixedPointSum
variable (p : ℕ) [hp : Fact p.Prime] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharP Ω p]
def ff (r : ℕ) : Finset Ω := (X ^ p ^ r - X : Polynomial Ω).roots.toFinset
variable {p Ω} {r : ℕ}
omit [IsAlgClosed Ω] [CharP Ω p] in
theorem mem_finiteSubfieldFinset_iff (hr : 1 ≤ r) {x : Ω} : x ∈ ff p Ω r ↔ x ^ p ^ r = x := by
  rw [ff, Multiset.mem_toFinset, mem_roots (FiniteField.X_pow_card_pow_sub_X_ne_zero Ω (by omega) hp.out.one_lt)]
  simp [sub_eq_zero]
theorem card_finiteSubfieldFinset (hr : 1 ≤ r) : (ff p Ω r).card = p ^ r := by
  rw [ff, Multiset.toFinset_card_of_nodup (nodup_roots (galois_poly_separable p _ (dvd_pow_self p (by omega)))), IsAlgClosed.card_roots_eq_natDegree,
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq Ω (by omega) hp.out.one_lt]
theorem shift {α A : Type} [CommRing A] [IsDomain A] (s : Finset α) (e : α ≃ α) (he : ∀ x, x ∈ s ↔ e x ∈ s) (g : α → A) (c : A) (hc : c ≠ 1) (h : ∀ x, g (e x) = c * g x) :
    ∑ x ∈ s, g x = 0 := by
  have := Finset.sum_equiv e he (f := fun x => c * g x) (g := g) fun x _ => (h x).symm
  rw [← Finset.mul_sum] at this
  exact eq_zero_of_mul_eq_self_left hc this
theorem sum_pow_finiteField_units_eq_ite (hr : 1 ≤ r) {A : Type} [CommRing A] [IsDomain A] (τ : Ω →* A) (hτ : Function.Injective τ) (m : ℕ) :
    ∑ z ∈ (ff p Ω r).erase 0, τ z ^ m = if (p ^ r - 1) ∣ m then ((p ^ r - 1 : ℕ) : A) else 0 := by
  have hq : 1 < p ^ r := Nat.one_lt_pow (by omega) hp.out.one_lt
  have hm : ∀ z : Ω, z ∈ (ff p Ω r).erase 0 ↔ z ^ (p ^ r - 1) = 1 := fun z => by
    rw [Finset.mem_erase, mem_finiteSubfieldFinset_iff hr, ← pow_sub_one_mul (by omega)]
    exact ⟨fun h => (mul_eq_right₀ h.1).1 h.2, fun h => ⟨fun e => by rw [e, zero_pow (by omega)] at h; exact zero_ne_one h, by rw [h, one_mul]⟩⟩
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [Finset.sum_congr rfl (g := fun _ => 1) fun z hz => by rw [← map_pow, pow_mul, (hm z).1 hz, one_pow, map_one], Finset.sum_const,
      Finset.card_erase_of_mem ((mem_finiteSubfieldFinset_iff hr).2 (zero_pow (by omega))), card_finiteSubfieldFinset hr, nsmul_one]
  · have : NeZero ((p ^ r - 1 : ℕ) : Ω) := ⟨by rw [Nat.cast_sub hq.le]; simp [show r ≠ 0 by omega]⟩
    obtain ⟨y, hy⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ r - 1)
    refine shift _ (Equiv.mulLeft₀ y (hy.ne_zero (by omega))) (fun x => ?_) _ (τ y ^ m) (fun e => h (hy.dvd_of_pow_eq_one m (hτ (by simpa using e)))) fun x => by simp [mul_pow]
    simp only [hm, Equiv.mulLeft₀_apply, mul_pow, hy.pow_eq_one, one_mul]
theorem orth (A : Type) [Field A] [IsAlgClosed A] [CharZero A] : ∃ ψ : AddChar (WittVector p Ω) A, (∀ w, ψ (p ^ 1 • w) = 1) ∧ ∀ r, 1 ≤ r → ∃ χ : AddChar Ω A,
    (∀ a, ψ (∑ i ∈ Finset.range r, WittVector.teichmuller p (a ^ p ^ i)) = χ a) ∧ ∀ b ∈ ff p Ω r, ∀ g : Ω → A,
      ∑ y ∈ ff p Ω r, ∑ w ∈ ff p Ω r, g y * χ (w * (y - b)) = p ^ r * g b := by
  let _ := ZMod.algebra Ω p
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one (ZMod p) (one_ne_zero (α := Ω))
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot A p
  let χ : AddChar Ω A := (AddChar.zmodChar p hζ.pow_eq_one).compAddMonoidHom l.toAddMonoidHom
  have h1 : χ 1 ≠ 1 := by
    show ζ ^ (l 1).val ≠ 1
    rw [hl, ZMod.val_one, pow_one]; exact hζ.ne_one hp.out.one_lt
  clear_value χ
  refine ⟨χ.compAddMonoidHom WittVector.constantCoeff.toAddMonoidHom, fun w => ?_, fun r hr => ?_⟩
  · rw [AddChar.compAddMonoidHom_apply, map_nsmul]; simp
  let T : Ω →+ Ω := ∑ i ∈ Finset.range r, (iterateFrobenius Ω p i).toAddMonoidHom
  have hT : ∀ a, T a = ∑ i ∈ Finset.range r, a ^ p ^ i := fun a => by simp [T, iterateFrobenius_def]
  have hq : 1 < p ^ r := Nat.one_lt_pow (by omega) hp.out.one_lt
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ p ^ r - (X + C 1) : Polynomial Ω) (by
    rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_add_C, degree_X_pow]; exact_mod_cast hq), degree_X_pow]; exact_mod_cast (by omega))
  have hy' : y ^ p ^ r = y + 1 := by simpa [sub_eq_zero] using hy
  have w1 : (y ^ p - y) ^ p ^ r = y ^ p - y := by rw [sub_pow_char_pow, pow_right_comm, hy', add_pow_char]; ring
  have w2 : T (y ^ p - y) = 1 := by
    simp only [hT, sub_pow_char_pow, ← pow_mul, ← pow_succ']
    rw [Finset.sum_range_sub fun i => y ^ p ^ i, hy']; simp
  refine ⟨χ.compAddMonoidHom T, fun a => ?_, fun b hb g => ?_⟩
  · rw [AddChar.compAddMonoidHom_apply, AddChar.compAddMonoidHom_apply, hT, map_sum]; rfl
  rw [Finset.sum_eq_single_of_mem b hb fun x hx hne => ?_]
  · simp [card_finiteSubfieldFinset hr]
  have h0 := sub_ne_zero.2 hne
  refine shift _ (Equiv.addLeft ((y ^ p - y) / (x - b))) (fun w => ?_) _ _ h1 fun w => ?_
  · rw [mem_finiteSubfieldFinset_iff hr] at hb hx
    rw [mem_finiteSubfieldFinset_iff hr, mem_finiteSubfieldFinset_iff hr, Equiv.coe_addLeft, add_pow_char_pow, div_pow, w1, sub_pow_char_pow, hb, hx, add_right_inj]
  · rw [Equiv.coe_addLeft, add_mul, div_mul_cancel₀ _ h0, AddChar.map_add_eq_mul, AddChar.compAddMonoidHom_apply, w2]; ring
section
variable {F A ι ι' κ : Type} [CommRing F] [CommRing A] [Fintype ι] [Fintype ι'] [Fintype κ] [DecidableEq ι] [DecidableEq ι'] (s : Finset F)
omit [CommRing F] in
theorem sum_sum (G : (ι ⊕ ι' → F) → A) : ∑ z ∈ piFinset (fun _ => s), G z = ∑ a ∈ piFinset (fun _ => s), ∑ b ∈ piFinset (fun _ => s), G (Sum.elim a b) := by
  rw [← Finset.sum_product']
  exact Finset.sum_equiv (Equiv.sumArrowEquivProdArrow ..) (fun z => by simp) fun z _ => congrArg G (Sum.elim_comp_inl_inr z).symm
theorem tori (h0 : 0 ∈ s) (g : κ → F → A) (hg : ∀ k, g k 0 = 1) (m : κ → F) (v : κ → ι → ℕ) :
    ∑ z ∈ piFinset (fun _ => s), ∏ k, g k (m k * ∏ i, z i ^ v k i) =
      ∑ B : Finset ι, ∑ z ∈ piFinset (fun _ : B => s.erase 0), ∏ k : {k // ∀ i ∉ B, v k i = 0}, g k (m k * ∏ i, z i ^ v k i) := by
  rw [← Finset.sum_fiberwise _ fun z => Finset.univ.filter fun i => z i ≠ 0]
  refine Finset.sum_congr rfl fun B _ => Finset.sum_bij' (fun z _ i => z i) (fun z _ i => if h : i ∈ B then z ⟨i, h⟩ else 0) ?_ ?_ ?_ ?_ ?_
  · simp only [Finset.mem_filter, mem_piFinset, Finset.mem_erase]
    rintro z ⟨h, rfl⟩ i
    exact ⟨(Finset.mem_filter.1 i.2).2, h i⟩
  · simp only [Finset.mem_filter, mem_piFinset, Finset.mem_erase]
    refine fun z h => ⟨fun i => ?_, Finset.ext fun i => ?_⟩ <;> by_cases hi : i ∈ B <;> simp [hi, h, h0]
  · simp only [Finset.mem_filter]
    rintro z ⟨h, rfl⟩
    ext i; simpa using Eq.symm
  · intro z _; ext i; simp
  · simp only [Finset.mem_filter]
    rintro z ⟨h, hB⟩
    rw [← Fintype.prod_subtype_mul_prod_subtype fun k => ∀ i ∉ B, v k i = 0, Finset.prod_eq_one (f := fun k : {k // ¬ ∀ i ∉ B, v k i = 0} => _), mul_one]
    · refine Finset.prod_congr (by congr!) fun k _ => ?_
      rw [Finset.prod_coe_sort B fun i => z i ^ v k i, Finset.prod_subset B.subset_univ fun i _ hi => by rw [k.2 i hi, pow_zero]]
    · rintro ⟨k, hk⟩ -
      push Not at hk
      obtain ⟨i, a, b⟩ := hk
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [show z i = 0 by simpa [← hB] using a, zero_pow b]), mul_zero, hg]
omit [DecidableEq ι] in
theorem eval_monomial_sum_variables {σ : Type} (x : σ → F) (z : ι → F) (d : σ ⊕ ι →₀ ℕ) (c : F) : MvPolynomial.eval (Sum.elim x z) (MvPolynomial.monomial d c) =
    c * ((Finsupp.sumFinsuppEquivProdFinsupp d).1.prod fun i n => x i ^ n) * ∏ i, z i ^ d (Sum.inr i) := by
  obtain ⟨⟨u, v⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective d
  rw [Equiv.apply_symm_apply, MvPolynomial.eval_monomial, mul_assoc]
  congr 1
  refine (Finsupp.prod_sumElim u v _).trans ?_
  rw [v.prod_fintype _ (by simp)]; rfl
end
end PadicSections.G.FunctionFieldLanglands.DworkTheory.TorusFixedPointSum
