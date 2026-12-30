import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.GroupRing
noncomputable section
namespace ArtinSoluble.G.Descent
open Matrix Charts IsLocalRing
set_option linter.unusedSectionVars false
variable {ι O S : Type} [CommRing O] [CommRing S] [Fintype ι] [DecidableEq ι]

structure Sol (r : ℕ) (Rel : ι → ι → ι → ι → Prop) (A : Bool → Finset ι → S) (M : Pair ι S) : Prop where
  skew : ∀ e, IsSkew id (M e)
  inv : ∀ e a b a' b', Rel a b a' b' → M e a' b' = M e a b
  poly : ∀ e J, pminor (M e) J = A e J
  rank : ∀ a b : Fin r → ι, IsUnit ((diff M).submatrix a b).det → defect (diff M) a b = 0

theorem diff_map (f : O →+* S) (M : Pair ι O) : diff (fun e => (M e).map f) = (diff M).map f := by ext; simp [diff]

variable {r : ℕ} {Rel : ι → ι → ι → ι → Prop} {A : Bool → Finset ι → O}

theorem Sol.of_maps {M : Pair ι O} (h : ∀ x : O, x ≠ 0 → ∃ (S : Type) (_ : CommRing S) (f : O →+* S), f x ≠ 0 ∧
    Sol r Rel (fun e J => f (A e J)) fun e => (M e).map f) : Sol r Rel A M := by
  have key {x y : O} (H : ∀ (S : Type) [CommRing S] (f : O →+* S), Sol r Rel (fun e J => f (A e J)) (fun e => (M e).map f) → f x = f y) : x = y := by
    by_contra n
    obtain ⟨S, _, f, ne, s⟩ := h _ (sub_ne_zero.2 n)
    exact ne (by rw [map_sub, H S f s, sub_self])
  refine ⟨fun e i j => key fun S _ f s => by simpa using s.skew e i j, fun e a b a' b' r => key fun S _ f s => s.inv e _ _ _ _ r,
    fun e J => key fun S _ f s => (principalMinor_map₂ ..).symm.trans (s.poly e J), fun a b u => Matrix.ext fun i j => key fun S _ f s => ?_⟩
  have := s.rank a b (by rw [diff_map]; have := u.map f; rwa [RingHom.map_det] at this)
  rw [diff_map, defect_map] at this
  simpa using congr($this i j)

theorem exists_sol (π : O) (sq : ∀ x : O, ∃ y, y ^ 2 = x) (sep : ∀ x : O, x ≠ 0 → ∃ k, ¬ π ^ k ∣ x)
    (h : ∀ k, ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W) (g : O →+* W) (M : Pair ι W), (∀ a b, g a ∣ g b → a ∣ b) ∧
      ∀ (S : Type) [CommRing S] (f : W →+* S), f (g π) ^ k = 0 → Sol r Rel (fun e J => f (g (A e J))) fun e => (M e).map f) :
    ∃ M, Sol r Rel A M := by
  choose s hs using fun e i j => sq (if i = j then A e {i} ^ 2 else br (A e) i j)
  let N (ε : Bool → ι → ι → Bool) : Pair ι O := fun e => of fun i j => cond (ε e i j) (s e i j) (-s e i j)
  have (k : ℕ) : ∃ (ε : _) (S : Type) (_ : CommRing S) (f : O →+* S), (∀ x, f x = 0 → π ^ k ∣ x) ∧
      Sol r Rel (fun e J => f (A e J)) fun e => (N ε e).map f := by
    obtain ⟨W, _, _, _, g, M, hg, H⟩ := h (k * 2)
    have this (e i j) : ∃ ε : Bool, g π ^ k ∣ M e i j - g (cond ε (s e i j) (-s e i j)) := by
      have : (g π ^ k) ^ 2 ∣ (M e i j - g (s e i j)) * (M e i j - g (-s e i j)) := by
        rw [← pow_mul, ← Ideal.Quotient.eq_zero_iff_dvd]
        have S := H _ (Ideal.Quotient.mk (.span {g π ^ (k * 2)})) (by rw [← map_pow (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_dvd])
        generalize Ideal.Quotient.mk (.span {g π ^ (k * 2)}) = f at S ⊢
        have h0 := congrArg (fun x => f (g x)) (hs e i j)
        split_ifs at h0 with n <;> simp only [br, map_pow, map_mul, map_sub, map_neg, ← S.poly] at h0 ⊢
        · subst n; rw [principalMinor_singleton, map_apply] at h0; linear_combination -h0
        · have h1 := h0.trans (bracket_principalMinor _ n)
          have h2 := S.skew e i j
          simp only [map_apply, id] at h1 h2
          linear_combination -h1 + f (M e i j) * h2
      rcases ValuationRing.dvd_total (M e i j - g (s e i j)) (M e i j - g (-s e i j)) with d | d
      · exact ⟨false, (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 (this.trans (by rw [pow_two]; exact mul_dvd_mul_right d _))⟩
      · exact ⟨true, (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 (this.trans (by rw [pow_two]; exact mul_dvd_mul_left _ d))⟩
    choose ε hε using this
    refine ⟨ε, _, inferInstance, (Ideal.Quotient.mk (.span {g π ^ k})).comp g, fun x hx => hg _ _ ?_, ?_⟩
    · rw [map_pow]; exact (Ideal.Quotient.eq_zero_iff_dvd _ _).1 hx
    have := H _ (Ideal.Quotient.mk (.span {g π ^ k})) (by rw [← map_pow (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_dvd]; exact pow_dvd_pow _ (by omega))
    have e (e) : (M e).map (Ideal.Quotient.mk (.span {g π ^ k})) = (N ε e).map ((Ideal.Quotient.mk (.span {g π ^ k})).comp g) :=
      Matrix.ext fun i j => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (hε e i j))
    simp only [e] at this; exact this
  choose ε hε using this
  obtain ⟨e, he⟩ := Finite.exists_infinite_fiber ε
  refine ⟨N e, .of_maps fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := sep x hx
  obtain ⟨l, rfl, hl⟩ := (Set.infinite_coe_iff.1 he).exists_gt k
  obtain ⟨S, _, f, hf, s⟩ := hε l
  exact ⟨S, _, f, fun z => hk ((pow_dvd_pow _ hl.le).trans (hf x z)), s⟩

theorem exists_valuation {B : Type} [CommRing B] (P Q : Ideal B) [P.IsPrime] (le : P ≤ Q) (hQ : Q ≠ ⊤) :
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W) (g : B →+* W), (∀ x, g x = 0 → x ∈ P) ∧ ∀ x ∈ Q, ¬ IsUnit (g x) := by
  let f := algebraMap B P.ResidueField
  obtain ⟨W, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (Q.map f.rangeRestrict) fun e => hQ (by
    have := Ideal.comap_map_of_surjective' _ f.rangeRestrict_surjective Q
    rwa [e, RingHom.ker_rangeRestrict, Ideal.ker_algebraMap_residueField, sup_eq_left.2 le, eq_comm] at this)
  refine ⟨W, inferInstance, inferInstance, inferInstance, f.codRestrict W fun x => h1 ⟨x, rfl⟩,
    fun x hx => Ideal.algebraMap_residueField_eq_zero.1 (congrArg Subtype.val hx), fun x hx => ?_⟩
  exact ValuationSubring.coe_mem_nonunits_iff.1 (h2 ⟨_, Ideal.mem_map_of_mem _ hx, rfl⟩)

open TensorProduct in
theorem amalgam {R V : Type} [CommRing R] [IsDomain R] [ValuationRing R] [IsDomain O] [ValuationRing O] [CommRing V] [IsDomain V] [IsLocalRing V]
    (j : R →+* O) (f : R →+* V) (hf : Function.Injective f) (lf : IsLocalHom f) :
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W) (g : O →+* W) (h : V →+* W),
      (∀ a b, g a ∣ g b → a ∣ b) ∧ ∀ x, h (f x) = g (j x) := by
  algebraize [j, f]
  have : FaithfulSMul R V := (faithfulSMul_iff_algebraMap_injective R V).2 hf
  have : IsLocalHom (algebraMap R V) := lf
  have : Module.Flat R V := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 (Submodule.isTorsionFree_iff_torsion_eq_bot.1
    (Module.isTorsionFree_iff_algebraMap_injective.2 hf))
  have : Module.FaithfullyFlat R V := .of_flat_of_isLocalHom
  obtain ⟨Q, _, hQ⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := O ⊗[R] V) (maximalIdeal O)
  obtain ⟨P, le, _, hP⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal O)) (q := maximalIdeal O) Q bot_le
  obtain ⟨W, _, _, _, g, h1, h2⟩ := exists_valuation P Q le Ideal.IsPrime.ne_top'
  refine ⟨W, _, inferInstance, inferInstance, g.comp (algebraMap O _), g.comp Algebra.TensorProduct.includeRight.toRingHom, fun a b d => ?_,
    fun x => congrArg g ((Algebra.TensorProduct.includeRight (A := O) (B := V)).commutes x)⟩
  obtain rfl | b0 := eq_or_ne b 0
  · simp
  obtain h | ⟨c, rfl⟩ := ValuationRing.dvd_total a b
  · exact h
  obtain ⟨u, hu⟩ := d
  simp only [RingHom.comp_apply, map_mul] at hu
  refine (IsUnit.mul_right_dvd (not_not.1 fun n => h2 _ ((Ideal.mem_of_liesOver Q (maximalIdeal O) c).1 n) (.of_mul_eq_one u ?_))).2 dvd_rfl
  exact mul_left_cancel₀ (fun z => b0 ((Ideal.mem_of_liesOver P ⊥ b).2 (h1 _ z))) (by linear_combination -hu)

end ArtinSoluble.G.Descent
