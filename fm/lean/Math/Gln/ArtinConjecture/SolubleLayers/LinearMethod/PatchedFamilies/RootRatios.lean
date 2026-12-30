import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
namespace ArtinSoluble.L.PatchedFamilies.Rat
open Polynomial
variable {S T I Ω : Type} [CommRing S] [CommRing T] [CommRing I] [Field Ω]

theorem exists_ext [IsAlgClosed Ω] [Algebra S T] [Algebra.IsIntegral S T] (inj : Function.Injective (algebraMap S T)) (x : S →+* Ω) :
    ∃ y : T →+* Ω, y.comp (algebraMap S T) = x := by
  have := RingHom.ker_isPrime x
  obtain ⟨Q, -, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker x) (⊥ : Ideal T) (Ideal.comap_bot_le_of_injective _ inj)
  have : Q.LiesOver (RingHom.ker x) := ⟨e.symm⟩
  let _ := x.kerLift.toAlgebra
  have : Module.IsTorsionFree (S ⧸ RingHom.ker x) Ω := Module.isTorsionFree_iff_algebraMap_injective.2 x.kerLift_injective
  have := Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective (S ⧸ RingHom.ker x) (T ⧸ Q))
  have : Algebra.IsIntegral (S ⧸ RingHom.ker x) (T ⧸ Q) := .tower_top S
  have := this.isAlgebraic
  have y : T ⧸ Q →ₐ[S ⧸ RingHom.ker x] Ω := IsAlgClosed.lift
  exact ⟨y.toRingHom.comp (Ideal.Quotient.mk Q), RingHom.ext fun s => y.commutes (Ideal.Quotient.mk _ s)⟩

theorem exists_split [IsDomain T] {P : T[X]} (h : P.coeff 0 = 1) : ∃ (U : Type) (_ : CommRing U) (_ : IsDomain U) (_ : Algebra T U)
    (_ : Algebra.IsIntegral T U) (β : Fin P.natDegree → U), Function.Injective (algebraMap T U) ∧ (∀ i, β i ≠ 0) ∧
      P.map (algebraMap T U) = ∏ i, (1 - C (β i) * X) := by
  obtain ⟨L, _, _, _, inj⟩ : ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra T L), Function.Injective (algebraMap T L) :=
    ⟨AlgebraicClosure (FractionRing T), _, inferInstance, inferInstance, (algebraMap (FractionRing T) _).injective.comp (IsFractionRing.injective T _)⟩
  obtain ⟨a, r, e⟩ : ∃ (a : L) (r : Fin P.natDegree → L), P.map (algebraMap T L) = C a * ∏ i, (X - C (r i)) := by
    have s := IsAlgClosed.splits (P.map (algebraMap T L))
    rw [← natDegree_map_eq_of_injective inj, s.natDegree_eq_card_roots, ← Multiset.length_toList]
    exact ⟨_, fun i => (P.map _).roots.toList[i.1], s.eq_prod_roots.trans (congrArg _ (by rw [Fin.prod_univ_fun_getElem _ (X - C ·)]; simp))⟩
  have one : 1 = a * ∏ i, -r i := by simpa [h, coeff_zero_prod] using congrArg (coeff · 0) e
  have ne (i) : r i ≠ 0 := neg_ne_zero.1 (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one one.symm) i (by simp))
  refine ⟨integralClosure T L, _, inferInstance, _, inferInstance, fun i => ⟨(r i)⁻¹, P.reverse, ?_, ?_⟩, fun _ _ e => inj (congrArg Subtype.val e),
    fun i e => inv_ne_zero (ne i) (congrArg Subtype.val e), map_injective (algebraMap _ L) Subtype.val_injective ?_⟩
  · rw [Monic, reverse_leadingCoeff, trailingCoeff_eq_coeff_zero (by simp [h]), h]
  · have := invertibleOfNonzero (ne i)
    rw [← invOf_eq_inv, eval₂_reverse_eq_zero_iff, ← eval_map, e]
    simp [eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  refine ((map_map ..).trans e).trans ?_
  rw [Polynomial.map_prod]
  conv_lhs => rw [ eq_inv_of_mul_eq_one_left one.symm, ← Finset.prod_inv_distrib, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Eq.trans (b := 1 - C (r i)⁻¹ * X) (Polynomial.funext fun x => by have := ne i; simp; field_simp; ring)
    (by rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C, map_X]; rfl)

theorem pairwise_of {m n} {α : Fin m → Ω} {β : Fin n → Ω} (a : ∀ i, α i ≠ 0) (b : ∀ i, β i ≠ 0) (e : ∏ i, (1 - C (α i) * X) = ∏ i, (1 - C (β i) * X))
    {F : Set Ω} (h : Pairwise fun i j => α i / α j ∉ F) : Pairwise fun i j => β i / β j ∉ F := by
  have r {n} {α : Fin n → Ω} (a : ∀ i, α i ≠ 0) : (∏ i, (1 - C (α i) * X)).roots.map (·⁻¹) = (List.ofFn α : Multiset Ω) := by
    have k (i) : (1 - C (α i) * X).roots = {(α i)⁻¹} := by rw [← roots_neg, neg_sub, ← C_1, roots_C_mul_X_sub_C _ (a i), mul_one]
    rw [roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ z => by simpa [z] using k i)]
    simp only [k, Multiset.bind_singleton, Multiset.map_map, Function.comp, inv_inv]; simp
  have := (Multiset.coe_eq_coe.1 ((r a).symm.trans (e ▸ r b))).pairwise (R := fun x y => x / y ∉ F ∧ y / x ∉ F)
    (List.pairwise_ofFn.2 fun _ _ l => ⟨h l.ne, h l.ne'⟩) And.symm
  rw [List.pairwise_ofFn] at this
  exact fun i j n => n.lt_or_gt.elim (this · |>.1) (this · |>.2)

variable (Ω) in
theorem common [IsDomain I] [IsIntegrallyClosed I] [CharZero I] (r : I →+* I) (idem : ∀ a, r (r a) = r a) (M : I[X]) {Z : ℤ[X]} (hZ : Z.Monic) :
    ∃ d ≠ 0, ∀ (x : I →+* Ω) z, x d ≠ 0 → aeval z Z = 0 → M.eval₂ x z = 0 → (M.map r).eval₂ x z = 0 := by
  classical
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra I K), IsFractionRing I K := ⟨FractionRing I, inferInstance, inferInstance, inferInstance⟩
  have inj := IsFractionRing.injective I K
  obtain ⟨g, m, d₁, d₂, a, b, e⟩ : ∃ g : K[X], g.Monic ∧ g ∣ M.map (algebraMap _ _) ∧ g ∣ Z.map (algebraMap _ _) ∧
      ∃ a b, g = M.map (algebraMap _ _) * a + Z.map (algebraMap _ _) * b :=
    ⟨gcd (M.map (algebraMap I K)) (Z.map (algebraMap ℤ K)), by rw [← normalize_gcd]; exact monic_normalize (gcd_ne_zero_of_right (hZ.map _).ne_zero), gcd_dvd_left _ _, gcd_dvd_right _ _, exists_gcd_eq_mul_add_mul _ _⟩
  have int := isIntegral_coeff_of_dvd Z g hZ m d₂
  obtain ⟨g, rfl⟩ := (mem_lifts (f := algebraMap I K) g).1 ((lifts_iff_coeff_lifts g).2 fun i => IsIntegrallyClosed.isIntegral_iff.1 (int i).tower_top)
  have fix : g.map r = g := Polynomial.ext fun i => by
    have k := int i
    rw [coeff_map, CompatibilityTheory.isIntegral_algebraMap_iff inj] at k
    rw [coeff_map, ← sub_eq_zero]
    by_contra ne
    obtain ⟨n, n0, d⟩ := ((k.map r.toIntAlgHom).sub k).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ne)
    simpa [idem, n0] using _root_.map_dvd r d
  let _ := Polynomial.algebra I K
  have := Polynomial.isLocalization (nonZeroDivisors I) K
  obtain ⟨a', b', ⟨_, d, d0, rfl⟩, ha, hb⟩ := IsLocalization.surj₂ ((nonZeroDivisors I).map C) K[X] a b
  have e : C d * g = M * a' + Z.map (algebraMap _ _) * b' := map_injective _ inj (by
    simp only [algebraMap_def, coe_mapRingHom] at ha hb
    simp only [Polynomial.map_mul, Polynomial.map_add, ← ha, ← hb, e, map_map, ← IsScalarTower.algebraMap_eq]; ring)
  refine ⟨d, nonZeroDivisors.ne_zero d0, fun x z n h k => eval₂_eq_zero_of_dvd_of_eval₂_eq_zero x z
    (Polynomial.map_dvd r ((map_dvd_map _ inj (inj.monic_map_iff.2 m)).1 d₁)) ?_⟩
  have := congrArg (eval₂ x z) e
  rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_map, RingHom.ext_int (x.comp _) (algebraMap _ _), ← aeval_def] at this
  simpa [fix, h, k, n] using this

theorem norm_le {F : Type} [NormedField F] [IsUltrametricDist F] [Algebra S T] [Algebra.IsIntegral S T] (y : T →+* F)
    (h : ∀ s, ‖y (algebraMap S T s)‖ ≤ 1) (t) : ‖y t‖ ≤ 1 :=
  (Valuation.integer.integers (NormedField.valuation (K := F))).mem_of_integral
    ((Algebra.IsIntegral.isIntegral (R := S) t).map_of_comp_eq ((y.comp (algebraMap S T)).codRestrict (NormedField.valuation (K := F)).integer h) y rfl)

variable {F : Type} [NormedField F] [IsUltrametricDist F] [IsAlgClosed F] {p : ℕ}

theorem ratios [IsDomain T] [Algebra S T] [Algebra.IsIntegral S T] (p0 : (p : F) ≠ 0) (p1 : ‖(p : F)‖ < 1) (ι : F →+* Ω) {P : T[X]} (h0 : P.coeff 0 = 1) {m : ℕ}
    (lead : P.leadingCoeff ∣ p ^ m) (e : S →+* S) (ε : S →+* F)
    (ax : ∀ A : Set F, A.Finite → ∃ x : T →+* F, (∀ s, x (algebraMap S T (e s)) = ε s) ∧ ∃ (d : ℕ) (α : Fin d → F), (∀ i, α i ≠ 0) ∧
      P.map x = ∏ i, (1 - C (α i) * X) ∧ Pairwise fun i j => α i / α j ∉ A) :
    ∃ h : T, h ≠ 0 ∧ ∀ (I : Type) [CommRing I] [IsDomain I] [IsIntegrallyClosed I] [CharZero I] (j : S →+* I) (r : I →+* I), (∀ a, r (r a) = r a) →
      r.comp j = j.comp e → ∀ f : ℕ, 0 < f → ∃ d ≠ 0, ∀ (x : T →+* F) (x' : I →+* Ω), (∀ t, ‖x t‖ ≤ 1) → (∀ s, x' (j s) = ι (x (algebraMap S T s))) →
        x h ≠ 0 → x' d ≠ 0 → ∃ α : Fin P.natDegree → F, (∀ i, α i ≠ 0) ∧ P.map x = ∏ i, (1 - C (α i) * X) ∧
          Pairwise fun i j => ∀ k : ℤ, (α i / α j) ^ f ≠ (p : F) ^ k := by
  obtain ⟨U, _, _, _, _, β, inj, β0, split⟩ := exists_split h0
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (algebraMap T U).comp (algebraMap S T) := ⟨_, rfl⟩
  have int : σ.IsIntegral := hσ ▸ RingHom.IsIntegral.trans _ _ Algebra.IsIntegral.isIntegral Algebra.IsIntegral.isIntegral
  have dv (i) : β i ∣ p ^ m := by
    have := leadingCoeff_dvd_leadingCoeff ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans split.symm.dvd)
    rw [leadingCoeff_map_of_injective inj, show 1 - C (β i) * X = C (-β i) * X + C 1 by simp; ring, leadingCoeff_linear (neg_ne_zero.2 (β0 i))] at this
    simpa using this.trans (_root_.map_dvd _ lead)
  choose γ hγ using dv
  have mul (y : U →+* F) (i) : (p : F) ^ m = y (β i) * y (γ i) := by simpa using congrArg y (hγ i)
  have ne (y : U →+* F) (i) : y (β i) ≠ 0 := left_ne_zero_of_mul (mul y i ▸ pow_ne_zero m p0)
  have rat (y : U →+* F) (i j) : y (β i * γ j) = p ^ m * (y (β i) / y (β j)) := by have := ne y j; rw [map_mul, mul y j]; field_simp
  have sp (y : U →+* F) : P.map (y.comp (algebraMap T U)) = ∏ i, (1 - C (y (β i)) * X) := by simp [← map_map, split, Polynomial.map_prod]
  let A := {a : Fin P.natDegree × Fin P.natDegree // a.1 ≠ a.2}
  choose M mon root using fun a : A => int (β a.1.1 * γ a.1.2)
  have nz (a : A) : (M a).eval₂ (σ.comp e) (β a.1.1 * γ a.1.2) ≠ 0 := fun z => by
    obtain ⟨x, hx, d, α, α0, eq, pw⟩ := ax _ ((finite_setOf_isRoot ((mon a).map ε).ne_zero).preimage (mul_right_injective₀ (pow_ne_zero m p0)).injOn)
    obtain ⟨y, rfl⟩ := exists_ext inj x
    have := congrArg y z
    rw [hom_eval₂, rat, map_zero, show y.comp (σ.comp e) = ε from hσ ▸ RingHom.ext hx, ← eval_map] at this
    exact pairwise_of α0 (ne y) (eq.symm.trans (sp y)) pw a.2 this
  choose h h0 dv using fun a => (Algebra.IsIntegral.isIntegral (R := T) _).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero (nz a))
  refine ⟨∏ a, h a, Finset.prod_ne_zero_iff.2 fun a _ => h0 a, fun I _ _ _ _ j r idem comm f pos => ?_⟩
  choose d d0 hd using fun a => common Ω r idem ((M a).map j) (monic_prod_of_monic (.range (2 * (m * f) + 1)) _ fun t _ => monic_X_pow_sub_C ((p : ℤ) ^ t) pos.ne')
  refine ⟨∏ a, d a, Finset.prod_ne_zero_iff.2 fun a _ => d0 a, fun x x' le ov xh xd => ?_⟩
  obtain ⟨y, rfl⟩ := exists_ext inj x
  rw [map_prod, Finset.prod_ne_zero_iff] at xh xd
  have ov : x'.comp j = (ι.comp y).comp σ := hσ ▸ RingHom.ext ov
  have pw {a b} {k : ℤ} (h : (y (β a) / y (β b)) ^ f = (p : F) ^ k) : ∃ t : ℕ, (m * f : ℕ) + k = t ∧ y (β a * γ b) ^ f = p ^ t := by
    have e : y (β a * γ b) ^ f = (p : F) ^ ((m * f : ℕ) + k) := by rw [rat, mul_pow, h, zpow_add₀ p0, zpow_natCast, pow_mul]
    have := norm_le y le ((β a * γ b) ^ f)
    rw [map_pow, e, norm_zpow, zpow_le_one_iff_right_of_lt_one₀ (norm_pos_iff.2 p0) p1] at this
    exact (Int.eq_ofNat_of_zero_le this).imp fun t h => ⟨h, by rw [e, h, zpow_natCast]⟩
  refine ⟨_, ne y, sp y, fun a b n k eq => ?_⟩
  obtain ⟨t, e₁, val⟩ := pw eq
  obtain ⟨_, e₂, -⟩ := pw (a := b) (b := a) (k := -k) (by rw [zpow_neg, ← eq, ← inv_pow, inv_div])
  have := hd ⟨(a, b), n⟩ x' (ι.comp y (β a * γ b)) (xd _ (Finset.mem_univ _))
    (by rw [map_prod]; exact Finset.prod_eq_zero (i := t) (Finset.mem_range.2 (by omega)) (by simpa [sub_eq_zero] using congrArg ι val))
    (by rw [eval₂_map, ov, ← hom_eval₂, root ⟨(a, b), n⟩, map_zero])
  rw [map_map, comm, eval₂_map, ← RingHom.comp_assoc, ov, RingHom.comp_assoc, ← hom_eval₂, RingHom.comp_apply, _root_.map_eq_zero] at this
  exact xh ⟨(a, b), n⟩ (Finset.mem_univ _) (zero_dvd_iff.1 (this ▸ _root_.map_dvd y (dv ⟨(a, b), n⟩)))

end ArtinSoluble.L.PatchedFamilies.Rat
