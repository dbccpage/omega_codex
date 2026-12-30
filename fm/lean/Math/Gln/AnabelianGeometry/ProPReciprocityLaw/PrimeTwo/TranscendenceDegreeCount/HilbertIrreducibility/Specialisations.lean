import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Specialise.Hull

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Hilbert
open MvPolynomial ProP.Count ProP.Index Index.Specialise

variable {J : Type} {S : Set ℂ} {ψ : ℂ → ℂ}

theorem exists_comp_eq_of_isIntegral {R B : Type} [CommRing R] [CommRing B] {j : R →+* B} (hj : j.IsIntegral)
    (f : R →+* ℂ) (h : RingHom.ker j ≤ RingHom.ker f) : ∃ g : B →+* ℂ, ∀ r, g (j r) = f r := by
  algebraize [j]
  have := RingHom.ker_isPrime f
  obtain ⟨Q, -, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker f) (⊥ : Ideal B) h
  have : Q.LiesOver (RingHom.ker f) := ⟨e.symm⟩
  let _ := f.kerLift.toAlgebra
  have : FaithfulSMul (R ⧸ RingHom.ker f) ℂ := (faithfulSMul_iff_algebraMap_injective ..).2 f.kerLift_injective
  have : Module.IsTorsionFree (R ⧸ RingHom.ker f) (B ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective ..)
  let g : B ⧸ Q →ₐ[R ⧸ RingHom.ker f] ℂ := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), fun r => g.commutes (Ideal.Quotient.mk _ r)⟩

def toIntegralClosure₃ (x : J → ℂ) : MvPolynomial J ℚ →+* hull (Set.range x) :=
  (aeval x).toRingHom.codRestrict _ fun P =>
    mem_hull_of_mem_adjoin ((Algebra.adjoin_range_eq_range_aeval ℚ x).ge ⟨P, rfl⟩)

theorem coe_toIntegralClosure_X (x : J → ℂ) (j : J) : (toIntegralClosure₃ x (X j) : ℂ) = x j := aeval_X ..

theorem isIntegral_toIntegralClosure (x : J → ℂ) : (toIntegralClosure₃ x).IsIntegral := by
  have e := Algebra.adjoin_range_eq_range_aeval ℚ x
  let f := (aeval x).codRestrict (Algebra.adjoin ℚ (Set.range x)) fun P => e.ge ⟨P, rfl⟩
  exact RingHom.IsIntegral.trans f.toRingHom (algebraMap _ (integralClosure (Algebra.adjoin ℚ (Set.range x)) ℂ))
    (RingHom.isIntegral_of_surjective _ fun c => (e.le c.2).imp fun _ => Subtype.ext) integralClosure.isIntegral

theorem exists_isSpecialisation_of_ringHom {B : Type} [CommRing B] {j : B →+* ℂ} (hj : Function.Injective j)
    (le : hull S ≤ j.range) (f : B →+* ℂ) (h : ∀ b, IsAlgebraic ℚ (j b) → f b = j b) :
    ∃ ψ, IsSpecialisation S ψ ∧ ∀ b, ψ (j b) = f b := by
  have e := hj.extend_apply f 0
  refine ⟨Function.extend j f 0, ⟨fun c hc => ?_, fun a ha b hb => ?_, fun a ha b hb => ?_⟩, e⟩
  · obtain ⟨c, rfl⟩ := le (mem_hull_of_isAlgebraic hc)
    rw [e, h c hc]
  all_goals obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (le ha) (le hb)
  · rw [← map_add, e, e, e, map_add]
  · rw [← map_mul, e, e, e, map_mul]

theorem exists_isSpecialisation {x y : J → ℂ}
    (h : ∀ P : MvPolynomial J (algebraicClosure ℚ ℂ), P.aeval x = 0 → P.aeval y = 0) :
    ∃ ψ, IsSpecialisation (Set.range x) ψ ∧ ∀ j, ψ (x j) = y j := by
  let j : MvPolynomial J (algebraicClosure ℚ ℂ) →+* hull (Set.range x) :=
    (aeval x).toRingHom.codRestrict _ fun P => eval₂_mem
      (fun i _ => mem_hull_of_isAlgebraic (mem_algebraicClosure_iff.1 (P.coeff i).2)) fun i => subset_hull ⟨i, rfl⟩
  have hj (P) : (j P : ℂ) = aeval x P := rfl
  have e : j.comp (map (algebraMap ℚ _)) = toIntegralClosure₃ x := RingHom.ext fun P => Subtype.ext (aeval_map_algebraMap _ x P)
  obtain ⟨f, hf⟩ := exists_comp_eq_of_isIntegral (j := j) (.tower_top (map (algebraMap ℚ _)) j (e ▸ isIntegral_toIntegralClosure x))
    (aeval y).toRingHom fun P hP => h P (congrArg Subtype.val hP)
  obtain ⟨ψ, hψ, k⟩ := exists_isSpecialisation_of_ringHom (j := (hull (Set.range x)).subtype) Subtype.val_injective
    (Subring.range_subtype _).ge f fun b hb => by
      have : j (C ⟨b, mem_algebraicClosure_iff.2 hb⟩) = b := Subtype.ext (aeval_C ..)
      exact (congrArg f this.symm).trans ((hf _).trans (aeval_C ..))
  exact ⟨ψ, hψ, fun i => by simpa [hj] using (k _).trans (hf (X i))⟩

theorem exists_denominator {G : Finset ℂ} (hG : ↑G ⊆ algebraicOver S) :
    ∃ D ∈ Algebra.adjoin ℚ S, D ≠ 0 ∧ ∀ c ∈ hull G, ∃ n : ℕ, D ^ n * c ∈ hull S := by
  let R := Algebra.adjoin ℚ S
  choose d hd int using fun c : G => (IntermediateField.isAlgebraic_adjoin_iff.1 (hG c.2)).exists_integral_multiple
  obtain ⟨D, D0, dvd⟩ : ∃ D : R, D ≠ 0 ∧ ∀ c, d c ∣ D :=
    ⟨∏ c, d c, Finset.prod_ne_zero_iff.2 fun c _ => hd c, fun c => Finset.dvd_prod_of_mem _ (Finset.mem_univ c)⟩
  replace D0 : algebraMap R ℂ D ≠ 0 := by simpa
  let A := Localization.Away D
  let _ : Algebra A ℂ := (IsLocalization.Away.lift D D0.isUnit).toAlgebra
  have : IsScalarTower R A ℂ := .of_algebraMap_eq' (IsLocalization.Away.lift_comp D D0.isUnit).symm
  have le : Algebra.adjoin ℚ (G : Set ℂ) ≤ ((integralClosure A ℂ).restrictScalars R).restrictScalars ℚ :=
    Algebra.adjoin_le fun c hc => by
      obtain ⟨v, hv⟩ := (IsLocalization.Away.isUnit_of_dvd (S := A) D (dvd ⟨c, hc⟩)).exists_left_inv
      have := ((int ⟨c, hc⟩).tower_top (A := A)).smul v
      rwa [← algebraMap_smul A (d _), smul_smul, hv, one_smul] at this
  refine ⟨D, D.2, D0, fun c hc => ?_⟩
  have : IsIntegral (integralClosure A ℂ) c :=
    IsIntegral.map_of_comp_eq (Subalgebra.inclusion le).toRingHom (.id ℂ) rfl hc
  obtain ⟨⟨_, n, rfl⟩, h⟩ := (isIntegral_trans (R := A) c this).exists_multiple_integral_of_isLocalization (.powers D)
  exact ⟨n, h⟩

theorem exists_isSpecialisation_away (h : IsSpecialisation S ψ) {D : ℂ} (hD : D ∈ hull S) (ne : ψ D ≠ 0)
    {G : Set ℂ} (hG : ∀ c ∈ hull G, ∃ n : ℕ, D ^ n * c ∈ hull S) :
    ∃ χ, IsSpecialisation G χ ∧ ∀ c (n : ℕ), D ^ n * c ∈ hull S → χ c = ψ (D ^ n * c) / ψ D ^ n := by
  have D0 : D ≠ 0 := fun e => ne (e ▸ h.1 0 isAlgebraic_zero)
  let d : hull S := ⟨D, hD⟩
  let A := Localization.Away d
  obtain ⟨j, hj⟩ : ∃ j : A →+* ℂ, ∀ c : hull S, j (algebraMap _ A c) = c :=
    ⟨_, IsLocalization.Away.lift_eq d (g := (hull S).subtype) D0.isUnit⟩
  obtain ⟨f, hf⟩ : ∃ f : A →+* ℂ, ∀ c : hull S, f (algebraMap _ A c) = ψ c :=
    ⟨_, IsLocalization.Away.lift_eq d (g := toRingHom h) ne.isUnit⟩
  have inj : Function.Injective j := IsLocalization.injective_of_map_algebraMap_zero (M := .powers d) A j
    fun c e => by rw [show c = 0 from Subtype.ext ((hj c).symm.trans e), map_zero]
  have key (c) (n : ℕ) (k : D ^ n * c ∈ hull S) : ∃ b, j b = c ∧ f b = ψ (D ^ n * c) / ψ D ^ n := by
    obtain ⟨v, hv⟩ := IsLocalization.Away.algebraMap_isUnit (S := A) d
    refine ⟨algebraMap (hull S) A ⟨_, k⟩ * ↑v⁻¹ ^ n, ?_⟩
    simp only [map_mul, map_pow, map_units_inv, hv, hj, hf, inv_pow, ← div_eq_mul_inv]
    exact ⟨mul_div_cancel_left₀ _ (pow_ne_zero _ D0), rfl⟩
  obtain ⟨χ, hχ, e⟩ := exists_isSpecialisation_of_ringHom (S := G) inj
    (fun c hc => (hG c hc).elim fun n k => (key c n k).imp fun _ => And.left) f fun b hb =>
      (congrArg f (inj (hj ⟨_, mem_hull_of_isAlgebraic hb⟩).symm)).trans ((hf _).trans (h.1 _ hb))
  refine ⟨χ, hχ, fun c n k => ?_⟩
  obtain ⟨b, rfl, hb⟩ := key c n k
  rw [e, hb]

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Hilbert
