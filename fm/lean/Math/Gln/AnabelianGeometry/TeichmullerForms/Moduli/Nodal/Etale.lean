import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Fractions

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Polynomial

variable {A G : Type} [CommRing A] [Algebra ℚ A] [Group G] [Fintype G] {n : ℕ} {W : Cover G n A} {Δ : A[X]}

theorem Nodal.branch_smul_derivation (h : W.IsAdmissible Δ) {M : Type} [AddCommGroup M] [Module A M] [Module W.ring M]
    (d : Derivation A W.ring M) {x : W.ring} (hx : x.1 = coord) (hd : d x = 0) (w : W.ring) : aeval x Δ • d w = 0 := by
  obtain ⟨η, hη⟩ := Covers.exists_isGenerator h
  obtain ⟨r, e, f, he, hf, h₁, h₂, h₃⟩ := exists_generators W
  obtain ⟨u, v, a, H₁, H₂, H₃⟩ : ∃ (u v : Fin r → W.ring) (a : Fin r → Fin r → A[X]),
      (∀ l, w * u l = ∑ m, aeval x (a l m) * u m) ∧ (∀ m, v m * w = ∑ l, v l * aeval x (a l m)) ∧
        ∑ l, v l * u l = aeval x Δ := by
    refine ⟨fun l => ⟨_, he l⟩, fun l => ⟨_, hη.poly_mul_mem (hf l)⟩, fun l m => tracePoly (f m * (w.1 * e l)),
      fun l => Subtype.ext ?_, fun m => Subtype.ext ?_, Subtype.ext ?_⟩
    · simpa [aeval_subalgebra_coe, hx] using h₁ _ (mul_mem w.2 (he l))
    · simpa [aeval_subalgebra_coe, hx, Finset.mul_sum, mul_assoc, mul_comm _ (f _), mul_left_comm] using
        congrArg (poly Δ * ·) (h₂ _ (Covers.dualizing_mul (hf m) w.2))
    · simp [aeval_subalgebra_coe, hx, mul_assoc, mul_comm (f _), ← Finset.mul_sum, h₃]
  have : ∑ l, v l • d (w * u l) = ∑ l, (v l * w) • d (u l) := by
    simp only [H₁, H₂, map_sum, d.leibniz, d.map_aeval, hd, smul_zero, add_zero, Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm
  simpa only [d.leibniz, smul_add, smul_smul, Finset.sum_add_distrib, add_eq_left, ← Finset.sum_smul, H₃] using this

private theorem etale_awayMap {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    [Module.Projective R S] (a : R) (h : ∀ w, algebraMap R S a • KaehlerDifferential.D R S w = 0) :
    (Localization.awayMap (algebraMap R S) a).Finite ∧ (Localization.awayMap (algebraMap R S) a).Etale := by
  refine ⟨RingHom.finite_localizationPreserves.away _ a _ _ (RingHom.finite_algebraMap.2 ‹_›), ?_⟩
  have := Module.finitePresentation_of_projective R S
  have : Algebra.FormallyUnramified R (Localization.Away (algebraMap R S a)) := by
    rw [← Algebra.basicOpen_subset_unramifiedLocus_iff, Algebra.unramifiedLocus_eq_compl_support]
    refine fun p hp hs => hp (Module.annihilator_le_of_mem_support hs ?_)
    rw [← Submodule.annihilator_top, ← KaehlerDifferential.span_range_derivation, Submodule.mem_annihilator_span]
    rintro ⟨_, w, rfl⟩; exact h w
  have : Algebra.Etale R (Localization.Away (algebraMap R S a)) := .of_formallyUnramified_of_flat
  let := (Localization.awayMap (algebraMap R S) a).toAlgebra
  have : IsScalarTower R (Localization.Away a) (Localization.Away (algebraMap R S a)) :=
    .of_algebraMap_eq fun r => by
      rw [RingHom.algebraMap_toAlgebra, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]; rfl
  exact Algebra.Etale.of_restrictScalars R _ _

theorem Cover.IsAdmissible.finite_etale (h : W.IsAdmissible Δ) :
    let f := Localization.awayMap (aeval (R := A) (⟨coord, W.coord_mem⟩ : W.ring)).toRingHom Δ
    f.Finite ∧ f.Etale := by
  let x : W.ring := ⟨coord, W.coord_mem⟩
  let := (aeval (R := A) x).toRingHom.toAlgebra
  have : IsScalarTower A A[X] W.ring := .of_algHom (aeval x)
  have val (p : A[X]) (w : W.ring) : (p • w).1 = poly p * w.1 := congrArg (· * w.1) (aeval_subalgebra_coe p _ x)
  obtain ⟨r, e, f, he, hf, H, -⟩ := Nodal.exists_generators W
  let σ : W.ring →ₗ[A[X]] Fin r → A[X] := ⟨⟨fun w l => tracePoly (f l * w.1), fun _ _ => funext fun _ => by simp [mul_add]⟩,
    fun p w => funext fun l => by
      simpa [val, mul_left_comm] using Covers.tracePoly_poly_mul (Covers.dualizing_mul (hf l) w.2) p⟩
  have split : Function.LeftInverse (Fintype.linearCombination A[X] fun l => (⟨_, he l⟩ : W.ring)) σ := fun w =>
    Subtype.ext (by simpa [Fintype.linearCombination_apply, val, σ] using (H _ w.2).symm)
  have := Module.Finite.of_surjective _ split.surjective
  have := Module.Projective.of_split σ (Fintype.linearCombination A[X] fun l => (⟨_, he l⟩ : W.ring))
    (LinearMap.ext split)
  exact etale_awayMap (S := W.ring) Δ <| Nodal.branch_smul_derivation h
    ((KaehlerDifferential.D A[X] W.ring).restrictScalars A) (x := x) rfl
    (aeval_X (R := A) x ▸ (KaehlerDifferential.D A[X] W.ring).map_algebraMap X)

end MainClauses.AnabelianReciprocity.Forms.Moduli
