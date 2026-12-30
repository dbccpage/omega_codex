import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.Directions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.TreeNontrivial
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial IntermediateField
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint)
theorem g1_int {k A κ : Type} [Field k] [Field A] [Field κ] [Algebra k κ] (ψ : A →+* κ) (i : ψ.IsIntegral) (E : IntermediateField k κ) (h : ∀ a, ψ a ∈ E) : Algebra.IsAlgebraic E κ := by
  let _ := ψ.toAlgebra
  have : Algebra.IsAlgebraic A κ := ⟨fun z => IsIntegral.isAlgebraic (i z)⟩
  exact isAlgebraic_intermediateField_of_algebraMap_mem E h
theorem g1_res {K Ω K₀ κ : Type} [Field K] [IsAlgClosed K] [Field Ω] [Algebra K Ω] [Field K₀] [IsAlgClosed K₀] [Field κ] [Algebra K₀ κ] {t : Ω} [Algebra.IsAlgebraic K⟮t⟯ Ω]
    {O : ValuationSubring K} {π : K → K₀} {R : ValuationSubring Ω} {r : Ω → κ} (hπ : NodalCurveReduction.IsResidueMap₂ O π) (hr : NodalCurveReduction.IsResidueMap₂ R r) (G : LiesOverGaussPoint O t R) (c : ∀ a ∈ O, algebraMap K₀ κ (π a) = r (algebraMap K Ω a)) :
    Transcendental K₀ (r t) ∧ Algebra.IsAlgebraic K₀⟮r t⟯ κ := by
  have m : t ∈ R := (R.valuation_le_one_iff _).1 (by simpa using (G.2 0 O.zero_mem).le)
  refine ⟨fun o => ?_, ?_⟩
  · obtain ⟨b, e⟩ := o.isIntegral.mem_range_algebraMap_of_minpoly_splits (K := K₀) (IsAlgClosed.splits _)
    obtain ⟨a, n, rfl⟩ := hπ.sur b
    exact ((hr.eq_iff m ((G.1 a).2 n)).1 (e.symm.trans (c a n))).ne (G.2 a n)
  obtain ⟨ρ, hρ⟩ := CurveFamilyReduction.exists_residue_allPlacesRational (R.comap (algebraMap K⟮t⟯ Ω))
  obtain ⟨ψ, i, e⟩ := CurveFamilyReduction.exists_integral_residueField_hom hρ hr (fun _ => .rfl) fun z => Algebra.IsIntegral.isIntegral (R := K⟮t⟯) z
  refine g1_int ψ i _ fun y => ?_
  obtain ⟨⟨u, n⟩, o, rfl⟩ := hρ.sur y
  rw [e _ o]
  change u ∈ R at o
  change r u ∈ _
  let T := (K₀⟮r t⟯.toSubring.comap hr.hom).map R.subtype
  have k : ∀ z, z ∈ T ↔ z ∈ R ∧ r z ∈ K₀⟮r t⟯ := fun z => ⟨fun ⟨a, h, e⟩ => e ▸ ⟨a.2, h⟩, fun ⟨h, h'⟩ => ⟨⟨z, h⟩, h', rfl⟩⟩
  have l : ∀ a ∈ O, algebraMap K Ω a ∈ T := fun a h => (k _).2 ⟨(G.1 a).2 h, c a h ▸ IntermediateField.algebraMap_mem _ _⟩
  have q : ∀ A : O[X], aeval t (A.map O.subtype) ∈ T := fun A => by
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => by
      rw [Algebra.smul_def, coeff_map]
      exact mul_mem (l _ (A.coeff i).2) (pow_mem ((k t).2 ⟨m, mem_adjoin_simple_self _ _⟩) i)
  obtain ⟨f, h, s⟩ := (mem_adjoin_simple_iff K u).1 n
  obtain ⟨a, A, rfl, -, v⟩ := MarkedExtensions₂.M.gaussPoint_exists_eq_C_mul_primitive G f
  obtain ⟨b, B, rfl, -, w⟩ := MarkedExtensions₂.M.gaussPoint_exists_eq_C_mul_primitive G h
  have qA := q A
  have qB := (k _).1 (q B)
  simp only [map_mul, aeval_C] at s
  generalize aeval t (A.map O.subtype) = x at *
  generalize aeval t (B.map O.subtype) = y at *
  have y0 : y ≠ 0 := fun e => by simp [e] at w
  have d : u * y = algebraMap K Ω (a / b) * x := by rw [s, mul_div_mul_comm, mul_assoc, div_mul_cancel₀ _ y0, map_div₀]
  have g : a / b ∈ O := by
    have := congrArg R.valuation d
    rw [map_mul, map_mul, v, w, mul_one, mul_one] at this
    rwa [← G.1, ← R.valuation_le_one_iff, ← this, R.valuation_le_one_iff]
  have := ((k _).1 (d ▸ mul_mem (l _ g) qA)).2
  rw [hr.mul _ o _ qB.1] at this
  simpa [mt (hr.ker y qB.1).1 w.not_lt] using div_mem this qB.2
theorem g1_holds : G1 := by
  intro p _ K Ω _ _ _ _ _ t B _ _ n _ p' _ K₀ Ω₀ _ _ _ _ _ t₀ B₀ _ _ n₀ _ O π _ _ _ hπ _ _ _
  obtain ⟨R, G⟩ := MarkedExtensions₂.M.exists_gaussPoint n O
  obtain ⟨κ, _, r, hr⟩ : ∃ (κ : Type) (_ : Field κ) (r : Ω → κ), NodalCurveReduction.IsResidueMap₂ R r := ⟨_, _, CurveFamilyReduction.exists_residue_allPlacesRational R⟩
  have := NodalCurveReduction.isAlgClosed_of_isResidueMap hr
  obtain ⟨ψ, c⟩ := SurfaceActionWeightCriterion.exists_residueField_hom_of_mem_iff hπ hr G.1
  let _ := ψ.toAlgebra
  obtain ⟨a, b⟩ := g1_res hπ hr G c
  have : IsAlgClosure K₀⟮r t⟯ κ := ⟨inferInstance, b⟩
  have : IsAlgClosure K₀⟮t₀⟯ Ω₀ := ⟨inferInstance, inferInstance⟩
  let j := (RatFunc.algEquivOfTranscendental _ a).symm.trans (RatFunc.algEquivOfTranscendental _ n₀)
  have h := IsAlgClosure.equivOfEquiv_algebraMap κ Ω₀ j.toRingEquiv
  generalize IsAlgClosure.equivOfEquiv κ Ω₀ j.toRingEquiv = e at h
  refine ⟨R, e ∘ r, G, ⟨fun x u y v => (congrArg e (hr.add x u y v)).trans (map_add ..), fun x u y v => (congrArg e (hr.mul x u y v)).trans (map_mul ..),
    fun x u => (map_eq_zero e).trans (hr.ker x u), e.surjective.forall.2 fun y => (hr.sur y).imp fun _ => And.imp_right (congrArg e)⟩,
    (h (AdjoinSimple.gen _ _)).trans (show (j _).1 = _ by simp [j]), fun x u => (congrArg e (c x u).symm).trans ((h (algebraMap K₀ _ (π x))).trans (congrArg Subtype.val (j.commutes _)))⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
