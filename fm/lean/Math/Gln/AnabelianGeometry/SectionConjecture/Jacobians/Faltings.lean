import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Defs
import Gln.Results.Clauses.AbelianVarieties.Assembly.GeometricTheorems
import Gln.Results.Clauses.AbelianVarieties.Assembly.HypothesesFromFaltings
import Gln.Results.Clauses.AbelianVarieties.Representations.ExtensionOfScalars
import Gln.Results.Clauses.AbelianVarieties.TateModules.Coordinates
import Gln.Results.Clauses.AbelianVarieties.TateModules.InducedMatrix
import Gln.Results.Clauses.AbelianVarieties.TateModules.HomologyLattice
import Gln.Results.Clauses.AbelianVarieties.TateModules.Faltings
import Gln.Results.Clauses.AbelianVarieties.TateModules.SimpleFactor
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Main

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac
open CategoryTheory AlgebraicGeometry MonObj Matrix MainClauses.AbelianCuspForms

theorem published_holds : CitedAbelianVarietyFacts :=
  (premises_of_faltings fromFermatFiles AbelianMotives.ClassicalResults₂.PeriodTheorem.faltings).1

theorem weil : MainClauses.AbelianCuspForms.Weil :=
  (premisesFromTree (tree_of fromFermatFiles)).2.1

theorem classicalFacts : ClassicalFacts :=
  (premisesFromTree (tree_of fromFermatFiles)).2.2.1

theorem homologyLattice : St_lattice := lattice published_holds classicalFacts coordinates induced

theorem faltingsBar : St_faltings :=
  faltings published_holds coordinates extend_semisimple commutant_extend

theorem mem_span_of_map {k L m n : Type} [Field k] [Field L] [Algebra k L] (S : Set (Matrix m n k))
    (N : Matrix m n k) (h : N.map (algebraMap k L) ∈
      Submodule.span L {w | ∃ M ∈ S, w = M.map (algebraMap k L)}) : N ∈ Submodule.span k S := by
  obtain ⟨π, hπ⟩ := (Algebra.linearMap k L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap k L).injective)
  have h1 : π 1 = 1 := by simpa using LinearMap.congr_fun hπ 1
  have hm : ∀ (c : L) (M : Matrix m n k), (c • M.map (algebraMap k L)).map π = π c • M := by
    intro c M
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [mul_comm c, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have key : ∀ w ∈ Submodule.span L {w | ∃ M ∈ S, w = M.map (algebraMap k L)},
      ∀ c : L, (c • w).map π ∈ Submodule.span k S := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨M, hM, rfl⟩ := hw
      intro c
      rw [hm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hM)
    | zero =>
      intro c
      rw [smul_zero, Matrix.map_zero _ π.map_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      intro c
      rw [smul_add, Matrix.map_add _ π.map_add]
      exact Submodule.add_mem _ (hx c) (hy c)
    | smul a x _ hx =>
      intro c
      rw [smul_smul]
      exact hx _
  have := key _ h 1
  rwa [hm, h1, one_smul] at this

theorem faltingsHolds : MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians.FaltingsHolds := by
  intro K _ _ ℓ _
  refine ⟨fun A => ((homologyLattice K A).some.tate ℓ).1, fun A T => ?_, fun A B T U N hN => ?_⟩
  · exact (extend_semisimple _ _ _ (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) _ T.ρ).1.2
      (faltingsBar K ℓ A T).1
  · refine mem_span_of_map (L := PadicAlgCl ℓ) _ N (Submodule.span_mono ?_
      (hom_tate faltingsBar product induced homologyLattice K ℓ A B T U _ (SimpleFactorConstituent.bar_comm hN)))
    rintro w ⟨φ, M, hφ, hM, rfl⟩
    exact ⟨M, ⟨φ, hφ, hM⟩, rfl⟩

theorem ontoSimple : MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians.OntoSimple := by
  intro K _ _ ℓ _ J A U T f hf hne hA
  obtain ⟨F, hF⟩ := (induced K ℓ J A U T f hf).1.exists
  refine ⟨F, ?_, (induced K ℓ J A U T f hf).2.1 F hF⟩
  obtain ⟨r, m, B, i, p, hm, hB, -, hsum⟩ := (classicalFacts K).poincare J
  have S : ∀ a, Tate ℓ (B a) := fun a => ((homologyLattice K (B a)).some.tate ℓ).1.some
  choose I hI using fun a => (induced K ℓ (B a) J (S a) U (i a) (hB a).2.1).1.exists
  choose P hP using fun a => (induced K ℓ J (B a) U (S a) (p a) (hB a).2.2.1).1.exists
  have hs : ∑ a, I a * P a = m • 1 := SimpleFactorConstituent.induces_unique
    (SimpleFactorConstituent.induces_sum _ _ fun a => SimpleFactorConstituent.induces_comp (hP a) (hI a))
    (hsum ▸ SimpleFactorConstituent.induces_pow U m)
  have hex : ∃ a, i a ≫ f ≠ 1 := by
    by_contra hc
    push Not at hc
    have h0 : ∀ a, F * I a = 0 := fun a => SimpleFactorConstituent.induces_unique
      (SimpleFactorConstituent.induces_comp (hI a) hF) ((hc a).symm ▸ SimpleFactorConstituent.induces_zero (S a) T)
    have h1 : (m : ℚ_[ℓ]) • F = 0 := by
      have := congrArg (F * ·) hs
      simp only [Matrix.mul_sum, ← Matrix.mul_assoc, h0, Matrix.zero_mul, Finset.sum_const_zero,
        Matrix.mul_smul, Matrix.mul_one] at this
      rw [Nat.cast_smul_eq_nsmul, ← this]
    have h2 : F = 0 := (smul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 hm.ne')
    refine hne ((classicalFacts K).torsion J A ℓ f Fact.out hf fun y hy => ?_)
    obtain ⟨x, rfl⟩ := (U.range y).2 hy
    have := hF x.toAdd
    rw [h2, zero_mulVec, ofAdd_zero, map_one] at this
    exact this.symm
  obtain ⟨a, ha⟩ := hex
  have hi := (hB a).2.1
  have hif : IsMonHom (i a ≫ f) := inferInstance
  obtain ⟨hfin, hsur⟩ := (classicalFacts K).isogeny (B a) A _ (hB a).1 hA hif ha
  obtain ⟨ψ, n, hψ, hn, -, hψf⟩ := (classicalFacts K).inverse (B a) A _ hif hfin hsur
  obtain ⟨G, hG⟩ := (induced K ℓ A (B a) T (S a) ψ hψ).1.exists
  have h3 : F * I a * G = n • 1 := SimpleFactorConstituent.induces_unique
    (SimpleFactorConstituent.induces_comp hG (SimpleFactorConstituent.induces_comp (hI a) hF)) (hψf ▸ SimpleFactorConstituent.induces_pow T n)
  intro y
  refine ⟨(I a * G) *ᵥ ((n : ℚ_[ℓ])⁻¹ • y), ?_⟩
  rw [mulVec_mulVec, ← Matrix.mul_assoc, h3, smul_mulVec, one_mulVec,
    ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_smul]

end SectionsAndComplements.Jac
