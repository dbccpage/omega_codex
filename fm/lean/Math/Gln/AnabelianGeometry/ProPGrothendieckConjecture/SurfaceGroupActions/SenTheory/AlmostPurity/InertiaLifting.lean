import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise

theorem exists_smul_sub_mem_prime_of_ringEquiv {A B G : Type} [CommRing A] [CommRing B] [Algebra A B] [Group G]
    [MulSemiringAction G B] [SMulCommClass G A B] [TopologicalSpace G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [IsTopologicalGroup G] [TopologicalSpace B] [DiscreteTopology B]
    [ContinuousSMul G B] [Algebra.IsInvariant A B G] (P : Ideal B) [P.IsPrime] (r : B ≃+* B)
    (hr : ∀ a, r (algebraMap A B a) - algebraMap A B a ∈ P) : ∃ g : G, ∀ b, r (g • b) - b ∈ P := by
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A) (G := G)
    P (P.comap r) (by
      ext a
      change algebraMap A B a ∈ P ↔ r (algebraMap A B a) ∈ P
      exact ⟨fun h => by simpa using P.add_mem (hr a) h, fun h => by simpa using P.sub_mem h (hr a)⟩)
  let q : B ≃+* B := (MulSemiringAction.toRingEquiv G B g).trans r
  have hq : ∀ b, q b ∈ P ↔ b ∈ P := fun b => by
    have := Ideal.smul_mem_pointwise_smul_iff (a := g) (S := P) (x := b)
    rw [← hg] at this
    exact this
  have hm : P = P.map (q : B →+* B) := by
    ext b
    rw [Ideal.mem_map_iff_of_surjective (q : B →+* B) q.surjective]
    exact ⟨fun h => ⟨q.symm b, (hq _).1 (by simpa using h), by simp⟩,
      fun ⟨x, hx, e⟩ => e ▸ (hq x).2 hx⟩
  let σ : (B ⧸ P) ≃ₐ[A ⧸ P.under A] B ⧸ P := AlgEquiv.ofRingEquiv (f := Ideal.quotientEquiv P P q hm)
    (fun a => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      change Ideal.Quotient.mk P (r (g • algebraMap A B a)) = Ideal.Quotient.mk P (algebraMap A B a)
      rw [smul_algebraMap]
      exact Ideal.Quotient.eq.2 (hr a))
  obtain ⟨h, hh⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) (P.under A) P σ.symm
  refine ⟨g * h.1, fun b => Ideal.Quotient.eq.1 ?_⟩
  have e := congrArg σ (DFunLike.congr_fun hh (Ideal.Quotient.mk P b))
  rw [AlgEquiv.apply_symm_apply] at e
  rw [mul_smul]
  exact e

theorem exists_smul_valuationSubring_eq {M L : Type} [Field M] [Field L] [Algebra M L] [IsGalois M L] (V W : ValuationSubring L)
    (e : ∀ a : M, algebraMap M L a ∈ V ↔ algebraMap M L a ∈ W) : ∃ t : L ≃ₐ[M] L, t • V = W := by
  obtain ⟨g, hg⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := M) V W (SetLike.ext e)
  refine ⟨g, SetLike.ext fun x => ?_⟩
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← hg]
  change g • g⁻¹ • x ∈ W ↔ _
  rw [smul_inv_smul]

theorem exists_fixing_smul_valuationSubring_eq {F L : Type} [Field F] [Field L] [Algebra F L] [IsGalois F L] (M : IntermediateField F L)
    (V W : ValuationSubring L) (e : ∀ a ∈ M, a ∈ V ↔ a ∈ W) :
    ∃ t : L ≃ₐ[F] L, (∀ a ∈ M, t a = a) ∧ t • V = W := by
  obtain ⟨g, hg⟩ := exists_smul_valuationSubring_eq (M := M) V W fun a => e a a.2
  exact ⟨g.restrictScalars F, fun a ha => g.commutes ⟨a, ha⟩, hg⟩

theorem exists_inertia_lift {F L : Type} [Field F] [Field L] [Algebra F L] [IsGalois F L] (V : ValuationSubring L)
    (M : IntermediateField F L) (s : L ≃ₐ[F] L) (hs : ∀ x ∈ M, x ∈ V → V.valuation (s x - x) < 1) :
    ∃ t : L ≃ₐ[F] L, (∀ x ∈ V, V.valuation (t x - x) < 1) ∧ ∀ x ∈ M, t x = s x := by
  set A := V.comap (algebraMap F L) with hA
  have hV : V.comap (algebraMap F L) = A := rfl
  have : IsInvariantSubring (L ≃ₐ[F] L) (FinitelyGeneratedFields.cjB L A) := ⟨fun g _ hx => FinitelyGeneratedFields.map_mem_iInf_valuationSubring_over g hx⟩
  have : IsInvariantSubring (L ≃ₐ[M] L) (FinitelyGeneratedFields.cjB L A) :=
    ⟨fun g _ hx => FinitelyGeneratedFields.map_mem_iInf_valuationSubring_over (g.restrictScalars F) hx⟩
  let _ : TopologicalSpace (FinitelyGeneratedFields.cjB L A) := ⊥
  have : DiscreteTopology (FinitelyGeneratedFields.cjB L A) := ⟨rfl⟩
  have : ContinuousSMul (L ≃ₐ[M] L) (FinitelyGeneratedFields.cjB L A) := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro x
    have := stabilizer_isOpen_of_isIntegral (K := M) (x : L)
    convert this using 1
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    exact Subtype.ext_iff
  have : (FinitelyGeneratedFields.cjP V hV).IsPrime := Ideal.comap_isPrime _ _
  have : Algebra.IsInvariant (FixedPoints.subring (FinitelyGeneratedFields.cjB L A) (L ≃ₐ[M] L)) (FinitelyGeneratedFields.cjB L A)
    (L ≃ₐ[M] L) := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  obtain ⟨g, hg⟩ := exists_smul_sub_mem_prime_of_ringEquiv (A := FixedPoints.subring (FinitelyGeneratedFields.cjB L A) (L ≃ₐ[M] L)) (G := L ≃ₐ[M] L)
    (FinitelyGeneratedFields.cjP V hV) (MulSemiringAction.toRingEquiv _ _ s) (by
      rintro ⟨b, hb⟩
      obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) (b : L)).2
        fun g => congrArg Subtype.val (hb g)
      rw [FinitelyGeneratedFields.mem_centerIdeal_iff_valuation_lt_one]
      exact hs b (ha ▸ a.2) (FinitelyGeneratedFields.mem_iInf_valuationSubring_over_iff.1 b.2 V hV))
  have key : ∀ b ∈ FinitelyGeneratedFields.cjB L A, V.valuation ((s * g.restrictScalars F) b - b) < 1 := fun b hb =>
    (FinitelyGeneratedFields.mem_centerIdeal_iff_valuation_lt_one V hV _).1 (hg ⟨b, hb⟩)
  refine ⟨s * g.restrictScalars F, fun x hx => ?_, fun x hx => congrArg s (g.commutes ⟨x, hx⟩)⟩
  generalize s * g.restrictScalars F = t at key
  obtain ⟨u, hu, h1, h2⟩ := FinitelyGeneratedFields.exists_denom_mul_mem_iInf_valuationSubring_over (A := A) V x hx
  have h3 : 1 ≤ V.valuation (t u) := not_lt.1 fun e => h1 (by
    simpa using V.valuation.map_sub_lt e (key u hu))
  have h4 : V.valuation ((t u - u) * x) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff x).2 hx)) (key u hu)
  have h5 := V.valuation.map_sub_lt (key _ h2) h4
  rw [show t (u * x) - u * x - (t u - u) * x = t u * (t x - x) by rw [map_mul]; ring, map_mul] at h5
  exact lt_of_le_of_lt (le_mul_of_one_le_left' h3) h5

theorem inertiaLifting_holds : InertiaLifting := fun _ _ _ _ _ _ V M _ s hs => exists_inertia_lift V M s hs

theorem exists_inertia_lift_complex_conj (V : ValuationSubring ℂ) : ∃ t : ℂ ≃ₐ[ℝ] ℂ, (∀ x ∈ V, V.valuation (t x - x) < 1) ∧
    ∀ x ∈ (⊥ : IntermediateField ℝ ℂ), t x = Complex.conjAe x :=
  haveI : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  haveI : IsGalois ℝ ℂ := {}
  inertiaLifting_holds ℝ ℂ V ⊥ Complex.conjAe fun x hx _ => by
    obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 hx
    rw [AlgEquiv.commutes, sub_self, map_zero]
    exact zero_lt_one

end ProPGrothendieck.SenTheoryCharts
