import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.DerivationConstants.MinimalPolynomialCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EtaBound.StabiliserIndex

noncomputable section
namespace AbsoluteGrothendieck.W80.Ker
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72 AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFieldAbelConverse.Ch AbsoluteGrothendieck.W72.Eta

theorem exists_polynomial_root_lift {A B : Type} [Field A] [Field B] [IsAlgClosed A] (φ : A →+* B) (K : Subfield A)
    (q : Polynomial B) (h0 : q ≠ 0) (hq : ∀ n, q.coeff n ∈ K.map φ) {f : B} (hf : q.eval f = 0) :
    ∃ (f0 : A) (Q : Polynomial A), f = φ f0 ∧ Q ≠ 0 ∧ (∀ i, Q.coeff i ∈ K) ∧ Q.eval f0 = 0 ∧
      Q.natDegree = q.natDegree := by
  have hl : q ∈ Polynomial.lifts φ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨a, -, ha⟩ := hq n
    exact ⟨a, ha⟩
  obtain ⟨Q, hQ⟩ := hl
  replace hQ : Q.map φ = q := hQ
  have hQ0 : Q ≠ 0 := by rintro rfl; apply h0; rw [← hQ, Polynomial.map_zero]
  have hm : f ∈ (Q.map φ).roots := by rw [hQ]; exact (Polynomial.mem_roots h0).2 hf
  rw [(IsAlgClosed.splits Q).roots_map φ] at hm
  obtain ⟨f0, h1, rfl⟩ := Multiset.mem_map.1 hm
  refine ⟨f0, Q, rfl, hQ0, fun i => ?_, (Polynomial.mem_roots hQ0).1 h1, by rw [← hQ, Polynomial.natDegree_map]⟩
  obtain ⟨a, ha, h2⟩ := hq i
  rw [← hQ, Polynomial.coeff_map] at h2
  rwa [← φ.injective h2]

theorem ker_main (p : ℕ) [Fact p.Prime] : DerivationKernelAlgebraic p := by
  classical
  intro g g' G G' ι φ hn hio hθ L x0 F hL D hD f hf h0
  have hFF : ∀ a ∈ G.FF, φ a ∈ G'.FF := fun a ha =>
    gaussField_map_mem_subfield G G' φ hn hio (fun j => hθ j ▸ et_θ_mem G' _) ha
  have hle : ∀ a ∈ G'.FF, a ∈ L := fun a ha => coe_FF0_subset_FF (G'.ext hL) ha
  have hK : ∀ l, l ∉ Set.range ι → ∀ a ∈ G.FF, D l (φ a) = 0 := fun l hl => by
    refine bounded_twisted_derivation_eq_zero_of_generators _ G.FF G.FF_eq (fun a => D l (φ a)) φ φ 1 (fun a ha b hb => ?_) (fun a ha b hb => ?_)
      (fun a _ h => (map_ne_zero φ).2 h) (fun a ha => ?_) ?_ ?_
    · simp only [map_add]; exact (hD l).2.1 _ (hle _ (hFF a ha)) _ (hle _ (hFF b hb))
    · simp only [map_mul]; exact (hD l).2.2.1 _ (hle _ (hFF a ha)) _ (hle _ (hFF b hb))
    · rw [one_mul, ← hn]; exact (norm_logDerivation_le_and_mem_FF0 _ hD l (hFF a ha)).1
    · simp only [map_one]; exact logDerivation_apply_one hD l
    · rintro a (ha | ⟨j, rfl⟩)
      · obtain ⟨b, rfl⟩ := (G.memIffMemRangeEmbedding a).1 ha
        simp only [hio]
        exact (hD l).2.2.2.1 _ ((G'.memIffMemRangeEmbedding _).2 ⟨b, rfl⟩)
      · simp only [hθ]
        exact ((hD l).2.2.2.2.1 (ι j)).trans (if_neg fun h => hl ⟨j, h.symm⟩)
  obtain ⟨hint, hdeg⟩ := isIntegral_and_minpoly_natDegree_le_of_mem_closure G'.FF x0 F hL.1.ne_zero (fun n => (hL.2.1 n).1) hL.2.2.1 (hL.2.2.2.2 ▸ hf)
  let T : Finset (Fin g') := Finset.univ.filter fun l => l ∉ Set.range ι
  let e : Fin T.card → Fin g' := T.orderEmbOfFin rfl
  have he : ∀ j, e j ∉ Set.range ι := fun j => (Finset.mem_filter.1 (T.orderEmbOfFin_mem rfl j)).2
  have hcl : IsClosed (G.FF.map φ : Set G'.CC) := by
    rw [Subfield.coe_map, G.FF_eq]
    exact (AddMonoidHomClass.isometry_of_norm φ hn).isClosedEmbedding.isClosedMap _ isClosed_closure
  have hco : ∀ n, (((minpoly G'.FF f).coeff n : G'.FF) : G'.CC) ∈ G.FF.map φ := fun n => by
    refine mem_constants_of_derivations_eq_zero (G'.ext hL) hD e (T.orderEmbOfFin rfl).injective _ hcl (fun c hc => ?_) (fun i => ?_)
      ?_ _ fun j => derivation_minpoly_coeff_eq_zero (G'.ext hL) hD hf hint _ (h0 _ (he j)) n
    · obtain ⟨b, rfl⟩ := (G'.memIffMemRangeEmbedding c).1 hc
      exact ⟨_, gaussField_constant_mem_subfield G b, hio b⟩
    · by_cases hi : i ∈ Set.range ι
      · obtain ⟨j, rfl⟩ := hi
        exact Or.inl ⟨_, et_θ_mem G j, hθ j⟩
      · have : i ∈ Set.range (T.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
        exact Or.inr this
    · rintro c ⟨a, ha, rfl⟩ j
      exact hK _ (he j) a ha
  obtain ⟨f0, Q, h1, h2, h3, h4, h5⟩ := exists_polynomial_root_lift φ G.FF ((minpoly G'.FF f).map (algebraMap G'.FF G'.CC))
    ((Polynomial.map_ne_zero_iff (algebraMap G'.FF G'.CC).injective).2 (minpoly.ne_zero hint))
    (fun n => by rw [Polynomial.coeff_map]; exact hco n) (f := f)
    (by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact minpoly.aeval _ _)
  exact ⟨f0, Q, h1, h2, h3, h4, by rw [h5, Polynomial.natDegree_map]; exact hdeg⟩

end AbsoluteGrothendieck.W80.Ker
end
