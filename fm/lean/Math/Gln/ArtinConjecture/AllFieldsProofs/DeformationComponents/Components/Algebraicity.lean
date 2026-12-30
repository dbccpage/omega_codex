import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ArtinConjecture.SolubleLayers.Algebra.CommutativeAlgebra.AdicCompleteness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l5a_alg : ST.powerSeriesEmbeddingPolynomialCriterion (p := p) := by
  intro E X P L x d n ψ α hP hxL hψ hc hmap hα hgal
  let ι : L →+* PadicAlgCl p := algebraMap L (PadicAlgCl p)
  let φ : X →+* MvPowerSeries (Fin d) (PadicAlgCl p) := (MvPowerSeries.map ι).comp ψ
  have hφ : Function.Injective φ := by
    intro a b hab
    apply hψ
    ext m
    exact congrArg (MvPowerSeries.coeff m) hab
  have hφc : ∀ c, MvPowerSeries.constantCoeff (φ c) = x.f c := by
    intro c
    rw [← hc c]
    exact MvPowerSeries.constantCoeff_map ι (ψ c)
  have hcomp : (MvPowerSeries.constantCoeff).comp φ = x.f := RingHom.ext hφc
  let I : Ideal (MvPowerSeries (Fin d) (PadicAlgCl p)) := .span (Set.range MvPowerSeries.X)
  have hI : I ≤ RingHom.ker (MvPowerSeries.constantCoeff : MvPowerSeries (Fin d) (PadicAlgCl p) →+* PadicAlgCl p) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact MvPowerSeries.constantCoeff_X i
  have hev : ∀ (G : Polynomial X) (r : MvPowerSeries (Fin d) (PadicAlgCl p)),
      MvPowerSeries.constantCoeff (G.eval₂ φ r) = (G.map x.f).eval (MvPowerSeries.constantCoeff r) := by
    intro G r
    rw [Polynomial.hom_eval₂, hcomp, Polynomial.eval_map]
  obtain ⟨r, hr, hr0⟩ : ∃ r, P.eval₂ φ r = 0 ∧ MvPowerSeries.constantCoeff r = α 0 := by
    have hroot : (P.map x.f).eval (α 0) = 0 := by
      rw [hmap, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
    have hder : (P.map x.f).derivative.eval (α 0) ≠ 0 := by
      rw [hmap]
      have hsep : (∏ i, (Polynomial.X - Polynomial.C (α i))).Separable := Polynomial.separable_prod_X_sub_C_iff.2 hα
      exact hsep.eval₂_derivative_ne_zero (RingHom.id _) (by rw [← Polynomial.eval, ← hmap]; exact hroot)
    have hmem : ∀ a, MvPowerSeries.constantCoeff a = 0 → a ∈ I := fun a ha =>
      (ArtinSoluble.CA.ker_constantCoeff (R := PadicAlgCl p) (σ := Fin d)).le (RingHom.mem_ker.2 ha)
    have : HenselianRing (MvPowerSeries (Fin d) (PadicAlgCl p)) I := inferInstance
    obtain ⟨a, ha, ha0⟩ := HenselianRing.is_henselian (I := I) (P.map φ) (hP.map φ) (MvPowerSeries.C (α 0))
      (hmem _ (by rw [Polynomial.eval_map, hev, MvPowerSeries.constantCoeff_C, hroot]))
      ((MvPowerSeries.isUnit_iff_constantCoeff.2 (by
        rw [Polynomial.derivative_map, Polynomial.eval_map, hev, MvPowerSeries.constantCoeff_C, ← Polynomial.derivative_map]
        exact isUnit_iff_ne_zero.2 hder)).map _)
    refine ⟨a, (Polynomial.eval_map φ a).symm.trans ha, ?_⟩
    have h0 := hI ha0
    rwa [RingHom.mem_ker, map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at h0
  have hker : RingHom.ker (Polynomial.eval₂RingHom φ r) = Ideal.span {P} := by
    refine le_antisymm (fun G hG => ?_) ((Ideal.span_singleton_le_iff_mem _).2 hr)
    rw [Ideal.mem_span_singleton, ← Polynomial.modByMonic_eq_zero_iff_dvd hP]
    replace hG : (G %ₘ P).eval₂ φ r = 0 := by
      rw [Polynomial.eval₂_modByMonic_eq_self_of_root hr]
      exact hG
    have hdeg : P.natDegree = n + 1 := by
      rw [← hP.natDegree_map x.f, hmap, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
    choose σ hσ hσα using hgal 0
    let s : Fin (n + 1) → MvPowerSeries (Fin d) (PadicAlgCl p) := fun i =>
      MvPowerSeries.map (σ i : PadicAlgCl p →+* PadicAlgCl p) r
    have hs : Function.Injective s := by
      intro i i' h
      apply hα
      have := congrArg MvPowerSeries.constantCoeff h
      simpa [s, hr0, hσα] using this
    have hfix : ∀ i, (MvPowerSeries.map (σ i : PadicAlgCl p →+* PadicAlgCl p)).comp φ = φ := by
      intro i
      ext c m
      exact (IntermediateField.mem_fixingSubgroup_iff L (σ i)).1 (hσ i) _ (MvPowerSeries.coeff m (ψ c)).2
    rw [← Polynomial.map_eq_zero_iff hφ]
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hs (fun i => ?_) ?_
    · have := congrArg (MvPowerSeries.map (σ i : PadicAlgCl p →+* PadicAlgCl p)) hG
      rw [Polynomial.hom_eval₂, hfix, map_zero] at this
      rw [Polynomial.eval_map]
      exact this
    · rw [Fintype.card_fin, ← hdeg]
      exact Polynomial.natDegree_map_le.trans_lt
        (Polynomial.natDegree_modByMonic_lt _ hP fun h => by simp [h] at hdeg)
  rw [Ideal.Quotient.isDomain_iff_prime, ← hker]
  exact RingHom.ker_isPrime _

end ArtinAllFieldsProofs.CrystallinePath
