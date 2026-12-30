import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussProlongation.Statement
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω]

def EmbeddingUnitBall₂ (j : Ω →+* ℂ_[l]) : ValuationSubring Ω where
  carrier := {c | ‖j c‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_mul, norm_mul] at *; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
  mem_or_inv_mem' x := by
    by_cases h : ‖j x‖ ≤ 1
    · exact Or.inl h
    · right; show ‖j x⁻¹‖ ≤ 1
      rw [map_inv₀, norm_inv]; push_neg at h; exact inv_le_one_of_one_le₀ h.le

theorem isAlgClosed_residueField_valuationSubring [IsAlgClosed Ω] (O : ValuationSubring Ω) : IsAlgClosed (IsLocalRing.ResidueField O) := by
  apply IsAlgClosed.of_exists_root
  intro p hp hirr
  have hl : p ∈ lifts (IsLocalRing.residue O) := by
    rw [lifts_iff_coeff_lifts]; intro n; exact IsLocalRing.residue_surjective _
  obtain ⟨Q, hQ, hdeg, hQm⟩ := lifts_and_natDegree_eq_and_monic hl hp
  have h1 : 0 < p.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hirr)
  have hd : (Q.map (algebraMap O Ω)).degree ≠ 0 := by
    rw [degree_eq_natDegree (hQm.map _).ne_zero, hQm.natDegree_map, hdeg]; exact_mod_cast h1.ne'
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (Q.map (algebraMap O Ω)) hd
  have hint : IsIntegral O y := ⟨Q, hQm, by rwa [IsRoot, eval_map] at hy⟩
  obtain ⟨y', rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hQ0 : Q.eval y' = 0 := by
    apply (IsFractionRing.injective O Ω)
    rw [map_zero, ← eval₂_at_apply, ← eval_map]; exact hy
  refine ⟨IsLocalRing.residue O y', ?_⟩
  rw [← hQ, eval_map, eval₂_at_apply, hQ0, map_zero]

theorem mem_range_of_isAlgebraic_padic [IsAlgClosed Ω] (j : Ω →+* ℂ_[l])
    (hQl : ∀ a : ℚ_[l], algebraMap ℚ_[l] ℂ_[l] a ∈ j.range) (z : ℂ_[l]) (hz : IsAlgebraic ℚ_[l] z) :
    z ∈ j.range := by
  have e : Ω ≃+* j.fieldRange := RingEquiv.ofBijective j.rangeRestrictField
    ⟨fun a b h => j.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.1 hx; exact ⟨a, rfl⟩⟩
  haveI : IsAlgClosed j.fieldRange := IsAlgClosed.of_ringEquiv Ω _ e
  have hl : (minpoly ℚ_[l] z).map (algebraMap ℚ_[l] ℂ_[l]) ∈ lifts (algebraMap j.fieldRange ℂ_[l]) := by
    rw [lifts_iff_coeff_lifts]; intro n; rw [coeff_map]
    obtain ⟨a, ha⟩ := hQl ((minpoly ℚ_[l] z).coeff n)
    exact ⟨⟨_, RingHom.mem_fieldRange.2 ⟨a, ha⟩⟩, rfl⟩
  obtain ⟨PL, hPL, -, hPLm⟩ := lifts_and_natDegree_eq_and_monic hl ((minpoly.monic hz.isIntegral).map _)
  have hint : IsIntegral j.fieldRange z :=
    ⟨PL, hPLm, by rw [← eval_map, hPL, eval_map, ← aeval_def]; exact minpoly.aeval _ _⟩
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible j.fieldRange (minpoly.irreducible hint)
  obtain ⟨y, rfl⟩ := (minpoly.natDegree_eq_one_iff).1 (natDegree_eq_of_degree_eq_some hdeg)
  obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.1 y.2
  exact ⟨a, ha⟩

theorem isAlgebraic_of_galois_fixed_of_ax (hAx : AxLemma₄) (K : FinitePadicSubfield l) (x : ℂ_[l]) (hx : ∀ σ, IsIsometryFixingField K σ → σ x = x) :
    IsAlgebraic ℚ_[l] x := by
  obtain ⟨C, hC⟩ := hAx l
  haveI : FiniteDimensional ℚ_[l] K.1 := K.2
  have halg : Algebra.IsAlgebraic ℚ_[l] K.1 := inferInstance
  have hcl : x ∈ closure (K.1 : Set ℂ_[l]) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    have hΔ : 0 < ε / (2 * (|C| + 1)) := by positivity
    obtain ⟨y, hy, hxy⟩ := hC K.1 halg x _ hΔ (fun σ hσ hfix => by
      rw [hx σ ⟨hσ, hfix⟩, sub_self, norm_zero]; exact hΔ.le)
    refine ⟨y, hy, ?_⟩
    rw [dist_eq_norm]
    calc ‖x - y‖ ≤ C * (ε / (2 * (|C| + 1))) := hxy
      _ ≤ |C| * (ε / (2 * (|C| + 1))) := mul_le_mul_of_nonneg_right (le_abs_self C) hΔ.le
      _ < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg C]
  haveI : FiniteDimensional ℚ_[l] (K.1.toSubalgebra.toSubmodule) := K.2
  have hc : IsClosed ((K.1.toSubalgebra.toSubmodule : Submodule ℚ_[l] ℂ_[l]) : Set ℂ_[l]) :=
    Submodule.closed_of_finiteDimensional _
  have hmem : x ∈ K.1 := hc.closure_subset hcl
  exact (IntermediateField.isAlgebraic_iff).1 (Algebra.IsAlgebraic.isAlgebraic (⟨x, hmem⟩ : K.1))

theorem constantsResidueDatumExists_of_ax (hAx : AxLemma₄) : ConstantsResidueDatumExists := by
  intro l _ Ω F _ _ _ j k τ hA
  haveI : IsAlgClosed Ω := hA.ff.1
  refine ⟨IsLocalRing.ResidueField (EmbeddingUnitBall₂ j), inferInstance,
    ⟨j, EmbeddingUnitBall₂ j, IsLocalRing.residue _, ⟨⟨hA.ff.1, isAlgClosed_residueField_valuationSubring _, inferInstance⟩,
      IsLocalRing.residue_surjective, fun c => Iff.rfl, fun z => ⟨?_, ?_⟩⟩⟩, rfl⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨k', hk'⟩ := hA.smooth₅ (algebraMap Ω F c)
    haveI : FiniteDimensional ℚ_[l] k.1 := k.2
    haveI : FiniteDimensional ℚ_[l] k'.1 := k'.2
    let K : FinitePadicSubfield l := ⟨k.1 ⊔ k'.1, inferInstance⟩
    apply isAlgebraic_of_galois_fixed_of_ax hAx K
    intro σ hσ
    have hσk : IsIsometryFixingField k σ := ⟨hσ.1, fun a ha => hσ.2 a (le_sup_left (a := k.1) ha)⟩
    have hσk' : IsIsometryFixingField k' σ := ⟨hσ.1, fun a ha => hσ.2 a (le_sup_right (b := k'.1) ha)⟩
    obtain ⟨c', h1, h2⟩ := hA.cst σ hσk c
    rw [hk' σ hσk'] at h1
    have : c' = c := (algebraMap Ω F).injective h1.symm
    rw [← h2, this]
  · intro hz
    exact mem_range_of_isAlgebraic_padic j (fun a => hA.ff.2.2 _ (k.1.algebraMap_mem a)) z hz
end
end PadicSections.G.LocalCurveModels
