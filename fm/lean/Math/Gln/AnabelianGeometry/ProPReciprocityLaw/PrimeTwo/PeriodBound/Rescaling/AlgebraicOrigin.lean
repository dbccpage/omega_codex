import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.ChartStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Disc
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rescaling.GaussSmallDiscPolynomials

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Rescale

open Filter Topology MumfordTateTateForms.LG ProP.Family ProP.Family.Varieties
open ProP.Count (algebraicOver)

variable {ι : ℂ ≃+* ℂ_[2]} {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} [Fact l.Prime] {Φ : Raw K₀ n g}
  {Z : LevelRing.Lin n g} {c : Fin g → ℕ} {w : Fin n → ℂ}

theorem dense_algebraic (ι : ℂ ≃+* ℂ_[2]) : Dense (ι '' MumfordTateTateForms.Qb) := (LevelRing.fieldRow.1 2).2 ι

theorem eventually_mem : ∀ᶠ v in nearby ι Φ w, v ∈ Φ.T := mem_inf_of_left (mem_principal_self _)

theorem eventually_nearby_goodReduction (isOpen : GoodReductionIsOpenAtTwo ι) (hg : 0 < g) (hS : LevelRing.Std Φ Z c)
    (hF : Φ.Fam l) (hw : w ∈ Φ.T) (disc : HasSmallDisc ι Φ l w) (good : GoodReduction (ι : ℂ →+* ℂ_[2]) (Z w)) :
    ∀ᶠ v in nearby ι Φ w, GoodReduction (ι : ℂ →+* ℂ_[2]) (Z v) := by
  obtain ⟨δ, pos, hδ⟩ := isOpen g _ hg (isPeriodMatrix_fibre hS hw) good
  obtain ⟨β, hβ⟩ := exists_torsion_eq hS
  obtain ⟨G, _, hG⟩ := hF.zero
  have nulls (v) (hv : v ∈ Φ.T) : ∃ ν ≠ (0 : ℂ), ∀ i, (G i).1 v = ν * null (Z v) (β i) := by
    obtain ⟨ν, ne, eq⟩ := hβ v hv
    refine ⟨ν, ne, fun i => ?_⟩
    rw [← (hG v hv).1, ← torsionThetaValue_zero 1, eq, torsionPoint, null]
    simp [Pi.zero_def]
  obtain ⟨μ, ne, hμ⟩ := nulls w hw
  filter_upwards [eventually_mem, eventually_all.2 fun i =>
    Metric.tendsto_nhds.1 ((disc.tendsto _ (G i).2).const_mul (ι μ⁻¹)) δ pos] with v hv near
  obtain ⟨ν, -, hν⟩ := nulls v hv
  refine hδ _ (μ⁻¹ * ν) (isPeriodMatrix_fibre hS hv) (β.surjective.forall.2 fun i => ?_)
  have := (near i).le
  rwa [Function.comp_apply, dist_eq_norm, ← map_mul, ← map_mul, ← map_sub, hμ, hν, inv_mul_cancel_left₀ ne,
    ← mul_assoc] at this

theorem frequently_algebraic (disc : HasSmallDisc ι Φ l w) : ∃ᶠ v in nearby ι Φ w, ∀ i, Φ.y v i ∈ MumfordTateTateForms.Qb := by
  have := mem_closure_iff_frequently.1 (dense_pi .univ (fun (_ : Fin n) _ => dense_algebraic ι) (ι ∘ Φ.y w))
  exact (frequently_map.1 (this.filter_mono disc.onto)).mono fun v h i =>
    ι.injective.mem_set_image.1 (h i trivial)

theorem mem_algebraicOver_empty {x : ℂ} : x ∈ algebraicOver ∅ ↔ x ∈ MumfordTateTateForms.Qb := by
  have := IntermediateField.isAlgebraic_adjoin (K := ℚ) (S := (∅ : Set ℂ)) (by simp)
  exact .trans ⟨fun h => IsAlgebraic.restrictScalars ℚ h, fun h => IsAlgebraic.tower_top _ h⟩
    mem_algebraicClosure_iff.symm

theorem exists_origin (isOpen : GoodReductionIsOpenAtTwo ι) (unramified : TateModulesAreUnramified ι) (hl : l ≠ 2)
    (hg : 0 < g) (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l) (hw : w ∈ Φ.T) (disc : HasSmallDisc ι Φ l w)
    (good : GoodReduction (ι : ℂ →+* ℂ_[2]) (Z w)) (ha : ‖ι (Φ.a w)‖ < 1) (s : ℂ)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    ∃ z ∈ Φ.T, ‖ι (Φ.a z)‖ < 1 ∧ (∀ i, ‖ι (s * (Φ.y w i - Φ.y z i))‖ < 1) ∧ ∃ K₁ ≥ K,
      FiniteDimensional ℚ K₁ ∧ Φ.a z ∈ K₁ ∧ (∀ i, Φ.y z i ∈ K₁) ∧ ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ K₁, σ c = c) →
        (∀ c, IsAlgebraic ℚ c → ‖ι c‖ ≤ 1 → ‖ι (σ c - c)‖ < 1) → IsTateMatrix (l := l) σ (Z z) (Z z) 1 := by
  have sheet := (disc.tendsto Φ.a (Algebra.subset_adjoin (.inl rfl))).norm.eventually_lt_const ha
  have near (i) : ∀ᶠ v in nearby ι Φ w, ‖ι (s * (Φ.y w i - Φ.y v i))‖ < 1 := by
    simpa using (((disc.tendsto (Φ.y · i) (Algebra.subset_adjoin (.inr (.inr ⟨i, rfl⟩)))).const_sub
      (ι (Φ.y w i))).const_mul (ι s)).norm.eventually_lt_const (u := 1) (by simp)
  obtain ⟨z, algebraic, hz, sheet, near, good⟩ := ((frequently_algebraic disc).and_eventually
    (eventually_mem.and (sheet.and ((eventually_all.2 near).and
      (eventually_nearby_goodReduction isOpen hg hS hF hw disc good))))).exists
  have coords : Set.range (Φ.y z) ⊆ algebraicOver ∅ :=
    Set.range_subset_iff.2 fun i => mem_algebraicOver_empty.2 (algebraic i)
  have primitive := mem_algebraicOver_empty.1 (mem_closedField.1
    ((fld_le_iff hS hF hz).2 coords (LevelRing.Z.reg_fld Φ z (Algebra.subset_adjoin (.inl rfl)))))
  obtain ⟨L, finite, hL⟩ := unramified l g _ hl ((isVarietyOver_fibre_iff hS hF hz).2 coords) good
  obtain ⟨K₁, le, finite₁, mem⟩ := LevelRing.L.adj_fin (K ⊔ L) (Option.elim · (Φ.a z) (Φ.y z))
    (Option.forall.2 ⟨primitive, algebraic⟩)
  exact ⟨z, hz, sheet, near, K₁, le_sup_left.trans le, finite₁, mem none, fun i => mem (some i),
    fun σ fix => hL σ fun c hc => fix c (le_sup_right.trans le hc)⟩

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Rescale
