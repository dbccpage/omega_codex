import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.PartDimensions.DimensionInequality

namespace AbsoluteGrothendieck.DiscClassDeformation.PartDimensions
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [IsAlgClosed CC] [CharZero CC] {m h R f : ℕ}

theorem sum_finrank_classPart_eq (hB : Base_Cut p) (hT : Th_Cut p) (L : LeafModule₂ p CC m h R f) {r : Fin (m + 1) → ℝ} {μ : ℝ} {q : ℕ}
    {v : Fin q → Fin R → LeafSeriesFractionField m CC} {γ : Fin q → CC} (hS : ExistsDiscData L r) (hC : Cond L μ r) (hG : Gens L r μ v γ)
    (XX : Finset CC) (h1 : ∀ x ∈ XX, ∀ x' ∈ XX, Near (L.β 0) μ x x' → x = x')
    (h2 : ∀ k, ∃ x ∈ XX, Near (L.β 0) μ x (γ k)) :
    1 + ∑ x ∈ XX, (Module.finrank (LeafSeriesFractionField m CC) (L.GrowthClassSpan r μ x) - 1) + f = R ∧
      ∀ x, 1 ≤ Module.finrank (LeafSeriesFractionField m CC) (L.GrowthClassSpan r μ x) := by
  obtain ⟨-, hW, hW1, -, hX⟩ := (hT CC m h R f L r μ hS hC).2 q v γ hG
  obtain ⟨hh, U, hD⟩ := id hS
  obtain ⟨-, -, -, hd, h01, hrk, -⟩ := hB CC m h R f L r hh U hD
  have h0 : Module.finrank (LeafSeriesFractionField m CC) L.W0 = 1 := finrank_span_singleton hd
  refine ⟨?_, fun x => h0.ge.trans (Submodule.finrank_mono (by rw [hW]; exact le_sup_left))⟩
  have e : (L.W0 ⊔ ⨆ x ∈ XX, L.GrowthClassSpan r μ x : Submodule (LeafSeriesFractionField m CC) (Fin R → LeafSeriesFractionField m CC)) = L.W1 := by
    refine le_antisymm (sup_le h01 (iSup₂_le fun x _ => Submodule.span_le.mpr fun ψ hψ => hψ.1)) ?_
    rw [hW1]
    refine sup_le le_sup_left (le_sup_of_le_right (Submodule.span_le.mpr ?_))
    rintro _ ⟨k, rfl⟩
    obtain ⟨x, hx, hn⟩ := h2 k
    refine (le_iSup₂ (f := fun x (_ : x ∈ XX) => L.GrowthClassSpan r μ x) x hx) ?_
    rw [hW]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨k, hn, rfl⟩)
  rw [← (hX XX h1).2, e, hrk]
end

theorem dl9_deformationInequalityOfParts (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.DiscClassDeformation.DeformationInequalityOfParts p := by
  intro hU hB _ hM hT hCo hJ CC _ _ _ _ _ h R f L0 r μ K q v γ hS hC hG
  classical
  obtain ⟨δ, hδ, hcone⟩ := mem_coboundaries_of_map_sub_mem_of_separated hB hM hT hCo L0 hS hC hG
  obtain ⟨hh, U, hD⟩ := id hS
  have hr : ∀ i, 0 < r i := fun i => (hD.rg.gen i).1
  obtain ⟨ε, η, hε, hη, hj⟩ := hJ CC h R f L0.β r K δ hD.rg hδ
  have hom : 0 < expConvergenceRadius p := expConvergenceRadius_pos₆
  refine ⟨ε, min η (min μ (expConvergenceRadius p / r 0 / 2)), hε, lt_min hη (lt_min hC.1 (by have := hr 0; positivity)),
    fun L1 hh0 hh1 U0 U1 hD0 hD1 hβ hTc hdc hρc q1 v1 γ1 hG1 x => ?_⟩
  obtain ⟨j, C, hj⟩ := hj L0 L1 hh0 hh1 U0 U1 rfl hD0 hD1 (fun i a => (hβ i a).trans (min_le_left _ _)) hTc hdc hρc
  have hS1 : ExistsDiscData L1 r := ⟨hh1, U1, hD1⟩
  have hC1 : Cond L1 μ r := ⟨hC.1, hC.2.1, fun i => i.elim0⟩
  have hc : ∀ a, ‖L1.β 0 a - L0.β 0 a‖ ≤ μ := fun a =>
    (hβ 0 a).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc' : ∀ i a, r i * ‖L1.β i a - L0.β i a‖ < expConvergenceRadius p := fun i a => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h1 := (hβ 0 a).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 (hr 0).le
    have h3 : r 0 * (expConvergenceRadius p / r 0 / 2) = expConvergenceRadius p / 2 := by have := (hr 0).ne'; field_simp
    linarith
  have hle := finrank_classPart_le hU hB hM hT L0 L1 hS hS1 hC hG hG1 hc hc' hj (hcone L1 j C hS1 hj)
  obtain ⟨XX, hx, hX1, hX2⟩ := exists_finset_representatives (Near (L0.β 0) μ)
    (fun y => near_of_norm_sub_le (hD.rg.add 0) (by simpa using hC.1.le)) (fun _ _ => near_symm_of_additive (hD.rg.add 0)) x
    (Finset.univ.image γ ∪ Finset.univ.image γ1)
  obtain ⟨e0, g0⟩ := sum_finrank_classPart_eq hB hT L0 hS hC hG XX hX1 fun k => hX2 _ (by simp)
  obtain ⟨e1, g1⟩ := sum_finrank_classPart_eq hB hT L1 hS1 hC1 hG1 XX (fun y hy y' hy' hn => hX1 y hy y' hy' (near_of_near_of_norm_sub_le hc hn))
    fun k => by
      obtain ⟨y, hy, hn⟩ := hX2 (γ1 k) (by simp)
      exact ⟨y, hy, near_of_near_of_norm_sub_le (fun a => by rw [norm_sub_rev]; exact hc a) hn⟩
  have h4 := (Finset.sum_eq_sum_iff_of_le (s := XX)
    (f := fun y => Module.finrank (LeafSeriesFractionField 0 CC) (L1.GrowthClassSpan r μ y) - 1)
    (g := fun y => Module.finrank (LeafSeriesFractionField 0 CC) (L0.GrowthClassSpan r μ y) - 1)
    fun y _ => Nat.sub_le_sub_right (hle y) 1).mp (by omega) x hx
  have h5 := g0 x
  have h6 := g1 x
  omega

end
end AbsoluteGrothendieck.DiscClassDeformation.PartDimensions
