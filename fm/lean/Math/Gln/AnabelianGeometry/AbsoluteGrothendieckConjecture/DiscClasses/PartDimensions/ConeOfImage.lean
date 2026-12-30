import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.PartDimensions.GrowthVectorSums

namespace AbsoluteGrothendieck.DiscClassDeformation.PartDimensions
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [IsAlgClosed CC] [CharZero CC] {h R f : ℕ}

def almostCommutesWithConnection (L0 L1 : LeafModule₂ p CC 0 h R f) (r : Fin 1 → ℝ) (δ : ℝ) (j : (Fin R → LeafSeriesFractionField 0 CC) → Fin R → LeafSeriesFractionField 0 CC) (C : ℝ) :
    Prop := ∀ ψ, IsCocycleWithLocalizedMinors L1 r ψ → IsCocycleWithLocalizedMinors L0 r (j ψ) ∧
  (∀ ψ', IsCocycleWithLocalizedMinors L1 r ψ' → j (ψ + ψ') = j ψ + j ψ') ∧
  (∀ g : PS 0 CC, MvPowerSeries.IsRestricted r g → j ((ik g : LeafSeriesFractionField 0 CC) • ψ) = (ik g : LeafSeriesFractionField 0 CC) • j ψ) ∧
  (j ψ ∈ L0.W0 ↔ ψ ∈ L1.W0) ∧ ∀ K' : ℝ, 0 ≤ K' → (L1.Bd r ψ K' → L0.Bd r (j ψ) (C * K')) ∧
    (L0.Bd r (j ψ) K' → L0.Bd r (j (L1.na ψ) - L0.na (j ψ)) (δ * K'))

theorem ultrametricBound_cocycle_leafBound (hB : Base_Cut p) (L : LeafModule₂ p CC 0 h R f) {r : Fin 1 → ℝ} (hS : ExistsDiscData L r) :
    UltrametricBound CC fun (x : Fin R → LeafSeriesFractionField 0 CC) (K : ℝ) => x ∈ L.W1 ∧ L.Bd r x K := by
  obtain ⟨hh, U, hD⟩ := hS
  have hr : ∀ i, 0 ≤ r i := fun i => (hD.rg.gen i).1.le
  obtain ⟨⟨A, -, -, hA⟩, -⟩ := hB CC 0 h R f L r hh U hD
  refine ⟨fun x K K' h1 h2 => ⟨h1.1, classNormLe_mono L (hr 0) h1.2 h2⟩, fun x y K h1 h2 => ⟨L.W1.add_mem h1.1 h2.1, ?_⟩,
    fun c x K h1 => ?_, fun K _ => ⟨L.W1.zero_mem, Bd_of_mem_W0 L L.W0.zero_mem K⟩⟩
  · simpa only [max_self] using classNormLe_add L hr h1.2 h2.2
  · rw [hA]
    exact ⟨L.W1.smul_mem _ h1.1, classNormLe_smul L hr expSeries_mul_expSeries hD.rg.add
      (NLe_of_HLe (HLe_C (additiveForm_apply_zero hD.rg.add) c)) h1.2⟩

theorem map_X_sub_C_sub_eq_nabla_commutator (hB : Base_Cut p) {L0 L1 : LeafModule₂ p CC 0 h R f} {r : Fin 1 → ℝ} (hS1 : ExistsDiscData L1 r) {δ C : ℝ}
    {j : (Fin R → LeafSeriesFractionField 0 CC) → Fin R → LeafSeriesFractionField 0 CC} (hj : almostCommutesWithConnection L0 L1 r δ j C) (y : CC) {u : Fin R → LeafSeriesFractionField 0 CC}
    (hu : IsCocycleWithLocalizedMinors L1 r u) : IsCocycleWithLocalizedMinors L1 r (L1.na u) ∧ j (L1.pol (Polynomial.X - Polynomial.C y) u) -
      (L0.na (j u) - (ik (MvPowerSeries.C y) : LeafSeriesFractionField 0 CC) • j u) = j (L1.na u) - L0.na (j u) := by
  obtain ⟨hh, U, hD⟩ := hS1
  have hr : ∀ i, 0 ≤ r i := fun i => (hD.rg.gen i).1.le
  obtain ⟨-, -, -, -, -, -, -, hT, -, -, -, ⟨C', -, -, hC⟩, -⟩ := hB CC 0 h R f L1 r hh U hD
  have h1 : IsCocycleWithLocalizedMinors L1 r (L1.na u) := by
    obtain ⟨a, K, b⟩ := hu
    exact ⟨nabla_mem_of_theta_stable L1 _ hT a, _, ((hC u K).1 b).1⟩
  have h2 := MvPowerSeries.isRestricted_C r (-y)
  refine ⟨h1, ?_⟩
  have e : L1.pol (Polynomial.X - Polynomial.C y) u = L1.na u + (ik (MvPowerSeries.C (-y)) : LeafSeriesFractionField 0 CC) • u := by
    rw [pol_X_sub_C, map_neg, map_neg, neg_smul, sub_eq_add_neg]
  rw [e, (hj _ h1).2.1 _ (isCocycleWithLocalizedMinors_smul L1 hr hD.rg.add (memLocalizationAwayS_of_isRestricted L1 hD.rg.add h2) hu), (hj _ hu).2.2.1 _ h2,
    map_neg, map_neg, neg_smul]
  abel

theorem mem_coboundaries_of_map_sub_mem_of_separated (hB : Base_Cut p) (hM : Mul_Cut p) (hT : Th_Cut p) (hCo : Cone_Cut p) (L0 : LeafModule₂ p CC 0 h R f)
    {r : Fin 1 → ℝ} {μ : ℝ} {q : ℕ} {v : Fin q → Fin R → LeafSeriesFractionField 0 CC} {γ : Fin q → CC} (hS : ExistsDiscData L0 r)
    (hC : Cond L0 μ r) (hG : Gens L0 r μ v γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (L1 : LeafModule₂ p CC 0 h R f) (j : (Fin R → LeafSeriesFractionField 0 CC) → Fin R → LeafSeriesFractionField 0 CC) (C : ℝ), ExistsDiscData L1 r →
      almostCommutesWithConnection L0 L1 r δ j C → ∀ S S' : Set CC, (∀ y ∈ S, ∀ c ∈ S', μ < ‖c - y‖) →
      ∀ w ∈ growthVectorSums L1 r μ S, ∀ o ∈ growthVectorSums L0 r μ S', j w - o ∈ L0.W0 → w ∈ L1.W0 := by
  obtain ⟨⟨Γ, hF, ⟨K0, hAc⟩, C0, hsp⟩, -⟩ := (hT CC 0 h R f L0 r μ hS hC).2 q v γ hG
  have hBS := ultrametricBound_cocycle_leafBound hB L0 hS
  obtain ⟨hh, U, hD⟩ := id hS
  have hr : ∀ i, 0 ≤ r i := fun i => (hD.rg.gen i).1.le
  obtain ⟨⟨A, hA1, hA2, hA3⟩, -, -, -, h01, -, -, hTh, -, -, hsep, -⟩ := hB CC 0 h R f L0 r hh U hD
  have hna := fun ψ => nabla_mem_of_theta_stable L0 _ hTh (ψ := ψ)
  have polarization_condition := fun P ψ => connectionPolynomial_mem_of_stable L0 _ hna P (ψ := ψ)
  obtain ⟨δ, hδ, hc⟩ := hCo CC (Fin R → LeafSeriesFractionField 0 CC) _ A Γ μ hD.rg.np hC.1 hBS hF
    ⟨K0, fun P B0 x K h1 h2 => by rw [hA2]; exact ⟨polarization_condition P x h2.1, hAc P B0 x K h1 h2.1 h2.2⟩⟩
    ⟨C0, fun x K hK hx => by
      obtain ⟨φ, h1, h2⟩ := hsp x hx.1 K hK hx.2
      exact ⟨φ, fun ε _ => ⟨h01 h1, Bd_of_mem_W0 L0 h1 ε⟩, fun g hg k => by
        rw [hA2]; exact ⟨polarization_condition _ _ (h2 g hg).1, (h2 g hg).2 k⟩⟩⟩
  refine ⟨δ, hδ, fun L1 j C hS1 hj S S' hSS w hw o ho hwo => ?_⟩
  have hC1 : Cond L1 μ r := ⟨hC.1, hC.2.1, fun i => i.elim0⟩
  obtain ⟨n, y, w', hy, hw', rfl⟩ := exists_separated_fin_sum_of_mem_growthVectorSums L1 hM hS1 hC1 hr hw
  obtain ⟨n', c, o', -, ho', rfl⟩ := exists_separated_fin_sum_of_mem_growthVectorSums L0 hM hS hC hr ho
  obtain ⟨hh1, U1, hD1⟩ := id hS1
  obtain ⟨-, -, -, -, -, -, -, hTh1, -⟩ := hB CC 0 h R f L1 r hh1 U1 hD1
  have hmr : ∀ i k, IsCocycleWithLocalizedMinors L1 r (L1.pol ((Polynomial.X - Polynomial.C (y i)) ^ k) (w' i)) := fun i k => by
    obtain ⟨h1, K, h2⟩ := (hw' i).2
    exact ⟨connectionPolynomial_mem_of_stable L1 _ (fun ψ => nabla_mem_of_theta_stable L1 _ hTh1 (ψ := ψ)) _ h1, _, h2 k⟩
  have hsum := isCocycleWithLocalizedMinors_sum_and_map_sum L1 hr j (fun ψ h1 => (hj ψ h1).2.1) Finset.univ w' fun i _ => isCocycleWithLocalizedMinors_of_mem_growthSpace L1 (hw' i).2
  have key := hc n n' y (fun i k => j (L1.pol ((Polynomial.X - Polynomial.C (y i)) ^ k) (w' i))) c o' hy
    (fun i => by
      obtain ⟨K, hK, -, h2⟩ := exists_growth_constant_of_mem L1 (hr 0) hC.1.le (hw' i).2
      refine ⟨C * K, fun k => ⟨(hj _ (hmr i k)).1.1, ?_⟩⟩
      rw [mul_assoc]
      exact ((hj _ (hmr i k)).2.2.2.2 _ (mul_nonneg hK (pow_nonneg hC.1.le k))).1 (h2 k))
    (fun i k K hK hz => by
      obtain ⟨h1, h2⟩ := map_X_sub_C_sub_eq_nabla_commutator hB hS1 hj (y i) (hmr i k)
      rw [pow_succ', connectionPolynomial_mul, hA1, hA3, h2]
      exact ⟨L0.W1.sub_mem (hj _ h1).1.1 (hna _ hz.1), ((hj _ (hmr i k)).2.2.2.2 K hK).2 hz.2⟩)
    (fun l => by
      obtain ⟨h1, K, h2⟩ := (ho' l).2
      exact ⟨K, fun k => by rw [hA2]; exact ⟨polarization_condition _ _ h1, h2 k⟩⟩)
    (fun i l => hSS _ (hw' i).1 _ (ho' l).1)
    (fun ε _ => by
      simp only [pow_zero, connectionPolynomial_one]
      rw [← hsum.2]
      exact ⟨h01 hwo, Bd_of_mem_W0 L0 hwo ε⟩)
  refine L1.W0.sum_mem fun i _ => (hj _ (isCocycleWithLocalizedMinors_of_mem_growthSpace L1 (hw' i).2)).2.2.2.1.mp (hsep _ fun ε hε => ?_)
  simpa only [pow_zero, connectionPolynomial_one] using (key i ε hε).2

end
end AbsoluteGrothendieck.DiscClassDeformation.PartDimensions
