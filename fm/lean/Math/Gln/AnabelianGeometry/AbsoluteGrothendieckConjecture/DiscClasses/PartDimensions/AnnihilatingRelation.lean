import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.PartDimensions.ConeOfImage

namespace AbsoluteGrothendieck.DiscClassDeformation.PartDimensions
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [IsAlgClosed CC] [CharZero CC] {m h R f : ℕ}

def minorLinearForm (L : LeafModule₂ p CC m h R f) (z : Fin R × Fin R) : (Fin R → LeafSeriesFractionField m CC) →ₗ[LeafSeriesFractionField m CC] LeafSeriesFractionField m CC where
  toFun ψ := mn L ψ z.1 z.2
  map_add' ψ φ := by simp only [mn, Pi.add_apply]; ring
  map_smul' c ψ := by simp only [mn, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem exists_relation_annihilating_class_part (hB : Base_Cut p) (hM : Mul_Cut p) (hT : Th_Cut p) (L : LeafModule₂ p CC m h R f)
    {r : Fin (m + 1) → ℝ} {μ : ℝ} {q : ℕ} {v : Fin q → Fin R → LeafSeriesFractionField m CC} {γ : Fin q → CC} (hS : ExistsDiscData L r)
    (hC : Cond L μ r) (hG : Gens L r μ v γ) (x : CC) :
    ∃ n : ℕ, 1 + n ≤ Module.finrank (LeafSeriesFractionField m CC) (L.GrowthClassSpan r μ x) ∧ ∀ T : Finset (Fin (m + 1) → Fin h → ℤ_[p]),
      (∀ (g0 : PS m CC) (K : ℝ), 0 ≤ K → HLe L.β r g0 K → ∃ g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC,
        g0 = ∑ a ∈ T, br L.β a * g a ∧ ∀ a, HasGaussNormLe r (g a) K) →
      ∀ (α : Type) [Fintype α] (u : α → Fin R → LeafSeriesFractionField m CC), (∀ a, IsCocycleWithLocalizedMinors L r (u a)) → n * T.card < Fintype.card α →
      ∃ c : α → PS m CC, (∀ a, MvPowerSeries.IsRestricted r (c a)) ∧ (∃ a, c a ≠ 0) ∧
        ∃ o ∈ growthVectorSums L r μ {y | ¬ Near (L.β 0) μ x y}, ∑ a, (ik (c a) : LeafSeriesFractionField m CC) • u a - o ∈ L.W0 := by
  classical
  obtain ⟨-, hW, -⟩ := (hT CC m h R f L r μ hS hC).2 q v γ hG
  obtain ⟨hh, U, hD⟩ := id hS
  have hr : ∀ i, 0 ≤ r i := fun i => (hD.rg.gen i).1.le
  have hβ := hD.rg.add
  obtain ⟨-, -, h0, hd, -⟩ := hB CC m h R f L r hh U hD
  obtain ⟨n, z, hn, hz⟩ := exists_coordinates_finrank_add_le L.W0 (L.GrowthClassSpan r μ x) (by rw [hW]; exact le_sup_left) (minorLinearForm L)
    fun i w hw => (h0 w).mp hw i.1 i.2
  have h1 : Module.finrank (LeafSeriesFractionField m CC) L.W0 = 1 := finrank_span_singleton hd
  refine ⟨n, (Nat.add_le_add_right h1.ge n).trans hn, fun T hTd α _ u hu hc => ?_⟩
  choose e he hue using fun a => hG.2 (u a) (hu a)
  let A : Finset (Fin q) := Finset.univ.filter fun k => Near (L.β 0) μ x (γ k)
  let A' : Finset (Fin q) := Finset.univ.filter fun k => ¬ Near (L.β 0) μ x (γ k)
  have hin : ∀ a, IsCocycleWithLocalizedMinors L r (∑ k ∈ A, e a k • v k) := fun a =>
    (isCocycleWithLocalizedMinors_sum_and_map_sum L hr id (fun _ _ _ _ => rfl) A _ fun k _ =>
      isCocycleWithLocalizedMinors_smul L hr hβ (he a k) (isCocycleWithLocalizedMinors_of_mem_growthSpace L (hG.1 k))).1
  obtain ⟨c, hc1, hc2, hc3⟩ := exists_restricted_linear_relation (β := L.β) hr T hTd (α := α) (ι := Fin n) (by simpa using hc)
    (fun a i => minorLinearForm L (z i) (∑ k ∈ A, e a k • v k)) fun a i => by
      obtain ⟨-, K, hK⟩ := hin a
      exact ⟨K, hK _ _⟩
  have hI : ∑ a, (ik (c a) : LeafSeriesFractionField m CC) • ∑ k ∈ A, e a k • v k ∈ L.W0 := by
    refine (h0 _).mpr fun i j => hz _ ?_ (fun k => ?_) (i, j)
    · refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ ?_)
      rw [hW]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨k, (Finset.mem_filter.mp ‹k ∈ A›).2, rfl⟩)
    · rw [map_sum]
      simpa only [map_smul (minorLinearForm L (z k)) (ik _), smul_eq_mul] using hc3 k
  refine ⟨c, hc1, hc2, ∑ a, (ik (c a) : LeafSeriesFractionField m CC) • ∑ k ∈ A', e a k • v k, ?_, ?_⟩
  · refine AddSubmonoid.sum_mem _ fun a _ => ?_
    rw [Finset.smul_sum]
    refine AddSubmonoid.sum_mem _ fun k hk => ?_
    rw [smul_smul]
    obtain ⟨K, hK⟩ := memLocalizationAwayS_of_isRestricted L hβ (hc1 a)
    obtain ⟨K', hK'⟩ := he a k
    exact smul_mem_growthVectorSums L hM hS hC (hr 0) (hG.1 k) ⟨_, NLe_mul hr hβ hK hK'⟩ fun b hb =>
      (Finset.mem_filter.mp hk).2 (near_trans_of_additive (hβ 0) hb (near_symm_of_additive (hβ 0) (near_add_apply hC.1.le _ b)))
  · have h2 : ∑ a, (ik (c a) : LeafSeriesFractionField m CC) • (u a - ∑ k, e a k • v k) ∈ L.W0 :=
      L.W0.sum_mem fun a _ => L.W0.smul_mem _ (hue a)
    convert L.W0.add_mem h2 hI using 1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← smul_sub, ← smul_add, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k => Near (L.β 0) μ x (γ k)) fun k => e a k • v k]
    congr 1
    abel

end
end AbsoluteGrothendieck.DiscClassDeformation.PartDimensions
