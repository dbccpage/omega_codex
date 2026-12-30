import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.BlockDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafCocycles
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.Twists

namespace AbsoluteGrothendieck.HolonomyTower.EigenbasisCoordinates
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h R f n : ℕ} {L : LeafModule₂ p CC 1 h R f}
  {wt : Fin n → ℤ}

theorem exists_common_denominator_powerSeries (ψ : Fin R → LeafSeriesFractionField 1 CC) : ∃ D : PS 1 CC, D ≠ 0 ∧ ∀ r, ∃ a : PS 1 CC, ik D * ψ r = ik a := by
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (PS 1 CC)) ψ
  refine ⟨D, nonZeroDivisors.coe_ne_zero D, fun r => ?_⟩
  obtain ⟨a, ha⟩ := hD r
  exact ⟨a, by rw [ha, Algebra.smul_def]⟩

theorem mem_HH_univ_of_integral {ψ : Fin R → LeafSeriesFractionField 1 CC} (h1 : ψ ∈ L.W1) (h2 : ∀ r, ∃ a : PS 1 CC, ψ r = ik a) :
    ψ ∈ L.KernelPreservingRows Set.univ := by
  choose a ha using h2
  exact ⟨h1, fun z _ _ => ⟨∑ r, a r * z r, trivial, by simp [ha]⟩⟩

theorem exists_coordinates_and_Th_mem_W1 (hd : L.LeafThetaConnection L.dK = 0) (hd1 : L.dK ∈ L.W1) (hL : L.Loc wt) :
    ∃ _ : EigenbasisCoordinates L wt, ∀ ψ ∈ L.W1, L.LeafThetaConnection ψ ∈ L.W1 := by
  obtain ⟨v, hv, hi, hH⟩ := hL
  let φ := Fintype.linearCombination (LeafSeriesFractionField 1 CC) (Fin.cons L.dK v : Fin (n + 1) → Fin R → LeafSeriesFractionField 1 CC)
  obtain ⟨ψ0, hψ0⟩ := φ.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr fun g hg => funext (Fintype.linearIndependent_iff.mp hi g hg))
  let co : (Fin R → LeafSeriesFractionField 1 CC) →ₗ[LeafSeriesFractionField 1 CC] (Fin n → LeafSeriesFractionField 1 CC) := (LinearMap.funLeft _ _ Fin.succ).comp ψ0
  have hco : ∀ (ψ : Fin R → LeafSeriesFractionField 1 CC) (g : Fin n → LeafSeriesFractionField 1 CC), ψ - ∑ k, g k • v k ∈ L.W0 → co ψ = g := by
    intro ψ g hg
    obtain ⟨c, hc⟩ := (mem_leafCoboundaries_iff L _).mp hg
    have h1 : ψ = φ (Fin.cons c g) := by
      simp [φ, Fintype.linearCombination_apply, Fin.sum_univ_succ, hc]
    have h2 : ψ0 ψ = Fin.cons c g := by rw [h1]; exact LinearMap.congr_fun hψ0 _
    funext k
    change ψ0 ψ k.succ = g k
    rw [h2, Fin.cons_succ]
  have hsp : ∀ ψ ∈ L.W1, ψ - ∑ k, co ψ k • v k ∈ L.W0 := by
    intro ψ hψ
    obtain ⟨D, hD, ha⟩ := exists_common_denominator_powerSeries ψ
    obtain ⟨g, hg⟩ := (hH _).mp (mem_HH_univ_of_integral (L.W1.smul_mem (ik D) hψ) ha)
    have h1 : ψ - ∑ k, ((ik D)⁻¹ * ik (g k) : LeafSeriesFractionField 1 CC) • v k ∈ L.W0 := by
      convert L.W0.smul_mem (ik D)⁻¹ hg using 1
      rw [smul_sub, smul_smul, inv_mul_cancel₀ (toFraction_ne_zero hD), one_smul, Finset.smul_sum]
      simp only [smul_smul]
    rw [hco ψ _ h1]; exact h1
  have hth0 : ∀ ψ ∈ L.W0, L.LeafThetaConnection ψ ∈ L.W0 := fun ψ hψ => by
    obtain ⟨c, rfl⟩ := (mem_leafCoboundaries_iff L ψ).1 hψ
    rw [rowTheta_smul, hd, smul_zero, add_zero]
    exact Submodule.smul_mem _ _ (dK_mem_W0 L)
  refine ⟨⟨co, fun ψ hψ => ⟨fun h0 => by simpa [h0] using hsp ψ hψ, fun h0 => hco ψ 0 (by simpa using h0)⟩, ?_, ?_, ?_⟩,
    ?_⟩
  · rw [eq_top_iff]
    intro g _
    exact ⟨∑ k, g k • v k, L.W1.sum_mem fun k _ => L.W1.smul_mem _ (hv k).1, hco _ _ (by simp)⟩
  · intro ψ hψ
    apply hco
    have h1 := hth0 _ (hsp ψ hψ)
    rw [rowTheta_sub, rowTheta_sum] at h1
    convert L.W0.add_mem h1 (L.W0.sum_mem (t := Finset.univ) fun k _ => L.W0.smul_mem (co ψ k) (hv k).2) using 1
    simp only [rowTheta_smul, ThK, add_smul, Finset.sum_add_distrib, smul_sub, Finset.sum_sub_distrib, smul_smul,
      mul_comm]
    abel
  · intro ψ hψ
    rw [hH]
    constructor
    · rintro ⟨g, hg⟩ k
      exact ⟨g k, by rw [hco ψ _ hg]⟩
    · intro hk
      choose g hg using hk
      exact ⟨g, by simpa only [hg] using hsp ψ hψ⟩
  · intro ψ hψ
    have h01 : L.W0 ≤ L.W1 := (Submodule.span_singleton_le_iff_mem _ _).2 hd1
    have h1 := h01 (hth0 _ (hsp ψ hψ))
    rw [rowTheta_sub, rowTheta_sum] at h1
    refine (L.W1.sub_mem_iff_left (L.W1.sum_mem fun k _ => ?_)).mp h1
    rw [rowTheta_smul]
    exact L.W1.add_mem (L.W1.smul_mem _ (hv k).1) (L.W1.smul_mem _
      ((L.W1.sub_mem_iff_left (L.W1.smul_mem _ (hv k).1)).mp (h01 (hv k).2)))

theorem iSupIndep_map_co_and_finrank_eq (c : EigenbasisCoordinates L wt) (hd : L.dK ≠ 0) (X : Type) [Fintype X]
    (W : X → Submodule (LeafSeriesFractionField 1 CC) (Fin R → LeafSeriesFractionField 1 CC)) (mu : X → ℕ)
    (hW : ∀ x, L.W0 ≤ W x ∧ W x ≤ L.W1 ∧ Module.finrank (LeafSeriesFractionField 1 CC) (W x) = mu x + 1) (hs : ∑ x, mu x = n)
    (ht : L.W0 ⊔ iSup W = L.W1) (h01 : L.W0 ≤ L.W1) : iSupIndep (fun x => (W x).map c.co) ∧ (⨆ x, (W x).map c.co) = ⊤ ∧
      ∀ x, Module.finrank (LeafSeriesFractionField 1 CC) ((W x).map c.co) = mu x := by
  classical
  have h1 : (⨆ x, (W x).map c.co) = ⊤ := by
    have h0 : L.W0.map c.co = ⊥ := eq_bot_iff.mpr (by
      rintro _ ⟨ψ, hψ, rfl⟩
      exact (c.ker ψ (h01 hψ)).mpr hψ)
    rw [← c.sur, ← ht, Submodule.map_sup, h0, bot_sup_eq, Submodule.map_iSup]
  have h2 : ∀ x, Module.finrank (LeafSeriesFractionField 1 CC) ((W x).map c.co) = mu x := by
    intro x
    have h3 := LinearMap.finrank_range_add_finrank_ker (c.co.domRestrict (W x))
    have h4 : LinearMap.ker (c.co.domRestrict (W x)) = L.W0.comap (W x).subtype := by
      ext ψ
      exact c.ker ψ ((hW x).2.1 ψ.2)
    rw [h4, (Submodule.comapSubtypeEquivOfLe (hW x).1).finrank_eq, LinearMap.range_domRestrict, (hW x).2.2,
      show Module.finrank (LeafSeriesFractionField 1 CC) L.W0 = 1 from finrank_span_singleton hd] at h3
    omega
  refine ⟨?_, h1, h2⟩
  have hsur : Function.Surjective (DirectSum.coeLinearMap fun x => (W x).map c.co) := by
    rw [← LinearMap.range_eq_top, DirectSum.range_coeLinearMap, h1]
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := DirectSum.coeLinearMap fun x => (W x).map c.co) (by
      rw [Module.finrank_directSum]; simp [h2, hs])).mpr hsur
  exact DirectSum.IsInternal.submodule_iSupIndep ⟨hinj, hsur⟩

end
end AbsoluteGrothendieck.HolonomyTower.EigenbasisCoordinates
