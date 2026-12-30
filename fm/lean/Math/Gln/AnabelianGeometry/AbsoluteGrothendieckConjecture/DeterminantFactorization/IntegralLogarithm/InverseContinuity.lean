import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.Continuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.Compactness
namespace AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.ConfigurationProductFibres MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem integralCoeffContinuousOn_of_integralLogarithm {h : ℕ} {T : Type} [TopologicalSpace T] {S : Set T} {c ν : T → padicIntMvPowerSeries p h}
    (h1 : ∀ t ∈ S, constantCoeff (c t) = 1) (h2 : ∀ t ∈ S, IsIntegralLogarithm p (c t) (ν t))
    (h0 : ∀ t ∈ S, lin p (c t) = 0) (hν : integralCoeffContinuousOn S ν) : integralCoeffContinuousOn S c := by
  classical
  let K : Set ((Fin h →₀ ℕ) → ℤ_[p]) :=
    {b | b 0 = 1} ∩ ⋂ i : Fin h, {b | b (Finsupp.single i 1) = 0}
  have hK : IsClosed K := (isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_iInter fun i => isClosed_eq (continuous_apply _) continuous_const)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  have hmem : ∀ b : (Fin h →₀ ℕ) → ℤ_[p], b ∈ K ↔
      constantCoeff (b : padicIntMvPowerSeries p h) = 1 ∧ lin p (b : padicIntMvPowerSeries p h) = 0 := fun b => by
    simp only [K, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun hb => ⟨hb.1, funext hb.2⟩, fun hb => ⟨hb.1, fun i => congrFun hb.2 i⟩⟩
  let νf : ((Fin h →₀ ℕ) → ℤ_[p]) → ((Fin h →₀ ℕ) → ℤ_[p]) := fun b =>
    if hb : constantCoeff (b : padicIntMvPowerSeries p h) = 1 then Classical.choose (exists_isIntegralLogarithm (b : padicIntMvPowerSeries p h) hb) else 0
  have hνf : ∀ b ∈ K, IsIntegralLogarithm p (b : padicIntMvPowerSeries p h) (νf b : padicIntMvPowerSeries p h) := fun b hb => by
    have hb1 := ((hmem b).1 hb).1
    simp only [νf, dif_pos hb1]
    exact (Classical.choose_spec (exists_isIntegralLogarithm (b : padicIntMvPowerSeries p h) hb1)).1
  have hcont : integralCoeffContinuousOn K (fun b => (νf b : padicIntMvPowerSeries p h)) :=
    integralCoeffContinuousOn_integralLogarithm (T := (Fin h →₀ ℕ) → ℤ_[p]) (S := K)
      (c := fun b : (Fin h →₀ ℕ) → ℤ_[p] => (b : padicIntMvPowerSeries p h)) (ν := fun b => (νf b : padicIntMvPowerSeries p h)) (fun b hb => ((hmem b).1 hb).1) hνf
      (fun I => (continuous_apply I).continuousOn)
  let Φ : K → ((Fin h →₀ ℕ) → ℤ_[p]) := fun b => νf b.1
  have hΦc : Continuous Φ := continuous_pi fun I =>
    (hcont I).comp_continuous continuous_subtype_val fun b => b.2
  have hΦi : Function.Injective Φ := fun b b' e => by
    have hb := (hmem b.1).1 b.2
    have hb' := (hmem b'.1).1 b'.2
    have h2' := hνf b'.1 b'.2
    have e' : (νf b.1 : padicIntMvPowerSeries p h) = νf b'.1 := e
    rw [← e'] at h2'
    exact Subtype.ext (isIntegralLogarithm_injective hb.1 hb'.1 (by rw [hb.2, hb'.2]) (hνf b.1 b.2) h2')
  have hind := (hΦc.isClosedEmbedding hΦi).isEmbedding.isInducing
  have hcK : ∀ t ∈ S, c t ∈ K := fun t ht => (hmem (c t)).2 ⟨h1 t ht, h0 t ht⟩
  let g : S → K := fun t => ⟨c t.1, hcK t.1 t.2⟩
  have hg : Continuous g := by
    rw [hind.continuous_iff]
    have e : Φ ∘ g = fun t : S => (ν t.1 : (Fin h →₀ ℕ) → ℤ_[p]) := funext fun t =>
      isIntegralLogarithm_unique (hνf _ (hcK t.1 t.2)) (h2 t.1 t.2)
    rw [e]
    exact continuous_pi fun I => continuousOn_iff_continuous_restrict.1 (hν I)
  intro I
  rw [continuousOn_iff_continuous_restrict]
  exact (continuous_apply I).comp (continuous_subtype_val.comp hg)

end
end AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
