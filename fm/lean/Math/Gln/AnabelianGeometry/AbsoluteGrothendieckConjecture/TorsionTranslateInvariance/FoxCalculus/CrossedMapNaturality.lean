import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxCalculus.SublatticeRange
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenTransport.Composition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.CrossedMapUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.BasisImages

namespace AbsoluteGrothendieck.W72.Fox
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
  AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {R h h' : ℕ} {b : Fin R → V}
  {ab : F → Fin h → ℤ_[p]} {ab' : F → Fin h' → ℤ_[p]}

theorem lc_ab (hab' : ∀ i, IsHom p V fun y => ab' y i) (M : Fin h' → Fin h → ℤ_[p])
    (hπ : ∀ v ∈ V, ab v = ∑ k, ab' v k • M k) (k : ℕ) :
    IsLocallyConstant fun v : V => fun j => PadicInt.toZModPow k (ab (v : F) j) := by
  have hl : IsLocallyConstant fun v : V => fun i => PadicInt.toZModPow k (ab' (v : F) i) :=
    isLocallyConstant_pi_fin fun i => (isLocallyConstant_toZModPow₃ k).comp_continuous (hab' i).1.domRestrict
  have e : (fun v : V => fun j => PadicInt.toZModPow k (ab (v : F) j)) =
      (fun c : Fin h' → ZMod (p ^ k) => fun j => ∑ i, c i * PadicInt.toZModPow k (M i j)) ∘
        fun v : V => fun i => PadicInt.toZModPow k (ab' (v : F) i) := by
    funext v j
    rw [Function.comp_apply, hπ v v.2, Finset.sum_apply, map_sum]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  rw [e]
  exact hl.comp _

theorem abelianisation_mul_of_factor (hab' : ∀ i, IsHom p V fun y => ab' y i) (M : Fin h' → Fin h → ℤ_[p])
    (hπ : ∀ v ∈ V, ab v = ∑ k, ab' v k • M k) {v w : F} (hv : v ∈ V) (hw : w ∈ V) :
    ab (v * w) = ab v + ab w := by
  rw [hπ _ (V.mul_mem hv hw), hπ v hv, hπ w hw, abelianCoords_mul hab' hv hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.add_apply, add_smul]

theorem pushforward_groupLike_eq (M : Fin h' → Fin h → ℤ_[p]) (hπ : ∀ v ∈ V, ab v = ∑ k, ab' v k • M k) {v : F}
    (hv : v ∈ V) : binomialSubstRingHom M (th p (ab' v)) = th p (ab v) := by
  rw [binomialSubstRingHom_binomialMonomial, hπ v hv]

theorem crossedMap_eq_sum_of_basis (hb : IsFreeProPBasis p V R b) (hab' : ∀ i, IsHom p V fun y => ab' y i)
    (M : Fin h' → Fin h → ℤ_[p]) (hπ : ∀ v ∈ V, ab v = ∑ k, ab' v k • M k)
    {E : F → padicIntMvPowerSeries p h} (hE : ∀ v ∈ V, ∀ y ∈ V, E (v * y) = E v + th p (ab v) * E y)
    (hEl : ∀ k, IsLocallyConstant fun y : V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (E y))
    {D' : F → Fin R → padicIntMvPowerSeries p h'} (hD : ∀ v ∈ V, ∀ y ∈ V, D' (v * y) = D' v + th p (ab' v) • D' y)
    (hDl : ∀ k l, IsLocallyConstant fun y : V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h' ^ k) (D' y l))
    (hDb : ∀ l, D' (b l) = Pi.single l 1) {y : F} (hy : y ∈ V) :
    E y = ∑ l, E (b l) * binomialSubstRingHom M (D' y l) := by
  have hsub : padicSeriesMaximalIdeal p h' ^ 0 ≤ (padicSeriesMaximalIdeal p h ^ 0).comap (binomialSubstRingHom M) := fun f hf => binomialSubstRingHom_mem_pow _ 0 hf
  clear hsub
  refine crossedMap_ext_of_basis (a := fun v : V => ab (v : F)) hb (fun v w => abelianisation_mul_of_factor hab' M hπ v.2 w.2)
    (lc_ab hab' M hπ) (E1 := fun v : V => E v)
    (E2 := fun v : V => ∑ l, E (b l) * binomialSubstRingHom M (D' v l))
    (fun v w => hE v v.2 w w.2) (fun v w => ?_) hEl (fun k => ?_) (fun r => ?_) ⟨y, hy⟩
  · show ∑ l, E (b l) * binomialSubstRingHom M (D' ((v : F) * w) l) =
      ∑ l, E (b l) * binomialSubstRingHom M (D' v l) + th p (ab (v : F)) * ∑ l, E (b l) * binomialSubstRingHom M (D' w l)
    rw [hD _ v.2 _ w.2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, pushforward_groupLike_eq M hπ v.2]
    ring
  · have hsub : padicSeriesMaximalIdeal p h' ^ k ≤ (padicSeriesMaximalIdeal p h ^ k).comap (binomialSubstRingHom M) := fun f hf => binomialSubstRingHom_mem_pow _ k hf
    have e : (fun v : V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (∑ l, E (b l) * binomialSubstRingHom M (D' v l))) =
        (fun c : Fin R → (padicIntMvPowerSeries p h' ⧸ padicSeriesMaximalIdeal p h' ^ k) =>
          ∑ l, Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (E (b l)) * Ideal.quotientMap _ (binomialSubstRingHom M) hsub (c l)) ∘
          fun v : V => fun l => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h' ^ k) (D' v l) := by
      funext v
      rw [Function.comp_apply, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, Ideal.quotientMap_mk]
    rw [e]
    exact (isLocallyConstant_pi_fin fun l => hDl k l).comp _
  · show E (b r) = ∑ l, E (b l) * binomialSubstRingHom M (D' (b r) l)
    rw [hDb r, Finset.sum_eq_single r]
    · rw [Pi.single_eq_same, map_one, mul_one]
    · intro l _ hl
      rw [Pi.single_eq_of_ne hl, map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ r) h
end

end
end AbsoluteGrothendieck.W72.Fox
