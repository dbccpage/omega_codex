import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ScalarModule

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}
variable {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {R : ℕ} {b : Fin R → V}

theorem additive_apply_one_eq_zero {a : V → Fin h → ℤ_[p]} (ha : ∀ v w, a (v * w) = a v + a w) : a 1 = 0 := by
  have := ha 1 1
  rw [mul_one] at this
  exact add_eq_left.mp this.symm

theorem crossedMap_one_eq_zero {a : V → Fin h → ℤ_[p]} (ha : ∀ v w, a (v * w) = a v + a w) {E : V → padicIntMvPowerSeries p h}
    (hE : ∀ v w, E (v * w) = E v + th p (a v) * E w) : E 1 = 0 := by
  have := hE 1 1
  rw [mul_one, additive_apply_one_eq_zero ha, binomialMonomial_zero, one_mul] at this
  exact add_eq_left.mp this.symm

def crossedMapSemidirectHom (k : ℕ) {a : V → Fin h → ℤ_[p]} (ha : ∀ v w, a (v * w) = a v + a w)
    {E : V → padicIntMvPowerSeries p h} (hE : ∀ v w, E (v * w) = E v + th p (a v) * E w) : V →* truncatedSeriesSemidirect p h k where
  toFun v := ⟨Multiplicative.ofAdd (Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (E v)),
    Multiplicative.ofAdd (fun j => PadicInt.toZModPow k (a v j))⟩
  map_one' := by
    refine SemidirectProduct.ext ?_ ?_
    · show Multiplicative.ofAdd (Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (E 1)) =
        Multiplicative.ofAdd (0 : truncatedSeriesRing p h k)
      rw [crossedMap_one_eq_zero ha hE, map_zero]
    · show Multiplicative.ofAdd (fun j => PadicInt.toZModPow k (a 1 j)) =
        Multiplicative.ofAdd (0 : Fin h → ZMod (p ^ k))
      rw [additive_apply_one_eq_zero ha]
      congr 1
      funext j
      exact map_zero _
  map_mul' v w := by
    refine SemidirectProduct.ext ?_ ?_
    · show Multiplicative.ofAdd (Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (E (v * w))) =
        Multiplicative.ofAdd (Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (E v) +
          truncatedBinomialMonomial p h k (fun j => PadicInt.toZModPow k (a v j)) *
            Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (E w))
      rw [hE, map_add, map_mul, mk_binomialMonomial]
    · show Multiplicative.ofAdd (fun j => PadicInt.toZModPow k (a (v * w) j)) =
        Multiplicative.ofAdd ((fun j => PadicInt.toZModPow k (a v j)) +
          fun j => PadicInt.toZModPow k (a w j))
      rw [ha]
      congr 1
      funext j
      exact map_add _ _ _

theorem isLocallyConstant_crossedMapSemidirectHom (k : ℕ) {a : V → Fin h → ℤ_[p]} (ha : ∀ v w, a (v * w) = a v + a w)
    (hal : IsLocallyConstant fun v => fun j => PadicInt.toZModPow k (a v j))
    {E : V → padicIntMvPowerSeries p h} (hE : ∀ v w, E (v * w) = E v + th p (a v) * E w)
    (hl : IsLocallyConstant fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (E v)) :
    IsLocallyConstant (crossedMapSemidirectHom k ha hE) :=
  (hl.prodMk hal).comp fun pr =>
    (⟨Multiplicative.ofAdd pr.1, Multiplicative.ofAdd pr.2⟩ : truncatedSeriesSemidirect p h k)

theorem crossedMap_ext_of_basis (hb : IsFreeProPBasis p V R b) {a : V → Fin h → ℤ_[p]}
    (ha : ∀ v w, a (v * w) = a v + a w)
    (hal : ∀ k, IsLocallyConstant fun v => fun j => PadicInt.toZModPow k (a v j))
    {E1 E2 : V → padicIntMvPowerSeries p h} (h1 : ∀ v w, E1 (v * w) = E1 v + th p (a v) * E1 w)
    (h2 : ∀ v w, E2 (v * w) = E2 v + th p (a v) * E2 w)
    (l1 : ∀ k, IsLocallyConstant fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (E1 v))
    (l2 : ∀ k, IsLocallyConstant fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (E2 v))
    (hg : ∀ r, E1 (b r) = E2 (b r)) (v : V) : E1 v = E2 v := by
  refine eq_of_forall_sub_mem_maximalIdeal_pow p fun k => ?_
  rw [← Ideal.Quotient.eq]
  have e := locallyConstant_hom_ext_of_isPGroup hb (P_pgroup k) (isLocallyConstant_crossedMapSemidirectHom k ha (hal k) h1 (l1 k))
    (isLocallyConstant_crossedMapSemidirectHom k ha (hal k) h2 (l2 k)) fun r => by
      refine SemidirectProduct.ext ?_ rfl
      show Multiplicative.ofAdd (Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (E1 (b r))) =
        Multiplicative.ofAdd (Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (E2 (b r)))
      rw [hg r]
  exact congrArg (fun x : truncatedSeriesSemidirect p h k => Multiplicative.toAdd (α := truncatedSeriesRing p h k) x.left)
    (DFunLike.congr_fun e v)

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
