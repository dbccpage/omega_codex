import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.BasisImages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.CrossedMapUniqueness

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.FreeQuotientModule
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h r : ℕ}
variable {F Q : Type} [Group F] [TopologicalSpace F] [Group Q] {V : Subgroup F}

variable (p) in
def homsDeterminedByGenerators (f : F →* Q) (V : Subgroup F) (e : Fin r → V) : Prop :=
  ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ φ φ' : V →* P, IsLocallyConstant φ →
    IsLocallyConstant φ' → (∀ v : V, f v = 1 → φ v = 1) → (∀ v : V, f v = 1 → φ' v = 1) →
    (∀ j, φ (e j) = φ' (e j)) → φ = φ'

theorem isLocallyConstant_of_comp_quotientMap {A B Y : Type} [TopologicalSpace A] [TopologicalSpace B] {π : A → B} (hπ : IsQuotientMap π)
    {φ : B → Y} (hφ : IsLocallyConstant (φ ∘ π)) : IsLocallyConstant φ :=
  fun s => hπ.isOpen_preimage.mp (hφ s)

theorem homsDeterminedByGenerators_of_quotient {G : Type} [Group G] [TopologicalSpace G] {W : Subgroup G} {a : Fin r → W} (f : F →* Q)
    (ha : IsFreeProPBasis p W r a) (π : V →* W) (hπ : IsQuotientMap π) (hk : ∀ v : V, π v = 1 → f v = 1)
    {e : Fin r → V} (he : ∀ j, π (e j) = a j) : homsDeterminedByGenerators p f V e := by
  intro P _ _ hP φ φ' l l' k k' hg
  have hd : ∀ ψ : V →* P, (∀ v : V, f v = 1 → ψ v = 1) → ∃ χ : W →* P, ∀ v, χ (π v) = ψ v := fun ψ hψ =>
    ⟨π.liftOfSurjective hπ.surjective ⟨ψ, fun v hv => hψ v (hk v hv)⟩, fun v =>
      π.liftOfRightInverse_comp_apply _ _ _ v⟩
  obtain ⟨χ, h1⟩ := hd φ k
  obtain ⟨χ', h2⟩ := hd φ' k'
  have e1 : χ = χ' := locallyConstant_hom_ext_of_isPGroup ha hP (isLocallyConstant_of_comp_quotientMap hπ (by rwa [show χ ∘ π = φ from funext h1]))
    (isLocallyConstant_of_comp_quotientMap hπ (by rwa [show χ' ∘ π = φ' from funext h2])) fun j => by rw [← he, h1, h2, hg]
  ext v
  rw [← h1, ← h2, e1]

theorem crossedHom_ext_of_basis {f : F →* Q} {e : Fin r → V} (hb : homsDeterminedByGenerators p f V e) {a : V → Fin h → ℤ_[p]}
    (ha : ∀ v w, a (v * w) = a v + a w)
    (hal : ∀ k, IsLocallyConstant fun v => fun j => PadicInt.toZModPow k (a v j))
    (ha0 : ∀ v : V, f v = 1 → a v = 0)
    {E1 E2 : V → padicIntMvPowerSeries p h} (h1 : ∀ v w, E1 (v * w) = E1 v + th p (a v) * E1 w)
    (h2 : ∀ v w, E2 (v * w) = E2 v + th p (a v) * E2 w)
    (l1 : ∀ k, IsLocallyConstant fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (E1 v))
    (l2 : ∀ k, IsLocallyConstant fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (E2 v))
    (k1 : ∀ v : V, f v = 1 → E1 v = 0) (k2 : ∀ v : V, f v = 1 → E2 v = 0)
    (hg : ∀ j, E1 (e j) = E2 (e j)) (v : V) : E1 v = E2 v := by
  refine eq_of_forall_sub_mem_maximalIdeal_pow p fun k => ?_
  rw [← Ideal.Quotient.eq]
  have hk : ∀ {E : V → padicIntMvPowerSeries p h} (hE : ∀ v w, E (v * w) = E v + th p (a v) * E w),
      (∀ v : V, f v = 1 → E v = 0) → ∀ v : V, f v = 1 → crossedMapSemidirectHom k ha hE v = 1 := fun {E} hE h0 v hv => by
    rw [← map_one (crossedMapSemidirectHom k ha hE)]
    refine SemidirectProduct.ext ?_ ?_
    · show Multiplicative.ofAdd (Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (E v)) =
        Multiplicative.ofAdd (Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (E 1))
      rw [h0 v hv, crossedMap_one_eq_zero ha hE]
    · show Multiplicative.ofAdd (fun j => PadicInt.toZModPow k (a v j)) =
        Multiplicative.ofAdd (fun j => PadicInt.toZModPow k (a 1 j))
      rw [ha0 v hv, additive_apply_one_eq_zero ha]
  have e1 := hb _ (P_pgroup k) _ _ (isLocallyConstant_crossedMapSemidirectHom k ha (hal k) h1 (l1 k))
    (isLocallyConstant_crossedMapSemidirectHom k ha (hal k) h2 (l2 k)) (hk h1 k1) (hk h2 k2) fun r => by
      refine SemidirectProduct.ext ?_ rfl
      show Multiplicative.ofAdd (Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (E1 (e r))) =
        Multiplicative.ofAdd (Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (E2 (e r)))
      rw [hg r]
  exact congrArg (fun x : truncatedSeriesSemidirect p h k => Multiplicative.toAdd (α := truncatedSeriesRing p h k) x.left)
    (DFunLike.congr_fun e1 v)

end
end AbsoluteGrothendieck.UnramifiedTowerOpen.FreeQuotientModule
