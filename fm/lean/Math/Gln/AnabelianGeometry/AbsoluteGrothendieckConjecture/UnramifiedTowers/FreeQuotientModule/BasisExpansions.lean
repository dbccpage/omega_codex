import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FreeQuotientModule.QuotientAction

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.FreeQuotientModule
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Topology Filter
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h r : ℕ}
variable {F Q : Type} [Group F] [TopologicalSpace F] [Group Q] {V : Subgroup F} {ab : F → Fin h → ℤ_[p]}
  {f : F →* Q} {e : Fin r → V} {ξ : Fin r → F → padicIntMvPowerSeries p h}

theorem additive_eq_zero_of_basis (hb : homsDeterminedByGenerators p f V e) (l : V → ℤ_[p]) (hl : ∀ v w, l (v * w) = l v + l w)
    (hc : ∀ k, IsLocallyConstant fun v => PadicInt.toZModPow k (l v)) (h0 : ∀ v : V, f v = 1 → l v = 0)
    (he : ∀ j, l (e j) = 0) (v : V) : l v = 0 := by
  refine PadicInt.ext_of_toZModPow.mp fun k => ?_
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let φ : V →* Multiplicative (ZMod (p ^ k)) := MonoidHom.mk'
    (fun v => Multiplicative.ofAdd (PadicInt.toZModPow k (l v))) fun v w => by rw [hl, map_add, ofAdd_add]
  have hφ : ∀ v, l v = 0 → φ v = 1 := fun v hv => by
    show Multiplicative.ofAdd (PadicInt.toZModPow k (l v)) = 1
    rw [hv, map_zero, ofAdd_zero]
  have h1 := hb _ (IsPGroup.of_card (n := k) (by show Nat.card (ZMod (p ^ k)) = p ^ k; simp)) φ 1
    ((hc k).comp Multiplicative.ofAdd) (IsLocallyConstant.const 1) (fun v hv => hφ v (h0 v hv))
    (fun _ _ => rfl) fun j => hφ _ (he j)
  rw [map_zero]
  exact DFunLike.congr_fun h1 v

theorem ab_eq_sum_constantCoeff (hb : homsDeterminedByGenerators p f V e) (hab : ∀ i, IsHom p V fun y => ab y i) (h0 : ∀ v, f v = 1 → ab v = 0)
    (hξ : ∀ j, isCrossedHomKillingKer f V ab (ξ j)) (hξe : ∀ j l, ξ j (e l) = if j = l then 1 else 0) {y : F} (hy : y ∈ V)
    (i : Fin h) : ab y i = ∑ j, MvPowerSeries.constantCoeff (ξ j y) * ab (e j) i := by
  refine sub_eq_zero.mp (additive_eq_zero_of_basis hb
    (fun v => ab v i - ∑ j, MvPowerSeries.constantCoeff (ξ j v) * ab (e j) i) (fun v w => ?_) (fun k => ?_)
    (fun v hv => ?_) (fun l => ?_) ⟨y, hy⟩)
  · have h1 : ab ((v : F) * w) i = ab v i + ab w i := (hab i).2 _ v.2 _ w.2
    simp only [Subgroup.coe_mul, h1, fun j => (hξ j).1 _ v.2 _ w.2, map_add, map_mul, constantCoeff_binomialMonomial, one_mul,
      add_mul, Finset.sum_add_distrib]
    ring
  · refine (IsLocallyConstant.iff_eventually_eq _).mpr fun u => ?_
    filter_upwards [eventually_all.2 fun j => ((hξ j).2.1 k).eventually_eq u,
      ((isLocallyConstant_toZModPow₃ k).comp_continuous (hab i).1.domRestrict).eventually_eq u] with u' hu' hu2
    have h1 : ∀ j, PadicInt.toZModPow k (MvPowerSeries.constantCoeff (ξ j u')) =
        PadicInt.toZModPow k (MvPowerSeries.constantCoeff (ξ j u)) := fun j => by
      have := (mem_maximalIdeal_pow_iff_dvd_coeff₂ p k _).mp (Ideal.Quotient.eq.mp (hu' j)) 0
      rw [toZModPow_eq_iff_pow_dvd_sub₂]
      simpa using this
    have h2 : PadicInt.toZModPow k (ab u' i) = PadicInt.toZModPow k (ab u i) := hu2
    simp only [map_sub, map_sum, map_mul, h1, h2]
  · simp [h0 v hv, fun j => (hξ j).2.2 v hv]
  · simp [hξe, apply_ite MvPowerSeries.constantCoeff]

theorem th_ab_sub_one_eq_sum (hb : homsDeterminedByGenerators p f V e) (hab : ∀ i, IsHom p V fun y => ab y i) (h0 : ∀ v, f v = 1 → ab v = 0)
    (hξ : ∀ j, isCrossedHomKillingKer f V ab (ξ j)) (hξe : ∀ j l, ξ j (e l) = if j = l then 1 else 0) {y : F} (hy : y ∈ V) :
    th p (ab y) - 1 = ∑ j, ξ j y * (th p (ab (e j)) - 1) := by
  refine (crossedHom_eq_sum_basis₂ (E := fun v => th p (ab v) - 1) hb hab h0 hξ hξe (RingHom.id _) (fun _ _ hg => hg)
    (fun _ _ => rfl) ⟨fun v hv w hw => ?_, fun k => ?_, fun v hv => ?_⟩ hy).trans
    (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  · beta_reduce
    rw [abelianCoords_mul hab hv hw, binomialMonomial_add]
    ring
  · simp only [map_sub]
    exact (isLocallyConstant_mk_binomialMonomial hab k).sub (IsLocallyConstant.const _)
  · beta_reduce
    rw [h0 v hv, binomialMonomial_zero, sub_self]

theorem crossedHom_eq_sum_basis {R : ℕ} {b : Fin R → V} (hb : IsFreeProPBasis p V R b) (hab : ∀ i, IsHom p V fun y => ab y i)
    {E : F → padicIntMvPowerSeries p h} (hE : isCrossedHomKillingKer f V ab E) {D : F → Fin R → padicIntMvPowerSeries p h}
    (hD : ∀ v ∈ V, ∀ y ∈ V, D (v * y) = D v + th p (ab v) • D y)
    (hDl : ∀ k l, IsLocallyConstant fun y : V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D y l))
    (hDb : ∀ l, D (b l) = Pi.single l 1) {y : F} (hy : y ∈ V) : E y = ∑ l, E (b l) * D y l := by
  refine crossedMap_ext_of_basis (a := fun v : V => ab (v : F)) hb (fun v w => abelianCoords_mul hab v.2 w.2)
    (fun k => isLocallyConstant_pi_fin fun j => (isLocallyConstant_toZModPow₃ k).comp_continuous (hab j).1.domRestrict)
    (E1 := fun v : V => E v) (E2 := fun v : V => ∑ l, E (b l) * D v l)
    (fun v w => hE.1 v v.2 w w.2) (fun v w => ?_) hE.2.1 (fun k => ?_) (fun r => ?_) ⟨y, hy⟩
  · simp only [Subgroup.coe_mul, hD _ v.2 _ w.2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  · simp only [map_sum, map_mul]
    exact (isLocallyConstant_pi_fin fun l => hDl k l).comp fun c => ∑ l, Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (E (b l)) * c l
  · simp [hDb, Pi.single_apply]

end
end AbsoluteGrothendieck.UnramifiedTowerOpen.FreeQuotientModule
