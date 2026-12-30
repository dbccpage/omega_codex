import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FreeQuotientModule.CrossedHomomorphismUniqueness

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.FreeQuotientModule
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h r : ℕ}
variable {F Q : Type} [Group F] [TopologicalSpace F] [Group Q] {V : Subgroup F}

def isCrossedHomKillingKer (f : F →* Q) (V : Subgroup F) (ab : F → Fin h → ℤ_[p]) (ξ : F → padicIntMvPowerSeries p h) : Prop :=
  (∀ v ∈ V, ∀ y ∈ V, ξ (v * y) = ξ v + th p (ab v) * ξ y) ∧
  (∀ k : ℕ, IsLocallyConstant fun y : V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (ξ (y : F))) ∧
  ∀ v : F, f v = 1 → ξ v = 0

theorem crossedHom_eq_sum_basis₂ {f : F →* Q} {e : Fin r → V} (hb : homsDeterminedByGenerators p f V e) {ab ab' : F → Fin h → ℤ_[p]}
    (hab' : ∀ i, IsHom p V fun y => ab' y i) (h0 : ∀ v, f v = 1 → ab' v = 0)
    {ξ : Fin r → F → padicIntMvPowerSeries p h} (hξ : ∀ j, isCrossedHomKillingKer f V ab (ξ j))
    (hξe : ∀ j l, ξ j (e l) = if j = l then 1 else 0) (S : padicIntMvPowerSeries p h →+* padicIntMvPowerSeries p h)
    (hS : ∀ k, ∀ g ∈ padicSeriesMaximalIdeal p h ^ k, S g ∈ padicSeriesMaximalIdeal p h ^ k) (hth : ∀ v ∈ V, th p (ab' v) = S (th p (ab v)))
    {E : F → padicIntMvPowerSeries p h} (hE : isCrossedHomKillingKer f V ab' E) {y : F} (hy : y ∈ V) :
    E y = ∑ l, E (e l) * S (ξ l y) := by
  refine crossedHom_ext_of_basis (a := fun v : V => ab' (v : F)) hb (fun v w => abelianCoords_mul hab' v.2 w.2)
    (fun k => isLocallyConstant_pi_fin fun j => (isLocallyConstant_toZModPow₃ k).comp_continuous (hab' j).1.domRestrict)
    (fun v hv => h0 v hv) (E1 := fun v : V => E v) (E2 := fun v : V => ∑ l, E (e l) * S (ξ l v))
    (fun v w => hE.1 v v.2 w w.2) (fun v w => ?_) hE.2.1 (fun k => ?_) (fun v hv => hE.2.2 v hv)
    (fun v hv => ?_) (fun j => ?_) ⟨y, hy⟩
  · show ∑ l, E (e l) * S (ξ l ((v : F) * w)) =
      ∑ l, E (e l) * S (ξ l v) + th p (ab' (v : F)) * ∑ l, E (e l) * S (ξ l w)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(hξ l).1 _ v.2 _ w.2, map_add, map_mul, hth _ v.2]
    ring
  · have hsub : padicSeriesMaximalIdeal p h ^ k ≤ (padicSeriesMaximalIdeal p h ^ k).comap S := fun g hg => hS k g hg
    have e1 : (fun v : V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (∑ l, E (e l) * S (ξ l v))) =
        (fun c : Fin r → (padicIntMvPowerSeries p h ⧸ padicSeriesMaximalIdeal p h ^ k) =>
          ∑ l, Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (E (e l)) * Ideal.quotientMap _ S hsub (c l)) ∘
          fun v : V => fun l => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (ξ l v) := by
      funext v
      rw [Function.comp_apply, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, Ideal.quotientMap_mk]
    rw [e1]
    exact (isLocallyConstant_pi_fin fun l => (hξ l).2.1 k).comp _
  · exact Finset.sum_eq_zero fun l _ => by rw [(hξ l).2.2 v hv, map_zero, mul_zero]
  · show E (e j) = ∑ l, E (e l) * S (ξ l (e j))
    simp [hξe, apply_ite S]

theorem fox_exists_crossedHom_dual_basis [IsTopologicalGroup F] [CompactSpace F] [TopologicalSpace Q] [T2Space Q] (f : F →* Q)
    (hf : Continuous f) (hV : IsOpen (V : Set F)) {ab : F → Fin h → ℤ_[p]}
    (hab : ∀ i, IsHom p V fun y => ab y i) (h0 : ∀ v, f v = 1 → v ∈ V ∧ ab v = 0)
    (hfr : IsFreeProP p (⊤ : Subgroup (V.map f))) :
    ∃ (r : ℕ) (e : Fin r → V) (ξ : Fin r → F → padicIntMvPowerSeries p h), homsDeterminedByGenerators p f V e ∧ (∀ j, isCrossedHomKillingKer f V ab (ξ j)) ∧
      ∀ j l, ξ j (e l) = if j = l then 1 else 0 := by
  classical
  obtain ⟨r, a, ha⟩ := hfr
  have ha : IsFreeProPBasis p (⊤ : Subgroup (V.map f)) r a := ha
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  let π : V →* (⊤ : Subgroup (V.map f)) := (f.subgroupMap V).codRestrict ⊤ fun _ => trivial
  have hπf : ∀ v : V, ((π v : V.map f) : Q) = f v := fun _ => rfl
  have hc : Continuous π := ((hf.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have hs : Function.Surjective π := by
    rintro ⟨⟨_, v, hv, rfl⟩, -⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  have hπ : IsQuotientMap π := hc.isClosedMap.isQuotientMap hc hs
  choose s hsπ using hs
  let ag : V.map f → Fin h → ℤ_[p] := fun g => ab (s ⟨g, trivial⟩)
  have hag : ∀ v : V, ag (π v) = ab v := fun v => by
    have h1 : f ((v : F)⁻¹ * s (π v)) = 1 := by
      rw [map_mul, ← hπf (s _), hsπ, hπf, map_inv, inv_mul_cancel]
    have h2 := abelianCoords_mul hab v.2 (h0 _ h1).1
    rw [mul_inv_cancel_left, (h0 _ h1).2, add_zero] at h2
    exact h2
  have hagH : ∀ i, IsHom p (⊤ : Subgroup (V.map f)) fun y => ag y i := fun i => by
    refine ⟨continuousOn_iff_continuous_domRestrict.mpr (hπ.continuous_iff.mpr ?_), fun x _ y _ => ?_⟩
    · exact (hab i).1.domRestrict.congr fun v => (congrFun (hag v) i).symm
    · have h1 := hag (s ⟨x, trivial⟩ * s ⟨y, trivial⟩)
      rw [map_mul, hsπ, hsπ] at h1
      exact (congrFun h1 i).trans ((hab i).2 _ (s _).2 _ (s _).2)
  let ξ : Fin r → F → padicIntMvPowerSeries p h := fun j v => if hv : v ∈ V then pushedUniversalDerivation ha ag (π ⟨v, hv⟩) j else 0
  have hξ : ∀ j (v : V), ξ j v = pushedUniversalDerivation ha ag (π v) j := fun j v => dif_pos v.2
  refine ⟨r, fun j => s (a j), ξ, homsDeterminedByGenerators_of_quotient f ha π hπ (fun v hv => by rw [← hπf, hv]; rfl) fun j => hsπ _,
    fun j => ⟨fun v hv y hy => ?_, fun k => ?_, fun v hv => ?_⟩, fun j l => ?_⟩
  · rw [hξ j ⟨v, hv⟩, hξ j ⟨y, hy⟩, ← hag ⟨v, hv⟩]
    refine (hξ j (⟨v, hv⟩ * ⟨y, hy⟩)).trans ?_
    rw [map_mul, foxDerivativeVector_mul ha hagH]
    rfl
  · simp only [hξ]
    exact (isLocallyConstant_foxDerivativeVector_mod_pow ha k j).comp_continuous hc
  · rw [hξ j ⟨v, (h0 v hv).1⟩, show π ⟨v, (h0 v hv).1⟩ = 1 from Subtype.ext (Subtype.ext hv), foxDerivativeVector_one]
    rfl
  · rw [hξ, hsπ, foxDerivativeVector_basis, Pi.single_apply]

end
end AbsoluteGrothendieck.UnramifiedTowerOpen.FreeQuotientModule
