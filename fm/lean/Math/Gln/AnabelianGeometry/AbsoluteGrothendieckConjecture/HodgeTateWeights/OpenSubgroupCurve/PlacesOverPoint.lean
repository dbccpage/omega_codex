import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.OpenSubgroupCurve.InertiaGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.OpenSubgroupCurve.FixedFieldDegree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.FormsOfHomomorphisms.ExtensionOfPlaces

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.Lc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.PuncturedLineInertia AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : R.Ctx p} {A : R.Arith X} (T : R.Pre A)

theorem place_mv_trans {a b : X.F} {O O' O'' : Place (Qb p) T.KK} (h : T.MapsPlaceTo₄ a O O')
    (h' : T.MapsPlaceTo₄ b O' O'') : T.MapsPlaceTo₄ (b * a) O O'' :=
  ⟨T.D.mul_mem h'.1 h.1, fun z => by rw [galoisTowerAction_mul T.toPre0 h'.1 h.1, h.2 z, h'.2]⟩

theorem place_mv_symm {a : X.F} {O O' : Place (Qb p) T.KK} (h : T.MapsPlaceTo₄ a O O') : T.MapsPlaceTo₄ a⁻¹ O' O :=
  ⟨T.D.inv_mem h.1, fun z => by
    rw [h.2, ← galoisTowerAction_mul T.toPre0 h.1 (T.D.inv_mem h.1), mul_inv_cancel, galoisTowerAction_one]⟩

variable (j : T.KK →ₐ[RatFunc (Qb p)] RatFuncAlgClosure p)

theorem embedding_algebraMap_eq_cst (a : Qb p) : j (algebraMap (Qb p) T.KK a) = cst p a := by
  rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK, j.commutes,
    ← IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) (RatFuncAlgClosure p), algebraMap_eq_const]

theorem embedding_x_sub_eq_un (a : Qb p) : j (T.x - algebraMap (Qb p) T.KK a) = un p (some a) := by
  rw [map_sub, embedding_algebraMap_eq_cst]
  show j (algebraMap (RatFunc (Qb p)) T.KK RatFunc.X) - cst p a = tt p - cst p a
  rw [j.commutes]
  rfl

theorem exists_valuationSubring_comap_eq_ov_some (O : Place (Qb p) T.KK) {a : Qb p}
    (h : O.1.valuation (T.x - algebraMap (Qb p) T.KK a) < 1) :
    ∃ Ot : ValuationSubring (RatFuncAlgClosure p), Ot.comap j.toRingHom = O.1 ∧ IsPlaceOverPoint₃ p Ot (some a) := by
  obtain ⟨Ot, hOt⟩ := CrossedProductTowers.DE.exists_valuationSubring_comap_eq₁₆ j.toRingHom O.1
  refine ⟨Ot, hOt, fun c => ?_, ?_⟩
  · have h1 := O.2.1 c
    rw [← hOt, ValuationSubring.mem_comap] at h1
    rw [← embedding_algebraMap_eq_cst T j]
    exact h1
  · rw [← hOt, comap_valuation_lt_one_iff₆] at h
    rw [← embedding_x_sub_eq_un T j]
    exact h

variable (hE : T.E = ⊤) {π : RatFuncAbsGaloisGroup p →* X.F} (hj : ∀ (γ : RatFuncAbsGaloisGroup p) (z : T.KK), j (T.a (π γ) z) = γ (j z))
include hE hj

theorem place_mv_of_comap_eq {O O' : Place (Qb p) T.KK} {Ot Ot' : ValuationSubring (RatFuncAlgClosure p)} (h : Ot.comap j.toRingHom = O.1)
    (h' : Ot'.comap j.toRingHom = O'.1) {δ : RatFuncAbsGaloisGroup p} (hδ : ∀ z : RatFuncAlgClosure p, z ∈ Ot ↔ δ z ∈ Ot') : T.MapsPlaceTo₄ (π δ) O O' := by
  refine ⟨by rw [geometric_group_eq_top T hE]; trivial, fun z => ?_⟩
  rw [← h, ← h']
  show j z ∈ Ot ↔ j (T.a (π δ) z) ∈ Ot'
  rw [hj]
  exact hδ _

theorem exists_inertia_lift_of_place_mv_self (hs : Function.Surjective π) {O : Place (Qb p) T.KK} {Ot : ValuationSubring (RatFuncAlgClosure p)}
    (h : Ot.comap j.toRingHom = O.1) {f : X.F} (hf : T.MapsPlaceTo₄ f O O) : ∃ δ : RatFuncAbsGaloisGroup p, π δ = f ∧ Ine p Ot δ := by
  obtain ⟨δ, rfl⟩ := hs f
  letI : Algebra T.KK (RatFuncAlgClosure p) := j.toRingHom.toAlgebra
  haveI : IsScalarTower (RatFunc (Qb p)) T.KK (RatFuncAlgClosure p) :=
    IsScalarTower.of_algebraMap_eq fun r => (j.commutes r).symm
  haveI : Algebra.IsAlgebraic T.KK (RatFuncAlgClosure p) := Algebra.IsAlgebraic.tower_top (K := RatFunc (Qb p)) T.KK
  haveI : Normal T.KK (RatFuncAlgClosure p) := Normal.tower_top_of_normal (RatFunc (Qb p)) T.KK (RatFuncAlgClosure p)
  haveI : Algebra.IsSeparable T.KK (RatFuncAlgClosure p) :=
    Algebra.isSeparable_tower_top_of_isSeparable (RatFunc (Qb p)) T.KK (RatFuncAlgClosure p)
  haveI : IsGalois T.KK (RatFuncAlgClosure p) := ⟨⟩
  obtain ⟨η, hη⟩ := valuationSubring_conj_of_isGalois (L := T.KK) Ot (Ot.comap (δ : RatFuncAlgClosure p →+* RatFuncAlgClosure p)) fun z => by
    have h1 := hf.2 z
    rw [← h] at h1
    show j z ∈ Ot ↔ δ (j z) ∈ Ot
    rw [← hj]
    exact h1
  have hD : ∀ f : X.F, f ∈ T.D := fun f => by rw [geometric_group_eq_top T hE]; trivial
  have h1 : π (η.restrictScalars (RatFunc (Qb p))) = 1 := by
    refine galoisTowerAction_faithful T.toPre0 (hD _) (hD _) fun z => j.toRingHom.injective ?_
    show j _ = j _
    rw [hj, galoisTowerAction_one]
    exact η.commutes z
  exact ⟨δ * η.restrictScalars (RatFunc (Qb p)), by rw [map_mul, h1, mul_one], fun z => hη z⟩

theorem exists_place_stabiliser_cyc_and_transitive {n : ℕ} {x : Fin n → X.F} {d : Fin n → Option (Qb p)} {ε : ℕ → Qb p}
    (h : IsPi p x d π ε) {c : Fin n} {a : Qb p} (hc : d c = some a) :
    ∃ B : Place (Qb p) T.KK, (∀ f : X.F, T.MapsPlaceTo₄ f B B ↔ f ∈ Cyc (x c)) ∧ ∀ O : Place (Qb p) T.KK,
      O.1.valuation (T.x - algebraMap (Qb p) T.KK a) < 1 → ∃ t : X.F, T.MapsPlaceTo₄ t B O := by
  obtain ⟨Ob, γ, hγ, hx⟩ := exists_nu_map_eq_of_isPi h c
  have hOb : IsPlaceOverPoint₃ p Ob (some a) := hc ▸ hγ.1
  have hlt : (Ob.comap j.toRingHom).valuation (T.x - algebraMap (Qb p) T.KK a) < 1 := by
    rw [comap_valuation_lt_one_iff₆]
    show Ob.valuation (j _) < 1
    rw [embedding_x_sub_eq_un]
    exact hOb.2
  let B : Place (Qb p) T.KK := ⟨Ob.comap j.toRingHom, fun c => by
      show j _ ∈ Ob
      rw [embedding_algebraMap_eq_cst]
      exact hOb.1 c, fun ht => by
      rcases (valuation_lt_one_iff_eq_zero_or_inv_not_mem₂ _).1 hlt with h0 | h0
      · exact un_ne_zero₂ p (some a) (by rw [← embedding_x_sub_eq_un T j, h0, map_zero])
      · exact h0 (by rw [ht]; trivial)⟩
  refine ⟨B, fun f => ⟨fun hf => ?_, fun hf => ?_⟩, fun O hO => ?_⟩
  · obtain ⟨δ, rfl, hδ⟩ := exists_inertia_lift_of_place_mv_self T j hE hj h.2.2.1 (O := B) (Ot := Ob) rfl hf
    rw [← hx]
    exact map_inertia_mem_cyc_of_nu X.proP h.2.1 h.2.2.2.2.1 hγ hδ
  · obtain ⟨ν, hν, -⟩ := exists_generator_place_stabiliser T.toPre0 ⊤ isOpen_univ B
    have h1 : x c ∈ Cyc (ν : X.F) := (hν.1 _).2 ⟨trivial, hx ▸ place_mv_of_comap_eq T j hE hj (O := B) (O' := B) rfl rfl hγ.2.1⟩
    exact ((hν.1 f).1 (MalnormalProcyclic.cyc_le_of_isClosed₂ (Subgroup.isClosed_topologicalClosure _) h1 hf)).2
  · obtain ⟨Ot, h1, h2⟩ := exists_valuationSubring_comap_eq_ov_some T j O hO
    obtain ⟨g, hg⟩ := ((w84_Nu p).2 (some a)).2.1 Ob Ot hOb h2
    exact ⟨π g, place_mv_of_comap_eq T j hE hj (O := B) rfl h1 hg⟩

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.Lc
