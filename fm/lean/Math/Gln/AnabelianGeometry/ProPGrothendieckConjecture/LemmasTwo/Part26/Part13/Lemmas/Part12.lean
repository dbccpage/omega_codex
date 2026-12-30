import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.FirstLemmas.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open IntermediateField ProPGrothendieck.CurveTowers Polynomial
open AbsoluteGrothendieck.L0 (Qb)
private theorem kf_ev {K : Type} [Field K] (σ : RingAut K) {h : K[X]} (k : ∀ i, σ (h.coeff i) = h.coeff i) (z : K) : σ (h.eval z) = h.eval (σ z) := by
  have e : h.map σ.toRingHom = h := Polynomial.ext fun i => by rw [coeff_map]; exact k i
  calc σ (h.eval z) = h.eval₂ σ.toRingHom (σ.toRingHom z) := (eval₂_at_apply σ.toRingHom z).symm
    _ = (h.map σ.toRingHom).eval (σ z) := (eval_map _ _).symm
    _ = _ := by rw [e]
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p}
private theorem exists_primitive_element_fixedField_layer (U : OpenNormalSubgroup X.P) : ∃ y ∈ fx (Qb p) X.T.af U.toSubgroup, ∀ s ∈ fx (Qb p) X.T.af U.toSubgroup, ∃ h : X.T.KK[X], (∀ i, h.coeff i ∈ fx (Qb p) X.T.af ⊤) ∧ s = h.eval y := by
  let L := fx (Qb p) X.T.af ⊤
  let E : IntermediateField L X.T.KK := extendScalars (tower_fixedField_top_le X.T U.toSubgroup)
  have fd : FiniteDimensional L E := (tower_finrank_level_eq_index X.T U.toSubgroup U.isOpen').1
  obtain ⟨α, hα⟩ := Field.exists_primitive_element L E
  refine ⟨α.1, α.2, fun s hs => ?_⟩
  have m : (⟨s, hs⟩ : E) ∈ L⟮α⟯ := hα ▸ mem_top
  rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic α), Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨q, hq⟩ := m
  refine ⟨q.map (algebraMap L X.T.KK), fun i => by rw [coeff_map]; exact (q.coeff i).2, ?_⟩
  rw [eval_map_algebraMap, show α.1 = E.val α from rfl, aeval_algHom_apply]
  exact (congrArg E.val hq).symm
private theorem exists_finset_representatives_action_on_layer (U : OpenNormalSubgroup X.P) : ∃ R : Finset X.P, ∀ d, ∃ r ∈ R, ∀ s ∈ fx (Qb p) X.T.af U.toSubgroup, X.T.af d s = X.T.af r s := by
  classical
  have := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen'
  let _ := Fintype.ofFinite (X.P ⧸ U.toSubgroup)
  refine ⟨Finset.univ.image (Quotient.out : X.P ⧸ U.toSubgroup → X.P), fun d => ⟨(d : X.P ⧸ U.toSubgroup).out, Finset.mem_image_of_mem _ (Finset.mem_univ _), fun s m => ?_⟩⟩
  have k : ((d : X.P ⧸ U.toSubgroup).out)⁻¹ * d ∈ U.toSubgroup := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  rw [← mul_inv_cancel_left (d : X.P ⧸ U.toSubgroup).out d, towerAction_mul_apply, mul_inv_cancel_left, (tower_mem_fixedField_iff X.T _ s).1 m _ k]
private theorem kf_st (U : OpenNormalSubgroup X.P) (d : X.P) {s : X.T.KK} (m : s ∈ fx (Qb p) X.T.af U.toSubgroup) : X.T.af d s ∈ fx (Qb p) X.T.af U.toSubgroup := (tower_mem_fixedField_iff X.T _ _).2 fun u o => by
  rw [← towerAction_mul_apply, show u * d = d * (d⁻¹ * u * d⁻¹⁻¹) by group, towerAction_mul_apply, (tower_mem_fixedField_iff X.T _ s).1 m _ (U.isNormal'.conj_mem u o d⁻¹)]
private theorem kf_in (U : OpenNormalSubgroup X.P) {d : X.P} (h : ∀ s ∈ fx (Qb p) X.T.af U.toSubgroup, X.T.af d s = s) : d ∈ U.toSubgroup := by
  obtain ⟨e, m, k⟩ := ((towerGaloisCorrespondence_holds (Qb p) X.P X.T).2.1 U.toSubgroup U.isOpen').2.2 (X.T.af d) h
  exact X.T.inj k ▸ m
theorem kf_of (_ : InertiaProPTameLayersGood) (_ : T1.G.PP) : LargerConstantFields := by
  classical
  intro p _ X N B U hN hB
  obtain ⟨-, -, -, gal, aut, -⟩ := Z.towerLayersStatement_holds p X ⊤ (fx (Qb p) X.T.af ⊤) rfl
  obtain ⟨y, yE, gen⟩ := exists_primitive_element_fixedField_layer U
  obtain ⟨R, rp⟩ := exists_finset_representatives_action_on_layer U
  have wit : ∀ r : X.P, ∃ a ∈ fx (Qb p) X.T.af U.toSubgroup, ∀ b ∈ fx (Qb p) X.T.af U.toSubgroup, X.v b ≤ 1 → ¬ X.v (X.T.af r b - b) < 1 → X.v a ≤ 1 ∧ ¬ X.v (X.T.af r a - a) < 1 := fun r => by
    by_cases h : ∃ b ∈ fx (Qb p) X.T.af U.toSubgroup, X.v b ≤ 1 ∧ ¬ X.v (X.T.af r b - b) < 1
    · obtain ⟨b, m, k⟩ := h
      exact ⟨b, m, fun _ _ _ _ => k⟩
    · exact ⟨0, zero_mem _, fun b m k k' => (h ⟨b, m, k, k'⟩).elim⟩
  choose a aE ha using wit
  choose! h hc he using gen
  obtain ⟨g, hg⟩ : ∃ g, g = (minpoly (fx (Qb p) X.T.af ⊤) y).map (algebraMap _ X.T.KK) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset X.T.KK, S = R.image (fun r => X.T.af r y) ∪ R.image a := ⟨_, rfl⟩
  have SE : ∀ s ∈ S, s ∈ fx (Qb p) X.T.af U.toSubgroup := fun s m => by
    rcases Finset.mem_union.1 (hS ▸ m) with m | m <;> obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 m
    exacts [kf_st U r yE, aE r]
  obtain ⟨N', md, le, hB'⟩ := GoodReductionTowerFrames.padicModelStatement_of Z.towerLayersStatement_holds p X N (B ∪ g.coeffs ∪ S.biUnion fun s => (h s).coeffs) hN fun z m => by
    rcases Finset.mem_union.1 m with m | m
    · rcases Finset.mem_union.1 m with m | m
      · exact hB z m
      · obtain ⟨i, -, rfl⟩ := mem_coeffs_iff.1 m
        rw [hg, coeff_map]
        exact ((minpoly (fx (Qb p) X.T.af ⊤) y).coeff i).2
    · obtain ⟨s, o, m⟩ := Finset.mem_biUnion.1 m
      obtain ⟨i, -, rfl⟩ := mem_coeffs_iff.1 m
      exact hc s (SE s o) i
  have cN : ∀ q : X.T.KK[X], (∀ z ∈ q.coeffs, z ∈ N') → ∀ i, q.coeff i ∈ N' := fun q k i => by
    by_cases o : q.coeff i = 0
    · exact o ▸ zero_mem _
    · exact k _ (coeff_mem_coeffs o)
  refine ⟨N', le, md, fun z m => hB' z (Finset.mem_union_left _ (Finset.mem_union_left _ m)), ?_⟩
  rintro θ c ⟨⟨fixN, -, com, ord⟩, inert⟩ d
  have aq : ∀ q : X.T.KK[X], (∀ i, q.coeff i ∈ fx (Qb p) X.T.af ⊤) → ∀ d z, X.T.af d (q.eval z) = q.eval (X.T.af d z) := fun q k d z => kf_ev _ (fun i => (tower_mem_fixedField_top_iff X.T _).1 (k i) d) z
  have r0 : aeval (θ y) (minpoly (fx (Qb p) X.T.af ⊤) y) = 0 := by
    rw [← eval_map_algebraMap, ← hg, ← kf_ev θ fun i => fixN _ (cN g (fun z m => hB' z (Finset.mem_union_left _ (Finset.mem_union_right _ m))) i), hg, eval_map_algebraMap, minpoly.aeval, map_zero]
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic y) r0
  obtain ⟨d0, -, hd⟩ := aut σ
  have ty : θ y = X.T.af d0 y := by rw [← hσ, hd]
  have tS : ∀ s ∈ S, θ s = X.T.af d0 s := fun s m =>
    calc θ s = θ ((h s).eval y) := congrArg θ (he s (SE s m))
      _ = (h s).eval (θ y) := kf_ev θ (fun i => fixN _ (cN _ (fun z o => hB' z (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨s, m, o⟩))) i)) y
      _ = X.T.af d0 ((h s).eval y) := by rw [ty, aq _ (hc s (SE s m))]
      _ = X.T.af d0 s := congrArg _ (he s (SE s m)).symm
  have tO : ∀ d, θ (X.T.af d y) = X.T.af d0 (X.T.af d y) := fun d => by
    obtain ⟨r, m, k⟩ := rp d
    rw [k y yE]
    exact tS _ (hS ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ m))
  have pw : ∀ j : ℕ, (θ ^ j) y = X.T.af (d0 ^ j) y := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', RingAut.mul_apply, ih, tO, pow_succ', towerAction_mul_apply]
  obtain ⟨m, pm, hm⟩ := ord y
  have fixE : ∀ d, X.T.af d y = y → ∀ s ∈ fx (Qb p) X.T.af U.toSubgroup, X.T.af d s = s := fun d k s sE =>
    calc X.T.af d s = X.T.af d ((h s).eval y) := congrArg _ (he s sE)
      _ = (h s).eval y := by rw [aq _ (hc s sE), k]
      _ = s := (he s sE).symm
  have inE : ∀ b ∈ fx (Qb p) X.T.af U.toSubgroup, X.v b ≤ 1 → X.v (X.T.af d0 b - b) < 1 := fun b bE b1 => by
    obtain ⟨r, mr, k⟩ := rp d0
    by_contra n
    rw [k b bE] at n
    obtain ⟨a1, a2⟩ := ha r b bE b1 n
    apply a2
    rw [← k _ (aE r), ← tS _ (hS ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ mr))]
    exact (inert _).1 a1
  let σ0 : X.T.KK ≃ₐ[fx (Qb p) X.T.af ⊤] X.T.KK := AlgEquiv.ofRingEquiv (f := X.T.af d0) fun z => (tower_mem_fixedField_top_iff X.T z.1).1 z.2 d0
  have sp : ∀ (j : ℕ) z, (σ0 ^ j) z = X.T.af (d0 ^ j) z := fun j => by
    induction j with
    | zero => simp
    | succ j ih => intro z; rw [pow_succ', AlgEquiv.mul_apply, ih, pow_succ', towerAction_mul_apply]; rfl
  have u0 : ∀ z ∈ fx (Qb p) X.T.af U.toSubgroup, X.T.af d0 z = z := CurvesPositiveChar.u0_holds p X.T.KK X.v X.D _ X.odd X.gd.1 X.gd.2.1 X.g X.x X.auxiliaryFullCondition.1 gal X.gd.2.2.1 X.gd.2.2.2 σ0 (fx (Qb p) X.T.af U.toSubgroup).toSubfield m
    (fun z o => tower_fixedField_top_le X.T _ o) pm fun z zE => ⟨kf_st U d0 zE, by rw [sp]; exact fixE _ (by rw [← pw, hm]) z zE, inE z zE⟩
  have e1 : X.T.af (c d) y = X.T.af d y := by
    have k : θ (X.T.af d y) = X.T.af (c d) (θ y) := congrArg (· y) (com d)
    rw [tO, u0 _ (kf_st U d yE), ty, u0 y yE] at k
    exact k.symm
  have k := U.isNormal'.conj_mem _ (kf_in U (fixE (d⁻¹ * c d) (by rw [towerAction_mul_apply, e1, ← towerAction_mul_apply, inv_mul_cancel, map_one]; rfl))) d
  rwa [mul_inv_cancel_left] at k
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
