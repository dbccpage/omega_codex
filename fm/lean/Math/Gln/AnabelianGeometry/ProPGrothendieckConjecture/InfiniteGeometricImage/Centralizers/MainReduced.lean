import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.TraceFormula

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
theorem commutatorInnerPowerCentral_of_reduced (od : LongOrbits) (nm : FixedRankIndexFormula) (en : FixedRankEqTwiceGenus) (t1 : T1) (t2 : T2) (pm : FixedFormsVanish) : OuterCentraliserStatement := by
  intro p hp Y s t q hs hq ht cm
  classical
  obtain ⟨N, -, cr, hN⟩ := exists_lefschetz_ne_zero_near_one (Y := Y) (U := ⊤) isOpen_univ
  have := normal_of_Cr cr
  obtain ⟨a, a0, fa, -⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cr hs.1)
  obtain ⟨b, b0, fb, -⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cr ht.1)
  obtain ⟨ps, -, -⟩ := hN _ (continuous_coe_pow hs.1 a) fa
  obtain ⟨pt, -, l0⟩ := hN _ (continuous_coe_pow ht.1 b) fb
  have : (In Y).Normal := ⟨by rintro _ ⟨y, rfl⟩ k; exact ⟨k y, MulEquiv.ext fun z => by simp⟩⟩
  let π := QuotientGroup.mk' (In Y)
  have pi : ∀ k, k ∈ In Y ↔ π k = 1 := fun k => (QuotientGroup.eq_one_iff k).symm
  obtain ⟨z, hz⟩ := (pi (s ^ a * t ^ b * (t ^ b * s ^ a)⁻¹)).2 (by
    rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_pow, map_pow]
    exact Commute.pow_pow (commutatorElement_eq_one_iff_commute.1 ((pi _).1 cm)) a b)
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ‖2 - tr p (t ^ b) ⊤‖⁻¹ (Nat.one_lt_cast.2 hp.1.one_lt : (1 : ℝ) < p)
  have h1 : HasMultiplier₂ (t ^ b) 1 := one_pow (M := ℤ_[p]ˣ) b ▸ hasMultiplier_pow ht b
  obtain ⟨o, y, c⟩ : ∃ o y, Commute (conj o * t ^ b) (conj y * (s ^ a) ^ p ^ M) := by_contra fun w => ((inv_lt_iff_one_lt_mul₀' (norm_pos_iff.2 l0)).1 hM).not_ge (by
    simpa using od p Y _ _ ⊤ ⊤ z trivial 1 trivial M h1 ps isOpen_univ ⟨le_rfl, Subgroup.le_normalizer⟩ (by simp) (by rw [hz]; group) fun o _ y _ c => w ⟨_, y, c⟩)
  have h2 : HasMultiplier₂ (conj o * t ^ b) 1 := one_mul (1 : ℤ_[p]ˣ) ▸ multiplier_Hm_mul (hasMultiplier_conj_one o) h1
  have H := fun T (h : ForallCommutingPairs T) => h p Y _ _ _ (multiplier_Hm_mul (hasMultiplier_conj_one y) (hasMultiplier_pow (hasMultiplier_pow hs a) (p ^ M))) (fun w => hq (((one_mul (_ : ℤ_[p]ˣ) ▸ w :).of_pow (pow_ne_zero M hp.1.ne_zero)).of_pow a0)) h2 c.symm (Pp_conj_mul y (ps.pow _)) (Pp_conj_mul o pt)
  obtain ⟨m, hm⟩ := H _ nm
  have e := (hm ⊤ isOpen_univ).symm.trans (H _ en)
  have fu : ∀ O : Subgroup Y.Q, IsOpen (O : Set Y.Q) → ∀ f, IsZeroExtendedHom O f → f ∈ PowerFixedForms p (conj o * t ^ b) O := fun O cO f hf => by
    obtain ⟨h, x, l, sf, B⟩ := exists_surface_generators_dual_basis Y cO
    have g := ((SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y O).2 h _ ⟨cO, x, fun _ => rfl, sf⟩).1
    let φ := (LinearMap.funLeft ℤ_[p] ℤ_[p] (Subtype.val ∘ x)).domRestrict (Submodule.span _ (PowerFixedForms p (conj o * t ^ b) O))
    have r := φ.range.finrank_quotient_add_finrank
    rw [LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero φ).2 fun v u => Subtype.ext (_root_.funext fun y => (B.z (mem_powerFixedForms_of_mem_span v.2).1 y).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrFun u i)))),
      show Module.finrank _ (Submodule.span _ (PowerFixedForms p (conj o * t ^ b) O)) = _ from hm O cO, show m = Y.g - 1 by simp at e; omega, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at r
    obtain ⟨d, d0, u⟩ := Module.finrank_eq_zero_iff.1 (show Module.finrank ℤ_[p] (_ ⧸ φ.range) = 0 by omega) (φ.range.mkQ (f ∘ Subtype.val ∘ x))
    obtain ⟨v, u⟩ := (Submodule.Quotient.mk_eq_zero _).1 u
    have u : ∀ y, v.1 y = d * f y := fun y => by
      rw [B.z (mem_powerFixedForms_of_mem_span v.2).1, B.z hf, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (congrArg _ (congrFun u j)).trans (mul_left_comm _ _ _)
    exact And.intro hf <| (mem_powerFixedForms_of_mem_span v.2).2.imp fun n => And.imp_right fun k => _root_.funext fun y => mul_left_cancel₀ d0 ((u _).symm.trans ((congrFun k y).trans (u y)))
  have T : IsStrictInvariantTower _ _ := fun V u => (H _ t1 V u).imp_right (And.imp_right (·.2.1))
  obtain ⟨n, P, n0, -, w, -⟩ := H _ t2 ⊤ isOpen_univ
  replace pm := H _ pm
  generalize conj y * (s ^ a) ^ p ^ M = σ at T w pm
  replace w : (conj o * t ^ b) ^ n ∈ In Y := ⟨1, MulEquiv.ext fun v => by_contra fun ne => by
    generalize conj o * t ^ b = τ at T w pm fu ne
    obtain ⟨O, c, k⟩ := exists_Cr_subset_of_isOpen Y (isOpen_compl_singleton (x := v⁻¹ * (τ ^ n) v)) fun e => ne (by simpa using inv_mul_eq_one.1 e.symm)
    have u := Subgroup.isOpen_mono (le_sup_right (a := hh p σ τ ⊤)) c.1
    obtain ⟨i, le⟩ := exists_iterate_tower_step_le T isOpen_univ u le_sup_left
    obtain ⟨h, z, l, sf, B⟩ := exists_surface_generators_dual_basis Y u
    have := normal_of_Cr c
    have := O.quotient_finite_of_isOpen c.1
    have := QuotientGroup.discreteTopology c.1
    let ρ := ((QuotientGroup.mk' O).comp (hh p σ τ ⊤ ⊔ O).subtype).rangeRestrict
    obtain ⟨φ, a, -⟩ := exists_surjective_zmod_le_ker_of_isPGroup (IsPGroup.to_subgroup ((proP_surfaceGroup Y O c.1 ‹_›).elim fun _ => .of_card) _) (H := ⊥) fun e => k ((QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val (e.ge (Subgroup.mem_top (ρ ⟨_, Subgroup.mem_sup_left (w v trivial)⟩)) :))) rfl
    obtain ⟨⟨_, ⟨y, m⟩, rfl⟩, b⟩ := a (.ofAdd 1)
    obtain ⟨x, r, o, d, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 m
    have e := mem_closed_subgroup_of_generators_mem₃ u sf ((φ.comp ρ).eqLocus (.mk' (fun y => .ofAdd (∑ i, PadicInt.toZMod (l i y) * (φ (ρ (z i))).toAdd)) fun a b => congrArg Multiplicative.ofAdd (by
      simp only [Subgroup.coe_mul, (B.1 _).1.2.2 _ a.2 _ b.2, map_add, add_mul, Finset.sum_add_distrib]; rfl))) (isClosed_eq (f := fun y => (φ (ρ y)).toAdd) (g := fun y => ∑ i, PadicInt.toZMod (l i y.1) * (φ (ρ (z i))).toAdd)
      ((continuous_of_discreteTopology (f := fun y => (φ y).toAdd)).comp ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _)) (continuous_finsetSum _ fun i _ =>
        (continuous_padicInt_toZMod₄.comp ((B.1 i).1.1.comp continuous_subtype_val)).mul continuous_const)) (fun j => congrArg Multiplicative.ofAdd (by simp [show ∀ i, l i (z j) = _ from fun i => (B.1 i).2.2 j, apply_ite]; rfl)) ⟨x, Subgroup.mem_sup_left r⟩
    refine one_ne_zero (α := ZMod p) (b.symm.trans ((congrArg φ (Subtype.ext (by simp [ρ, (QuotientGroup.eq_one_iff o).2 d]))).trans (e.trans (congrArg Multiplicative.ofAdd (Finset.sum_eq_zero fun j _ => ?_)))))
    obtain ⟨g, g1, g2⟩ := exists_form_restrict_open (B.1 j).1 le (isOpen_iterate_tower_step T isOpen_univ i)
    rw [g2 x (Subgroup.mem_iInf.1 r i), pm _ (isOpen_iterate_tower_step T isOpen_univ i) g (fu _ (isOpen_iterate_tower_step T isOpen_univ i) g g1) x (Subgroup.mem_iInf.2 fun j => Function.iterate_add_apply (nx p σ τ) j i ⊤ ▸ Subgroup.mem_iInf.1 r (j + i)), map_zero, zero_mul]⟩
  exact ⟨b * n, mul_ne_zero b0 n0, by rwa [pi, map_pow, map_mul, (pi _).1 ⟨o, rfl⟩, one_mul, ← map_pow, ← pow_mul, ← pi] at w⟩
theorem c_head2 (fn : VirtuallySolubleAction.FiniteOrbitOfAllLayers) (wl : CuspidalExtension.LF) (s1 : S1) (fq : CanonicalFreeQuotient) : OuterCentraliserStatement :=
  have rm := lefschetz_integral_sum_of_intersection intersection_numbers_exist
  have od := longOrbits_of_hypothesis rm
  have uu := commutingPairUniform_of_longOrbits rm od (independentMotionEstimate_of_iterateSizeBound ad_of iterateSizeBound_holds) s1 (k2_of fn wl s1)
  have nm := fixedRankIndexFormula_of_commutingPairUniform s1 uu
  have t1 := t1_of intersection_numbers_exist s1 uu nm
  have t2 := t2_of rm od s1 t1
  have m0 := m0_of intersection_numbers_exist s1 uu nm dp_of
  have pm := fixedFormsVanish_of_fixedRankIndexFormula intersection_numbers_exist nm m0 t1 t2 fq (w1_of dp_of)
  commutatorInnerPowerCentral_of_reduced od nm (fixed_rank_eq_two_mul_genus_of intersection_numbers_exist nm m0 t1 t2 pm) t1 t2 pm
end ProPGrothendieck.SO.C
