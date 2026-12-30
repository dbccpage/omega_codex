import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Purity.GenericPurity
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.ResidueFields
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity
open LocalSystemEquidistribution SpecializationOpenStabilizer FibrationGenerators PushforwardCyclotomicCharacter
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] [IsDomain A] [Algebra ka A] {X : LadicGaloisSystem l A} {io : PadicAlgCl l →+* ℂ}
theorem isPureOfModulus_one_of_isFunField (hC : PurityGeneralLinear.LC) (hD : PurityGeneralLinear.PlacesAndPointsDictionary) (hP : Pts) (hb : Base ka kb l) {a : A} (hN : Nice ka A a) (hF : B.IsFunField ka (FractionRing A)) (hs : X.Simple) (hd : X.HasFiniteDeterminant) (hu : X.Unr kb ka a) :
    IsPureOfModulus ka kb X a io 1 := by
  have := hb.1
  obtain ⟨S, i, -, -, -, H⟩ := hD ka kb l A (FractionRing A) a hb hN hF
  let σ : PurityGeneralLinear.Gal (FractionRing A) l X.d := ⟨X.ρ.comp (i.symm : _ →* _), continuous_matrix fun p q => (X.cont p q).comp i.symm.continuous, X.fin.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩⟩
  obtain ⟨h1, h2⟩ := H X σ fun g => congrArg X.ρ (i.symm_apply_apply g)
  obtain ⟨sq, hq⟩ := IsAlgClosed.exists_pow_nat_eq (Nat.card ka : PadicAlgCl l) two_pos
  obtain ⟨-, c2, -, -, c5⟩ := hC ka (FractionRing A) l sq X.d hF hb.2.2 hq
  have ok : σ.IsIrreducibleFiniteOrderDet ka := by
    refine ⟨hs.1, (S.finite_toSet.image Subtype.val).subset ?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl, hx⟩
      exact ⟨x, not_not.1 fun h => hx (h1.1 hu x h), rfl⟩
    · have := hs.2
      rw [← i.symm.surjective.range_comp fun g => (X.ρ g).val] at this; exact this
    · have : Finite (GeneralLinearGroup.det.comp σ.ρ).range := (hd.preimage Units.val_injective.injOn).subset (by rintro _ ⟨g, rfl⟩; exact ⟨_, rfl⟩)
      exact isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card (GeneralLinearGroup.det.comp σ.ρ).range, Nat.card_pos, MonoidHom.ext fun g =>
        congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, g, rfl⟩ : (GeneralLinearGroup.det.comp σ.ρ).range)))⟩
  obtain ⟨C, -, c⟩ := c2 σ ok
  obtain ⟨-, ⟨E, -, e⟩, -⟩ := c5 σ ok
  simpa using isPureOfModulus_of_pure hP hb hN hu (((h2 C fun V h => c V (h1.1 hu V h)).1 io).2 fun V h x hx => ((e V _ (c V (h1.1 hu V h))).2 x hx).1 io)
theorem exists_isPureOfModulus_of_isAlgebraic (hP : Pts) (hb : Base ka kb l) [IsIntegrallyClosed A] [Algebra.IsAlgebraic ka A] {a : A} (hN : Nice ka A a) (hs : X.Simple) : ∃ s, 0 < s ∧ IsPureOfModulus ka kb X a io s := by
  have := hN.2.1
  have : Finite A := fin_alg hb
  obtain ⟨m, z₀, la, h0, hz₀, l0, hl⟩ := cen hP hb hs
  have t0 : 0 < ‖io la‖ ^ (m : ℝ)⁻¹ := by have := (_root_.map_ne_zero io).2 l0; positivity
  have ht := Real.rpow_inv_natCast_pow (norm_nonneg (io la)) (show m ≠ 0 by omega)
  refine ⟨_, t0, fun n hn z hz g hg x hx => ?_⟩
  have e : g ^ m = z₀ ^ n := AlgEquiv.ext fun y => by rw [deg_all hb (deg_pow (deg_of_frb hP hb hN hz hg) m), deg_all hb (deg_pow hz₀ n), mul_comm]
  have := Multiset.mem_map_of_mem (· ^ m) hx
  rw [← system_eigenvalues_pow, inv_pow, e, ← inv_pow, system_eigenvalues_pow, Multiset.mem_map] at this
  obtain ⟨y, hy, e⟩ := this
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) (show m ≠ 0 by omega)).1 ?_
  rw [pow_right_comm, ht, ← norm_pow, ← norm_pow, ← map_pow, ← map_pow, ← e, hl y hy]
theorem isFunField_algebraicClosure_of_trdeg_le_one {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra.EssFiniteType k K] (h : Algebra.trdeg k K ≤ 1) {x : K} (hx : Transcendental k x) : B.IsFunField (algebraicClosure k K) K := by
  have hx' := (Algebra.IsAlgebraic.transcendental_iff k (algebraicClosure k K)).1 hx
  refine ⟨(IntermediateField.fg_top_iff (F := algebraicClosure k K) (E := K)).2 (Algebra.EssFiniteType.of_comp k _ K), ⟨x, hx', ?_⟩,
    fun a ha => ⟨⟨a, mem_algebraicClosure_iff.2 (ha.restrictScalars k)⟩, rfl⟩⟩
  rw [← trdeg_add_eq k (algebraicClosure k K), trdeg_eq_zero (R := k) (A := algebraicClosure k K), zero_add] at h
  exact IntermediateField.isAlgebraic_adjoin_iff_top.2 ⟨fun a => isAlgebraic_adjoin_of_trdeg_le_one₂ h hx' a⟩
theorem pu_one_of_isFunField_fractionRing (k : Type) [Field k] [Algebra ka k] [Algebra k A] [IsScalarTower ka k A] [FiniteDimensional ka k] (hC : PurityGeneralLinear.LC) (hD : PurityGeneralLinear.PlacesAndPointsDictionary) (hP : Pts) (hb : Base ka kb l) {a : A} (hN : Nice ka A a)
    (hF : B.IsFunField k (FractionRing A)) (hs : X.Simple) (hd : X.HasFiniteDeterminant) (hu : X.Unr kb ka a) : IsPureOfModulus ka kb X a io 1 := fun n hn z hz g hg x hx => by
  have := hb.1
  have := hb.2.1
  have := hN.2.1
  have : IsAlgClosed kb := IsAlgClosure.isAlgClosed ka
  letI : Algebra k kb := (z.toRingHom.comp (algebraMap k A)).toAlgebra
  have : IsScalarTower ka k kb := IsScalarTower.of_algebraMap_eq fun c => by
    change _ = z _; rw [← IsScalarTower.algebraMap_apply, z.commutes]
  have hb' : Base k kb l := ⟨Module.finite_of_finite ka, ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ka) _⟩, fun e => hb.2.2 ((algebraMap ka k).injective (by simpa using e))⟩
  have p := isPureOfModulus_one_of_isFunField (io := io) hC hD hP hb' ⟨hN.1, .of_restrictScalars_finiteType ka k A, hN.2.2⟩ hF hs hd fun y hy g hg => hu (y.restrictScalars ka) hy g hg
  have hc : 0 < Module.finrank ka k := Module.finrank_pos
  have := p n hn ⟨z.toRingHom, fun _ => rfl⟩ hz (g ^ Module.finrank ka k) (by
    have := isFrobenius_pow₂ hg (Module.finrank ka k)
    unfold Frb at this ⊢
    rw [Module.natCard_eq_pow_finrank (K := ka) (V := k), ← pow_mul, mul_comm]; exact this) (x ^ Module.finrank ka k) (by rw [← inv_pow, system_eigenvalues_pow]; exact Multiset.mem_map_of_mem _ hx)
  rwa [map_pow, norm_pow, one_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) hc.ne', ← one_pow n] at this
theorem pu_one_of_trdeg_le_one (hC : PurityGeneralLinear.LC) (hD : PurityGeneralLinear.PlacesAndPointsDictionary) (hP : Pts) (hb : Base ka kb l) [IsIntegrallyClosed A] {a : A} (hN : Nice ka A a) (ht : Algebra.trdeg ka A ≤ 1)
    (hs : X.Simple) (hd : X.HasFiniteDeterminant) (hu : X.Unr kb ka a) : IsPureOfModulus ka kb X a io 1 := by
  by_cases h : Algebra.IsAlgebraic ka A
  · obtain ⟨s, s0, h⟩ := exists_isPureOfModulus_of_isAlgebraic (io := io) hP hb hN hs
    exact purity_modulus_eq_one_of_finite_det hP hb hN hs.1 hd s0 h ▸ h
  obtain ⟨x, hx⟩ := (Algebra.transcendental_iff_not_isAlgebraic.2 h).1
  have := hN.2.1
  have := FibrationArgument.ess (ka := ka) (B := A)
  have := finiteDimensional_algebraicClosure_of_essFiniteType (K := ka) (F := FractionRing A)
  have := IsLocalization.isAlgebraic (FractionRing A) (nonZeroDivisors A)
  have hF := isFunField_algebraicClosure_of_trdeg_le_one ((td ka A (FractionRing A)).ge.trans ht) ((transcendental_algebraMap_iff (IsFractionRing.injective A (FractionRing A))).2 hx)
  have hi := IsFractionRing.injective A (FractionRing A)
  choose j hj using fun c : algebraicClosure ka (FractionRing A) => IsIntegrallyClosed.isIntegral_iff.1 ((mem_algebraicClosure_iff.1 c.2).isIntegral.tower_top (A := A))
  letI : Algebra (algebraicClosure ka (FractionRing A)) A := RingHom.toAlgebra
    ⟨⟨⟨j, hi (by simp [hj])⟩, fun _ _ => hi (by simp [hj])⟩, hi (by simp [hj]), fun _ _ => hi (by simp [hj])⟩
  have : IsScalarTower ka (algebraicClosure ka (FractionRing A)) A := IsScalarTower.of_algebraMap_eq fun c => hi (Eq.symm (hj _))
  refine pu_one_of_isFunField_fractionRing (algebraicClosure ka (FractionRing A)) hC hD hP hb hN ?_ hs hd hu
  convert hF
  exact Algebra.algebra_ext _ _ hj
end PadicSections.G.FunctionFieldLanglands.GenericPurity
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands FunctionFieldLanglands.LocalSystemEquidistribution
theorem purity_on_curves_of_langlands_correspondence : LC → PlacesAndPointsDictionary → Rst → Pts → P1 := by
  intro hC hD _ hP ka kb _ _ _ l _ A _ _ _ a R hb hN ht hs hd hu
  refine ⟨hs, hd, hu, fun io n hn z hz x hx => ?_⟩
  have := FibrationGenerators.dom hN.1
  have := hN.2.2
  obtain ⟨r, h⟩ := GenericPurity.exists_isGaloisRestrictionAlong_localization_away (ka := ka) kb hN.1
  have hv : IsScalarTower.toAlgHom ka A (Localization.Away a) a ∣ 1 := isUnit_iff_dvd_one.1 (IsLocalization.Away.algebraMap_isUnit a)
  have p := GenericPurity.pu_one_of_trdeg_le_one (io := io) hC hD hP hb (FibrationGenerators.nice_loc hN) ((FibrationGenerators.trdeg_localization_away₂ hN.1).le.trans ht) (h.simple hs)
    (hd.subset (by rintro _ ⟨g, rfl⟩; exact ⟨_, rfl⟩)) (GenericPurity.unr_dvd (h.unr hu) hv)
  have hr : Rat n z := by
    unfold LadicGaloisSystem.ev at hx; split_ifs at hx with e
    exacts [GenericPurity.rat_of_frb e.choose_spec, by simp at hx]
  obtain ⟨y, hy, rfl⟩ := (GenericPurity.loc_bij a 1 n).2.2 (show z ∈ _ from ⟨by simpa using hz, hr⟩)
  rw [← h.ev hP hb hN (FibrationGenerators.nice_loc hN) hv hu (GenericPurity.mem_PQ_of_dvd (one_dvd _) hy)] at hx
  rw [p.ev hn (by simp) x hx]; simp
end PadicSections.G.PurityGeneralLinear
