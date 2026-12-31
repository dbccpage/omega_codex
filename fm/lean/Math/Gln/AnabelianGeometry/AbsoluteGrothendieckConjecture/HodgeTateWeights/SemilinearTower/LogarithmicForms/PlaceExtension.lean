import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.RootsOfUnity

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem valuationSubring_valuation_lt_one_iff_inv_notMem₂ {L : Type} [Field L] (O : ValuationSubring L) (z : L) :
    O.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ O := by
  by_cases hz : z = 0
  · simp [hz]
  have hv : 0 < O.valuation z := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hz
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv₀ hv]
  simp [hz]

theorem exists_valuationSubring_comap_ringHom_eq {K L : Type} [Field K] [Field L] (ι : K →+* L) (O : ValuationSubring K) :
    ∃ O' : ValuationSubring L, O'.comap ι = O := by
  let f : O →+* L := ι.comp O.subtype
  have hf : Function.Injective f := ι.injective.comp Subtype.val_injective
  let e : O ≃+* f.range := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let I : Ideal f.range := (IsLocalRing.maximalIdeal O).comap e.symm.toRingHom
  have hI : I ≠ ⊤ := Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal O).ne_top
  obtain ⟨B, hAB, hB⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  refine ⟨B, ?_⟩
  ext z
  rw [ValuationSubring.mem_comap]
  refine ⟨fun h => ?_, fun h => hAB ⟨⟨z, h⟩, rfl⟩⟩
  by_contra hz
  have hz0 : z ≠ 0 := fun h0 => hz (h0 ▸ O.zero_mem)
  have hi : z⁻¹ ∈ O := (O.mem_or_inv_mem z).resolve_left hz
  have hm : (⟨z⁻¹, hi⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
    rw [ValuationSubring.valuation_lt_one_iff, valuationSubring_valuation_lt_one_iff_inv_notMem₂]
    right
    simpa using hz
  have h1 : e ⟨z⁻¹, hi⟩ ∈ I := by
    show e.symm (e _) ∈ IsLocalRing.maximalIdeal O
    rwa [e.symm_apply_apply]
  have h2 : ι z⁻¹ ∈ B.nonunits := hB ⟨_, h1, rfl⟩
  rw [ValuationSubring.mem_nonunits_iff, valuationSubring_valuation_lt_one_iff_inv_notMem₂, ← map_inv₀, inv_inv] at h2
  rcases h2 with h2 | h2
  · exact inv_ne_zero hz0 ((map_eq_zero_iff ι ι.injective).1 h2)
  · exact h2 h

variable {X : Ctx p} {A : Arith X}

theorem exists_place_comap_fixed_field_eq (T : Pre A) (V : Subgroup X.F) (b : Place (Qb p) (T.M V)) :
    ∃ O : Place (Qb p) T.KK, O.1.comap (algebraMap (T.M V) T.KK) = b.1 := by
  obtain ⟨O, hO⟩ := exists_valuationSubring_comap_ringHom_eq (algebraMap (T.M V) T.KK) b.1
  refine ⟨⟨O, fun c => ?_, fun h => ?_⟩, hO⟩
  · have h1 : algebraMap (Qb p) (T.M V) c ∈ b.1 := b.2.1 c
    rw [← hO, ValuationSubring.mem_comap] at h1
    exact h1
  · apply b.2.2
    rw [← hO, h]
    ext z
    simp

theorem towerAction_eq_act_inl₃ {T : Pre0 A} {d : X.F} (hd : d ∈ T.D) (z : T.KK) :
    T.a d z = T.act ⟨SemidirectProduct.inl d, hd⟩ z := dif_pos hd

theorem towerAction_mul₃ {T : Pre0 A} {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (z : T.KK) :
    T.a (d * d') z = T.a d (T.a d' z) := by
  have h : d * d' ∈ T.D := T.D.mul_mem hd hd'
  rw [towerAction_eq_act_inl₃ h, towerAction_eq_act_inl₃ hd, towerAction_eq_act_inl₃ hd']
  have : (⟨SemidirectProduct.inl (d * d'), h⟩ : T.E) = ⟨SemidirectProduct.inl d, hd⟩ * ⟨SemidirectProduct.inl d', hd'⟩ :=
    Subtype.ext (map_mul SemidirectProduct.inl d d')
  rw [this, map_mul]
  rfl

theorem towerAction_one₄ (T : Pre0 A) (z : T.KK) : T.a 1 z = z := by
  have h : (1 : X.F) ∈ T.D := T.D.one_mem
  rw [towerAction_eq_act_inl₃ h]
  have : (⟨SemidirectProduct.inl 1, h⟩ : T.E) = 1 := Subtype.ext (map_one SemidirectProduct.inl)
  rw [this, map_one]
  rfl

theorem towerAction_inv_apply_apply₂ {T : Pre0 A} {d : X.F} (hd : d ∈ T.D) (z : T.KK) : T.a d⁻¹ (T.a d z) = z := by
  rw [← towerAction_mul₃ (T.D.inv_mem hd) hd, inv_mul_cancel, towerAction_one₄]

theorem towerAction_apply_inv_apply₂ {T : Pre0 A} {d : X.F} (hd : d ∈ T.D) (z : T.KK) : T.a d (T.a d⁻¹ z) = z := by
  rw [← towerAction_mul₃ hd (T.D.inv_mem hd), mul_inv_cancel, towerAction_one₄]

theorem towerAction_faithful₃ {T : Pre0 A} {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (h : ∀ z, T.a d z = T.a d' z) :
    d = d' := by
  have h1 : T.act ⟨SemidirectProduct.inl d, hd⟩ = T.act ⟨SemidirectProduct.inl d', hd'⟩ := by
    ext z; rw [← towerAction_eq_act_inl₃ hd, ← towerAction_eq_act_inl₃ hd']; exact h z
  have h2 := congrArg Subtype.val (T.faith h1)
  exact SemidirectProduct.inl_injective h2

theorem towerAction_apply_of_mem_fixed_field {T : Pre0 A} {V : Subgroup X.F} {d : X.F} (hd : d ∈ T.D ⊓ V) (z : T.KK) (hz : z ∈ T.M V) :
    T.a d z = z := hz d hd

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
