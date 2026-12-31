import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Places
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Groups

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Cusps
open Filter Topology MulAction Forms.Rigidity IntermediateField Descent Descent.Universal
open AnabelianReciprocityLaw (Extension)
open scoped Pointwise

namespace Universal
variable {k : Type} (F : Type) {Ω : Type} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω]
  [Algebra F Ω] [IsScalarTower k F Ω]

variable {F} in
theorem exists_smul_eq_self {E : Type} [Field E] [Algebra E Ω] [IsGalois E Ω]
    (le : ∀ a, ∃ y, algebraMap E Ω y = algebraMap F Ω a) {V : ValuationSubring Ω} {s : Gal(Ω/F)}
    (h : ∀ y, algebraMap E Ω y ∈ V ↔ s (algebraMap E Ω y) ∈ V) :
    ∃ t : Gal(Ω/F), t • V = V ∧ ∀ y, t (algebraMap E Ω y) = s (algebraMap E Ω y) := by
  obtain ⟨τ, hτ⟩ := AnabelianReciprocityLaw.Layers.Places.exists_smul_eq_of_comap_eq (F := E) (V := V) (W := V.comap (s : Ω →+* Ω)) rfl
    (SetLike.ext fun y => (h y).symm)
  exact ⟨s * .ofRingEquiv (f := τ.toRingEquiv) fun a => (le a).elim fun y e => e ▸ τ.commutes y,
    smul_valuationSubring_eq_iff.2 fun x => smul_valuationSubring_eq_iff.1 hτ x, fun y => congrArg s (τ.commutes y)⟩

variable [IsFunctionField k F]

variable (k) in
theorem finite_poles [Algebra.IsAlgebraic F Ω] (y : Ω) : (Place.under F '' {w : Place k Ω | y ∉ w.ring}).Finite := by
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := F) y)
  have := IsFunctionField.of_finite k F F⟮y⟯
  have : IsScalarTower k F⟮y⟯ Ω := .to₁₃₄ k F _ Ω
  refine ((Place.finite_ord_ne_zero k (AdjoinSimple.gen F y)).image (Place.under F)).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w.under F⟮y⟯, fun h => hw ((w.under F⟮y⟯).ord_nonneg_iff.1 h.ge), rfl⟩

variable [IsAlgClosed k] [IsGalois F Ω]

theorem exists_ord_eq [IsFunctionField k Ω] (v : Place k Ω) {b : Ω}
    (hb : ∀ σ : Gal(Ω/F), σ • v.ring = v.ring → σ b = b) : ∃ u ≠ 0, v.ord b = v.ord (algebraMap F Ω u) := by
  have := IsFunctionField.finiteDimensional k F Ω
  let I := stabilizer Gal(Ω/F) v.ring
  let L : IntermediateField F Ω := FixedPoints.intermediateField I
  have := IsFunctionField.of_finite k F L
  have : IsScalarTower k L Ω := .to₁₃₄ k F _ Ω
  obtain ⟨c, rfl⟩ : ∃ c : L, algebraMap L Ω c = b := ⟨⟨b, fun σ => hb σ σ.2⟩, rfl⟩
  obtain ⟨t, ht⟩ := (v.comap (IsScalarTower.toAlgHom k F Ω)).exists_ord_eq_one
  refine ⟨t ^ (v.comap (IsScalarTower.toAlgHom k L Ω)).ord c,
    zpow_ne_zero _ (Place.ne_zero_of_ord_ne_zero _ (ne_zero_of_eq_one ht)), ?_⟩
  rw [v.ord_algebraMap_eq_mul, v.ord_algebraMap_eq_mul, Place.ord_zpow, ht, mul_one,
    ramificationIndex_eq_card_stabilizer (F := F) Gal(Ω/F), ramificationIndex_eq_card_stabilizer (F := L) I]
  congr 2
  exact Nat.card_congr (.subtypeUnivEquiv fun σ : I => σ.2)

theorem exists_valuation_eq_of_fixed (w : Place k Ω) {b : Ω} (hb : ∀ σ : Gal(Ω/F), σ • w.ring = w.ring → σ b = b) :
    ∃ u : F, w.ring.valuation b = w.ring.valuation (algebraMap F Ω u) := by
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := F) b)
  obtain ⟨M, _, _, c, rfl⟩ : ∃ M : IntermediateField F Ω, FiniteDimensional F M ∧ IsGalois F M ∧
      ∃ c, algebraMap M Ω c = b :=
    ⟨normalClosure F F⟮b⟯ Ω, inferInstance, inferInstance, ⟨b, le_normalClosure _ (mem_adjoin_simple_self F b)⟩, rfl⟩
  obtain rfl | c0 := eq_or_ne c 0
  · exact ⟨0, by simp⟩
  have := IsFunctionField.of_finite k F M
  have : IsScalarTower k M Ω := .to₁₃₄ k F _ Ω
  let v := w.under M
  obtain ⟨u, u0, hu⟩ := exists_ord_eq F v (b := c) fun γ hγ => by
    obtain ⟨σ, hσ, e⟩ := exists_smul_eq_self (fun a => ⟨algebraMap F M a, rfl⟩) (V := w.ring) (s := γ.liftNormal Ω)
      fun y => γ.liftNormal_commutes Ω y ▸ smul_valuationSubring_eq_iff.1 hγ y
    exact (algebraMap M Ω).injective (by rw [← γ.liftNormal_commutes, ← e, hb σ hσ])
  have : v.valuation c = v.valuation (algebraMap F M u) := by
    rw [v.valuation_eq_exp c0, hu, v.valuation_eq_exp ((map_ne_zero _).2 u0)]
  exact ⟨u, (isEquiv_comap v.valuation w.ring (algebraMap _ Ω) fun _ => v.valuation_le_one_iff).eq_iff.1 this⟩

end Universal

namespace PuncturedCover
variable {p : ℕ} [Fact p.Prime] {K k : Type} [Field K] [Field k] [IsAlgClosed k] {X : Extension K}
  (Y : PuncturedCover p X k)

theorem finite_under_cusps (hX : IsProHyperbolic p X) :
    (Place.under Y.F '' {w : Place k Y.E | stabilizer X.Δ w.ring ≠ ⊥}).Finite := by
  obtain ⟨N, hN⟩ := hX.eventually_not_le.exists
  let U := geometricPart N
  have finite (q : X.Δ ⧸ U.toSubgroup) (hq : q ≠ 1) :
      (Place.under Y.F '' {w : Place k Y.E | ∃ γ : X.Δ, γ • w.ring = w.ring ∧ q = γ}).Finite := by
    obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, hy, ne⟩ : ∃ y ∈ Y.level U.toSubgroup, δ • y ≠ y := by
      by_contra! h
      exact hq ((QuotientGroup.eq_one_iff δ).2 (Y.mem_of_smul_eq U.isClosed h))
    refine ((Universal.finite_poles k Y.F y).union (Universal.finite_poles k Y.F (δ • y - y)⁻¹)).subset ?_
    rw [← Set.image_union]
    refine Set.image_mono fun w ⟨γ, hγ, e⟩ => imp_iff_not_or.1 fun mem => ?_
    have same := Y.mem_level.1 hy _ (QuotientGroup.eq.1 e)
    rw [mul_smul, inv_smul_eq_iff] at same
    exact ((AnabelianReciprocityLaw.Layers.Places.valuation_lt_one_iff _ _).1 (same ▸ Y.valuation_sub_lt_one hγ mem)).resolve_left
      (sub_ne_zero.2 ne)
  refine ((Set.toFinite {q : X.Δ ⧸ U.toSubgroup | q ≠ 1}).biUnion finite).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨_, ⟨γ, hγ, rfl⟩, out⟩ := SetLike.not_le_iff_exists.1 <| hN _ <| (Y.mem_cuspGroups _).2
    ⟨mt (Subgroup.map_eq_bot_iff_of_injective _ X.Δ.subtype_injective).1 hw, w, rfl⟩
  exact Set.mem_biUnion (mt (QuotientGroup.eq_one_iff γ).1 out) ⟨w, ⟨γ, hγ, rfl⟩, rfl⟩

variable [CharZero k] {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra Y.E Ω] [IsScalarTower k Y.E Ω] [IsAlgClosure Y.E Ω]

theorem character_eq_one (χ : Gal(Ω/Y.E) →* k) (hχ : IsLocallyConstant χ) (pow : ∀ σ, χ σ ^ p = 1)
    (h : ∀ w : Place k Ω, stabilizer X.Δ (w.under Y.E).ring = ⊥ → ∀ σ : Gal(Ω/Y.E), σ • w.ring = w.ring → χ σ = 1)
    (σ : Gal(Ω/Y.E)) : χ σ = 1 := by
  have : IsScalarTower k Y.F Ω := .to₁₂₄ k Y.F Y.E Ω
  have := isGalois_of_isAlgClosure Y.F Y.E Ω
  have constant (σ : Gal(Ω/Y.E)) (c : k) : σ (algebraMap k Ω c) = algebraMap k Ω c :=
    (σ.restrictScalars k).commutes c
  obtain ⟨b, b0, hb⟩ := exists_coboundary (fun σ => algebraMap k Ω (χ σ)) (by simp [constant, mul_comm])
    ((hχ.eventually_eq 1).mono fun σ h => by simp [h])
  obtain ⟨f, hf⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := Y.E) (b ^ p)).2 fun σ => by
    rw [map_pow, ← congr($(hb σ) ^ p), mul_pow, ← map_pow (algebraMap k Ω), pow, map_one, mul_one]
  have fixed (w : Place k Ω) (hw : stabilizer X.Δ (w.under Y.E).ring = ⊥) (σ : Gal(Ω/Y.F))
      (hσ : σ • w.ring = w.ring) : σ b = b := by
    obtain ⟨γ, hγ⟩ : ∃ γ : X.Δ, ∀ y, σ (algebraMap Y.E Ω y) = algebraMap Y.E Ω (γ • y) :=
      ((Levels.toAlgAut_bijective Y.F Y.isOpen).2 (σ.restrictNormal Y.E)).imp fun γ e y =>
        (σ.restrictNormal_commutes Y.E y).symm.trans (congrArg _ (AlgEquiv.congr_fun e y).symm)
    obtain rfl : γ = 1 := hw.le <| smul_valuationSubring_eq_iff.2 fun y =>
      (smul_valuationSubring_eq_iff.1 hσ _).trans (iff_of_eq (congrArg (· ∈ w.ring) (hγ y)))
    let τ : Gal(Ω/Y.E) := .ofRingEquiv (f := σ.toRingEquiv) fun y => by simpa using hγ y
    change τ b = b
    simpa [h w hw τ hσ] using hb τ
  obtain ⟨u, rfl⟩ := Y.exists_root f fun v hv => by
    obtain ⟨w, hw⟩ := v.exists_over (IsScalarTower.toAlgHom k Y.E Ω)
    have e : (w.under Y.E).ring = v.ring := SetLike.ext hw
    obtain ⟨u, hu⟩ := Universal.exists_valuation_eq_of_fixed Y.F w (fixed w (e ▸ hv))
    use u
    rw [← map_pow, (isEquiv_comap v.ring.valuation w.ring (algebraMap Y.E Ω)
      fun x => (v.ring.valuation_le_one_iff x).trans (hw x).symm).eq_iff]
    simp only [Valuation.comap_apply, hf, map_pow, hu]
    rfl
  obtain ⟨c, hc⟩ : algebraMap Y.E Ω u / b ∈ Set.range (algebraMap k Ω) := by
    by_contra hc
    refine transcendental_iff_notMem_range.2 hc (.of_pow (Fact.out : p.Prime).pos ?_)
    rw [div_pow, ← map_pow, hf, div_self (pow_ne_zero p b0)]
    exact isAlgebraic_one
  have u0 : algebraMap Y.E Ω u ≠ 0 :=
    ne_zero_pow (Fact.out : p.Prime).ne_zero (by rw [← map_pow, hf]; exact pow_ne_zero p b0)
  have : σ b = b := by rw [← div_div_cancel₀ (b := b) u0, ← hc, map_div₀, constant, σ.commutes]
  simpa [this, b0] using hb σ

theorem mem_of_stabilizer_le (N : OpenNormalSubgroup Gal(Ω/Y.E)) (hN : IsPGroup p (Gal(Ω/Y.E) ⧸ N.toSubgroup))
    (h : ∀ w : Place k Ω, stabilizer X.Δ (w.under Y.E).ring = ⊥ → stabilizer Gal(Ω/Y.E) w.ring ≤ N.toSubgroup)
    (σ : Gal(Ω/Y.E)) : σ ∈ N := by
  by_contra hσ
  have : Nontrivial (Gal(Ω/Y.E) ⧸ N.toSubgroup) := ⟨σ, 1, mt (QuotientGroup.eq_one_iff σ).1 hσ⟩
  obtain ⟨χ, pow, x, hx⟩ := exists_character k hN
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective x
  exact hx <| Y.character_eq_one (χ.comp (QuotientGroup.mk' _)) ((isLocallyConstant_mk N).comp χ) (fun _ => pow _)
    (fun w hw σ hσ => (congrArg χ ((QuotientGroup.eq_one_iff σ).2 (h w hw hσ))).trans χ.map_one) τ

end PuncturedCover
end MainClauses.AnabelianReciprocity.ProP.Cusps
