import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.WeierstrassCurve.VariableChangePointEquiv
open WeierstrassCurve IsLocalRing NumberField Filter IsDedekindDomain
noncomputable section
namespace TotallyRealModularity.GoodModelsOverDVR
section dvr
open Polynomial IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

lemma int_quartic (c3 c2 c1 c0 : R) (x : K) (h : x ^ 4 + algebraMap R K c3 * x ^ 3 +
    algebraMap R K c2 * x ^ 2 + algebraMap R K c1 * x + algebraMap R K c0 = 0) :
    ∃ y, algebraMap R K y = x := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  refine ⟨X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0, by monicity!, ?_⟩
  simpa [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow] using h

lemma mul_inv_aux (n : ℕ) {u w A B : K} (hw : u * w = 1) (h : w ^ n * A = B) : A = u ^ n * B := by
  rw [← h, ← mul_assoc, ← mul_pow, hw, one_pow, one_mul]

theorem descend (V V' : WeierstrassCurve R) (hV : IsUnit V.Δ) (hV' : IsUnit V'.Δ)
    (C : VariableChange K) (h : C • V.baseChange K = V'.baseChange K) :
    ∃ D : VariableChange R, D • V = V' := by
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  obtain ⟨e, he⟩ := hV
  obtain ⟨e', he'⟩ := hV'
  have hui : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
  have ha1 := congrArg WeierstrassCurve.a₁ h
  have ha2 := congrArg WeierstrassCurve.a₂ h
  have ha3 := congrArg WeierstrassCurve.a₃ h
  have ha4 := congrArg WeierstrassCurve.a₄ h
  have ha6 := congrArg WeierstrassCurve.a₆ h
  have hb6 := congrArg WeierstrassCurve.b₆ h
  have hb8 := congrArg WeierstrassCurve.b₈ h
  have hD := congrArg WeierstrassCurve.Δ h
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, variableChange_b₆, variableChange_b₈, variableChange_Δ, baseChange,
    map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_b₂, map_b₄, map_b₆, map_b₈, map_Δ] at ha1 ha2 ha3 ha4 ha6 hb6 hb8 hD
  have hD1 := mul_inv_aux 12 hui hD
  obtain ⟨y1, hy1⟩ : ∃ y, algebraMap R K y = (C.u : K) := by
    apply IsIntegrallyClosed.isIntegral_iff.mp
    refine IsIntegral.of_pow (n := 12) (by norm_num) ?_
    have : (C.u : K) ^ 12 = algebraMap R K (V.Δ * (e'⁻¹ : Rˣ)) := by
      have h1 : algebraMap R K V'.Δ * algebraMap R K ((e'⁻¹ : Rˣ) : R) = 1 := by
        rw [← map_mul, ← he']; simp
      rw [map_mul, hD1, mul_comm ((C.u : K) ^ 12), mul_assoc, mul_comm, mul_assoc, mul_comm _ (algebraMap R K V'.Δ), h1, mul_one]
    rw [this]; exact isIntegral_algebraMap
  obtain ⟨y2, hy2⟩ : ∃ y, algebraMap R K y = ((C.u⁻¹ : Kˣ) : K) := by
    apply IsIntegrallyClosed.isIntegral_iff.mp
    refine IsIntegral.of_pow (n := 12) (by norm_num) ?_
    have : ((C.u⁻¹ : Kˣ) : K) ^ 12 = algebraMap R K (V'.Δ * (e⁻¹ : Rˣ)) := by
      have h1 : algebraMap R K V.Δ * algebraMap R K ((e⁻¹ : Rˣ) : R) = 1 := by
        rw [← map_mul, ← he]; simp
      rw [map_mul, ← hD, mul_assoc, h1, mul_one]
    rw [this]; exact isIntegral_algebraMap
  have hy12 : y1 * y2 = 1 := hinj (by rw [map_mul, hy1, hy2, hui, map_one])
  set u : K := (C.u : K) with hu
  have e2 := mul_inv_aux 2 hui ha2
  have e6 := mul_inv_aux 6 hui ha6
  have f6 := mul_inv_aux 6 hui hb6
  have f8 := mul_inv_aux 8 hui hb8
  rw [← hy1] at e2 e6 f6 f8
  simp only [← map_pow, ← map_mul] at e2 e6 f6 f8
  obtain ⟨r0, hr⟩ : ∃ y, algebraMap R K y = C.r := by
    have h43 : (4 : R) + (-3) = 1 := by norm_num
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one h43 with h4 | h3
    · obtain ⟨w, hw⟩ := h4.exists_left_inv
      have hw' : algebraMap R K w * 4 = 1 := by
        have := congrArg (algebraMap R K) hw
        simp only [map_mul, map_neg, map_ofNat, map_one] at this
        exact this
      refine int_quartic (w * V.b₂) (w * (2 * V.b₄)) (w * (V.b₆ - y1 ^ 6 * V'.b₆)) 0 _ ?_
      simp only [map_mul, map_sub, map_pow, map_ofNat, map_zero] at f6 ⊢
      rw [hy1] at *
      linear_combination (C.r * algebraMap R K w) * f6 - C.r ^ 4 * hw'
    · obtain ⟨w, hw⟩ := h3.exists_left_inv
      have hw' : algebraMap R K w * (-3) = 1 := by
        have := congrArg (algebraMap R K) hw
        simp only [map_mul, map_neg, map_ofNat, map_one] at this
        exact this
      refine int_quartic (-w * V.b₂) (-w * (3 * V.b₄)) (-w * (3 * V.b₆))
        (-w * (V.b₈ - y1 ^ 8 * V'.b₈)) _ ?_
      simp only [map_mul, map_sub, map_neg, map_pow, map_ofNat] at f8 ⊢
      rw [hy1] at *
      linear_combination (-algebraMap R K w) * f8 - C.r ^ 4 * hw'
  obtain ⟨s0, hs⟩ : ∃ y, algebraMap R K y = C.s := by
    refine int_quartic V.a₁ (y1 ^ 2 * V'.a₂ - V.a₂ - 3 * r0) 0 0 _ ?_
    simp only [map_mul, map_sub, map_pow, map_ofNat, map_zero] at e2 ⊢
    rw [hr] at *
    linear_combination (-C.s ^ 2) * e2
  obtain ⟨t0, ht⟩ : ∃ y, algebraMap R K y = C.t := by
    refine int_quartic (V.a₃ + r0 * V.a₁)
      (y1 ^ 6 * V'.a₆ - V.a₆ - r0 * V.a₄ - r0 ^ 2 * V.a₂ - r0 ^ 3) 0 0 _ ?_
    simp only [map_add, map_mul, map_sub, map_pow, map_zero] at e6 ⊢
    rw [hr] at *
    linear_combination (-C.t ^ 2) * e6
  refine ⟨⟨⟨y1, y2, hy12, by rw [mul_comm, hy12]⟩, r0, s0, t0⟩, ?_⟩
  apply WeierstrassCurve.map_injective hinj
  show WeierstrassCurve.map _ _ = WeierstrassCurve.map _ _
  rw [← map_variableChange]
  refine Eq.trans ?_ h
  congr 1
  ext
  · exact hy1
  · exact hr
  · exact hs
  · exact ht

theorem card_smul {k : Type*} [Field k] (D : VariableChange k) (W : WeierstrassCurve k) :
    Nat.card (D • W).toAffine.Point = Nat.card W.toAffine.Point := by
  classical exact Nat.card_congr (Affine.Point.variableChangeEquiv D W)

theorem card_red (V V' : WeierstrassCurve R) (hV : IsUnit V.Δ) (hV' : IsUnit V'.Δ)
    (C : VariableChange K) (h : C • V.baseChange K = V'.baseChange K) :
    Nat.card (V.map (residue R)).toAffine.Point = Nat.card (V'.map (residue R)).toAffine.Point := by
  obtain ⟨D, rfl⟩ := descend V V' hV hV' C h
  rw [← map_variableChange, card_smul]

lemma val_unit {x : R} (hx : IsUnit x) :
    valuation K (maximalIdeal R) (algebraMap R K x) = 1 := by
  refine le_antisymm (valuation_le_one _ _) (not_lt.mp fun h => ?_)
  exact (IsLocalRing.mem_maximalIdeal _).mp ((valuation_lt_one_iff_mem _ _).mp h) hx

lemma unit_of_good (W : WeierstrassCurve K) [hW : W.HasGoodReduction R] :
    IsUnit (integralModel R W).Δ := by
  have h1 := (hasGoodReduction_iff_isElliptic_reduction R).mp hW
  have h2 := (W.reduction R).isUnit_Δ
  rw [reduction, map_Δ] at h2
  exact (isUnit_map_iff (residue R) _).mp h2

lemma good_of_unit (W : WeierstrassCurve K) (hmin : IsMinimal R W) (C : VariableChange K)
    (V : WeierstrassCurve R) (hV : IsUnit V.Δ) (h : C • W = V.baseChange K) :
    W.HasGoodReduction R := by
  have hi : IsIntegral R (C • W) := ⟨V, h⟩
  have hi1 : IsIntegral R W := inferInstance
  have h1 : (valuation_Δ_aux R (C • W)).1 = 1 := by
    rw [valuation_Δ_aux_eq_of_isIntegral, h, baseChange, map_Δ]
    exact val_unit hV
  have hle : (valuation_Δ_aux R ((1 : VariableChange K) • W)) ≤ valuation_Δ_aux R (C • W) := by
    show (valuation_Δ_aux R ((1 : VariableChange K) • W)).1 ≤ (valuation_Δ_aux R (C • W)).1
    rw [h1]; exact (valuation_Δ_aux R _).2
  have h2 : (valuation_Δ_aux R (C • W)).1 ≤ (valuation_Δ_aux R ((1 : VariableChange K) • W)).1 :=
    hmin.val_Δ_maximal.2 hi hle
  rw [h1, one_smul, valuation_Δ_aux_eq_of_isIntegral] at h2
  refine (hasGoodReduction_iff R W).mpr ⟨hmin, le_antisymm ?_ h2⟩
  rw [← valuation_Δ_aux_eq_of_isIntegral]
  exact (valuation_Δ_aux R W).2

theorem good_iff (W : WeierstrassCurve K) : (W.minimal R).HasGoodReduction R ↔
    ∃ (V : WeierstrassCurve R) (C : VariableChange K), IsUnit V.Δ ∧ C • W = V.baseChange K := by
  constructor
  · intro hg
    exact ⟨integralModel R (W.minimal R), (W.exists_isMinimal R).choose, unit_of_good _,
      (baseChange_integralModel_eq R (W.minimal R)).symm⟩
  · rintro ⟨V, C, hV, h⟩
    refine good_of_unit _ inferInstance (C * (W.exists_isMinimal R).choose⁻¹) V hV ?_
    rw [← h, minimal, mul_smul, inv_smul_smul]

theorem card_eq (W : WeierstrassCurve K) [hg : (W.minimal R).HasGoodReduction R]
    (V : WeierstrassCurve R) (C : VariableChange K) (hV : IsUnit V.Δ)
    (h : C • W = V.baseChange K) :
    Nat.card (V.map (residue R)).toAffine.Point =
      Nat.card ((W.minimal R).reduction R).toAffine.Point := by
  refine card_red V _ hV (unit_of_good (W.minimal R)) ((W.exists_isMinimal R).choose * C⁻¹) ?_
  rw [baseChange_integralModel_eq, ← h, mul_smul, inv_smul_smul]
  rfl

end dvr
variable {F : Type} [Field F] [NumberField F]

lemma val_coe (v : Pl F) (x : F) :
    Valued.v (algebraMap F (v.adicCompletion F) x) = v.valuation F x :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x

lemma ev_le_one (x : F) : ∀ᶠ v : Pl F in cofinite, v.valuation F x ≤ 1 := by
  have := HeightOneSpectrum.Support.finite (𝓞 F) x
  filter_upwards [this.compl_mem_cofinite] with v hv
  exact not_lt.mp hv

theorem ev_model (W : WeierstrassCurve F) [W.IsElliptic] : ∀ᶠ v : Pl F in cofinite,
    ∃ V : WeierstrassCurve (v.adicCompletionIntegers F), IsUnit V.Δ ∧
      (1 : VariableChange (v.adicCompletion F)) • W.baseChange (v.adicCompletion F) =
        V.baseChange (v.adicCompletion F) := by
  filter_upwards [ev_le_one W.a₁, ev_le_one W.a₂, ev_le_one W.a₃, ev_le_one W.a₄, ev_le_one W.a₆,
    ev_le_one W.Δ, ev_le_one W.Δ⁻¹] with v h1 h2 h3 h4 h6 hd hd'
  let i : F → v.adicCompletion F := algebraMap F (v.adicCompletion F)
  have mem : ∀ x : F, v.valuation F x ≤ 1 → i x ∈ v.adicCompletionIntegers F := fun x hx => by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    exact (val_coe v x).trans_le hx
  let V : WeierstrassCurve (v.adicCompletionIntegers F) :=
    ⟨⟨_, mem _ h1⟩, ⟨_, mem _ h2⟩, ⟨_, mem _ h3⟩, ⟨_, mem _ h4⟩, ⟨_, mem _ h6⟩⟩
  have hV : W.baseChange (v.adicCompletion F) = V.baseChange (v.adicCompletion F) := by
    ext <;> rfl
  refine ⟨V, ?_, by rw [one_smul, hV]⟩
  have hΔ : ((V.Δ : v.adicCompletionIntegers F) : v.adicCompletion F) = i W.Δ := by
    have := congrArg WeierstrassCurve.Δ hV
    simp only [baseChange, map_Δ] at this
    exact this.symm
  have hW0 : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, mem _ hd'⟩, Subtype.ext ?_⟩
  show ((V.Δ : v.adicCompletionIntegers F) : v.adicCompletion F) * i W.Δ⁻¹ = 1
  rw [hΔ, ← map_mul, mul_inv_cancel₀ hW0, map_one]

end TotallyRealModularity.GoodModelsOverDVR
namespace TotallyRealModularity
open GoodModelsOverDVR
theorem gm : GoodModelsExist := by
  intro F _ _ W _
  refine ⟨fun v => ⟨⟨fun hg => ?_, ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨V, C, hV, h⟩ := (good_iff (R := v.adicCompletionIntegers F) _).mp hg
    exact ⟨_, V, C, hV, h, rfl⟩
  · rintro ⟨b, V, C, hV, h, -⟩
    exact (good_iff (R := v.adicCompletionIntegers F) _).mpr ⟨V, C, hV, h⟩
  · rintro b ⟨V, C, hV, h, rfl⟩
    have hg : Good W v := (good_iff (R := v.adicCompletionIntegers F) _).mpr ⟨V, C, hV, h⟩
    have : (minEq W v).HasGoodReduction (v.adicCompletionIntegers F) := hg
    unfold a
    rw [card_eq (R := v.adicCompletionIntegers F) _ V C hV h]
  · filter_upwards [ev_model W] with v ⟨V, hV, h⟩
    exact (good_iff (R := v.adicCompletionIntegers F) _).mpr ⟨V, 1, hV, h⟩
end TotallyRealModularity
