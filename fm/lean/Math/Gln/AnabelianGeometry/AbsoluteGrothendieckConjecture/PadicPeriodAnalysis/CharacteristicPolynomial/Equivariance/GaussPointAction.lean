import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Assembly.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Equivariance.Main

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

def actionDerivationCommutation : Prop :=
  ∀ (p : ℕ) (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g : ℕ)
    (G : Type) [Group G] [TopologicalSpace G]
    (actC : G →* RingAut C') (act : G →* RingAut (MvPowerSeries (Fin g) C'))
    (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')),
    baseFieldGroupSetting p C' G → isPolydiscActionSetting p actC act d →
    ∀ (B : polydiscConnectionBundle p C' g (fun σ f => act σ f) d), isAdmissibleBundleFactor B → B.m ≠ 0 →
    ∀ σ : G, ∀ r ∈ admissibleNormRadii C' p, ∀ f ∈ tateAlgebraEqualRadius C' g r,
      act σ (d f) = MvPowerSeries.C (B.v σ) * d (act σ f)

def actionShiftNormBound : Prop :=
  ∀ (p : ℕ) (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g : ℕ)
    (G : Type) [Group G] [TopologicalSpace G]
    (actC : G →* RingAut C') (act : G →* RingAut (MvPowerSeries (Fin g) C'))
    (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')),
    baseFieldGroupSetting p C' G → isPolydiscActionSetting p actC act d →
    ∀ (B : polydiscConnectionBundle p C' g (fun σ f => act σ f) d), isAdmissibleBundleFactor B → B.m ≠ 0 →
    ∀ (x la' : C'), (p : ℝ) < ‖la'‖ →
    (∀ r ∈ admissibleNormRadii C' p, ∃ s : ℝ, s < ‖la'‖ ∧ ∃ K : ℝ, ∀ w ∈ idempotentBundleSections (B.e r) r,
          ∀ k : ℕ, vectorGaussNorm r ((shiftedConnection B x)^[k] w) ≤ K * s ^ k * vectorGaussNorm r w) →
    ∀ σ : G, ‖(B.v σ)⁻¹ * actC σ x - x‖ ≤ ‖la'‖

theorem ringAut_action_inv_apply_apply {G R : Type*} [Group G] [CommRing R] (act : G →* RingAut R) (σ : G) (f : R) :
    act σ⁻¹ (act σ f) = f := by
  have h : act σ⁻¹ * act σ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have := congrArg (fun φ : RingAut R => φ f) h
  simpa using this

theorem ringAut_action_apply_inv_apply {G R : Type*} [Group G] [CommRing R] (act : G →* RingAut R) (σ : G) (f : R) :
    act σ (act σ⁻¹ f) = f := by
  have h : act σ * act σ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have := congrArg (fun φ : RingAut R => φ f) h
  simpa using this

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G]

def actionTateAut (r : ℝ) (act : G →* RingAut (MvPowerSeries (Fin g) C'))
    (hact : ∀ σ, ∀ f ∈ tateAlgebraEqualRadius C' g r, act σ f ∈ tateAlgebraEqualRadius C' g r) (σ : G) :
    polyradiusTateAlgebra C' g (uniformPolyradius g r) ≃+* polyradiusTateAlgebra C' g (uniformPolyradius g r) where
  toFun f := ⟨act σ f, hact σ f f.2⟩
  invFun f := ⟨act σ⁻¹ f, hact σ⁻¹ f f.2⟩
  left_inv f := Subtype.ext (ringAut_action_inv_apply_apply act σ f)
  right_inv f := Subtype.ext (ringAut_action_apply_inv_apply act σ f)
  map_mul' f h := Subtype.ext (map_mul (act σ) _ _)
  map_add' f h := Subtype.ext (map_add (act σ) _ _)

theorem norm_gaussField_ringEquivOfRingEquiv (r : ℝ) [Fact (∀ i : Fin g, 0 < uniformPolyradius g r i)] (act : G →* RingAut (MvPowerSeries (Fin g) C'))
    (hact : ∀ σ, ∀ f ∈ tateAlgebraEqualRadius C' g r, act σ f ∈ tateAlgebraEqualRadius C' g r) (σ : G)
    (hg : ∀ f ∈ tateAlgebraEqualRadius C' g r, polyradiusGaussNorm (fun _ : Fin g => r) (act σ f) = polyradiusGaussNorm (fun _ : Fin g => r) f)
    (y : tateGaussField C' g (uniformPolyradius g r)) :
    ‖IsFractionRing.ringEquivOfRingEquiv (K := tateGaussField C' g (uniformPolyradius g r)) (L := tateGaussField C' g (uniformPolyradius g r))
      (actionTateAut r act hact σ) y‖ = ‖y‖ := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := polyradiusTateAlgebra C' g (uniformPolyradius g r)) y
  rw [map_div₀, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap, norm_div, norm_div, norm_algebraMap_tateGaussField_eq_gaussNorm, norm_algebraMap_tateGaussField_eq_gaussNorm,
    norm_algebraMap_tateGaussField_eq_gaussNorm, norm_algebraMap_tateGaussField_eq_gaussNorm]
  change polyradiusGaussNorm (fun _ : Fin g => r) (act σ a) / polyradiusGaussNorm (fun _ : Fin g => r) (act σ b) = _
  rw [hg a a.2, hg b b.2]

section bundle

variable {p : ℕ} [TopologicalSpace G] {act' : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}
  (B : polydiscConnectionBundle p C' g act' d) {r : ℝ} (hr : r ∈ admissibleNormRadii C' p)

def bundleActionTate (σ : G) : (Fin B.n → polyradiusTateAlgebra C' g (uniformPolyradius g r)) →+ (Fin B.n → polyradiusTateAlgebra C' g (uniformPolyradius g r)) where
  toFun w := sectionToTateVector B (B.ρ_mem r hr σ _ (idempotent_mulVec_mem_sections hr (tateVectorToSeries_mem w))).1
  map_zero' := by
    apply tateVectorToSeries_injective B
    have h0 : tateVectorToSeries (0 : Fin B.n → polyradiusTateAlgebra C' g (uniformPolyradius g r)) = 0 := by funext j; rfl
    rw [tateVectorToSeries_toR, h0, Matrix.mulVec_zero, map_zero]
  map_add' v w := by
    apply tateVectorToSeries_injective B
    have e3 : ∀ v v' : Fin B.n → polyradiusTateAlgebra C' g (uniformPolyradius g r),
        tateVectorToSeries (v + v') = tateVectorToSeries v + tateVectorToSeries v' := by
      intro v v'; funext i; simp [tateVectorToSeries]
    show B.ρ σ ((B.e r).mulVec (tateVectorToSeries (v + w))) = _
    conv_rhs => rw [e3]
    rw [e3, Matrix.mulVec_add, map_add]
    rfl

theorem tateVectorToSeries_Rσ (σ : G) (w) : tateVectorToSeries (bundleActionTate B hr σ w) = B.ρ σ ((B.e r).mulVec (tateVectorToSeries w)) := rfl

end bundle

theorem bundleCharpolyEquivariance_of (hD : actionDerivationCommutation) (hT : actionShiftNormBound) : bundleCharpolyEquivariance := by
  intro p C' _ _ _ g G _ _ actC act d hbase hStar B hSB x la' hla hgr σ
  have hbase0 := hbase
  have hStar0 := hStar
  obtain ⟨hpP, -, -, -, hpn, -, -, -⟩ := hbase
  obtain ⟨hiso, -, hsemi, hconst, -, hactr, hder⟩ := hStar
  have hp0 : 0 < p := hpP.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpP.one_lt
  have hL0 : 0 < ‖la'‖ := lt_trans (by exact_mod_cast hp0) hla
  have hla0 : la' ≠ 0 := norm_pos_iff.mp hL0
  have hsl0 : actC σ la' ≠ 0 := by rw [← norm_pos_iff, hiso]; exact hL0
  have hv1 : ‖B.v σ‖ = 1 := by
    have h := hSB.2.2 σ
    have hp' : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have : B.v σ = 1 + (B.v σ - 1) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; linarith), norm_one]
    exact max_eq_left (by linarith)
  have hv0 : B.v σ ≠ 0 := by rw [← norm_pos_iff, hv1]; exact one_pos
  set c : C' := B.v σ * la' / actC σ la' with hc
  have hc1 : ‖c‖ = 1 := by rw [hc, norm_div, norm_mul, hv1, hiso, one_mul, div_self hL0.ne']
  have hct : c * actC σ la' = B.v σ * la' := by rw [hc, div_mul_cancel₀ _ hsl0]
  have hcases : B.m = 0 ∨ B.m ≠ 0 := by omega
  have hact : ∀ r ∈ admissibleNormRadii C' p, ∀ σ, ∀ f ∈ tateAlgebraEqualRadius C' g r, act σ f ∈ tateAlgebraEqualRadius C' g r :=
    fun r hr σ f hf => (hactr r hr σ f hf).1
  have hτ : ∀ r (hr : r ∈ admissibleNormRadii C' p) [Fact (∀ i : Fin g, 0 < uniformPolyradius g r i)],
      ∃ τK : tateGaussField C' g (uniformPolyradius g r) ≃+* tateGaussField C' g (uniformPolyradius g r),
        τK = IsFractionRing.ringEquivOfRingEquiv (actionTateAut r act (hact r hr) σ) ∧
        (∀ y, ‖τK y‖ = ‖y‖) ∧
        (∀ f (hf : f ∈ tateAlgebraEqualRadius C' g r) (hf' : act σ f ∈ tateAlgebraEqualRadius C' g r),
          τK (algebraMap (polyradiusTateAlgebra C' g (uniformPolyradius g r)) _ ⟨f, hf⟩) =
            algebraMap (polyradiusTateAlgebra C' g (uniformPolyradius g r)) _ ⟨act σ f, hf'⟩) := by
    intro r hr _
    refine ⟨_, rfl, norm_gaussField_ringEquivOfRingEquiv r act (hact r hr) σ (fun f hf => (hactr r hr σ f hf).2), fun f hf hf' => ?_⟩
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    rfl
  rcases hcases with hm | hm
  · refine ⟨c, 0, hc1, by simp, hct, fun r hr hd hp _ n0 hdec b A hst => ?_⟩
    obtain ⟨τK, -, hτiso, hτc⟩ := hτ r hr
    refine ⟨τK, hτiso, hτc, fun k => ?_⟩
    haveI : IsEmpty (Fin B.m) := by rw [hm]; infer_instance
    rw [Matrix.charpoly_isEmpty, Matrix.charpoly_isEmpty]
    simp only [Polynomial.coeff_one]
    split_ifs <;> simp <;> exact (bundleOperatorData B hr hd hp x la' hla n0 hdec).ε0_nn
  · set δ : C' := (B.v σ)⁻¹ * actC σ x - x with hδ
    have hδL : ‖δ‖ ≤ ‖la'‖ := hT p C' g G actC act d hbase0 hStar0 B hSB hm x la' hla hgr σ
    set t : C' := δ / la' with ht
    have ht1 : ‖t‖ ≤ 1 := by rw [ht, norm_div, div_le_one hL0]; exact hδL
    have hdD := hD p C' g G actC act d hbase0 hStar0 B hSB hm σ
    have i1 : (actC σ la')⁻¹ * B.v σ = c * la'⁻¹ := by rw [hc]; field_simp
    have i2 : (actC σ la')⁻¹ * actC σ x = c * la'⁻¹ * x + c * t := by
      rw [hc, ht, hδ]; field_simp; ring
    refine ⟨c, t, hc1, ht1, hct, fun r hr hd hp _ n0 hdec b A hst => ?_⟩
    obtain ⟨τK, hτdef, hτiso, hτc⟩ := hτ r hr
    refine ⟨τK, hτiso, hτc, ?_⟩
    set X := bundleOperatorData B hr hd hp x la' hla n0 hdec with hX
    have hXe : X.e = bundleIdempotentTate B hr := rfl
    set τR := actionTateAut r act (hact r hr) σ with hτR
    have hτcR : ∀ f, τK (algebraMap _ _ f) = algebraMap _ _ (τR f) := fun f => by
      rw [hτdef, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    set R := bundleActionTate B hr σ with hR
    set Rinv := bundleActionTate B hr σ⁻¹ with hRinv
    have hfix : ∀ w, X.e.mulVec w = w → tateVectorToSeries w ∈ idempotentBundleSections (B.e r) r := fun w hw =>
      tateVectorToSeries_sec B hr (hXe ▸ hw)
    have hRmem' : ∀ τ : G, ∀ w, X.e.mulVec (bundleActionTate B hr τ w) = bundleActionTate B hr τ w := by
      intro τ w
      rw [hXe]; apply tateVectorToSeries_injective B
      rw [tateVectorToSeries_mulVec B hr, tateVectorToSeries_Rσ]
      exact (B.ρ_mem r hr τ _ (idempotent_mulVec_mem_sections hr (tateVectorToSeries_mem w))).2
    have hcvR : ∀ τ : G, ∀ w, X.e.mulVec w = w → tateVectorToSeries (bundleActionTate B hr τ w) = B.ρ τ (tateVectorToSeries w) := by
      intro τ w hw; rw [tateVectorToSeries_Rσ, (hfix w hw).2]
    have hRR' : ∀ τ τ' : G, τ * τ' = 1 → ∀ w, X.e.mulVec w = w →
        bundleActionTate B hr τ (bundleActionTate B hr τ' w) = w := by
      intro τ τ' hττ w hw
      apply tateVectorToSeries_injective B
      have hs := hfix w hw
      rw [hcvR τ _ (hRmem' τ' w), hcvR τ' w hw, ← B.ρ_mul r hr τ τ' _ hs, hττ, B.ρ_one r hr _ hs]
    have hcvsmul : ∀ (f : polyradiusTateAlgebra C' g (uniformPolyradius g r)) (w : Fin B.n → polyradiusTateAlgebra C' g (uniformPolyradius g r)),
        tateVectorToSeries (f • w) = (f : MvPowerSeries (Fin g) C') • tateVectorToSeries w := by
      intro f w; funext i; simp [tateVectorToSeries]
    have hRsemi : ∀ f w, X.e.mulVec w = w → R (f • w) = τR f • R w := by
      intro f w hw
      have hfw : X.e.mulVec (f • w) = f • w := by rw [Matrix.mulVec_smul, hw]
      apply tateVectorToSeries_injective B
      rw [hcvR σ _ hfw, hcvsmul, hcvsmul, hcvR σ w hw, B.ρ_semi r hr σ _ f.2 _ (hfix w hw)]
      rfl
    have hρU : ∀ u ∈ idempotentBundleSections (B.e r) r, B.ρ σ (normalizedShiftedConnection B x la' u) =
        (MvPowerSeries.C c : MvPowerSeries (Fin g) C') • (normalizedShiftedConnection B x la' (B.ρ σ u) -
          (MvPowerSeries.C t : MvPowerSeries (Fin g) C') • B.ρ σ u) := by
      intro u hu
      have hnu := B.connectionMem r hr u hu
      have hxu := idempotentBundleSections_C_smul_mem x hu
      unfold normalizedShiftedConnection shiftedConnection
      rw [B.ρ_semi r hr σ _ (C_mem_tateAlgebraEqualRadius₂ _) _ (idempotentBundleSections_sub_mem hnu hxu), map_sub,
        B.ρ_semi r hr σ _ (C_mem_tateAlgebraEqualRadius₂ _) _ hu, B.rho_nabla r hr σ u hu]
      change (act σ (MvPowerSeries.C la'⁻¹)) • _ = _
      rw [ringAction_C_eq_C_actC actC act hsemi, map_inv₀]
      have hC : ∀ a : C', act σ (MvPowerSeries.C a) = MvPowerSeries.C (actC σ a) :=
        fun a => ringAction_C_eq_C_actC actC act hsemi σ a
      change _ • (_ - (act σ (MvPowerSeries.C x)) • _) = _
      rw [hC]
      have e1' : (MvPowerSeries.C (actC σ la')⁻¹ : MvPowerSeries (Fin g) C') * MvPowerSeries.C (B.v σ) =
          MvPowerSeries.C c * MvPowerSeries.C la'⁻¹ := by rw [← map_mul, ← map_mul, i1]
      have e2' : (MvPowerSeries.C (actC σ la')⁻¹ : MvPowerSeries (Fin g) C') * MvPowerSeries.C (actC σ x) =
          MvPowerSeries.C c * MvPowerSeries.C la'⁻¹ * MvPowerSeries.C x + MvPowerSeries.C c * MvPowerSeries.C t := by
        rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, i2]
      funext i
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination (B.na (B.ρ σ u) i) * e1' - (B.ρ σ u i) * e2'
    have hRU : ∀ w, X.e.mulVec w = w →
        R (X.U w) = tateConst (uniformPolyradius g r) c • (X.U (R w) - tateConst (uniformPolyradius g r) t • R w) := by
      intro w hw
      have hs := hfix w hw
      have hUw : X.e.mulVec (X.U w) = X.U w := X.U_mem w hw
      apply tateVectorToSeries_injective B
      rw [hcvR σ _ hUw]
      have e1 : tateVectorToSeries (X.U w) = normalizedShiftedConnection B x la' (tateVectorToSeries w) := by
        change tateVectorToSeries (scaledConnectionTate B hr x la' w) = _
        rw [tateVectorToSeries_scaledConnectionTate, hs.2]
      have e2 : tateVectorToSeries (X.U (R w)) = normalizedShiftedConnection B x la' (B.ρ σ (tateVectorToSeries w)) := by
        change tateVectorToSeries (scaledConnectionTate B hr x la' (R w)) = _
        rw [tateVectorToSeries_scaledConnectionTate, ← hcvR σ w hw, ← tateVectorToSeries_mulVec B hr, ← hXe, hRmem' σ w]
      have e3 : ∀ (f : polyradiusTateAlgebra C' g (uniformPolyradius g r)) (v v' : Fin B.n → polyradiusTateAlgebra C' g (uniformPolyradius g r)),
          tateVectorToSeries (f • (v - v')) = (f : MvPowerSeries (Fin g) C') • (tateVectorToSeries v - tateVectorToSeries v') := by
        intro f v v'; funext i; simp [tateVectorToSeries, mul_sub]
      rw [e1, e3, hcvsmul, e2, hcvR σ w hw, hρU _ hs]
      rfl
    have hτD : ∀ f, τR (X.D f) = tateConst (uniformPolyradius g r) c * X.D (τR f) := by
      intro f
      apply Subtype.ext
      change act σ (MvPowerSeries.C la'⁻¹ * d f) = MvPowerSeries.C c * (MvPowerSeries.C la'⁻¹ * d (act σ f))
      rw [hsemi, hdD r hr f f.2, map_inv₀]
      have e1' : (MvPowerSeries.C (actC σ la')⁻¹ : MvPowerSeries (Fin g) C') * MvPowerSeries.C (B.v σ) =
          MvPowerSeries.C c * MvPowerSeries.C la'⁻¹ := by rw [← map_mul, ← map_mul, i1]
      linear_combination (d (act σ f)) * e1'
    exact gaussPointEquivariance_thm C' g (uniformPolyradius g r) B.n B.m X τR τK hτcR hτiso R Rinv c t hc1 ht1
      (fun w _ => hRmem' σ w) (fun w _ => hRmem' σ⁻¹ w) (hRR' σ σ⁻¹ (mul_inv_cancel σ))
      (hRR' σ⁻¹ σ (inv_mul_cancel σ)) hRsemi hRU hτD b A hst

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
