import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.RationalLocalFactor

open Complex MeasureTheory
open GaussianFoundations QuaternionForms QuaternionForms.Factors

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial)
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)
open OnePrime

theorem OnePrime.weight_pos {ξ : ℝ} (h : 0 < ξ) (u : Lie.S3) : 0 < weight ξ u := by
  have r := (abs_lt.1 (radius_lt h)).2
  have r0 := Real.exp_pos (-ξ / 2)
  have n : ‖(u : Quaternion ℝ)‖ = 1 := by simp
  have e := Quaternion.normSq_eq_norm_mul_self (u : Quaternion ℝ)
  rw [n, Quaternion.normSq_def'] at e
  have : (u : Quaternion ℝ).re ≤ 1 := by nlinarith [sq_nonneg (u : Quaternion ℝ).imI, sq_nonneg (u : Quaternion ℝ).imJ, sq_nonneg (u : Quaternion ℝ).imK]
  rw [weight_eq]
  exact inv_pos.2 (by nlinarith [sq_pos_of_pos (sub_pos.2 r)])

theorem OnePrime.factor_one (p : ℕ) [Fact p.Prime] : FactorOf (WeilGroup.Basic p) 1 fun s => eulerFactorPolynomial 0 ((p : ℂ) ^ (-s)) / eulerFactorPolynomial {1} ((p : ℂ) ^ (-s)) := by
  obtain ⟨θ, hθ⟩ := Local.deg_surjective (p := p) 1
  convert FactorOf.basic (WeilGroup.Basic.mk (π := Representation.trivial ℂ (WeilGroup p) ℂ) 0 ⟨by simp, fun x => by simpa using continuous_const⟩ hθ) with g s
  · simp [spinChar_zero, Representation.trivial]
  · have e : (Representation.trivial ℂ (WeilGroup p) ℂ).toInvariants (WeilGroup.inertia p) θ = 1 := rfl
    have t : Representation.invariants ((Representation.trivial ℂ (WeilGroup p) ℂ).comp (WeilGroup.inertia p).subtype) = ⊤ :=
      eq_top_iff.2 fun _ _ _ => rfl
    rw [e, ← one_smul ℂ (1 : _ →ₗ[ℂ] _), smul_smul, ← sub_smul, LinearMap.det_smul, map_one, t]
    simp [eulerFactorPolynomial]

theorem s_one : St_one := by
  intro p hp
  let I : Subgroup (WeilGroup p × Lie.S3) := (WeilGroup.inertia p).prod ⊤
  have hI : ∀ g, g ∈ I ↔ WeilGroup.deg g.1 = 0 := fun g => by simp [I, Subgroup.mem_prod, Local.Fields.mem_inertia]
  have : CompactSpace I := isCompact_iff_compactSpace.1 (by
    convert (Weil.Numbers.isCompact_deg (p := p) 0).prod (isCompact_univ (X := Lie.S3)) using 1
    ext g; simpa using hI g)
  let : MeasurableSpace I := borel I
  have : BorelSpace I := ⟨rfl⟩
  let μ : Measure I := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  choose Φ hΦ using fun k : ℕ+ => Local.deg_surjective (p := p) (k : ℕ)
  have ξ : ∀ k : ℕ+, 0 < (k : ℕ) * Real.log p := fun k =>
    mul_pos (by exact_mod_cast k.pos) (Real.log_pos (by exact_mod_cast hp.out.one_lt))
  let t (k : ℕ+) (τ : I) : WeilGroup p × Lie.S3 := (Φ k, 1) * τ.1
  have ct : ∀ k, Continuous (t k) := fun k => continuous_const.mul continuous_subtype_val
  let w (k : ℕ+) (τ : I) : ℝ := weight ((k : ℕ) * Real.log p) (t k τ).2
  have cw : ∀ k, Continuous (w k) := fun k => (continuous_weight (ξ k)).comp (ct k).snd
  have int : ∀ k (φ : C(WeilGroup p × Lie.S3, ℂ)), Integrable (fun τ => φ (t k τ) * w k τ) μ := fun k φ =>
    Factors.integrable μ ((φ.continuous.comp (ct k)).mul (continuous_ofReal.comp (cw k)))
  have ran : ∀ (k : ℕ+) g, WeilGroup.deg g.1 = (k : ℕ) ↔ ∃ τ, t k τ = g := fun k g => by
    refine ⟨fun h => ⟨⟨(Φ k, 1)⁻¹ * g, (hI _).2 ?_⟩, mul_inv_cancel_left _ _⟩, ?_⟩
    · show -WeilGroup.deg (Φ k) + WeilGroup.deg g.1 = 0
      rw [h, hΦ, neg_add_cancel]
    · rintro ⟨τ, rfl⟩
      show WeilGroup.deg (Φ k) + WeilGroup.deg τ.1.1 = _
      rw [hΦ, (hI _).1 τ.2, add_zero]
  have main : ∀ χ M (A B : Multiset ℂ), FactorOf (WeilGroup.Basic p) χ M → (∀ z ∈ A + B, ‖z‖ ≤ 1) →
      (∀ s, M s = eulerFactorPolynomial B ((p : ℂ) ^ (-s)) / eulerFactorPolynomial A ((p : ℂ) ^ (-s))) → ∀ k : ℕ+, ∫ τ, χ (t k τ) * w k τ ∂μ = ps k A - ps k B := by
    intro χ M A B h hA hM k
    obtain ⟨b, d, h1, h2, h3⟩ := terms_prime μ (j := I.subtype) continuous_subtype_val (by simpa using hI) h
    exact (h3 k (Φ k, 1) k.pos (hΦ k)).trans (terms_eq hp.out h1 hA (fun s hs => (h2 s hs).symm.trans (hM s)) k)
  refine ⟨⟨fun k => {g | WeilGroup.deg g.1 = (k : ℕ)}, fun k => ⟨⟨fun φ => ∫ τ, φ (t k τ) * w k τ ∂μ, fun φ ψ => ?_⟩, fun c φ => ?_⟩,
    fun j m u hu => ?_, fun k φ h => ?_, fun k φ h u hu => ?_⟩, fun _ => rfl, fun k => ?_, fun χ M h => ?_⟩
  · simp only [ContinuousMap.add_apply, add_mul, integral_add (int k φ) (int k ψ)]
  · simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, RingHom.id_apply]
  · show WeilGroup.deg (u.1 ^ (m : ℕ)) = _
    rw [Local.Fields.deg_pow, hu, PNat.mul_coe]; push_cast; ring
  · show ∫ τ, φ (t k τ) * w k τ ∂μ = 0
    simp [fun τ => h _ ((ran k _).2 ⟨τ, rfl⟩)]
  · obtain ⟨τ, rfl⟩ := (ran k u).1 hu
    have c : Continuous fun τ => normSq (φ (t k τ)) * w k τ := (continuous_normSq.comp (φ.continuous.comp (ct k))).mul (cw k)
    have e : ∫ τ, normSq (φ (t k τ)) * w k τ ∂μ = 0 := by
      rw [← ofReal_eq_zero, ← integral_complex_ofReal, ← h]
      simp [← mul_conj]
    rw [integral_eq_zero_iff_of_nonneg (fun τ => mul_nonneg (normSq_nonneg _) (weight_pos (ξ k) _).le) (Factors.integrable μ c),
      c.ae_eq_iff_eq μ continuous_zero] at e
    exact normSq_eq_zero.1 ((mul_eq_zero.1 (congrFun e τ)).resolve_right (weight_pos (ξ k) _).ne')
  · exact (main 1 _ {1} 0 (factor_one p) (by simp) (fun _ => rfl) k).trans (by simp [ps])
  · obtain ⟨A, B, h1, h2⟩ := rational h
    exact ⟨A, B, h1, fun s _ => h2 s, main χ M A B h (fun z hz => (h1 z hz).2) h2⟩

end GeneralLinearForms.Local
