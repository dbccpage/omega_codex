import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.ResidueAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.OrthonormalBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.Density
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Existence.GaussFieldDerivations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {S : gaussFieldSetting p CC}

theorem FF0_le (T : Subfield CC) (hT : IsClosed (T : Set CC)) (h1 : ∀ c ∈ S.C', c ∈ T)
    (h2 : ∀ j, S.y j ∈ T) : S.FF0 ≤ T := by
  change (S.FF0 : Set CC) ⊆ T
  rw [S.FF0_eq]
  refine closure_minimal (Subfield.closure_le.2 ?_) hT
  rintro _ (h | ⟨j, rfl⟩)
  exacts [h1 _ h, h2 j]

theorem exists_isometric_extension_fixing_variables (τ : S.C' ≃+* S.C') (hτ : ∀ c : S.C', ‖(τ c : CC)‖ = ‖(c : CC)‖) :
    ∃ σ : CC ≃+* CC, (∀ c, ‖σ c‖ = ‖c‖) ∧ (∀ c : S.C', σ c = τ c) ∧ ∀ j, σ (S.y j) = S.y j := by
  have hgn : ∀ P : MvPolynomial (Fin S.g) S.C',
      ‖evalAtCoordinates S (MvPolynomial.map τ.toRingHom P)‖ = ‖evalAtCoordinates S P‖ := fun P => by
    refine (S.gauss _).trans (Eq.trans ?_ (S.gauss P).symm)
    rw [mvPolynomialGaussNorm, mvPolynomialGaussNorm, MvPolynomial.support_map_of_injective _ τ.injective]
    congr 2
    funext m
    rw [MvPolynomial.coeff_map]
    exact NNReal.eq (hτ _)
  have hinj : Function.Injective ((evalAtCoordinates S).comp (MvPolynomial.map τ.toRingHom)) :=
    (evalAtCoordinates_inj S).comp (MvPolynomial.map_injective _ τ.injective)
  let ψ : FractionRing (MvPolynomial (Fin S.g) S.C') →+* CC := IsFractionRing.lift hinj
  have hψ : ∀ P, ψ (algebraMap _ _ P) = evalAtCoordinates S (MvPolynomial.map τ.toRingHom P) :=
    fun P => IsFractionRing.lift_algebraMap _ _
  have hψn : ∀ z, ‖ψ z‖ = ‖ratFuncEmbedding S z‖ := fun z => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin S.g) S.C') z
    rw [map_div₀, map_div₀, hψ, hψ, ratFuncEmbedding_alg, ratFuncEmbedding_alg, norm_div, norm_div, hgn, hgn]
  let e : FractionRing (MvPolynomial (Fin S.g) S.C') ≃+* gaussRationalFunctionField S :=
    RingEquiv.ofBijective ((ratFuncEmbedding S).codRestrict (gaussRationalFunctionField S) (ratFuncEmbedding_mem S))
      ⟨RingHom.injective _, fun w => by
        obtain ⟨z, hz⟩ := gaussRationalFunctionField_subset_range_eval S w w.2
        exact ⟨z, Subtype.ext hz⟩⟩
  let g : gaussRationalFunctionField S →+* CC := ψ.comp e.symm.toRingHom
  have hge : ∀ z, g (e z) = ψ z := fun z => congrArg ψ (e.symm_apply_apply z)
  have hgn' : ∀ w : gaussRationalFunctionField S, ‖g w‖ = ‖w‖ := fun w => by
    obtain ⟨z, rfl⟩ := e.surjective w
    rw [hge, hψn]; rfl
  let i : gaussRationalFunctionField S →+* S.FF0 := Subfield.inclusion (gaussRationalFunctionField_subset_FF0 S)
  have ue : IsUniformInducing i :=
    (AddMonoidHomClass.isometry_of_norm i (fun _ => rfl)).isUniformInducing
  have dr : DenseRange i := by
    rw [Metric.denseRange_iff]
    intro x r hr
    have hx : (x : CC) ∈ closure (gaussRationalFunctionField S : Set CC) := by
      have := x.2
      rwa [← SetLike.mem_coe, S.FF0_eq] at this
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx r hr
    exact ⟨⟨y, hy⟩, hxy⟩
  have u0 : UniformContinuous g := (AddMonoidHomClass.isometry_of_norm g hgn').uniformContinuous
  let φ : S.FF0 →+* CC := IsDenseInducing.extendRingHom ue dr u0
  have e0 : ∀ a, φ (i a) = g a := fun a => (ue.isDenseInducing dr).extend_eq u0.continuous a
  have c0 : Continuous φ := (uniformContinuous_uniformly_extend ue dr u0).continuous
  have hφn : ∀ c, ‖φ c‖ = ‖c‖ := fun c =>
    DenseRange.induction_on dr c (isClosed_eq (continuous_norm.comp c0) continuous_norm)
      fun a => by rw [e0, hgn']; rfl
  have hφP : ∀ P, φ (i (e (algebraMap _ _ P))) = evalAtCoordinates S (MvPolynomial.map τ.toRingHom P) :=
    fun P => by rw [e0, hge, hψ]
  have hiP : ∀ P, ((i (e (algebraMap _ _ P)) : S.FF0) : CC) = evalAtCoordinates S P := ratFuncEmbedding_alg S
  have : CompleteSpace S.FF0 := (gaussFieldSetting_isClosed_baseField S).completeSpace_coe
  have hrg : S.FF0 ≤ φ.fieldRange := by
    refine FF0_le _ (AddMonoidHomClass.isometry_of_norm φ hφn).isClosedEmbedding.isClosed_range
      (fun c hc => ⟨_, (hφP (MvPolynomial.C (τ.symm ⟨c, hc⟩))).trans ?_⟩)
      (fun j => ⟨_, (hφP (MvPolynomial.X j)).trans ?_⟩) <;> simp [evalAtCoordinates]
  obtain ⟨σ, h1, h2⟩ := AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.isometric_embedding_extension p CC S.FF0 S.FF0 S.FF0 φ S.norm_p le_rfl
    (gaussFieldSetting_isClosed_baseField S) (AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.closure_algebraic_over_FF0_eq_univ S) (AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.closure_algebraic_over_FF0_eq_univ S)
    (fun z hz => isAlgebraicOverSubfield_of_mem hz) (fun a _ => hφn a)
    (fun b hb => by obtain ⟨a, ha⟩ := hrg hb; exact ⟨a, a.2, ha⟩)
  have h3 : ∀ P, σ (evalAtCoordinates S P) = evalAtCoordinates S (MvPolynomial.map τ.toRingHom P) := fun P => by
    rw [← hiP, h2, hφP]
  refine ⟨σ, h1, fun c => ?_, fun j => ?_⟩
  · simpa [evalAtCoordinates] using h3 (MvPolynomial.C c)
  · simpa [evalAtCoordinates] using h3 (MvPolynomial.X j)

theorem norm_map_sub_lt_one_of_mem_FF0 (σ : CC ≃+* CC) (hn : ∀ c, ‖σ c‖ = ‖c‖) (hy : ∀ j, σ (S.y j) = S.y j)
    (hC : ∀ c ∈ S.C', ‖c‖ ≤ 1 → ‖σ c - c‖ < 1) (a : CC) (ha : a ∈ S.FF0) (h1 : ‖a‖ ≤ 1) :
    ‖σ a - a‖ < 1 := by
  have L1 : ∀ (P : MvPolynomial (Fin S.g) S.C') (c : CC), c ∈ S.C' → 0 < ‖c‖ →
      ‖evalAtCoordinates S P‖ ≤ ‖c‖ → ‖σ (evalAtCoordinates S P / c) - evalAtCoordinates S P / c‖ < 1 := by
    intro P c hc hp hle
    have e : evalAtCoordinates S P / c = ∑ m ∈ P.support, ((P.coeff m : S.C') : CC) / c * ∏ i, S.y i ^ m i := by
      change MvPolynomial.eval₂ _ _ P / c = _
      rw [MvPolynomial.eval₂_eq', Finset.sum_div]
      exact Finset.sum_congr rfl fun m _ => by rw [Subfield.coe_subtype]; ring
    rw [e, map_sum, ← Finset.sum_sub_distrib]
    refine ultrametric_norm_sum_lt₃ _ _ one_pos fun m hm => ?_
    rw [map_mul, map_prod]
    simp only [map_pow, hy]
    rw [← sub_mul, norm_mul, norm_prod]
    simp only [norm_pow, norm_gaussVariable, one_pow, Finset.prod_const_one, mul_one]
    refine hC _ (S.C'.div_mem (P.coeff m).2 hc) ?_
    rw [norm_div, div_le_one hp]
    exact (norm_coeff_le_mvPolynomialGaussNorm_of_mem_support P m hm).trans ((S.gauss P).symm.trans_le hle)
  have hx : a ∈ closure (gaussRationalFunctionField S : Set CC) := by rwa [← SetLike.mem_coe, S.FF0_eq] at ha
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 hx 1 one_pos
  rw [dist_eq_norm] at hd
  have hw1 : ‖w‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max a (-(a - w))
    rw [show a + -(a - w) = w by ring, norm_neg] at this
    exact this.trans (max_le h1 hd.le)
  have h2 : ‖σ w - w‖ < 1 := by
    obtain ⟨z, rfl⟩ := gaussRationalFunctionField_subset_range_eval S w hw
    obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin S.g) S.C') z
    rw [map_div₀, ratFuncEmbedding_alg, ratFuncEmbedding_alg] at hw1 ⊢
    have hq0 : evalAtCoordinates S Q ≠ 0 := fun h =>
      nonZeroDivisors.ne_zero hQ (evalAtCoordinates_inj S (h.trans (map_zero _).symm))
    obtain ⟨m, hm⟩ := exists_mvPolynomialGaussNorm_eq_norm_coeff Q
    set c : CC := ((Q.coeff m : S.C') : CC)
    have hqc : ‖evalAtCoordinates S Q‖ = ‖c‖ := (S.gauss Q).trans hm
    have hp : 0 < ‖c‖ := hqc ▸ norm_pos_iff.2 hq0
    have hc0 : c ≠ 0 := norm_pos_iff.1 hp
    rw [norm_div, div_le_one (norm_pos_iff.2 hq0), hqc] at hw1
    have a1 := L1 P c (Q.coeff m).2 hp hw1
    have a2 := L1 Q c (Q.coeff m).2 hp hqc.le
    set f := evalAtCoordinates S P / c with hf
    set q := evalAtCoordinates S Q / c with hq
    have hq1 : ‖q‖ = 1 := by rw [hq, norm_div, hqc, div_self hp.ne']
    have hf1 : ‖f‖ ≤ 1 := by rw [hf, norm_div, div_le_one hp]; exact hw1
    have hq2 : q ≠ 0 := norm_pos_iff.1 (by rw [hq1]; exact one_pos)
    have hq3 : σ q ≠ 0 := by simpa using hq2
    have e1 : evalAtCoordinates S P / evalAtCoordinates S Q = f / q := by rw [hf, hq]; field_simp
    have e2 : σ (f / q) - f / q = ((σ f - f) * q - f * (σ q - q)) / (σ q * q) := by
      rw [map_div₀]; field_simp; ring
    rw [e1, e2, norm_div, norm_mul (σ q), hn, hq1, mul_one, div_one]
    refine ultrametric_norm_sub_lt₃ (by rwa [norm_mul, hq1, mul_one]) ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hf1).trans_lt a2
  have e : σ a - a = σ (a - w) + (σ w - w) - (a - w) := by rw [map_sub]; ring
  rw [e]
  exact ultrametric_norm_sub_lt₃ (ultrametric_norm_add_lt₄ (by rwa [hn]) h2) hd

theorem exists_inert_lift_fixing_variables (A : GaussFieldArithmeticForm S) (u : padicInertiaSubgroup p) : ∃ σ : CC ≃+* CC, (∀ c, ‖σ c‖ = ‖c‖) ∧
    (∀ z : ℂ_[p], σ (A.io z) = A.io (u • z)) ∧ (∀ j, σ (S.y j) = S.y j) ∧ Inert σ := by
  let e : ℂ_[p] ≃+* S.C' := RingEquiv.ofBijective
    (A.io.codRestrict S.C' fun z => (A.memIffMemRangeEmbedding _).2 ⟨z, rfl⟩) ⟨RingHom.injective _, fun c => by
      obtain ⟨z, hz⟩ := (A.memIffMemRangeEmbedding _).1 c.2
      exact ⟨z, Subtype.ext hz⟩⟩
  let τ : S.C' ≃+* S.C' :=
    (e.symm.trans (MulSemiringAction.toRingEquiv (padicAbsGaloisGroup p) ℂ_[p] (u : padicAbsGaloisGroup p))).trans e
  have hτ : ∀ z, ((τ (e z) : S.C') : CC) = A.io (u • z) := fun z => by
    simp only [τ, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]; rfl
  obtain ⟨σ, h1, h2, h3⟩ := exists_isometric_extension_fixing_variables τ (fun c => by
    obtain ⟨z, rfl⟩ := e.surjective c
    rw [hτ, A.io_norm]
    exact (sub_isom _ u z).trans (A.io_norm z).symm)
  have h4 : ∀ z, σ (A.io z) = A.io (u • z) := fun z => (h2 (e z)).trans (hτ z)
  have hc : ∀ s : CC ≃+* CC, (∀ c, ‖s c‖ = ‖c‖) → (∀ c ∈ S.C', s c ∈ S.C') →
      (∀ j, s (S.y j) = S.y j) → ∀ a ∈ S.FF0, s a ∈ S.FF0 := fun s hs hC hy =>
    FF0_le (S.FF0.comap s.toRingHom) ((gaussFieldSetting_isClosed_baseField S).preimage
      (AddMonoidHomClass.isometry_of_norm s hs).continuous)
      (fun c hc => C'_le_FF0 S (hC c hc))
      (fun j => by
        change s (S.y j) ∈ S.FF0
        rw [hy]; exact gaussRationalFunctionField_subset_FF0 S (Subfield.subset_closure (Or.inr ⟨j, rfl⟩)))
  obtain ⟨t, t1, t2, t3⟩ := exists_isometric_aut_fixing_residue_eq S.FF0 S.norm_p (gaussFieldSetting_isClosed_baseField S) (AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.closure_algebraic_over_FF0_eq_univ S) σ h1
    (hc σ h1 (fun c hc => by rw [h2 ⟨c, hc⟩]; exact Subtype.coe_prop _) h3)
    (hc σ.symm (fun c => by rw [← h1, RingEquiv.apply_symm_apply])
      (fun c hc => by
        have := h2 (τ.symm ⟨c, hc⟩)
        rw [RingEquiv.apply_symm_apply] at this
        rw [(σ.symm_apply_eq.2 this.symm : σ.symm c = _)]; exact Subtype.coe_prop _)
      (fun j => σ.symm_apply_eq.2 (h3 j).symm))
    (norm_map_sub_lt_one_of_mem_FF0 σ h1 h3 (fun c hc hc1 => by
      obtain ⟨z, rfl⟩ := (A.memIffMemRangeEmbedding _).1 hc
      obtain ⟨b, hb, hzb⟩ := AbsoluteGrothendieck.GaussPointSenTheory.G.exists_completedMaxUnramified_norm_sub_lt_one z (by rwa [A.io_norm] at hc1)
      have e1 : σ (A.io z) - A.io z = σ (A.io (z - b)) - A.io (z - b) := by
        rw [map_sub, map_sub, h4 b, completedMaxUnramified_fix u b hb]; ring
      rw [e1]
      exact ultrametric_norm_sub_lt₃ (by rwa [h1, A.io_norm]) (by rwa [A.io_norm])))
  have t4 : ∀ a ∈ S.FF0, t.symm a = a := fun a ha => t.symm_apply_eq.2 (t2 a ha).symm
  have t5 : ∀ c, ‖t.symm c‖ = ‖c‖ := fun c => by rw [← t1, RingEquiv.apply_symm_apply]
  refine ⟨σ.trans t.symm, fun c => (t5 _).trans (h1 c), fun z => ?_, fun j => ?_, fun w hw => ?_⟩
  · change t.symm (σ _) = _
    rw [h4]; exact t4 _ (C'_le_FF0 S ((A.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩))
  · change t.symm (σ _) = _
    rw [h3]; exact t4 _ (gaussRationalFunctionField_subset_FF0 S (Subfield.subset_closure (Or.inr ⟨j, rfl⟩)))
  · change ‖t.symm (σ w) - w‖ < 1
    rw [← t1, map_sub, RingEquiv.apply_symm_apply]; exact t3 w hw

end AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

end
