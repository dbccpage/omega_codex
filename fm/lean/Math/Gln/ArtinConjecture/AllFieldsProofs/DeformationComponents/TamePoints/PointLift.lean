import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.AuxiliaryFields.TameExtension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

theorem isUnit_det_of_residually_one {E : PField p} {X : Dom E} {n : ℕ} (A : Mat n X.R) (h : IsResiduallyTrivial A) :
    IsUnit A.det := by
  have : IsLocalRing X.R := X.cnl.isLocalRing
  have hm : (IsLocalRing.residue X.R).mapMatrix A = 1 := by
    ext i k
    have h0 : IsLocalRing.residue X.R ((A - 1) i k) = 0 := (IsLocalRing.residue_eq_zero_iff _).2 (h i k)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h0
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, h0, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  by_contra hnu
  have h0 : IsLocalRing.residue X.R A.det = 0 := (IsLocalRing.residue_eq_zero_iff _).2 hnu
  rw [RingHom.map_det, hm, Matrix.det_one] at h0
  exact one_ne_zero h0

theorem val_pt_eq_map (𝒦 : PField p) {n : ℕ} {E : PField p} {X : Dom E}
    (ρ : 𝒦.fixingSubgroup → Mat n X.R) (hρ : IsLift ρ) (x : X.Pt) (s : 𝒦.fixingSubgroup) :
    (toL (pt ρ x) s.1).val = (ρ s).map x.f := by
  have hu : IsUnit (Matrix.det (pt ρ x ⟨s.1, s.2⟩)) := by
    show IsUnit (Matrix.det ((ρ s).map x.f))
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (isUnit_det_of_residually_one _ (hρ.res s)).map x.f
  unfold toL
  rw [dif_pos s.2, dif_pos hu]
  rfl

theorem continuous_map_lift_at_point (𝒦 : PField p) {n : ℕ} {E : PField p} {X : Dom E}
    (ρ : 𝒦.fixingSubgroup → Mat n X.R) (hρ : IsLift ρ) (x : X.Pt) :
    Continuous (fun s => (ρ s).map x.f) := by
  have : IsLocalRing X.R := X.cnl.isLocalRing
  have : IsNoetherianRing X.R := X.cnl.isNoetherianRing
  obtain ⟨N, -, -, hN⟩ := hρ.cont
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at hN
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (IsLocalRing.maximalIdeal X.R) :
    (IsLocalRing.maximalIdeal X.R).FG)
  set r : NNReal := G.sup (fun g => ‖x.f g‖₊) with hr
  have hr1 : r < 1 := by
    rw [hr, Finset.sup_lt_iff (by norm_num)]
    intro g hg
    have hgm : g ∈ IsLocalRing.maximalIdeal X.R := hG ▸ Submodule.subset_span hg
    have := x.lt g hgm
    rw [← coe_nnnorm] at this
    exact_mod_cast this
  have hm1 : ∀ c ∈ IsLocalRing.maximalIdeal X.R, ‖x.f c‖ ≤ (r : ℝ) := by
    intro c hc
    rw [← hG] at hc
    induction hc using Submodule.span_induction with
    | mem g hg =>
      rw [← coe_nnnorm]
      exact_mod_cast (Finset.le_sup (f := fun g => ‖x.f g‖₊) hg)
    | zero => simp
    | add b c _ _ hb hc =>
      rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb hc)
    | smul a b _ hb =>
      rw [smul_eq_mul, map_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (x.le a)).trans hb
  have key : ∀ m : ℕ, ∀ a ∈ (IsLocalRing.maximalIdeal X.R) ^ m, ‖x.f a‖ ≤ (r : ℝ) ^ m := by
    intro m
    induction m with
    | zero => intro a _; simpa using x.le a
    | succ m ih =>
      intro a ha
      rw [pow_succ] at ha
      refine Submodule.mul_induction_on ha ?_ ?_
      · intro b hb c hc
        rw [map_mul, norm_mul, pow_succ]
        exact mul_le_mul (ih b hb) (hm1 c hc) (norm_nonneg _) (pow_nonneg r.2 _)
      · intro b c hb hc
        rw [map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb hc)
  have entry : ∀ (m : ℕ) (M : Mat n X.R), M ∈ (IsLocalRing.maximalIdeal X.R) ^ m • N →
      ∀ i k, M i k ∈ (IsLocalRing.maximalIdeal X.R) ^ m := by
    intro m M hM i k
    refine Submodule.smul_induction_on (p := fun M : Mat n X.R => M i k ∈ (IsLocalRing.maximalIdeal X.R) ^ m)
      hM ?_ ?_
    · intro a ha M' _
      rw [Matrix.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ ha
    · intro M' M'' h' h''
      rw [Matrix.add_apply]
      exact add_mem h' h''
  refine continuous_matrix fun i k => ?_
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (show (r : ℝ) < 1 by exact_mod_cast hr1)
  filter_upwards [hN m t] with t' ht'
  rw [dist_eq_norm]
  have := key m _ (entry m _ ht' i k)
  rw [Matrix.sub_apply, map_sub] at this
  simp only [Matrix.map_apply]
  exact this.trans_lt hm

theorem pt_liftQ : ST.pt_liftQ (p := p) := by
  intro 𝒦 n E X ρ hρ x
  have hfun : (fun s : 𝒦.fixingSubgroup => (toL (pt ρ x) s.1).val) = fun s => (ρ s).map x.f :=
    funext fun s => val_pt_eq_map 𝒦 ρ hρ x s
  rw [hfun]
  refine ⟨fun g h => ?_, continuous_map_lift_at_point 𝒦 ρ hρ x, fun g i k => ?_⟩
  · rw [hρ.mul g h, Matrix.map_mul]
  · have e : ((ρ g).map x.f - 1) i k = x.f ((ρ g - 1) i k) := by
      rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.map_apply, map_sub, Matrix.one_apply,
        Matrix.one_apply]
      split_ifs <;> simp
    rw [e]
    exact x.lt _ (hρ.res g i k)

end ArtinAllFieldsProofs.CrystallinePath
