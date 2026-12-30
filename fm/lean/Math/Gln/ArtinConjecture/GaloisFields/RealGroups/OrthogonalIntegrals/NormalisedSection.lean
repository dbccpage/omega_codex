import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.PositivityInjectivity
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.RealGroups.OrthogonalIntegrals.TranslationInvariance
set_option autoImplicit false
set_option linter.all false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.VectorValuedIntegral
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}

abbrev O (N : ℕ) := Matrix.orthogonalGroup (Fin N) ℝ
abbrev C (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

instance : SecondCountableTopology (O N) :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance : IsTopologicalGroup (O N) where
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val (p := fun x : Matrix (Fin N) (Fin N) ℝ => x ∈ Matrix.orthogonalGroup (Fin N) ℝ)).star

theorem left_inv {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    (hR : μ.IsMulRightInvariant) : μ.IsHaarMeasure := by
  have key : ∀ ν : Measure G, IsProbabilityMeasure ν → ν.IsMulLeftInvariant → ν.IsHaarMeasure := by
    intro ν hp hl
    refine Measure.isHaarMeasure_of_isCompact_nonempty_interior ν Set.univ isCompact_univ (by simp) ?_ ?_ <;> simp
  have uniq : ∀ ν ν' : Measure G, IsProbabilityMeasure ν → IsProbabilityMeasure ν' → ν.IsMulLeftInvariant →
      ν'.IsMulLeftInvariant → ν = ν' := by
    intro ν ν' hp hp' hl hl'
    haveI := key ν hp hl
    haveI := key ν' hp' hl'
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure ν ν'
  haveI := hR
  haveI hp : IsProbabilityMeasure μ.inv := Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
  haveI := key μ.inv hp inferInstance
  have hR' : μ.inv.IsMulRightInvariant := by
    refine ⟨fun g => ?_⟩
    refine uniq _ _ (Measure.isProbabilityMeasure_map (measurable_mul_const g).aemeasurable) hp ⟨fun h => ?_⟩ inferInstance
    rw [Measure.map_map (measurable_const_mul h) (measurable_mul_const g)]
    have e : (fun x => h * x) ∘ (fun x => x * g) = (fun x => x * g) ∘ (fun x => h * x) := by
      funext x; simp [mul_assoc]
    rw [e, ← Measure.map_map (measurable_mul_const g) (measurable_const_mul h), map_mul_left_eq_self μ.inv h]
  haveI := hR'
  have hμ : μ.IsMulLeftInvariant := by
    have h : (μ.inv.inv).IsMulLeftInvariant := inferInstance
    rwa [Measure.inv_inv] at h
  exact key μ inferInstance hμ

theorem pt_mem (g : C N) (hg : IsUnit g.det) : (g⁻¹ * g.map conj) * (g⁻¹ * g.map conj).map conj = 1 := by
  have h1 : (g.map conj).map conj = g := by ext i j; simp
  have h2 : g.map conj * (g⁻¹).map conj = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv g hg]; simp
  rw [Matrix.map_mul, h1, Matrix.mul_assoc, ← Matrix.mul_assoc (g.map conj), h2, Matrix.one_mul,
    Matrix.nonsing_inv_mul g hg]

def sec (z : ℂ) (s : C N) : C N := conj z • (1 : C N) + z • s.map conj

theorem sec_eq {z : ℂ} {s : C N} (hs : s * s.map conj = 1) (h : IsUnit (sec z s).det) :
    (sec z s)⁻¹ * (sec z s).map conj = s := by
  have hs' : s.map conj * s = 1 := mul_eq_one_comm.1 hs
  have e : (sec z s).map conj = sec z s * s := by
    rw [sec, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, hs']
    ext i j
    by_cases hij : i = j <;> simp [Matrix.map_apply, hij, add_comm]
  rw [e, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h, Matrix.one_mul]

theorem sec_exists (s : C N) : ∃ z : ℂ, IsUnit (sec z s).det := by
  set A : C N := s.map conj with hA
  obtain ⟨t, ht⟩ := (show ∃ t : ℝ, A.charpoly.eval (-(⟨t, 1⟩ : ℂ) / conj (⟨t, 1⟩ : ℂ)) ≠ 0 from by
    by_contra! h
    have hz : ∀ t : ℝ, (⟨t, 1⟩ : ℂ) ≠ 0 := fun t h0 => by simpa using congrArg Complex.im h0
    refine A.charpoly_monic.ne_zero (Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono
      (fun x hx => ?_) (Set.infinite_range_of_injective (f := fun t : ℝ => -(⟨t, 1⟩ : ℂ) / conj (⟨t, 1⟩ : ℂ)) ?_)))
    · obtain ⟨t, rfl⟩ := hx; exact h t
    · intro a b e
      have := (div_eq_div_iff ((map_ne_zero _).2 (hz a)) ((map_ne_zero _).2 (hz b))).1 e
      have := congrArg Complex.im this
      simp at this
      linarith)
  have hz : (⟨t, 1⟩ : ℂ) ≠ 0 := fun h0 => by simpa using congrArg Complex.im h0
  generalize (⟨t, 1⟩ : ℂ) = z at ht hz
  refine ⟨conj z, ?_⟩
  rw [Matrix.eval_charpoly] at ht
  have e : sec (conj z) s = (-(conj z)) • (Matrix.scalar (Fin N) (-z / conj z) - A) := by
    have hc : conj z ≠ 0 := (map_ne_zero _).2 hz
    ext i j
    by_cases hij : i = j <;> simp [sec, hA, hij] <;> field_simp <;> ring
  rw [e, Matrix.det_smul, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ (by simp [hz])) ht

theorem surj (hN : 0 < N) {s : C N} (hs : s * s.map conj = 1) :
    ∃ g : GL (Fin N) ℂ, ‖g.val.det‖ = 1 ∧ (g⁻¹).val * g.val.map conj = s := by
  obtain ⟨z, hz⟩ := sec_exists s
  set g : C N := sec z s
  set r : ℝ := ‖g.det‖ ^ (-(N : ℝ)⁻¹) with hr
  have hd : 0 < ‖g.det‖ := norm_pos_iff.2 hz.ne_zero
  have hr0 : 0 < r := Real.rpow_pos_of_pos hd _
  have hu : IsUnit ((r : ℂ) • g).det := by
    rw [Matrix.det_smul, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hr0.ne')) hz.ne_zero
  refine ⟨Matrix.GeneralLinearGroup.mk'' _ hu, ?_, ?_⟩
  · show ‖((r : ℂ) • g).det‖ = 1
    rw [Matrix.det_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, Fintype.card_fin, hr,
      ← Real.rpow_natCast, ← Real.rpow_mul hd.le, neg_mul, inv_mul_cancel₀ (by exact_mod_cast hN.ne'),
      Real.rpow_neg_one, inv_mul_cancel₀ hd.ne']
  · rw [Matrix.coe_units_inv]
    show ((r : ℂ) • g)⁻¹ * ((r : ℂ) • g).map conj = s
    conv_rhs => rw [← sec_eq hs hz]
    have e : ((r : ℂ) • g)⁻¹ = (r : ℂ)⁻¹ • g⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hr0.ne'),
        Matrix.mul_nonsing_inv g hz, one_smul]
    rw [e, show ((r : ℂ) • g).map conj = (r : ℂ) • g.map conj by ext i j; simp, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, inv_mul_cancel₀ (by exact_mod_cast hr0.ne'), one_smul]

theorem cont_int (μ : Measure (O N)) [IsProbabilityMeasure μ] (v : C N → ℂ)
    (hv : ContinuousOn v {g | IsUnit g.det}) {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] (G : X → C N) (hG : Continuous G) (hu : ∀ x, IsUnit (G x).det) :
    Continuous fun x => ∫ o, v ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * G x) ∂μ := by
  have hc : Continuous fun p : X × O N => v ((p.2 : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * G p.1) := by
    refine hv.comp_continuous ?_ fun p => ?_
    · exact ((continuous_subtype_val.comp continuous_snd).matrix_map (Complex.continuous_ofReal)).matrix_mul
        (hG.comp continuous_fst)
    · show IsUnit (_ : C N).det
      rw [Matrix.det_mul]
      refine IsUnit.mul ?_ (hu p.1)
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero]
      have h := ArtinGaloisProofs.a5_l2a.orth_det p.2.2
      simp only [Complex.coe_algebraMap, ne_eq, Complex.ofReal_eq_zero]
      intro h0; rw [h0] at h; simp at h
  simpa using continuous_parametric_integral_of_continuous hc isCompact_univ (μ := μ)

theorem contOn (μ : Measure (O N)) [IsProbabilityMeasure μ] (v Φ : C N → ℂ)
    (hv : ContinuousOn v {g | IsUnit g.det}) (hΦ : ArtinGalois.EllipticWhittakerLocal.PhiOf μ v Φ) :
    ContinuousOn Φ {s : C N | s * s.map conj = 1} := by
  intro s₀ hs₀
  obtain ⟨z, hz⟩ := sec_exists s₀
  have hc : Continuous fun s : C N => sec z s :=
    continuous_const.add ((continuous_id.matrix_map Complex.continuous_conj).const_smul z)
  have ho : IsOpen {s : C N | IsUnit (sec z s).det} := by
    simp only [isUnit_iff_ne_zero]
    exact isOpen_ne_fun hc.matrix_det continuous_const
  haveI : LocallyCompactSpace {s : C N // IsUnit (sec z s).det} := ho.locallyCompactSpace
  haveI h2 : SecondCountableTopology (C N) := inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))
  haveI : SecondCountableTopology {s : C N // IsUnit (sec z s).det} := TopologicalSpace.Subtype.secondCountableTopology _
  haveI : FirstCountableTopology {s : C N // IsUnit (sec z s).det} :=
    @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _ this
  have hF : ContinuousOn (fun s : C N => ∫ o, v ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * sec z s) ∂μ)
      {s : C N | IsUnit (sec z s).det} := by
    rw [continuousOn_iff_continuous_restrict]
    exact cont_int μ v hv (fun s : {s : C N // IsUnit (sec z s).det} => sec z s.1) (hc.comp continuous_subtype_val)
      fun s => s.2
  refine ((hF.continuousAt (ho.mem_nhds hz)).continuousWithinAt).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz)] with s h1 h2
    conv_lhs => rw [← sec_eq h1 h2]
    exact hΦ _ h2
  · conv_lhs => rw [← sec_eq hs₀ hz]
    exact hΦ _ hz

theorem vec_int (μ : Measure (O N)) (l : Fin N → ℤ) (v : C N → ℂ) (hvec : ∀ g, ‖g.det‖ = 1 → v g = ArtinGalois.KA.vec l g)
    (g : C N) (hg : ‖g.det‖ = 1) :
    ∫ o, v ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * g) ∂μ =
      ∫ o, ArtinGalois.KA.vec l ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * g) ∂μ := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun o => hvec _ ?_)
  have h : |(o : Matrix (Fin N) (Fin N) ℝ).det| = 1 := ArtinGaloisProofs.a5_l2a.orth_det o.2
  rw [Matrix.det_mul, norm_mul, hg, mul_one, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  simpa using h

theorem main : ArtinGalois.EllipticWhittakerLocal.WhittakerNonvanishingOfParts := by
  unfold ArtinGalois.EllipticWhittakerLocal.WhittakerNonvanishingOfParts
  intro hKA _ hP hI hC N hN
  refine ⟨N * N + 1, fun l κ v Φ hκ hκ1 hgap _ _ hsm hvec μ hμ hR hΦ ψ hψc hψ1 hψR => ?_⟩
  have hmono : StrictMono l := fun i j h => by have := hgap i j h; omega
  obtain ⟨K, hK⟩ := hKA N l κ hN hκ1 hgap μ hμ hR
  have hdec : ∀ s : C N, s * s.map conj = 1 → ‖Φ s‖ ≤ K * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)) := by
    intro s hs
    obtain ⟨g, hg, he⟩ := surj hN hs
    have hu : IsUnit g.val.det := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
    have h := hK g hg
    rw [← vec_int μ l v hvec g.val hg, ← hΦ g.val hu, ← Matrix.coe_units_inv, he] at h
    exact h
  have hcl : IsClosed {s : C N | s * s.map conj = 1} :=
    isClosed_eq (continuous_id.matrix_mul (continuous_id.matrix_map Complex.continuous_conj)) continuous_const
  obtain ⟨Φ', hΦ'⟩ := ContinuousMap.exists_restrict_eq hcl
    ⟨_, continuousOn_iff_continuous_restrict.1 (contOn μ v Φ hsm.continuousOn hΦ)⟩
  have heq : ∀ s : C N, s * s.map conj = 1 → Φ' s = Φ s := fun s hs => DFunLike.congr_fun hΦ' ⟨s, hs⟩
  have hdec' : ∀ s : C N, s * s.map conj = 1 → ‖Φ' s‖ ≤ K * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)) := fun s hs => by
    rw [heq s hs]; exact hdec s hs
  have hκN : N * N < κ := by omega
  have hInt := hI N κ Φ' K hN hκN Φ'.continuous hdec'
  by_contra! hW
  have hz : ∀ s : C N, s * s.map conj = 1 → Φ' s = 0 := by
    refine hC N κ K Φ' ψ hN hκN Φ'.continuous hdec' hψc hψ1 hψR hInt fun a ha => ?_
    rw [← hW a ha]
    unfold ArtinGalois.EllipticWhittakerLocal.WPhiInf
    refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    simp only
    set u : C N := Matrix.of fun i j => if i = j then 1 else
      if h : i < j then Complex.I * (b ⟨(i, j), h⟩ : ℂ) else 0 with hu
    have hd : IsUnit u.det := by
      rw [Matrix.det_of_isUpperTriangular (fun i j h => by
        have h' : j < i := h
        simp [hu, h'.ne', not_lt.2 h'.le])]
      simp [hu]
    have hua : IsUnit (u * a).det := by rw [Matrix.det_mul]; exact hd.mul ha
    have hm := pt_mem (u * a) hua
    rw [Matrix.mul_inv_rev, Matrix.map_mul] at hm
    rw [heq _ (by simpa [Matrix.mul_assoc] using hm)]
  haveI := hμ
  haveI : μ.IsHaarMeasure := left_inv μ hR
  have hpos := (hP N l hN hmono μ hμ hR fun U hU hne => hU.measure_pos μ hne).2
  have h1 := hΦ 1 (by simp)
  rw [vec_int μ l v hvec 1 (by simp), show (1 : C N)⁻¹ * (1 : C N).map conj = 1 by simp, ← heq 1 (by simp),
    hz 1 (by simp)] at h1
  simp only [Matrix.mul_one] at h1
  rw [← h1] at hpos
  simp at hpos

end ArtinGaloisProofs.VectorValuedIntegral

theorem ArtinGalois.EllipticWhittakerLocal.whittakerNonvanishingOfParts_holds : ArtinGalois.EllipticWhittakerLocal.WhittakerNonvanishingOfParts := ArtinGaloisProofs.VectorValuedIntegral.main
