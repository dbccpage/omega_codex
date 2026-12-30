import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.TestVectors.SphericalClasses

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
namespace Normal
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear Fix IsLocalWhittakerFunction Eq1At)
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff spn InCuspidalClass)
open GeneralLinearForms.ConverseTheoremPreliminaries (wl IsTrivialOffPlaces)
variable {n r : ℕ} {v : Pl ℚ}

theorem flip {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (Γ : Subgroup H) [Countable Γ] (e : H → H) (hm : ∀ x y, e (x * y) = e x * e y) (hi : ∀ x, e (e x) = x) (hc : Continuous e) (hΓ : ∀ γ ∈ Γ, e γ ∈ Γ)
    (F : H → ℂ) (hF : ∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) (h0 : ∫ g in fd Γ, F g ∂Measure.haar = 0) : ∫ g in fd Γ, F (e g) ∂Measure.haar = 0 := by
  unfold fd at h0 ⊢
  split_ifs at h0 ⊢ with h
  swap
  · simp
  obtain ⟨m, u⟩ := h.choose_spec
  generalize h.choose = D at m u h0
  let E : H ≃* H := ⟨⟨e, e, hi, hi⟩, hm⟩
  let E' : H ≃ᵐ H := ⟨⟨e, e, hi, hi⟩, hc.measurable, hc.measurable⟩
  have h1 : ((Measure.haar : Measure H).map e).IsHaarMeasure := E.isHaarMeasure_map _ hc hc
  have h2 : (Measure.haar : Measure H).map e = Measure.haarScalarFactor (Measure.haar.map e) Measure.haar • Measure.haar := Measure.isMulLeftInvariant_eq_smul _ _
  have d : IsFundamentalDomain Γ D (Measure.haar : Measure H) := .mk' m.nullMeasurableSet u
  have d' : IsFundamentalDomain Γ (e ⁻¹' D) (Measure.haar : Measure H) := .mk' (hc.measurable m).nullMeasurableSet fun g => by
    obtain ⟨γ, h3, h4⟩ := u (e g)
    refine ⟨⟨e γ, hΓ _ γ.2⟩, show e (e γ * g) ∈ D by rwa [hm, hi], fun δ hδ => Subtype.ext ?_⟩
    have h5 : e (δ.1 * g) ∈ D := hδ
    rw [hm] at h5
    rw [← h4 ⟨e δ, hΓ _ δ.2⟩ h5]
    exact (hi _).symm
  have h3 : ∫ y in e ⁻¹' D, F y ∂Measure.haar.map e = ∫ x in e ⁻¹' (e ⁻¹' D), F (e x) ∂Measure.haar := setIntegral_map_equiv E' F _
  have h4 : e ⁻¹' (e ⁻¹' D) = D := Set.ext fun x => by simp only [Set.mem_preimage, hi]
  rw [h4] at h3
  rw [← h3, h2, Measure.restrict_smul, integral_smul_nnreal_measure, ← d.setIntegral_eq d' fun γ g => hF _ γ.2 g, h0, smul_zero]

section
variable {R : Type} [CommRing R]
theorem tmul (g h : GL (Fin n) R) : transposeInverse₃ (g * h) = transposeInverse₃ g * transposeInverse₃ h := Units.ext (transpose_mul _ _)
theorem tt (g : GL (Fin n) R) : transposeInverse₃ (transposeInverse₃ g) = g := Units.ext (transpose_transpose _)
theorem transposeInv_one₅ : transposeInverse₃ (1 : GL (Fin n) R) = 1 := Units.ext transpose_one
theorem transposeInv_diagonal (t : Rˣ) : transposeInverse₃ (blockScalarDiagonal n t : GL (Fin n) R) = (blockScalarDiagonal n t)⁻¹ := Units.ext (diagonal_transpose _)
theorem tw : transposeInverse₃ (wl n : GL (Fin n) R) = wl n := (converseParameterLists_wl_holds R n).2.1
theorem ww : (wl n : GL (Fin n) R) * wl n = 1 := (converseParameterLists_wl_holds R n).2.2.1
theorem tup (g : GL (Fin r) R) : transposeInverse₃ (up r.le_succ g) = up r.le_succ (transposeInverse₃ g) := (converseParameterLists_wl_holds R _).2.2.2.2.1 _ _ g
theorem tcont [TopologicalSpace R] [IsTopologicalRing R] : Continuous (transposeInverse₃ : GL (Fin n) R → GL (Fin n) R) :=
  Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩
theorem w_up (h : GL (Fin r) R) : wl (r + 1) * transposeInverse₃ (up r.le_succ h) = cyc r * up r.le_succ (wl r * transposeInverse₃ h) := by
  rw [tup, cyc, mul_assoc, ← map_mul, ← mul_assoc, ww, one_mul]
end
theorem transposeInv_rat (γ : GL (Fin n) ℚ) : transposeInverse₃ (rat γ : G ℚ n) = rat (transposeInverse₃ γ) := (((converseParameterLists_wl_holds ℚ n).2.2.2.2.2 _ _).2 γ).symm
theorem tj (x : AdicGeneralLinear v n) : transposeInverse₃ (finitePlaceEmbedding v x : G ℚ n) = finitePlaceEmbedding v (transposeInverse₃ x) := GeneralLinearForms.Proofs₂.InverseTranspose₂.inverseTranspose_jFin adelicAnalysis_aux_three_holds v x
theorem transposeInv_mem_integralGroup {x : AdicGeneralLinear v n} (h : x ∈ KO v n) : transposeInverse₃ x ∈ KO v n := GeneralLinearForms.Proofs₂.InverseTranspose₂.inverseTranspose_mem_maximalCompact₂ adelicAnalysis_aux_three_holds h
theorem longWeyl_mem_integralGroup : (wl n : AdicGeneralLinear v n) ∈ KO v n := GeneralLinearForms.Proofs₂.LevelWhittakerSupport.longWeylElement_mem_maximalCompact (cmp n) v
theorem rationalMatrixProperty_top (γ : GL (Fin n) ℚ) : IsUnipotentFromRow n γ := fun a _ h _ => absurd h (not_le.2 a.isLt)

theorem integral_slab_tinv_eq_zero (H : HilbertSpaceProperties n) {F : Fn n} (h : Fa F) (h0 : ∫ g, F g ∂slabMeasure n = 0) : ∫ g, F (transposeInverse₃ g) ∂slabMeasure n = 0 := by
  have hl := adelic_analysis_logarithm_statement ℚ
  have hc := GeneralLinearForms.Proofs₂.PairingElementarySymmetricAdjoint.continuous_logDet_of_ideleLogNorm (m := n) hl
  have : Countable (Matrix (Fin n) (Fin n) ℚ) := inferInstanceAs (Countable (Fin n → Fin n → ℚ))
  have : Countable (GL (Fin n) ℚ) := Units.val_injective.countable
  have : Countable ((Subgroup.closure {γ : GL (Fin n) ℚ | IsUnipotentFromRow n γ}).map (rat : _ →* G ℚ n)) := ((Set.to_countable _).image _).to_subtype
  have mb : MeasurableSet (determinantBand n 0) := hc.neg.measurable measurableSet_Icc
  have ms : MeasurableSet {g : G ℚ n | lnd g ∈ Set.Icc (0 : ℝ) 1} := hc.measurable measurableSet_Icc
  rw [← H.integralDeterminantBandEq F h 0, ← integral_indicator mb] at h0
  have := flip _ transposeInverse₃ tmul tt tcont (by rintro _ ⟨γ, -, rfl⟩; exact ⟨transposeInverse₃ γ, Subgroup.subset_closure (rationalMatrixProperty_top _), (transposeInv_rat γ).symm⟩) _ (by
    rintro _ ⟨γ, -, rfl⟩ g
    have e : lnd (rat γ * g) = lnd g := by
      have := GeneralLinearForms.Proofs₂.PairingElementarySymmetricAdjoint.logDet_rational_eq_zero hl γ
      unfold lnd at this ⊢
      rw [map_mul, hl.mul, this, zero_add]
    have e' : rat γ * g ∈ determinantBand n 0 ↔ g ∈ determinantBand n 0 := by
      show -lnd (rat γ * g) ∈ Set.Icc (0 : ℝ) (0 + 1) ↔ -lnd g ∈ Set.Icc (0 : ℝ) (0 + 1)
      rw [e]
    simp only [Set.indicator_apply, e', h.inv γ g (rationalMatrixProperty_top γ)]) h0
  rw [slabMeasure, ← integral_indicator ms, ← this]
  refine integral_congr_ae (.of_forall fun g => ?_)
  have e : transposeInverse₃ g ∈ determinantBand n 0 ↔ g ∈ {g : G ℚ n | lnd g ∈ Set.Icc (0 : ℝ) 1} := by
    show -lnd (transposeInverse₃ g) ∈ Set.Icc (0 : ℝ) (0 + 1) ↔ lnd g ∈ Set.Icc (0 : ℝ) 1
    rw [GeneralLinearForms.Proofs₂.ContinuationDualIntegral.logNormDet_inverseTranspose hl, neg_neg, zero_add]
  simp only [Set.indicator_apply, e]

theorem co_conj (c : ℚ) (p : ℕ) (φ : Fn n) : co (-c) p (fun g => conj (φ g)) = fun g => conj (co c p φ g) := by
  obtain ⟨ad, ab, -, tr, -⟩ := adelic_analysis_additive_character ℚ
  have ng : ∀ x : Ad ℚ, psi (-x) = conj (psi x) := fun x => by
    have h := ad x (-x)
    rw [add_neg_cancel, ← map_zero (algebraMap ℚ (Ad ℚ)), tr] at h
    rw [← Complex.inv_eq_conj (ab x)]; exact eq_inv_of_mul_eq_one_right h.symm
  unfold co
  induction n - 1 - p with
  | zero => rfl
  | succ j ih =>
    funext g
    simp only [coF, ih, step, avg, ← integral_conj, map_mul, map_neg, neg_mul, ng]

theorem avg_conj {ι : Type} [Fintype ι] (F : (ι → Ad ℚ) → ℂ) : avg (fun x => conj (F x)) = conj (avg F) := by
  unfold avg
  exact integral_conj

def io (φ : Fn n) : Fn n := fun g => conj (φ (transposeInverse₃ g))
theorem involution_involution₄ (φ : Fn n) : io (io φ) = φ := funext fun g => by simp only [io, tt, conj_conj]
theorem involution_mul_jFin_eq_of_fixed {φ : Fn n} {x : AdicGeneralLinear v n} (h : ∀ g, φ (g * finitePlaceEmbedding v (transposeInverse₃ x)) = φ g) (g : G ℚ n) : io φ (g * finitePlaceEmbedding v x) = io φ g := by
  rw [io, io, tmul, tj, h]
theorem SphH_involution {φ : Fn (r + 1)} (h : IsSphericalForBlock v φ) : IsSphericalForBlock v (io φ) := fun x hx => involution_mul_jFin_eq_of_fixed fun g => by rw [tup, h _ (transposeInv_mem_integralGroup hx)]
theorem Has_involution {π : Class n} (A : CuspidalClassProperties π) {φ : Fn n} (h : π.Has φ) : π.Has (io φ) := by
  have c : Continuous fun g => conj (φ g) := continuous_conj.comp h.cont
  have cu : IsCuspidalFunction₂ (io φ) := s_GodementJacquet_St_iota ℚ n (fun g => conj (φ g)) c ⟨fun γ g hγ => congrArg conj (h.inv γ g hγ), fun i h1 h2 g => by
    have := h.cu.2 i h1 h2 g
    exact (avg_conj _).trans ((congrArg conj this).trans (map_zero _))⟩
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨M, hM, hL⟩ := h.lvl
  refine ⟨⟨⟨⟨c.comp tcont, C, fun g => by rw [io, RCLike.norm_conj]; exact hC _⟩, cu.1⟩, fun x g => ?_⟩, cu,
    ⟨M, hM, s_ArchimedeanConverse_levelOfDualFunction ℚ n M (fun g => conj (φ g)) fun y g hy => congrArg conj (hL y g hy)⟩, h.sat.mono fun u hu => ?_⟩
  · rw [io, io, tmul, transposeInv_diagonal, ← h.flat x, mul_inv_cancel_left]
  ·
    have e := (A.unit u).1
    have := s_GammaMultiplicativity_dualSatakeParametersInverse ℚ _ u _ _ ((s_IwahoriForms_St_barS ℚ u _ _).1 _ hu) fun h => by simpa using e 0 (by simpa using h)
    rwa [Multiset.map_map, Multiset.map_congr rfl fun z hz => (by simp [← inv_eq_conj (e z hz)] : _ = id z), Multiset.map_id] at this
theorem exists_loc_involution_eq_conj {φ : Fn n} (h : Au φ) {g : G ℚ n} (hg : gv v g = 1) : ∃ g', gv v g' = 1 ∧ ∀ x, loc v (io φ) g x = conj (loc v φ g' (wl n * transposeInverse₃ x)) := by
  obtain ⟨e1, e2⟩ := (converseParameterLists_wl_holds (Ad ℚ) n).2.2.2.2.2 _ (pv v)
  refine ⟨wl n * transposeInverse₃ g * finitePlaceEmbedding v (wl n), ?_, fun x => ?_⟩
  · rw [map_mul, map_mul, ((cmp n).jF v _).2.1, show gv v (wl n) = wl n from e1, show gv v (transposeInverse₃ g) = transposeInverse₃ (gv v g) from e2 g, hg, transposeInv_one₅, mul_one, ww]
  · have := (s_GammaMultiplicativity_whittakerOfDualFunction ℚ n 1 (fun g => conj (φ g)) (continuous_conj.comp h.cont) (fun γ g hγ => congrArg conj (h.inv γ g hγ)) (g * finitePlaceEmbedding v x)).1
    rw [co_conj, tmul, tj] at this
    rw [loc, loc, mul_assoc, ← map_mul, ← mul_assoc (wl n : AdicGeneralLinear v n), ww, one_mul, mul_assoc]
    exact this
theorem ip_eq_zero_of_ip_involution_eq_zero (H : HilbertSpaceProperties n) {φ ψ : Fn n} (h : Fa (io φ)) (h' : Fa (io ψ)) (h0 : ip (io φ) (io ψ) = 0) : ip φ ψ = 0 := by
  have := integral_slab_tinv_eq_zero H (isFlatAutomorphic_mul_conj₂ h' h) (show ip (io ψ) (io φ) = 0 by rw [petersson_conj_symm₃, h0, map_zero])
  simpa only [ip, io, tt, conj_conj, mul_comm] using this

variable {π : Class (r + 1)} {ν : AdicGeneralLinear v r →₀ ℂ}
theorem Nf_involution_actH (L : St_local) (A : CuspidalClassProperties π) (hv : π.sat v ≠ 0) (hν : Normaliser v (π.sat v) ν) {φ : Fn (r + 1)} (h : π.Has φ) (hs : Sph v φ) :
    IsKirillovNormalForm v (io (blockAction v ν φ)) := by
  refine ⟨SphH_involution fun κ hκ g => ?_, fun g x hg ne => ?_⟩
  · have := hν.1 (fun y => φ (g * finitePlaceEmbedding v (up r.le_succ y))) (fun y hy z => by
      beta_reduce
      rw [MonoidHom.id_apply, map_mul, map_mul, ← mul_assoc, hs _ (blockEmbedding_mem_maximalCompact_succ hy)]) κ hκ 1
    simpa only [blockAction_apply, act, MonoidHom.id_apply, one_mul, map_mul, mul_assoc] using this
  · obtain ⟨g', hg', e⟩ := exists_loc_involution_eq_conj ((isTranslationCombination_blockAction ν).has A h).toAu hg
    have e' : ∀ y, loc v (blockAction v ν φ) g' y = actUp ν (loc v φ g') y := fun y => by
      rw [loc, (isTranslationCombination_blockAction ν).whittaker_comm h.cont, blockAction_apply, actUp, act_map]
      simp only [loc, map_mul, mul_assoc]
    rw [e, e', w_up, hν.2 _ (isSph L A hv h hs hg'), map_ne_zero] at ne
    have ne' := right_ne_zero_of_mul ne
    unfold Steinberg.unit at ne'
    split_ifs at ne' with ex
    swap
    · exact absurd rfl ne'
    obtain ⟨y, hy, hκ⟩ := ex
    refine ⟨_, _, ((converseParameterLists_wl_holds _ r).2.2.2.1 y hy).1, mul_mem longWeyl_mem_integralGroup (transposeInv_mem_integralGroup hκ), ?_⟩
    rw [mul_assoc, ← mul_assoc (wl r : AdicGeneralLinear v r) (wl r), ww, one_mul, mul_assoc, ← tmul, mul_inv_cancel_left, tmul, tw, tt, ← mul_assoc, ww, one_mul]

theorem fix (L : St_local) (A : CuspidalClassProperties π) (hv : π.sat v ≠ 0) (hν : Normaliser v (π.sat v) ν) :
    ∃ m, ∀ φ, π.Has φ → Sph v φ → IsFixedByLocalSet v (lastColumnCongruence v (r + 1) m) (blockAction v ν φ) := by
  obtain ⟨ϖ, hϖ⟩ := (s_Ve_uniformiserAndDetCompatibility ℚ 1 v).1
  have hq := (numberFieldPlaces_residueCard_holds ℚ).1 v
  have h1 : ‖ϖ.val‖ = (q v)⁻¹ := (((bas.nrm v ϖ.val).2.1 1).1 hϖ).trans (_root_.zpow_neg_one _)
  have h2 : ∀ (m : ℕ) (a : ℝ), a * q v ^ m ≤ 1 ↔ a ≤ ‖ϖ.val ^ m‖ := fun m a => by
    rw [norm_pow, h1, inv_pow, ← one_div, le_div_iff₀ (pow_pos (by linarith) m)]
  have h3 : ‖ϖ.val‖ < 1 := h1.trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
  obtain ⟨m, hm⟩ := L.nhds v (r + 1) _ ((tcont.tendsto' (1 : AdicGeneralLinear v (r + 1)) 1 transposeInv_one₅).eventually ((isTranslationCombination_blockAction ν).isUniformlySmoothAt_image (Smo_Lev_holds 1)))
  refine ⟨m + 1, fun φ h hs x hx => ?_⟩
  have h4 := Has_involution A ((isTranslationCombination_blockAction ν).has A h)
  rw [← involution_involution₄ (blockAction v ν φ)]
  refine involution_mul_jFin_eq_of_fixed fun g => ?_
  by_cases z : io (blockAction v ν φ) = 0
  · rw [z]; rfl
  obtain ⟨pos, hc, C⟩ := A.form _ z h4
  refine s_LocalLevelBound_St_k1 ℚ v r 1 ϖ (ϖ.val ^ (m + 1)) pos _ hc _ (L.un _) hϖ ?_ ((C _).2 ⟨z, h4⟩) ((nf_iff L hϖ h4.toAu).2 (Nf_involution_actH L A hv hν h hs))
    (fun κ hκ => involution_mul_jFin_eq_of_fixed (hm ⟨hκ.1, fun i j => (h2 _ _).2 ((hκ.2 i j).trans ?_)⟩ _ ⟨φ, sph_lev hs 1, rfl⟩)) _ (transposeInv_mem_integralGroup hx.1) (fun b => ?_) g
  · rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h3 m.succ_ne_zero
  · rw [norm_pow, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) h3.le m.le_succ
  · obtain ⟨K, hK⟩ := (L.grp v (r + 1) (m + 1) (lastColumnCongruence v (r + 1) (m + 1)) (by simp)).2.2.1
    have hi : x⁻¹ ∈ lastColumnCongruence v (r + 1) (m + 1) := hK ▸ K.inv_mem (show x ∈ (K : Set _) from hK ▸ hx)
    have := (h2 _ _).1 (hi.2 b (Fin.last r) rfl)
    rwa [Matrix.sub_apply, Matrix.one_apply] at this
end Normal
open UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Normal

theorem s_normal (L : St_local) (H : HilbertPeterssonConvolutionStatement) (C : St_class) (Ap : St_apart) : St_normal := fun r hr π v ν hv hν => by
  have A := (C (r + 1) r.succ_pos).1 π
  have H := H (r + 1) r.succ_pos
  refine ⟨fix L A hv hν, fun φ h => ?_, fun φ φ₀ h h₀ hs hs₀ h0 => ?_⟩
  · have R := isTranslationCombination_rightTranslate 1 (cyc r : GeneralLinearForms.Steinberg.AdicGeneralLinear v (r + 1))
    obtain ⟨T, hT, h1, h2⟩ := spherical hr L H Ap A hv (R.has A h)
    obtain ⟨μ, e⟩ := (hT.comp R).eq
    refine ⟨μ, congrFun e φ ▸ h1, fun g hg => ?_⟩
    rw [← congrFun e φ, h2 g hg, R.whittaker_comm h.cont]
    exact one_mul _
  · have h1 := Has_involution A h
    have h2 := Has_involution A ((isTranslationCombination_blockAction ν).has A h₀)
    refine ip_eq_zero_of_ip_involution_eq_zero H h1.toFa h2.toFa (apart hr L Ap A h1 h2 (SphH_involution hs) (fun g hg => ?_) (Nf_involution_actH L A hv hν h₀ hs₀))
    obtain ⟨g', hg', e⟩ := exists_loc_involution_eq_conj h.toAu hg
    have := e (GeneralLinearForms.RankinSelbergDefinitions.up r.le_succ 1)
    rw [w_up, map_one, loc_one, transposeInv_one₅, mul_one, loc, map_mul, ← mul_assoc, whittaker_mul_eq_of_invariant (hs _ longWeyl_mem_integralGroup)] at this
    rw [this]
    exact (congrArg conj (h0 g' hg')).trans (map_zero _)

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
