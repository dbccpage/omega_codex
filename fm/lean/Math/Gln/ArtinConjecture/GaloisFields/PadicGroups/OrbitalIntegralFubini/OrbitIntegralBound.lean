import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitalIntegralFubini.SectionBound
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.NonsplitZetaIntegrand.LeftInverse
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIdentity.Integrability
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.OrbitColumnExchange
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.InertUnramifiedVector (norm_σ norm_e σe δv_ne two_δ_ne conjMatrix_apply conjMatrix_mul₄ conjMatrix_one₄ σδ)
open ArtinGaloisProofs.RightInvarianceSupport (act_mul upperLeftEmbedding_map_mul upperLeftEmbedding_map_one det_ul_ne_zero continuous_ul)

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r : ℕ}

abbrev Par (n r : ℕ) : Type := (TA n r → Q.y.K) × (UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K)

abbrev uP (p : Par Q n r) : Matrix (Fin n) (Fin n) Q.x.K := Q.uR n r p.1 p.2.1 p.2.2

theorem shape (p : Par Q n r) : Shape Q (r := r) (uP Q p) where
  tri := fun i j (hji : j < i) => by
    have hv : j.val < i.val := hji
    simp only [uP, QL.uR, Matrix.of_apply]
    rw [if_neg (ne_of_gt hji)]
    split_ifs <;> first | rfl | omega
  diag := fun i => by simp [uP, QL.uR]
  col := fun i j hj => by
    simp only [uP, QL.uR, Matrix.of_apply, Matrix.one_apply]
    split_ifs <;> first | rfl | omega
  mid := fun i j hi hj => by
    simp only [uP, QL.uR, Matrix.of_apply, Matrix.one_apply]
    split_ifs <;> first
      | omega
      | (rw [map_mul, σδ, σe]; ring)
      | (simp; done)
      | (simp; norm_num)

theorem uP_cont : Continuous fun p : Par Q n r => uP Q p := by
  refine continuous_matrix fun i j => ?_
  simp only [uP, QL.uR, Matrix.of_apply]
  split_ifs
  · exact continuous_const
  · exact continuous_const.mul (Q.e.cont.comp ((continuous_apply _).comp continuous_fst))
  · exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)
  · exact (continuous_apply _).comp (continuous_snd.comp continuous_snd)
  · exact continuous_const

theorem continuous_character_orbitUnipotent : Continuous fun p : Par Q n r => (Q.inertSuperdiagonalCharacter (uP Q p) : ℂ) := by
  unfold QL.inertSuperdiagonalCharacter
  refine continuous_subtype_val.comp (Q.Dx.cont.comp (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ?_))
  split_ifs
  · exact (uP_cont Q).matrix_elem i j
  · exact continuous_const

theorem pt (g : Matrix (Fin n) (Fin n) Q.x.K) (hg : IsUnit g.det) (Y : Fin (n - r) → Fin r → Q.y.K) :
    IsUnit ((1 - ArtinGaloisProofs.FaLocallyConstant.dX Q n r Y) * g).det ∧
      Q.act (Q.sX n r Y) g = Q.act 1 ((1 - ArtinGaloisProofs.FaLocallyConstant.dX Q n r Y) * g) := by
  obtain ⟨h1, h2⟩ := ArtinGaloisProofs.FaLocallyConstant.isUnit_det_and_act_one_sub_dX Q Y (n := n) (r := r)
  exact ⟨by rw [det_mul]; exact h1.mul hg, by rw [act_mul, h2]⟩

theorem up_act {h : Q.y.G n} : Q.act 1 (Q.up h.val) = 1 := by
  have e : Q.entrywiseConjugate (Q.up h.val) = Q.up h.val := Matrix.ext fun i j => by
    simp only [conjMatrix_apply, QL.up, Matrix.map_apply, σe]
  have hu : IsUnit (Q.up h.val).det := by
    rw [QL.up, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.2 ((map_ne_zero _).2 (Matrix.GeneralLinearGroup.det_ne_zero h))
  simp only [QL.act, e, Matrix.mul_one, Matrix.nonsing_inv_mul _ hu]

theorem bdd {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Matrix (Fin n) (Fin n) Q.x.K, IsUnit g.det → ‖Φ (Q.act 1 g)‖ ≤ C := by
  obtain ⟨_, hinv, hcpt, _⟩ := hΦ
  obtain ⟨C, hC, hC0, hCa⟩ := ArtinGaloisProofs.RightInvarianceSupport.cover Q (r := n) _ hcpt.isCompact
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have hc : Continuous fun c : C => ‖Φ (Q.act 1 c.1)‖ :=
    (ArtinGaloisProofs.a5_x2.cont_act Q Φ hinv _ continuous_subtype_val fun c => isUnit_iff_ne_zero.2 (hC0 _ c.2)).norm
  obtain ⟨B, hB⟩ := (isCompact_range hc).bddAbove
  refine ⟨max B 0, le_max_right _ _, fun g hg => ?_⟩
  by_cases h0 : Φ (Q.act 1 g) = 0
  · rw [h0, norm_zero]; exact le_max_right _ _
  obtain ⟨h, c, hc', e⟩ := hCa (Matrix.GeneralLinearGroup.mkOfDetNeZero g hg.ne_zero) (Q.act 1 g)
    (subset_tsupport _ h0) (by
      show g * (g⁻¹ * 1 * Q.entrywiseConjugate g) = Q.entrywiseConjugate g
      rw [Matrix.mul_one, Matrix.mul_nonsing_inv_cancel_left _ _ hg])
  have e' : g = Q.up h.val * c := e
  rw [e', act_mul, up_act]
  exact (hB ⟨⟨c, hc'⟩, rfl⟩).trans (le_max_left _ _)

theorem supp {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) :
    ∃ E : ℕ, ∀ s, Φ s ≠ 0 → ∀ i j, HasNormLeResiduePow E (s i j) := by
  obtain ⟨_, _, hcpt, _⟩ := hΦ
  have hg : Continuous fun N : Matrix (Fin n) (Fin n) Q.x.K => ∑ i, ∑ j, ‖N i j‖ :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_norm.comp ((continuous_apply j).comp (continuous_apply i))
  obtain ⟨C, hC⟩ := hcpt.isCompact.bddAbove_image hg.continuousOn
  obtain ⟨E, hE⟩ := pow_unbounded_of_one_lt C (ArtinGaloisProofs.IntegralExchange.q_one_lt Q.x)
  refine ⟨E, fun s hs i j => le_trans ?_ hE.le⟩
  refine le_trans ?_ (hC ⟨s, subset_tsupport _ hs, rfl⟩)
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, ‖s i j‖)
    (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => ‖s i j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ j)

theorem move (h : r ≤ n) (a : Q.x.G r) (U s : Matrix (Fin n) (Fin n) Q.x.K) (hU : U.det = 1) :
    U * (Q.ul n a.val * Q.act s (U * Q.ul n a.val) * Q.entrywiseConjugate (Q.ul n (a⁻¹).val)) = s * Q.entrywiseConjugate U ∧
    (Q.ul n a.val * Q.act s (U * Q.ul n a.val) * Q.entrywiseConjugate (Q.ul n (a⁻¹).val)) * Q.entrywiseConjugate (Q.ul n a.val) =
      Q.ul n a.val * Q.act s (U * Q.ul n a.val) := by
  have hu : IsUnit (U * Q.ul n a.val).det := by
    rw [det_mul, hU, one_mul]
    exact isUnit_iff_ne_zero.2 (det_ul_ne_zero Q h _ (Matrix.GeneralLinearGroup.det_ne_zero a))
  have e1 : Q.ul n a.val * Q.ul n (a⁻¹).val = 1 := by rw [← upperLeftEmbedding_map_mul Q h, Units.mul_inv, upperLeftEmbedding_map_one]
  have e2 : Q.ul n (a⁻¹).val * Q.ul n a.val = 1 := by rw [← upperLeftEmbedding_map_mul Q h, Units.inv_mul, upperLeftEmbedding_map_one]
  refine ⟨?_, ?_⟩
  · simp only [QL.act, ← Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, conjMatrix_mul₄, Matrix.mul_assoc, Matrix.mul_assoc, ← conjMatrix_mul₄,
      e1, conjMatrix_one₄, Matrix.mul_one]
  · rw [Matrix.mul_assoc, ← conjMatrix_mul₄, e2, conjMatrix_one₄, Matrix.mul_one]

def box (E : ℕ) : Set (Par Q n r) :=
  (Set.univ.pi fun _ => {b | ‖b‖ ≤ (Q.y.q : ℝ) ^ E}) ×ˢ
    ((Set.univ.pi fun _ => {b | ‖b‖ ≤ (Q.x.q : ℝ) ^ E}) ×ˢ (Set.univ.pi fun _ => {b | ‖b‖ ≤ (Q.x.q : ℝ) ^ E}))

theorem box_cpt (E : ℕ) : IsCompact (box Q (n := n) (r := r) E) := by
  have c1 : ∀ {x : LocalCorrespondence.LF} (R : ℝ), IsCompact {b : x.K | ‖b‖ ≤ R} := fun {x} R => by
    convert isCompact_closedBall (0 : x.K) R using 1
    ext b; simp
  exact (isCompact_univ_pi fun _ => c1 _).prod ((isCompact_univ_pi fun _ => c1 _).prod (isCompact_univ_pi fun _ => c1 _))

theorem Le_ul_apply (a : Matrix (Fin r) (Fin r) Q.x.K) {E : ℕ} (ha : ∀ i j, HasNormLeResiduePow E (a i j)) (i j : Fin n) :
    HasNormLeResiduePow E (Q.ul n a i j) := by
  simp only [QL.ul, Matrix.of_apply]
  split_ifs with h1 h2
  · exact ha _ _
  · exact HasNormLeResiduePow.one _
  · exact HasNormLeResiduePow.zero _

theorem mul_Le {ι : Type} [Fintype ι] {x : LocalCorrespondence.LF} {E E' : ℕ} {A B : Matrix ι ι x.K} (hA : ∀ i j, HasNormLeResiduePow E (A i j))
    (hB : ∀ i j, HasNormLeResiduePow E' (B i j)) (i j : ι) : HasNormLeResiduePow (E + E') ((A * B) i j) := by
  rw [Matrix.mul_apply]
  exact HasNormLeResiduePow.sum _ fun l _ => (hA i l).mul (hB l j)

theorem uA (h : 2 * r < n) (p : Par Q n r) (q : TA n r) :
    uP Q p ⟨r + q.1.1.val, by omega⟩ ⟨r + q.1.2.val, by omega⟩ = Q.δv * Q.e.f (p.1 q) := by
  obtain ⟨⟨q1, q2⟩, hq, hq'⟩ := q
  have hqv : q1.val < q2.val := hq
  have hqw : q2.val < n - 2 * r := hq'
  simp only [uP, QL.uR, Matrix.of_apply]
  rw [if_neg, dif_pos, dif_pos]
  · simp
  · omega
  · omega
  · intro e; have := congrArg Fin.val e; simp only at this; omega

theorem uB (h : 2 * r < n) (p : Par Q n r) (q : UpperTriangularTailIndex n r) :
    uP Q p ⟨r + q.1.1.val, by omega⟩ ⟨r + q.1.2.val, by omega⟩ = p.2.1 q := by
  obtain ⟨⟨q1, q2⟩, hq, hq'⟩ := q
  have hqv : q1.val < q2.val := hq
  have hqw : n - 2 * r ≤ q2.val := hq'
  simp only [uP, QL.uR, Matrix.of_apply]
  rw [if_neg, dif_pos, dif_neg]
  · simp
  · omega
  · omega
  · intro e; have := congrArg Fin.val e; simp only at this; omega

theorem sectionUnipotent_apply_topRight (h : 2 * r < n) (p : Par Q n r) (q : Fin r × Fin (n - r - 1)) :
    uP Q p ⟨q.1.val, by omega⟩ ⟨r + 1 + q.2.val, by omega⟩ = p.2.2 q := by
  obtain ⟨q1, q2⟩ := q
  simp only [uP, QL.uR, Matrix.of_apply]
  rw [if_neg, dif_neg, dif_pos]
  · refine congrArg p.2.2 (Prod.ext rfl (Fin.ext ?_))
    show r + 1 + q2.val - r - 1 = q2.val
    omega
  · exact ⟨q1.isLt, by omega⟩
  · omega
  · intro e; have := congrArg Fin.val e; simp only at this; omega

theorem in_box (h : 2 * r < n) : ∃ κ : ℕ,
    ∀ {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}, Q.Test ω Φ → ∃ d : ℕ, ∀ (a : Q.x.G r) (E : ℕ), (∀ i j, HasNormLeResiduePow E (a.val i j)) → (∀ i j, HasNormLeResiduePow E ((a⁻¹).val i j)) →
      ∀ p : Par Q n r, Φ (Q.act (Q.sX n r (Q.eR n r)) (uP Q p * Q.ul n a.val)) ≠ 0 → p ∈ box Q (κ * E + d) := by
  obtain ⟨κ, d, hg⟩ := geom Q (n := n) (r := r) h
  obtain ⟨d', hd'⟩ := exists_Le Q.δv⁻¹
  refine ⟨κ * 2, fun {ω Φ} hΦ => ?_⟩
  obtain ⟨E₀, hE₀⟩ := supp Q hΦ
  refine ⟨κ * E₀ + d + d', fun a E ha ha' p hp => ?_⟩
  have ht : ∀ i j, HasNormLeResiduePow (E + E₀ + E) ((Q.ul n a.val * Q.act (Q.sX n r (Q.eR n r)) (uP Q p * Q.ul n a.val) *
      Q.entrywiseConjugate (Q.ul n (a⁻¹).val)) i j) := fun i j =>
    mul_Le (E := E + E₀) (E' := E) (fun i j => mul_Le (E := E) (E' := E₀) (Le_ul_apply Q _ ha) (hE₀ _ hp) i j)
      (fun i j => HasNormLeResiduePow.bar Q (Le_ul_apply Q _ ha' i j)) i j
  have e := (move Q (n := n) (by omega) a (uP Q p) (Q.sX n r (Q.eR n r)) (shape Q p).det).1
  have hb : ∀ i j, HasNormLeResiduePow (κ * 2 * E + κ * E₀ + d) (uP Q p i j) := fun i j =>
    (hg _ _ _ (shape Q p) ht e i j).mono (le_of_eq (by ring))
  refine ⟨fun q _ => ?_, ⟨fun q _ => ?_, fun q _ => ?_⟩⟩
  · have h1 := uA Q h p q ▸ hb ⟨r + q.1.1.val, by omega⟩ ⟨r + q.1.2.val, by omega⟩
    have h2 : HasNormLeResiduePow (κ * 2 * E + κ * E₀ + d + d') (Q.e.f (p.1 q)) := by
      have := h1.mul hd'
      rwa [mul_comm Q.δv, mul_inv_cancel_right₀ (δv_ne Q)] at this
    have hxy : (Q.x.q : ℝ) = (Q.y.q : ℝ) ^ 2 := by exact_mod_cast Q.inert
    unfold HasNormLeResiduePow at h2
    rw [norm_e, hxy, pow_right_comm] at h2
    show ‖_‖ ≤ _
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h2.trans (le_of_eq ?_))
    simp only [← add_assoc]
  · exact (uB Q h p q ▸ hb ⟨r + q.1.1.val, by omega⟩ ⟨r + q.1.2.val, by omega⟩).mono (by omega)
  · exact (sectionUnipotent_apply_topRight Q h p q ▸ hb ⟨q.1.val, by omega⟩ ⟨r + 1 + q.2.val, by omega⟩).mono (by omega)

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
theorem est {x y : LocalCorrespondence.LF} (μ₁ : Measure y.K) (μ₂ : Measure x.K) [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure]
    {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (f : (ι₁ → y.K) × (ι₂ → x.K) × (ι₃ → x.K) → ℂ) (B : ℝ) (hf : ∀ p, ‖f p‖ ≤ B) (hq : (y.q : ℝ) ≤ x.q) (E : ℕ)
    (hs : ∀ p, f p ≠ 0 → p ∈ (Set.univ.pi fun _ => {b : y.K | ‖b‖ ≤ (y.q : ℝ) ^ E}) ×ˢ
      ((Set.univ.pi fun _ => {b : x.K | ‖b‖ ≤ (x.q : ℝ) ^ E}) ×ˢ (Set.univ.pi fun _ => {b : x.K | ‖b‖ ≤ (x.q : ℝ) ^ E}))) :
    ‖∫ p, f p ∂((Measure.pi fun _ => μ₁).prod ((Measure.pi fun _ => μ₂).prod (Measure.pi fun _ => μ₂)))‖ ≤
      B * ((μ₁.real {b | ‖b‖ ≤ 1}) ^ Fintype.card ι₁ * ((μ₂.real {b | ‖b‖ ≤ 1}) ^ Fintype.card ι₂ *
        (μ₂.real {b | ‖b‖ ≤ 1}) ^ Fintype.card ι₃)) *
        ((x.q : ℝ) ^ E) ^ (Fintype.card ι₁ + (Fintype.card ι₂ + Fintype.card ι₃)) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf 0)
  have c1 : ∀ {x : LocalCorrespondence.LF} (R : ℝ), IsCompact {b : x.K | ‖b‖ ≤ R} := fun {x} R => by
    convert isCompact_closedBall (0 : x.K) R using 1
    ext b; simp
  set S := (Set.univ.pi fun _ : ι₁ => {b : y.K | ‖b‖ ≤ (y.q : ℝ) ^ E}) ×ˢ
      ((Set.univ.pi fun _ : ι₂ => {b : x.K | ‖b‖ ≤ (x.q : ℝ) ^ E}) ×ˢ (Set.univ.pi fun _ : ι₃ => {b : x.K | ‖b‖ ≤ (x.q : ℝ) ^ E}))
  have hS : IsCompact S := (isCompact_univ_pi fun _ => c1 _).prod ((isCompact_univ_pi fun _ => c1 _).prod
    (isCompact_univ_pi fun _ => c1 _))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) fun p hp => by
    by_contra hne
    exact hp (hs p hne)]
  refine (norm_setIntegral_le_of_norm_le_const (C := B) hS.measure_lt_top fun p _ => hf p).trans ?_
  have hv : ∀ {x : LocalCorrespondence.LF} (μ : Measure x.K) [μ.IsAddHaarMeasure] (l : ℕ),
      μ.real {b | ‖b‖ ≤ (x.q : ℝ) ^ l} = (x.q : ℝ) ^ l * μ.real {b | ‖b‖ ≤ 1} := fun {x} μ _ l => by
    have e := SymplecticTransfer.addHaar_ball_residueCard_zpow (v := x.v) μ (l : ℤ)
    rw [zpow_natCast, show SymplecticTransfer.qv x.v = (x.q : ℝ) from rfl] at e
    rw [measureReal_def, e, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def]
  simp only [S, measureReal_def, Measure.prod_prod, Measure.pi_pi, ENNReal.toReal_mul, ENNReal.toReal_pow,
    Finset.prod_const, Finset.card_univ]
  simp only [← measureReal_def, hv]
  calc B * (((y.q : ℝ) ^ E * μ₁.real {b | ‖b‖ ≤ 1}) ^ Fintype.card ι₁ *
        ((((x.q : ℝ) ^ E * μ₂.real {b | ‖b‖ ≤ 1}) ^ Fintype.card ι₂) *
          ((x.q : ℝ) ^ E * μ₂.real {b | ‖b‖ ≤ 1}) ^ Fintype.card ι₃))
      ≤ B * (((x.q : ℝ) ^ E * μ₁.real {b | ‖b‖ ≤ 1}) ^ Fintype.card ι₁ *
        ((((x.q : ℝ) ^ E * μ₂.real {b | ‖b‖ ≤ 1}) ^ Fintype.card ι₂) *
          ((x.q : ℝ) ^ E * μ₂.real {b | ‖b‖ ≤ 1}) ^ Fintype.card ι₃)) := by gcongr
    _ = _ := by ring

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem or_bound (h : 2 * r < n) : ∃ κ : ℕ,
    ∀ {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}, Q.Test ω Φ →
    (∀ a : Q.x.G r, Integrable (fun p : Par Q n r =>
        Φ (Q.act (Q.sX n r (Q.eR n r)) (uP Q p * Q.ul n a.val)) * conj (Q.inertSuperdiagonalCharacter (uP Q p) : ℂ))
      ((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx)))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Q.x.G r) (E : ℕ), (∀ i j, HasNormLeResiduePow E (a.val i j)) →
      (∀ i j, HasNormLeResiduePow E ((a⁻¹).val i j)) → ‖Q.OrbitalIntegral₂ n r Φ a.val‖ ≤ C * ((Q.x.q : ℝ) ^ E) ^ κ := by
  haveI : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  haveI : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  obtain ⟨κ, hbox'⟩ := in_box Q h
  refine ⟨κ * (Fintype.card (TA n r) + (Fintype.card (UpperTriangularTailIndex n r) + Fintype.card (Fin r × Fin (n - r - 1)))),
    fun {ω Φ} hΦ => ?_⟩
  obtain ⟨d, hbox⟩ := hbox' hΦ
  have hunit : ∀ (a : Q.x.G r) (p : Par Q n r), IsUnit (uP Q p * Q.ul n a.val).det := fun a p => by
    rw [det_mul, (shape Q p).det, one_mul]
    exact isUnit_iff_ne_zero.2 (det_ul_ne_zero Q (by omega) _ (Matrix.GeneralLinearGroup.det_ne_zero a))
  have hcont : ∀ a : Q.x.G r, Continuous fun p : Par Q n r =>
      Φ (Q.act (Q.sX n r (Q.eR n r)) (uP Q p * Q.ul n a.val)) * conj (Q.inertSuperdiagonalCharacter (uP Q p) : ℂ) := fun a => by
    simp only [fun p => (pt Q (uP Q p * Q.ul n a.val) (hunit a p) (Q.eR n r)).2]
    refine (ArtinGaloisProofs.a5_x2.cont_act Q Φ hΦ.2.1 _ (continuous_const.matrix_mul ((uP_cont Q).matrix_mul continuous_const))
      fun p => (pt Q _ (hunit a p) (Q.eR n r)).1).mul (Complex.continuous_conj.comp (continuous_character_orbitUnipotent Q))
  refine ⟨fun a => ?_, ?_⟩
  · have hex : ∀ z : Matrix (Fin r) (Fin r) Q.x.K, ∃ E, ∀ i j, HasNormLeResiduePow E (z i j) := fun z => by
      choose f hf using fun q : Fin r × Fin r => exists_Le (z q.1 q.2)
      exact ⟨∑ q, f q, fun i j => (hf (i, j)).mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))⟩
    obtain ⟨E₁, h1⟩ := hex a.val
    obtain ⟨E₂, h2⟩ := hex (a⁻¹).val
    refine (hcont a).integrable_of_hasCompactSupport (HasCompactSupport.intro (box_cpt Q (κ * (E₁ + E₂) + d)) fun p hp => ?_)
    by_contra hne
    exact hp (hbox a (E₁ + E₂) (fun i j => (h1 i j).mono (by omega)) (fun i j => (h2 i j).mono (by omega)) p
      (left_ne_zero_of_mul hne))
  obtain ⟨B, hB0, hB⟩ := bdd Q hΦ
  set N := Fintype.card (TA n r) + (Fintype.card (UpperTriangularTailIndex n r) + Fintype.card (Fin r × Fin (n - r - 1))) with hN
  refine ⟨B * ((Q.Dy.dx.real {b | ‖b‖ ≤ 1}) ^ Fintype.card (TA n r) * ((Q.Dx.dx.real {b | ‖b‖ ≤ 1}) ^ Fintype.card (UpperTriangularTailIndex n r) *
      (Q.Dx.dx.real {b | ‖b‖ ≤ 1}) ^ Fintype.card (Fin r × Fin (n - r - 1))))
    * ((Q.x.q : ℝ) ^ d) ^ N, by positivity, fun a E ha ha' => ?_⟩
  have hy : (Q.y.q : ℝ) ≤ Q.x.q := by
    have hxy : (Q.x.q : ℝ) = (Q.y.q : ℝ) ^ 2 := by exact_mod_cast Q.inert
    rw [hxy]
    exact le_self_pow₀ (q1 _) two_ne_zero
  refine (est (x := Q.x) (y := Q.y) Q.Dy.dx Q.Dx.dx _ B (fun p => ?_) hy (κ * E + d)
    fun p hp => hbox a E ha ha' p (left_ne_zero_of_mul hp)).trans (le_of_eq ?_)
  · rw [norm_mul, Complex.norm_conj, QL.inertSuperdiagonalCharacter, Circle.norm_coe, mul_one]
    exact (pt Q _ (hunit a p) (Q.eR n r)).2 ▸ hB _ (pt Q _ (hunit a p) (Q.eR n r)).1
  · rw [← hN]
    ring

theorem last_row (h : 2 * r < n) (l : Fin r) (hl : l.val + 1 = r) {ω : Q.x.Kˣ →* ℂˣ}
    {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) :
    ∃ B : ℕ, ∀ a : Q.x.G r, Q.OrbitalIntegral₂ n r Φ a.val ≠ 0 → ∀ c, HasNormLeResiduePow B (a.val l c) := by
  obtain ⟨E₀, hE₀⟩ := supp Q hΦ
  obtain ⟨d, hd⟩ := exists_Le (2 * Q.δv)⁻¹
  refine ⟨E₀ + d, fun a ha c => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : Par Q n r, Φ (Q.act (Q.sX n r (Q.eR n r)) (uP Q p * Q.ul n a.val)) ≠ 0 := by
    by_contra hc
    push_neg at hc
    refine ha ?_
    unfold QL.OrbitalIntegral₂
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p => by simp [hc p])
  obtain ⟨e1, e2⟩ := move Q (n := n) (by omega) a (uP Q p) (Q.sX n r (Q.eR n r)) (shape Q p).det
  set s' := Q.act (Q.sX n r (Q.eR n r)) (uP Q p * Q.ul n a.val)
  set t := Q.ul n a.val * s' * Q.entrywiseConjugate (Q.ul n (a⁻¹).val)
  have hsh := shape Q p
  have htop : ∀ c : Fin r, t (bc h l) (tc h c) = if c = l then 2 * Q.δv else 0 := fun c => by
    have := congrFun (congrFun e1 (bc h l)) (tc h c)
    rw [Matrix.mul_apply, Finset.sum_eq_single (bc h l), hsh.diag, one_mul, s_mul Q h, Finset.sum_eq_single l,
      if_pos rfl, conjMatrix_apply, conjMatrix_apply, hsh.col _ _ c.isLt, hsh.col _ _ c.isLt, Matrix.one_apply_ne
        (fun e => by have := congrArg Fin.val e; simp only at this; omega), map_zero, zero_add] at this
    · rw [this, Matrix.one_apply]
      simp only [Fin.ext_iff, eq_comm (a := l.val)]
      split_ifs <;> simp
    · intro b _ hb
      rw [if_neg]
      exact fun e => hb (Fin.ext (by have := congrArg Fin.val e; simp only at this; omega))
    · simp
    · intro b _ hb
      rw [hsh.tri (show b < bc h l from lt_of_le_of_ne (Fin.le_def.2 (by simp only; omega)) hb), zero_mul]
    · simp
  have e3 := congrFun (congrFun e2 (bc h l)) (tc h c)
  rw [ArtinGaloisProofs.RightInvarianceSupport.ul_mul_apply_of_not_lt Q _ _ _ _ (by simp only; omega), Matrix.mul_apply] at e3
  have e4 : ∑ j, t (bc h l) j * Q.entrywiseConjugate (Q.ul n a.val) j (tc h c) = 2 * Q.δv * Q.σ (a.val l c) := by
    rw [Finset.sum_eq_single (tc h l)]
    · rw [htop, if_pos rfl, conjMatrix_apply]
      simp [QL.ul]
    · intro j _ hj
      rcases lt_or_ge j.val r with hjr | hjr
      · rw [show j = tc h ⟨j.val, hjr⟩ from rfl, htop, if_neg, zero_mul]
        exact fun e => hj (Fin.ext (congrArg Fin.val e :))
      · rw [conjMatrix_apply]
        simp [QL.ul, show ¬ j.val < r by omega, show j ≠ tc h c from fun e => by
          have := congrArg Fin.val e; simp only at this; omega]
    · simp
  refine HasNormLeResiduePow.of_bar Q ?_
  rw [show Q.σ (a.val l c) = s' (bc h l) (tc h c) * (2 * Q.δv)⁻¹ by
    rw [← e3, e4, mul_comm (2 * Q.δv), mul_inv_cancel_right₀ (two_δ_ne Q)]]
  exact (hE₀ _ hp _ _).mul hd

end ArtinGaloisProofs.OrbitColumnExchange
