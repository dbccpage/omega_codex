import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitalIntegralUnfolding.CoordinateBox
import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitalIntegralUnfolding.OrbitMatricesPairing
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.InertLocalField
import Gln.ArtinConjecture.GaloisFields.LFunctions.LatticeAverages.ProperSection
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertUnfolding₂
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r M : ℕ}

theorem isClosed_setOf_inS : IsClosed {s : Matrix (Fin n) (Fin n) Q.x.K | Q.InLocalSymmetricSpace s} :=
  isClosed_eq (continuous_id.matrix_mul (continuous_matrix fun i j => Q.cont.comp (continuous_id.matrix_elem i j)))
    continuous_const

theorem cont_act {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ)
    (S : Matrix (Fin n) (Fin n) Q.x.K)
    {α : Type} [TopologicalSpace α] (f : α → Matrix (Fin n) (Fin n) Q.x.K) (hf : Continuous f)
    (hd : ∀ a, IsUnit (f a).det) : Continuous fun a => Φ (Q.act S (f a)) := by
  obtain ⟨-, ⟨V, hV, hinv⟩, -, -⟩ := hΦ
  refine continuous_iff_continuousAt.2 fun a => ?_
  have h : ∀ᶠ a' in 𝓝 a, (f a)⁻¹ * f a' ∈ V :=
    (continuous_const.matrix_mul hf).continuousAt.preimage_mem_nhds (by
      show V ∈ 𝓝 ((f a)⁻¹ * f a)
      rwa [Matrix.nonsing_inv_mul _ (hd a)])
  refine (continuousAt_congr ?_).2 (continuousAt_const (y := Φ (Q.act S (f a))))
  filter_upwards [h] with a' ha'
  rw [← hinv (Q.act S (f a)) _ ha', ArtinGaloisProofs.TestFunctionAverage.act_mul, Matrix.mul_nonsing_inv_cancel_left _ _ (hd a)]

theorem cont_on {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) :
    ContinuousOn Φ {s | Q.InLocalSymmetricSpace s} := by
  obtain ⟨-, ⟨V, hV, hinv⟩, -, -⟩ := hΦ
  intro s0 hs0
  have h2 : (2 : Q.x.K) ≠ 0 := (mul_ne_zero_iff.1 (ArtinGaloisProofs.InertUnramifiedVector.two_δ_ne Q)).1
  have hs0' : s0 * Q.entrywiseConjugate s0 = 1 := hs0
  let g : Matrix (Fin n) (Fin n) Q.x.K → Matrix (Fin n) (Fin n) Q.x.K :=
    fun s => (2 : Q.x.K)⁻¹ • (1 + s0 * Q.entrywiseConjugate s)
  have hb : Continuous fun s : Matrix (Fin n) (Fin n) Q.x.K => Q.entrywiseConjugate s :=
    continuous_matrix fun i j => Q.cont.comp (continuous_id.matrix_elem i j)
  have hg : Continuous g :=
    Continuous.const_smul ((continuous_const (y := (1 : Matrix (Fin n) (Fin n) Q.x.K))).add
      ((continuous_const (y := s0)).matrix_mul hb)) (2 : Q.x.K)⁻¹
  have hg0 : g s0 = 1 := by
    simp only [g, hs0', ← two_smul Q.x.K (1 : Matrix (Fin n) (Fin n) Q.x.K), smul_smul, inv_mul_cancel₀ h2, one_smul]
  have h1 : ∀ᶠ s in 𝓝 s0, g s ∈ V := hg.continuousAt.preimage_mem_nhds (by rw [hg0]; exact hV)
  have h3 : ∀ᶠ s in 𝓝 s0, (g s).det ≠ 0 :=
    (hg.matrix_det).continuousAt.eventually_ne (by rw [hg0, det_one]; exact one_ne_zero)
  refine (continuousWithinAt_const (b := Φ s0)).congr_of_eventuallyEq ?_ rfl
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h3] with s hs ha hb
  have hs' : s * Q.entrywiseConjugate s = 1 := hs
  have hbar : Q.entrywiseConjugate (g s) = (2 : Q.x.K)⁻¹ • (1 + Q.entrywiseConjugate s0 * s) := by
    refine Matrix.ext fun i j => ?_
    have e : Q.entrywiseConjugate (1 + s0 * Q.entrywiseConjugate s) = 1 + Q.entrywiseConjugate s0 * s := by
      rw [show Q.entrywiseConjugate (1 + s0 * Q.entrywiseConjugate s) = Q.entrywiseConjugate 1 + Q.entrywiseConjugate (s0 * Q.entrywiseConjugate s) from Matrix.map_add _ (map_add Q.σ) _ _,
        ArtinGaloisProofs.InertUnramifiedVector.conjMatrix_mul₄, ArtinGaloisProofs.InertUnramifiedVector.conjMatrix_one₄, ArtinGaloisProofs.InertUnramifiedVector.conjMatrix_conjMatrix]
    rw [ArtinGaloisProofs.InertUnramifiedVector.conjMatrix_apply]
    show Q.σ ((2 : Q.x.K)⁻¹ * (1 + s0 * Q.entrywiseConjugate s) i j) = (2 : Q.x.K)⁻¹ * (1 + Q.entrywiseConjugate s0 * s) i j
    rw [map_mul, map_inv₀, map_ofNat, ← ArtinGaloisProofs.InertUnramifiedVector.conjMatrix_apply, e]
  have key : s0 * Q.entrywiseConjugate (g s) = g s * s := by
    rw [hbar]
    simp only [g, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_assoc, mul_eq_one_comm.1 hs']
    rw [← Matrix.mul_assoc, hs0', Matrix.one_mul, add_comm]
  rw [← hinv s0 (g s) ha]
  congr 1
  rw [QL.act, Matrix.mul_assoc, key, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 hb)]

theorem phi_bd {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) :
    (∃ B : ℝ, 0 ≤ B ∧ ∀ s, ‖Φ s‖ ≤ B) ∧ ∃ R : ℝ, 1 ≤ R ∧ ∀ s, Φ s ≠ 0 → ∀ i j, ‖s i j‖ ≤ R := by
  have hK : IsCompact (tsupport Φ ∩ {s | Q.InLocalSymmetricSpace s}) := hΦ.2.2.1.inter_right (isClosed_setOf_inS Q)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn ((cont_on Q hΦ).mono Set.inter_subset_right)
  refine ⟨⟨max B 0, le_max_right _ _, fun s => ?_⟩, ?_⟩
  · by_cases h : Φ s = 0
    · rw [h, norm_zero]; exact le_max_right _ _
    · refine (hB s ⟨subset_tsupport _ h, ?_⟩).trans (le_max_left _ _)
      by_contra hn
      exact h (hΦ.1 s hn)
  · obtain ⟨R, hR⟩ := hΦ.2.2.1.exists_bound_of_continuousOn
      (f := fun s : Matrix (Fin n) (Fin n) Q.x.K => ((fun p : Fin n × Fin n => s p.1 p.2) : Fin n × Fin n → Q.x.K))
      (continuous_pi fun (p : Fin n × Fin n) => continuous_id.matrix_elem p.1 p.2).continuousOn
    refine ⟨max R 1, le_max_right _ _, fun s hs i j => le_trans ?_ ((hR s (subset_tsupport _ hs)).trans (le_max_left _ _))⟩
    exact norm_le_pi_norm (fun p : Fin n × Fin n => s p.1 p.2) (i, j)

def OrbitIntegrand (hr : 0 < r) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a : Matrix (Fin r) (Fin r) Q.x.K) (p : OrbitVariables Q n r) : ℂ :=
  Φ (Q.act (Q.act (Q.sX n r (Q.eR n r)) (Q.uR n r p.2.1 p.2.2.1 p.2.2.2 * Q.ul n a)) (Q.nUp n r r p.1)) *
    (conj (Q.inertSuperdiagonalCharacter (Q.uR n r p.2.1 p.2.2.1 p.2.2.2)) * (Q.Dx.ψ (-(p.1 ⟨r - 1, by omega⟩)) : ℂ))

theorem norm_orbitIntegrand_le {hr : 0 < r} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} {B : ℝ} (hB : ∀ s, ‖Φ s‖ ≤ B)
    (a : Matrix (Fin r) (Fin r) Q.x.K) (p : OrbitVariables Q n r) : ‖OrbitIntegrand Q hr Φ a p‖ ≤ B := by
  rw [OrbitIntegrand, norm_mul, norm_mul, Complex.norm_conj, QL.inertSuperdiagonalCharacter, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one]
  exact hB _

theorem Am_det (b : Tri M → Q.y.K) : (MiddleUnitriangularBlock₂ Q b).det = 1 := ArtinGaloisProofs.InertUnramifiedVector.det_deltaUnitriangular Q b

theorem Am_bar (b : Tri M → Q.y.K) : (MiddleUnitriangularBlock₂ Q b).map Q.σ + MiddleUnitriangularBlock₂ Q b = (2 : Q.x.K) • 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [MiddleUnitriangularBlock₂, ArtinGaloisProofs.InertUnramifiedVector.deltaUnitriangular_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
  split_ifs with h1 h2
  · rw [map_one, smul_eq_mul, mul_one]; norm_num
  · rw [map_mul, ArtinGaloisProofs.InertUnramifiedVector.σδ, ArtinGaloisProofs.InertUnramifiedVector.σe]; simp
  · simp

theorem supp_box (h : n = r + (M + r)) (hM : 0 < M) (hr : 0 < r) {ω : Q.x.Kˣ →* ℂˣ}
    {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) :
    (∃ R : ℝ, ∀ (a : Q.x.G r) (p : OrbitVariables Q n r), OrbitIntegrand Q hr Φ a.val p ≠ 0 →
        HasEntriesNormLe ((Q.uK (sh Q h p).1)⁻¹ * a.val.map Q.σ) R) ∧
    ∀ C0 : ℝ, 1 ≤ C0 → ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : Q.x.G r) (p : OrbitVariables Q n r), HasEntriesNormLe a.val C0 → OrbitIntegrand Q hr Φ a.val p ≠ 0 →
      ∀ T : ℝ, 1 ≤ T → ‖a.val.det‖⁻¹ ≤ T → ‖p‖ ≤ C * T ^ (M + 2) := by
  obtain ⟨-, R, hR1, hR⟩ := phi_bd Q hΦ
  have hs : ∀ (a : Q.x.G r) (p : OrbitVariables Q n r), OrbitIntegrand Q hr Φ a.val p ≠ 0 →
      ∃ s, HasEntriesNormLe s R ∧ blS Q M r * (ut Q a.val (a.val * W1 (n := n) Q p.1 0 + W1 Q 0 p.2.2.2)
          (a.val * W2 (n := n) (M := M) Q p.1 0 + W2 (n := n) (M := M) Q 0 p.2.2.2) (MiddleUnitriangularBlock₂ Q (sh Q h p).2.1) (MiddleRightBlock Q (sh Q h p).2.2.1)
          (Q.uK (sh Q h p).1)).map Q.σ =
        ut Q a.val (a.val * W1 (n := n) Q p.1 0 + W1 Q 0 p.2.2.2) (a.val * W2 (n := n) (M := M) Q p.1 0 + W2 (n := n) (M := M) Q 0 p.2.2.2)
          (MiddleUnitriangularBlock₂ Q (sh Q h p).2.1) (MiddleRightBlock Q (sh Q h p).2.2.1) (Q.uK (sh Q h p).1) * s := by
    intro a p hp
    have e := hR _ (left_ne_zero_of_mul hp)
    refine ⟨Matrix.reindex (eI h).symm (eI h).symm
      (Q.act (Q.act (Q.sX n r (Q.eR n r)) (Q.uR n r p.2.1 p.2.2.1 p.2.2.2 * Q.ul n a.val)) (Q.nUp n r r p.1)),
      fun i j => e (eI h i) (eI h j), ?_⟩
    refine eqs (h := h) Q (P1 := a.val * W1 (n := n) Q p.1 0 + W1 Q 0 p.2.2.2)
      (P2 := a.val * W2 (n := n) (M := M) Q p.1 0 + W2 (n := n) (M := M) Q 0 p.2.2.2)
      (A := MiddleUnitriangularBlock₂ Q (sh Q h p).2.1) (B := MiddleRightBlock Q (sh Q h p).2.2.1) (Dd := Q.uK (sh Q h p).1) ?_ ?_ ?_ _ ?_
    · exact Matrix.GeneralLinearGroup.det_ne_zero a
    · exact Am_det Q _
    · exact det_uK_eq_one Q _
    rw [← act_mul, uR_eq_big_ut Q h hM, ul_eq_big_ut Q h, nUp_big Q h hM, ← big_mul, ← big_mul, upperTriangularBlocks_mul, upperTriangularBlocks_mul]
    simp only [sh, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, big,
      Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  refine ⟨⟨‖2 * Q.δv‖⁻¹ * R, fun a p hp => ?_⟩, fun C0 hC0 => ?_⟩
  · obtain ⟨s, hsR, e⟩ := hs a p hp
    exact alpha Q (det_uK_eq_one Q _) hsR e
  obtain ⟨C, hC, hbox⟩ := box Q (r := r) (M := M) R C0 hR1 hC0
  obtain ⟨K, hK, hK'⟩ : ∃ K : ℝ, 1 ≤ K ∧ ‖Q.δv‖⁻¹ * C ≤ K := ⟨_, le_max_left _ _, le_max_right _ _⟩
  refine ⟨C0 ^ r * C + C + K, by nlinarith [pow_nonneg (zero_le_one.trans hC0) r], fun a p hLa hp T hT hTa => ?_⟩
  obtain ⟨s, hsR, e⟩ := hs a p hp
  obtain ⟨h1, h2, hA, hB, hD⟩ := hbox _ _ _ _ _ _ s (Matrix.GeneralLinearGroup.det_ne_zero a) (Am_det Q _)
    (det_uK_eq_one Q _) (Am_bar Q _) hLa hsR e T hT hTa
  have hT12 : T ^ (M + 1) ≤ T ^ (M + 2) := pow_le_pow_right₀ hT (by omega)
  have h0C : 0 ≤ C0 ^ r * C := by positivity
  have big0 : C * T ^ (M + 1) ≤ (C0 ^ r * C + C + K) * T ^ (M + 2) :=
    mul_le_mul (by linarith) hT12 (by positivity) (by linarith)
  have norms_le_uniformBound : 0 ≤ (C0 ^ r * C + C + K) * T ^ (M + 2) := le_trans (by positivity) big0
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg norms_le_uniformBound).2 fun i => ?_, norm_prod_le_iff.2 ⟨?_,
    norm_prod_le_iff.2 ⟨?_, (pi_norm_le_iff_of_nonneg norms_le_uniformBound).2 fun q => ?_⟩⟩⟩
  · have hai : HasEntriesNormLe (a⁻¹).val (T * C0 ^ r) := by
      rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
      refine ((hLa.adj hC0).smul _).mono ?_
      rw [norm_inv, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right hTa (by positivity)
    have hz : HasEntriesNormLe ((a⁻¹).val * (a.val * W1 (n := n) Q p.1 0 + W1 Q 0 p.2.2.2 : Matrix (Fin r) (Fin M) Q.x.K))
        (T * C0 ^ r * (C * T ^ (M + 1))) := hai.mul h1 (by positivity) (by positivity)
    have hz' := hz i ⟨0, hM⟩
    rw [Matrix.mul_add, ← Matrix.mul_assoc, a.inv_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply,
      Finset.sum_eq_zero (fun l _ => by simp [W1, BigCellTopRowEntry]), add_zero] at hz'
    simp only [W1, BigCellTopRowEntry, Matrix.of_apply, if_true] at hz'
    refine hz'.trans ?_
    calc T * C0 ^ r * (C * T ^ (M + 1)) = C0 ^ r * C * T ^ (M + 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine (pi_norm_le_iff_of_nonneg norms_le_uniformBound).2 fun q => ?_
    obtain ⟨q, rfl⟩ := (eTA h).symm.surjective q
    have hq := hA q.1.1 q.1.2
    simp only [MiddleUnitriangularBlock₂, ArtinGaloisProofs.InertUnramifiedVector.deltaUnitriangular_apply, if_neg q.2.ne, dif_pos q.2, norm_mul, ArtinGaloisProofs.InertUnramifiedVector.norm_e, sh] at hq
    have hδ : 0 < ‖Q.δv‖ := norm_pos_iff.2 (ArtinGaloisProofs.InertUnramifiedVector.δv_ne Q)
    have hq2 : ‖p.2.1 ((eTA h).symm q)‖ ^ 2 ≤ K * T ^ (M + 1) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hK' (by positivity))
      rw [mul_assoc, le_inv_mul_iff₀ hδ]
      exact hq
    have hb1 : 1 ≤ (C0 ^ r * C + C + K) * T ^ (M + 2) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hT)
    have hK2 : K * T ^ (M + 1) ≤ (C0 ^ r * C + C + K) * T ^ (M + 2) :=
      mul_le_mul (by linarith) hT12 (by positivity) (by linarith)
    nlinarith [norm_nonneg (p.2.1 ((eTA h).symm q))]
  · refine (pi_norm_le_iff_of_nonneg norms_le_uniformBound).2 fun q => ?_
    obtain ⟨q, rfl⟩ := (bottomTriangleMiddleRightIndex h).surjective q
    rcases q with q | q
    · have hq := hD q.1.1 q.1.2
      rw [uK_apply_eq_ite, if_neg q.2.ne, dif_pos q.2] at hq
      exact hq.trans big0
    · exact (hB q.1 q.2).trans big0
  · have e : ∀ l c, BigCellTopRowEntry (n := n) Q (0 : Fin r → Q.x.K) p.2.2.2 l c + ∑ t, a.val l t * BigCellTopRowEntry (n := n) Q p.1 0 t c =
        if c = 0 then ∑ t, a.val l t * p.1 t else BigCellTopRowEntry (n := n) Q (0 : Fin r → Q.x.K) p.2.2.2 l c := by
      intro l c
      unfold BigCellTopRowEntry
      split_ifs <;> simp
    have hc : q.2.val + 1 < M + r := by have := q.2.isLt; omega
    by_cases hcM : q.2.val + 1 < M
    · have hq := h1 q.1 ⟨q.2.val + 1, hcM⟩
      rw [Matrix.add_apply, Matrix.mul_apply, add_comm] at hq
      simp only [W1, Matrix.of_apply, e, Nat.succ_ne_zero, if_false] at hq
      simp only [BigCellTopRowEntry, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, dif_pos q.2.isLt] at hq
      exact hq.trans big0
    · have hq := h2 q.1 ⟨q.2.val + 1 - M, by omega⟩
      rw [Matrix.add_apply, Matrix.mul_apply, add_comm] at hq
      simp only [W2, Matrix.of_apply, e, show M + (q.2.val + 1 - M) = q.2.val + 1 by omega, Nat.succ_ne_zero,
        if_false] at hq
      simp only [BigCellTopRowEntry, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, dif_pos q.2.isLt] at hq
      exact hq.trans big0

theorem continuous_orbitVariables_unipotent (hM : 0 < M) (h : n = r + (M + r)) : Continuous fun p : OrbitVariables Q n r =>
    Q.uR n r p.2.1 p.2.2.1 p.2.2.2 := by
  refine continuous_matrix fun i j => ?_
  simp only [QL.uR, Matrix.of_apply]
  split_ifs
  · exact continuous_const
  · exact continuous_const.mul (Q.e.cont.comp ((continuous_apply _).comp (continuous_fst.comp continuous_snd)))
  · exact (continuous_apply _).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  · exact (continuous_apply _).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  · exact continuous_const

theorem continuous_orbitIntegrand (h : n = r + (M + r)) (hM : 0 < M) (hr : 0 < r) {ω : Q.x.Kˣ →* ℂˣ}
    {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) {α : Type} [TopologicalSpace α]
    (f : α → Q.x.G r) (hf : Continuous fun x => (f x).val) (g : α → OrbitVariables Q n r) (hg : Continuous g) :
    Continuous fun x => OrbitIntegrand Q hr Φ (f x).val (g x) := by
  have hu := (continuous_orbitVariables_unipotent Q hM h).comp hg
  have hl : Continuous fun x => Q.ul n (f x).val := by
    refine continuous_matrix fun i j => ?_
    simp only [QL.ul, Matrix.of_apply]
    split_ifs
    · exact hf.matrix_elem _ _
    · exact continuous_const
    · exact continuous_const
  have hn : Continuous fun x => Q.nUp n r r (g x).1 := by
    refine continuous_matrix fun i j => ?_
    simp only [QL.nUp, Matrix.of_apply]
    split_ifs
    · exact continuous_const
    · exact (continuous_apply _).comp (continuous_fst.comp hg)
    · exact continuous_const
  unfold OrbitIntegrand
  refine Continuous.mul ?_ ((Complex.continuous_conj.comp ?_).mul ?_)
  · simp only [← act_mul]
    refine cont_act Q hΦ _ _ ((hu.matrix_mul hl).matrix_mul hn) fun x => ?_
    try simp only [Function.comp_apply]
    show IsUnit (Matrix.det (_ * _ * _))
    rw [uR_eq_big_ut Q h hM, ul_eq_big_ut Q h, nUp_big Q h hM, ← big_mul, ← big_mul, upperTriangularBlocks_mul, upperTriangularBlocks_mul, big_det, det_upperTriangularBlocks]
    simp only [Matrix.mul_one, Matrix.one_mul, det_uK_eq_one, Am_det, mul_one]
    exact (Matrix.isUnit_iff_isUnit_det _).1 (f x).isUnit
  · refine continuous_subtype_val.comp (Q.Dx.cont.comp (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => ?_))
    split_ifs
    · exact hu.matrix_elem i j
    · exact continuous_const
  · exact continuous_subtype_val.comp (Q.Dx.cont.comp ((continuous_apply _).comp (continuous_fst.comp hg)).neg)

end ArtinGaloisProofs.InertUnfolding₂
