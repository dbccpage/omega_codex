import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.FoldingSteps
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.UnitriangularEntries
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.RightInvarianceSupport
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL ArtinGaloisProofs.InertUnramifiedVector

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r : ℕ}

theorem ul_mul_apply_of_lt (h : r ≤ n) (a : Matrix (Fin r) (Fin r) Q.x.K) (B : Matrix (Fin n) (Fin n) Q.x.K) (i j : Fin n)
    (hi : i.val < r) : (Q.ul n a * B) i j = ∑ l : Fin r, a ⟨i, hi⟩ l * B (Fin.castLE h l) j := by
  rw [Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ (fun l hl => ?_) fun l => ?_
  · have hl' : ¬ l.val < r := fun c => hl ⟨⟨l, c⟩, rfl⟩
    have hne : i ≠ l := fun e => hl' (e ▸ hi)
    simp [QL.ul, hl', hne]
  · simp [QL.ul, hi]

theorem ul_mul_apply_of_not_lt (a : Matrix (Fin r) (Fin r) Q.x.K) (B : Matrix (Fin n) (Fin n) Q.x.K) (i j : Fin n)
    (hi : ¬ i.val < r) : (Q.ul n a * B) i j = B i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [QL.ul, hi]
  · intro l _ hl; simp [QL.ul, hi, Ne.symm hl]
  · simp

theorem upperLeftEmbedding_map_mul (h : r ≤ n) (a b : Matrix (Fin r) (Fin r) Q.x.K) : Q.ul n (a * b) = Q.ul n a * Q.ul n b := by
  ext i j
  by_cases hi : i.val < r
  · rw [ul_mul_apply_of_lt Q h a _ i j hi]
    by_cases hj : j.val < r
    · simp [QL.ul, hi, hj, Matrix.mul_apply]
    · have hne : i ≠ j := fun e => hj (e ▸ hi)
      have hne' : ∀ l : Fin r, Fin.castLE h l ≠ j := fun l e => hj (e ▸ l.isLt)
      simp [QL.ul, hj, hne, hne']
  · rw [ul_mul_apply_of_not_lt Q a _ i j hi]
    simp [QL.ul, hi]

theorem upperLeftEmbedding_map_one : Q.ul n (1 : Matrix (Fin r) (Fin r) Q.x.K) = 1 := by
  ext i j
  by_cases h : i.val < r ∧ j.val < r
  · simp [QL.ul, h.1, h.2, Matrix.one_apply, Fin.ext_iff]
  · simp only [QL.ul, Matrix.of_apply, dif_neg h, Matrix.one_apply]

theorem det_ul_ne_zero (h : r ≤ n) (a : Matrix (Fin r) (Fin r) Q.x.K) (ha : a.det ≠ 0) : (Q.ul n a).det ≠ 0 := by
  intro e
  have e1 := congrArg Matrix.det (upperLeftEmbedding_map_mul Q h a a⁻¹)
  rw [Matrix.mul_nonsing_inv a (isUnit_iff_ne_zero.2 ha), upperLeftEmbedding_map_one, det_one, det_mul, e, zero_mul] at e1
  exact one_ne_zero e1

theorem det_lrU (b : Tri (n - r) → Q.y.K) : (Q.lrU n r b).det = 1 := by
  have ht : (Q.lrU n r b).BlockTriangular id := fun i j (h : j < i) => by
    have hn : ¬ (r ≤ i.val ∧ r ≤ j.val ∧ i.val < j.val) := fun c => by
      have h' : j.val < i.val := h
      omega
    simp [QL.lrU, h.ne', h.not_gt]
  rw [det_of_upperTriangular ht]
  exact Finset.prod_eq_one fun i _ => by simp [QL.lrU]

theorem continuous_ul : Continuous fun a : Matrix (Fin r) (Fin r) Q.x.K => Q.ul n a := by
  refine continuous_matrix fun i j => ?_
  by_cases h : i.val < r ∧ j.val < r
  · simp only [QL.ul, Matrix.of_apply, dif_pos h]
    exact continuous_id.matrix_elem _ _
  · simp only [QL.ul, Matrix.of_apply, dif_neg h]
    exact continuous_const

theorem act_mul (s g p : Matrix (Fin n) (Fin n) Q.x.K) : Q.act s (g * p) = Q.act (Q.act s g) p := by
  simp only [QL.act, Matrix.mul_inv_rev, conjMatrix_mul₄, Matrix.mul_assoc]

def blk (h : r ≤ n) (s : Matrix (Fin n) (Fin n) Q.x.K) : Matrix (Fin r) (Fin r) Q.x.K :=
  s.submatrix (Fin.castLE h) (Fin.castLE h)

theorem blk_act (h : r ≤ n) (a : Matrix (Fin r) (Fin r) Q.x.K) (ha : a.det ≠ 0)
    (X : Fin (n - r) → Fin r → Q.y.K) (b : Tri (n - r) → Q.y.K) :
    a * blk Q h (Q.act (Q.sX n r X) (Q.lrU n r b * Q.ul n a)) = Q.entrywiseConjugate a := by
  have hg : IsUnit (Q.lrU n r b * Q.ul n a).det := by
    rw [det_mul, det_lrU, one_mul]
    exact isUnit_iff_ne_zero.2 (det_ul_ne_zero Q h a ha)
  have e : (Q.lrU n r b * Q.ul n a) * Q.act (Q.sX n r X) (Q.lrU n r b * Q.ul n a) =
      Q.sX n r X * Q.entrywiseConjugate (Q.lrU n r b * Q.ul n a) := by
    simp only [QL.act, ← Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hg, Matrix.one_mul]
  generalize Q.act (Q.sX n r X) (Q.lrU n r b * Q.ul n a) = s at e ⊢
  refine Matrix.ext fun i j => ?_
  have hi : (Fin.castLE h i).val < r := i.isLt
  have hj : (Fin.castLE h j).val < r := j.isLt
  have hni : ¬ r ≤ (Fin.castLE h i).val := by omega
  have hU : ∀ B : Matrix (Fin n) (Fin n) Q.x.K, ∀ l, (Q.lrU n r b * B) (Fin.castLE h i) l = B (Fin.castLE h i) l := by
    intro B l
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE h i)]
    · simp [QL.lrU]
    · intro c _ hc; simp [QL.lrU, Ne.symm hc, hni]
    · simp
  have hX : ∀ B : Matrix (Fin n) (Fin n) Q.x.K, ∀ l, (Q.sX n r X * B) (Fin.castLE h i) l = B (Fin.castLE h i) l := by
    intro B l
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE h i)]
    · simp [QL.sX]
    · intro c _ hc; simp [QL.sX, Ne.symm hc, hni]
    · simp
  have e' := congrFun (congrFun e (Fin.castLE h i)) (Fin.castLE h j)
  rw [Matrix.mul_assoc, hU, hX, conjMatrix_apply, hU, ul_mul_apply_of_lt Q h a _ _ _ hi] at e'
  rw [conjMatrix_apply, Matrix.mul_apply]
  simpa [blk, QL.ul] using e'

theorem norm_det_near (r : ℕ) :
    {p : Matrix (Fin r) (Fin r) Q.x.K | ‖p.det‖ = 1} ∈ 𝓝 1 := by
  have hc : Continuous fun p : Matrix (Fin r) (Fin r) Q.x.K => p.det := continuous_id.matrix_det
  refine mem_of_superset (hc.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one)) fun p hp => ?_
  have hp' : ‖p.det - 1‖ < 1 := by simpa [dist_eq_norm] using hp
  have h1 : ‖p.det‖ ≤ 1 := by
    have := SymplecticTransfer.norm_add_le_of_le_local (r := 1) hp'.le (le_of_eq norm_one)
    simpa using this
  refine le_antisymm h1 (not_lt.1 fun hl => ?_)
  have := SymplecticTransfer.norm_add_lt_of_lt_local (r := 1) hl (show ‖-(p.det - 1)‖ < 1 by rwa [norm_neg])
  simp at this

theorem exists_nat (S : Matrix (Fin r) (Fin r) Q.x.K) (hS : S.det ≠ 0) :
    ∃ t : ℕ, ((1 + S) + (t : Q.x.K) • (Q.δv • (1 - S))).det ≠ 0 := by
  haveI : CharZero Q.x.K := charZero_of_injective_algebraMap (algebraMap k Q.x.K).injective
  by_contra hc
  push_neg at hc
  let A : Matrix (Fin r) (Fin r) Q.x.K := 1 + S
  let B : Matrix (Fin r) (Fin r) Q.x.K := Q.δv • (1 - S)
  let P : Polynomial Q.x.K := (A.map Polynomial.C + (Polynomial.X : Polynomial Q.x.K) • B.map Polynomial.C).det
  have hev : ∀ t, P.eval t = (A + t • B).det := by
    intro t
    change Polynomial.evalRingHom t (Matrix.det _) = _
    rw [RingHom.map_det]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp
    exact mul_comm _ _
  have hP : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P
      ((Set.infinite_range_of_injective (Nat.cast_injective (R := Q.x.K))).mono ?_)
    rintro _ ⟨t, rfl⟩
    exact (hev _).trans (hc t)
  have h2 := hev (-Q.δv⁻¹)
  rw [hP, Polynomial.eval_zero] at h2
  have e : A + (-Q.δv⁻¹) • B = (2 : Q.x.K) • S := by
    simp only [A, B, smul_smul, neg_mul, inv_mul_cancel₀ (δv_ne Q)]
    module
  rw [e, det_smul] at h2
  exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hS h2.symm

def cM (t : ℕ) (S : Matrix (Fin r) (Fin r) Q.x.K) : Matrix (Fin r) (Fin r) Q.x.K :=
  (1 + Q.entrywiseConjugate S) + (t : Q.x.K) • (Q.δv • (1 - Q.entrywiseConjugate S))

theorem barM_cM (t : ℕ) (S : Matrix (Fin r) (Fin r) Q.x.K) (hS : S * Q.entrywiseConjugate S = 1) :
    Q.entrywiseConjugate (cM Q t S) = cM Q t S * S := by
  have h' : Q.entrywiseConjugate S * S = 1 := mul_eq_one_comm.1 hS
  have e1 : cM Q t S * S = (S + 1) + (t : Q.x.K) • (Q.δv • (S - 1)) := by
    simp only [cM, Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, h']
  rw [e1]
  refine Matrix.ext fun i j => ?_
  by_cases hij : i = j <;>
    simp [conjMatrix_apply, cM, hij, σσ, σδ] <;> ring

theorem cM_cont (t : ℕ) : Continuous fun S : Matrix (Fin r) (Fin r) Q.x.K => cM Q t S := by
  have hb : Continuous fun S : Matrix (Fin r) (Fin r) Q.x.K => Q.entrywiseConjugate S := continuous_id.matrix_map Q.cont
  exact (continuous_const.add hb).add (((continuous_const.sub hb).const_smul Q.δv).const_smul (t : Q.x.K))

theorem cover (M : Set (Matrix (Fin r) (Fin r) Q.x.K)) (hM : IsCompact M) :
    ∃ C : Set (Matrix (Fin r) (Fin r) Q.x.K), IsCompact C ∧ (∀ c ∈ C, c.det ≠ 0) ∧
      ∀ a : Q.x.G r, ∀ S ∈ M, a.val * S = Q.entrywiseConjugate a.val → ∃ h : Q.y.G r, ∃ c ∈ C, a.val = Q.up h.val * c := by
  have hb : Continuous fun S : Matrix (Fin r) (Fin r) Q.x.K => Q.entrywiseConjugate S := continuous_id.matrix_map Q.cont
  have hN : IsCompact (M ∩ {S | S * Q.entrywiseConjugate S = 1}) :=
    hM.inter_right (isClosed_eq (continuous_id.matrix_mul hb) continuous_const)
  have hd : ∀ t, Continuous fun S : Matrix (Fin r) (Fin r) Q.x.K => ‖(cM Q t S).det‖ :=
    fun t => (cM_cont Q t).matrix_det.norm
  obtain ⟨s, hs⟩ := hN.elim_finite_subcover
    (fun p : ℕ × ℕ => {S | 1 / ((p.2 : ℝ) + 1) < ‖(cM Q p.1 S).det‖})
    (fun p => isOpen_lt continuous_const (hd _)) (fun S hS => by
      have h1 : S * Q.entrywiseConjugate S = 1 := hS.2
      have h0 : (Q.entrywiseConjugate S).det ≠ 0 := fun e => one_ne_zero (α := Q.x.K) (by
        have := congrArg Matrix.det h1
        rwa [det_mul, e, mul_zero, det_one, eq_comm] at this)
      obtain ⟨t, ht⟩ := exists_nat Q _ h0
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (norm_pos_iff.2 ht)
      exact Set.mem_iUnion.2 ⟨(t, j), hj⟩)
  refine ⟨⋃ p ∈ s, (fun S => cM Q p.1 S) '' ((M ∩ {S | S * Q.entrywiseConjugate S = 1}) ∩
      {S | 1 / ((p.2 : ℝ) + 1) ≤ ‖(cM Q p.1 S).det‖}), ?_, ?_, ?_⟩
  · exact s.isCompact_biUnion fun p _ =>
      (hN.inter_right (isClosed_le continuous_const (hd _))).image (cM_cont Q _)
  · intro c hc
    obtain ⟨p, _, S, hS, rfl⟩ := Set.mem_iUnion₂.1 hc
    exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hS.2)
  intro a S hS e
  have hu : IsUnit a.val := a.isUnit
  have e2 : S * Q.entrywiseConjugate S = 1 := by
    refine hu.mul_left_cancel ?_
    rw [← Matrix.mul_assoc, e, Matrix.mul_one]
    have := congrArg Q.entrywiseConjugate e
    rwa [conjMatrix_mul₄, conjMatrix_conjMatrix] at this
  obtain ⟨p, hp, hp'⟩ := Set.mem_iUnion₂.1 (hs ⟨hS, e2⟩)
  have hp' : 1 / ((p.2 : ℝ) + 1) < ‖(cM Q p.1 S).det‖ := hp'
  set c := cM Q p.1 S with hc
  have hcu : IsUnit c.det := isUnit_iff_ne_zero.2 (norm_pos_iff.1 (lt_trans (by positivity) hp'))
  set h0 := a.val * c⁻¹ with h0d
  have hh : h0 * c = a.val := by rw [h0d, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hcu, Matrix.mul_one]
  have hfix : Q.entrywiseConjugate h0 = h0 := by
    have h1 := congrArg Q.entrywiseConjugate hh
    rw [conjMatrix_mul₄, hc, barM_cM Q _ _ e2, ← hc, ← e, ← Matrix.mul_assoc] at h1
    have h2 := congrArg (fun A => A * Q.entrywiseConjugate S) h1
    simp only [Matrix.mul_assoc, e2, Matrix.mul_one] at h2
    conv_lhs => rw [← Matrix.mul_one (Q.entrywiseConjugate h0), ← Matrix.mul_nonsing_inv _ hcu, ← Matrix.mul_assoc, h2]
  have hr : ∀ i j, ∃ y, Q.e.f y = h0 i j := fun i j => (Q.fix _).1 (congrFun (congrFun hfix i) j)
  choose f hf using hr
  have hup : Q.up (Matrix.of f) = h0 := Matrix.ext hf
  have hdet : (Matrix.of f).det ≠ 0 := by
    intro e0
    have e1 : (Q.up (Matrix.of f)).det = 0 := by
      rw [QL.up, ← RingHom.mapMatrix_apply, ← RingHom.map_det, e0, map_zero]
    rw [hup] at e1
    have := congrArg Matrix.det hh
    rw [det_mul, e1, zero_mul] at this
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero this.symm
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of f) hdet, c,
    Set.mem_iUnion₂.2 ⟨p, hp, S, ⟨⟨hS, e2⟩, hp'.le⟩, rfl⟩, ?_⟩
  change a.val = Q.up (Matrix.of f) * c
  rw [hup, hh]

theorem main : OrbitalFamilySmoothSupport (F := F) (k := k) := by
  intro G m r' hr Q ω Φ hT
  obtain ⟨_, ⟨V, hV, hinv⟩, hcpt, _⟩ := hT
  have hle : r' + 1 ≤ m + 1 := by omega
  have hbc : Continuous fun s : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K => blk Q hle s :=
    continuous_id.matrix_submatrix _ _
  obtain ⟨C, hC, hC0, hCa⟩ := cover Q _ (hcpt.isCompact.image hbc)
  refine ⟨C, (fun p => Q.ul (m + 1) p) ⁻¹' V ∩ {p | ‖p.det‖ = 1}, hC, hC0,
    inter_mem ((continuous_ul Q).continuousAt.preimage_mem_nhds (by rwa [upperLeftEmbedding_map_one])) (norm_det_near Q _), ?_, ?_⟩
  · rintro a p ⟨hp, hp1 : ‖p.val.det‖ = 1⟩
    unfold QL.InertPartialOrbitalIntegral
    rw [Units.val_mul, det_mul, norm_mul, hp1, mul_one, upperLeftEmbedding_map_mul Q hle]
    simp only [← Matrix.mul_assoc, act_mul Q _ _ (Q.ul (m + 1) p.val), hinv _ _ hp]
  · intro a ha
    have : ∃ (X : Fin (m + 1 - (r' + 1)) → Fin (r' + 1) → Q.y.K) (b : Tri (m + 1 - (r' + 1)) → Q.y.K),
        Φ (Q.act (Q.sX (m + 1) (r' + 1) X) (Q.lrU (m + 1) (r' + 1) b * Q.ul (m + 1) a.val)) ≠ 0 := by
      by_contra hc
      push_neg at hc
      refine ha (funext fun xr => ?_)
      unfold QL.InertPartialOrbitalIntegral
      simp only [hc, zero_mul, integral_zero, mul_zero, Pi.zero_apply]
    obtain ⟨X, b, hXb⟩ := this
    exact hCa a _ (Set.mem_image_of_mem _ (subset_tsupport _ hXb))
      (blk_act Q hle a.val ((Matrix.isUnit_iff_isUnit_det _).1 a.isUnit).ne_zero X b)

end ArtinGaloisProofs.RightInvarianceSupport

theorem ArtinGalois.EllipticWhittakerLocal.orbitalFamilySupportAllFields_holds : ArtinGalois.EllipticWhittakerLocal.OrbitalFamilySupportAllFields := by
  unfold ArtinGalois.EllipticWhittakerLocal.OrbitalFamilySupportAllFields
  intro F k _ _ _ _ _
  exact ArtinGaloisProofs.RightInvarianceSupport.main
