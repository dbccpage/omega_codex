import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.SplitMean
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergSmoothing.TestFunctionAverage
import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitMean.IteratedAverages
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitWhittakerFold
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal
open ArtinGaloisProofs.a5x_avg (nG box mu T box_compact nCol_cont nCol_mul nCol_zero ev_unit)

attribute [local instance] bK

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G) {n r : ℕ}

theorem nUp_eq (c : ℕ) (h : r ≤ c) (z : Fin r → Q.x.K) : Q.nUp n r c z = (nG (x := Q.x) n r c h z).val := by
  refine Matrix.ext fun i j => ?_
  change _ = upperUnipotentColumn (x := Q.x) n r c z i j
  simp only [QS.nUp, upperUnipotentColumn, Matrix.of_apply]

theorem unitriangular_det (b : QL.Tri n → Q.x.K) : (Q.uT b).det = 1 := by
  have h : (Q.uT b).BlockTriangular id := fun i j hij => by
    simp only [id_eq] at hij
    simp [QS.uT, hij.ne', not_lt.2 hij.le]
  rw [det_of_isUpperTriangular h]
  simp [QS.uT]

theorem continuous_unitriangular_map : Continuous (Q.uT (n := n)) := by
  refine continuous_matrix fun i j => ?_
  simp only [QS.uT, Matrix.of_apply]
  split_ifs <;> fun_prop

theorem continuous_uT_inv : Continuous fun b : QL.Tri n → Q.x.K => (Q.uT b)⁻¹ := by
  have e : (fun b : QL.Tri n → Q.x.K => (Q.uT b)⁻¹) = fun b => (Q.uT b).adjugate := funext fun b => by
    simp [Matrix.inv_def, unitriangular_det]
  rw [e]
  exact (continuous_unitriangular_map Q).matrix_adjugate

theorem unitriangularCharacter_continuous : Continuous (Q.splitUnipotentCharacter (n := n)) := by
  refine continuous_subtype_val.comp (Q.D.cont.comp (continuous_finsetSum _ fun p _ => ?_))
  split_ifs <;> fun_prop

theorem cont_Test {α : Type} [TopologicalSpace α] {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}
    (hΦ : Q.Test ω Φ) {M : α → Matrix (Fin n) (Fin n) Q.x.K} (hM : Continuous M) (hd : ∀ p, IsUnit (M p).det) :
    Continuous fun p => Φ (M p) := by
  obtain ⟨⟨V, hV, hinv⟩, -, -⟩ := hΦ
  refine continuous_iff_continuousAt.2 fun p => (continuousAt_const (y := Φ (M p))).congr ?_
  have hc : Continuous fun q => (M p)⁻¹ * M q := continuous_const.matrix_mul hM
  filter_upwards [hc.continuousAt.preimage_mem_nhds (by rwa [Matrix.nonsing_inv_mul _ (hd p)])] with q hq
  have := hinv (M p) 1 _ (mem_of_mem_nhds hV) hq (by simp) (by
    rw [Matrix.det_mul]; exact (Matrix.isUnit_nonsing_inv_det _ (hd p)).mul (hd q))
  rwa [inv_one, one_mul, Matrix.mul_nonsing_inv_cancel_left _ _ (hd p), eq_comm] at this

theorem supp [NeZero n] {ι : Type} [TopologicalSpace ι] {ω : Q.x.Kˣ →* ℂˣ}
    {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) {K : Set ι} (hK : IsCompact K)
    (A B : ι → Q.x.G n) (hA : Continuous fun z => (A z).val) (hB : Continuous fun z => (B z).val) :
    ∃ S : Set (QL.Tri n → Q.x.K), IsCompact S ∧
      ∀ z ∈ K, ∀ b, Φ ((A z).val * (Q.uT b)⁻¹ * (B z).val) ≠ 0 → b ∈ S := by
  obtain ⟨-, ⟨C, hC, hCu, hsup⟩, -⟩ := hΦ
  let P : Matrix (Fin n) (Fin n) Q.x.K × ι → Matrix (Fin n) (Fin n) Q.x.K := fun p => (B p.2).val * p.1⁻¹ * (A p.2).val
  have hdet : ∀ p ∈ C ×ˢ K, (P p).det ≠ 0 := fun p hp => by
    simp only [P, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero (B p.2).det_ne_zero (Matrix.isUnit_nonsing_inv_det _ (hCu _ hp.1)).ne_zero)
      (A p.2).det_ne_zero
  have hP : ContinuousOn P (C ×ˢ K) := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    refine ((hB.comp (continuous_snd.comp continuous_subtype_val)).matrix_mul ?_).matrix_mul
      (hA.comp (continuous_snd.comp continuous_subtype_val))
    suffices ContinuousOn (fun p : Matrix (Fin n) (Fin n) Q.x.K × ι => p.1⁻¹) (C ×ˢ K) from
      continuousOn_iff_continuous_domRestrict.1 this
    refine ContinuousOn.congr (f := fun p => (p.1.det)⁻¹ • p.1.adjugate) ?_ fun p _ => by
      simp [Matrix.inv_def, Ring.inverse_eq_inv']
    exact ((continuous_fst.matrix_det).continuousOn.inv₀ fun p hp => (hCu _ hp.1).ne_zero).smul
      continuous_fst.matrix_adjugate.continuousOn
  have h2 : ContinuousOn (fun p => ‖(P p).det‖⁻¹) (C ×ˢ K) :=
    ((continuous_id.matrix_det).comp_continuousOn hP).norm.inv₀ fun p hp => norm_ne_zero_iff.2 (hdet p hp)
  obtain ⟨R, hR⟩ := ((hC.prod hK).image_of_continuousOn h2).bddAbove
  let E : Q.x.K × (Matrix (Fin n) (Fin n) Q.x.K × ι) → QL.Tri n → Q.x.K := fun p t => p.1 * P p.2 t.1.1 t.1.2
  refine ⟨E '' (Metric.closedBall 0 (max 1 R) ×ˢ (C ×ˢ K)), ?_, fun z hz b hne => ?_⟩
  · refine ((isCompact_closedBall _ _).prod (hC.prod hK)).image_of_continuousOn (continuousOn_pi.2 fun t => ?_)
    exact continuous_fst.continuousOn.mul (((continuous_id.matrix_elem t.1.1 t.1.2).comp_continuousOn hP).comp
      continuous_snd.continuousOn fun p hp => hp.2)
  obtain ⟨-, a, ha⟩ := hsup _ hne
  set c := (a : Q.x.K) • ((A z).val * (Q.uT b)⁻¹ * (B z).val) with hc
  have hu : IsUnit (Q.uT b).det := by rw [unitriangular_det]; exact isUnit_one
  have e : Q.uT b = (a : Q.x.K) • P (c, z) := by
    have hi : c⁻¹ = ((a⁻¹ : Q.x.Kˣ) : Q.x.K) • (((B z)⁻¹).val * Q.uT b * ((A z)⁻¹).val) := by
      refine Matrix.inv_eq_right_inv ?_
      simp only [hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc]
      rw [Matrix.mul_assoc _ (B z).val, Units.mul_inv, mul_one, Matrix.nonsing_inv_mul_cancel_right _ _ hu,
        Units.mul_inv, Units.inv_mul, one_smul]
    simp only [P, hi, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul, ← Matrix.mul_assoc,
      one_mul]
    rw [Matrix.mul_assoc, Units.inv_mul, mul_one]
  refine ⟨((a : Q.x.K), (c, z)), ⟨mem_closedBall_zero_iff.2 ?_, ha, hz⟩, funext fun t => ?_⟩
  · have hd := congrArg (fun M => ‖Matrix.det M‖) e
    simp only [unitriangular_det, norm_one, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow] at hd
    have hle : ‖(a : Q.x.K)‖ ^ n ≤ R := by
      rw [eq_inv_of_mul_eq_one_left hd.symm]
      exact hR ⟨(c, z), ⟨ha, hz⟩, rfl⟩
    rcases le_or_gt ‖(a : Q.x.K)‖ 1 with h | h
    · exact h.trans (le_max_left _ _)
    · exact ((le_self_pow₀ h.le (NeZero.ne n)).trans hle).trans (le_max_right _ _)
  · show (a : Q.x.K) * P (c, z) t.1.1 t.1.2 = b t
    rw [← smul_eq_mul, ← Matrix.smul_apply, ← e]
    simp [QS.uT, t.2, t.2.ne]

theorem lvW {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) :
    IsRightInvariantNearOne (x := Q.x) (Q.SplitWhittakerOfTestFunction Φ) := by
  obtain ⟨⟨V, hV, hinv⟩, -, -⟩ := hΦ
  refine ⟨V, hV, fun g₁ g₂ h₁ h₂ k₁ k₂ => ?_⟩
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  dsimp only
  rw [Units.val_mul, Units.val_mul, Matrix.mul_inv_rev,
    show h₁.val⁻¹ * g₁.val⁻¹ * (Q.uT b)⁻¹ * (g₂.val * h₂.val) = h₁.val⁻¹ * (g₁.val⁻¹ * (Q.uT b)⁻¹ * g₂.val) * h₂.val
      by simp only [Matrix.mul_assoc],
    hinv _ _ _ k₁ k₂ ((Matrix.isUnit_iff_isUnit_det _).1 h₁.isUnit) ((Matrix.isUnit_iff_isUnit_det _).1 h₂.isUnit)]

def P (S : AverageSequenceData Q.x r) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (i : ℕ) : Matrix (Fin n) (Fin n) Q.x.K → ℂ := fun s =>
  ∫ z in {z : (Fin r → Q.x.K) × (Fin r → Q.x.K) | ∀ t, ‖z.1 t‖ ≤ (Q.x.q : ℝ) ^ S.l i ∧ ‖z.2 t‖ ≤ (Q.x.q : ℝ) ^ S.l i},
    S.a i z.1 * S.b i z.2 * Φ ((Q.nUp n r (S.j i) z.1)⁻¹ * s * Q.nUp n r (S.j i) z.2)
    ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))

theorem box_eq (l : ℕ) : {z : (Fin r → Q.x.K) × (Fin r → Q.x.K) |
    ∀ t, ‖z.1 t‖ ≤ (Q.x.q : ℝ) ^ l ∧ ‖z.2 t‖ ≤ (Q.x.q : ℝ) ^ l} = box Q.x r l ×ˢ box Q.x r l := by
  ext z; simp [box, forall_and]

theorem test_P (S : AverageSequenceData Q.x r) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) (i : ℕ) :
    Q.Test ω (P Q S Φ i) := by
  refine ArtinGaloisProofs.TestFunctionAverage.test_weightedAverage_split Q (S.hj i) hΦ ?_ ?_ _ _
  · rw [box_eq]; exact (box_compact _).prod (box_compact _)
  · rw [box_eq]; exact (box_compact _).measurableSet.prod (box_compact _).measurableSet

theorem step [NeZero n] (S : AverageSequenceData Q.x r) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}
    (hΦ : Q.Test ω Φ) (i : ℕ) :
    Q.SplitWhittakerOfTestFunction (P Q S Φ i) = O1 Q.D S (O2 Q.D S (Q.SplitWhittakerOfTestFunction Φ) i) i := by
  funext g₁ g₂
  have := Q.D.haar
  have : IsFiniteMeasureOnCompacts Q.splitQuotientMeasure := IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  set j := S.j i
  have hj := S.hj i
  let N : (Fin r → Q.x.K) → Q.x.G n := fun z => nG n r j hj z
  let K := box Q.x r (S.l i) ×ˢ box Q.x r (S.l i)
  have hK : IsCompact K := (box_compact _).prod (box_compact _)
  let A : (Fin r → Q.x.K) × (Fin r → Q.x.K) → Q.x.G n := fun z => (N z.1)⁻¹ * g₁⁻¹
  let B : (Fin r → Q.x.K) × (Fin r → Q.x.K) → Q.x.G n := fun z => g₂ * N z.2
  have hA : Continuous fun z => (A z).val :=
    ((nCol_cont n r j).comp continuous_fst.neg).matrix_mul continuous_const
  have hB : Continuous fun z => (B z).val :=
    continuous_const.matrix_mul ((nCol_cont n r j).comp continuous_snd)
  let f : (QL.Tri n → Q.x.K) → (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ := fun b z =>
    S.a i z.1 * S.b i z.2 * (Φ ((A z).val * (Q.uT b)⁻¹ * (B z).val) * conj (Q.splitUnipotentCharacter b))
  have hf : Continuous (Function.uncurry f) := by
    refine (((S.ca i).comp continuous_snd.fst).mul ((S.cb i).comp continuous_snd.snd)).mul
      ((cont_Test Q hΦ (((hA.comp continuous_snd).matrix_mul ((continuous_uT_inv Q).comp continuous_fst)).matrix_mul
        (hB.comp continuous_snd)) fun p => ?_).mul
        (Complex.continuous_conj.comp ((unitriangularCharacter_continuous Q).comp continuous_fst)))
    rw [Matrix.det_mul, Matrix.det_mul]
    exact (((Matrix.isUnit_iff_isUnit_det _).1 (A p.2).isUnit).mul
      (Matrix.isUnit_nonsing_inv_det _ (by rw [unitriangular_det]; exact isUnit_one))).mul
      ((Matrix.isUnit_iff_isUnit_det _).1 (B p.2).isUnit)
  obtain ⟨U, hU, hsU⟩ := supp Q hΦ hK A B hA hB
  have h1 : Q.SplitWhittakerOfTestFunction (P Q S Φ i) g₁ g₂ = ∫ b, (∫ z in K, f b z ∂(mu Q.D r).prod (mu Q.D r))
      ∂Measure.pi fun _ => Q.splitQuotientMeasure := by
    refine integral_congr_ae (ae_of_all _ fun b => ?_)
    dsimp only [P]
    rw [box_eq, ← integral_mul_const]
    refine setIntegral_congr_fun hK.measurableSet fun z _ => ?_
    simp only [f, A, B, N, nUp_eq Q _ hj, Units.val_mul, Matrix.coe_units_inv, Matrix.mul_assoc, j]
    ring
  rw [h1, integral_integral_swap]
  · have h2 : ∀ z : (Fin r → Q.x.K) × (Fin r → Q.x.K), ∫ b, f b z ∂(Measure.pi fun _ => Q.splitQuotientMeasure) =
        S.a i z.1 * (S.b i z.2 * Q.SplitWhittakerOfTestFunction Φ (g₁ * N z.1) (g₂ * N z.2)) := fun z => by
      rw [← mul_assoc, QS.SplitWhittakerOfTestFunction, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun b => ?_)
      simp only [f, A, B, Units.val_mul, Matrix.coe_units_inv, Matrix.mul_inv_rev]
    simp_rw [h2]
    rw [setIntegral_prod]
    · simp only [O1, O2, T1, T2, T]
      simp_rw [integral_const_mul]
      rfl
    · exact (((S.ca i).comp continuous_fst).mul (((S.cb i).comp continuous_snd).mul
        (continuous_mul_columnUnipotent_pair (lvW Q hΦ) hj hj g₁ g₂))).continuousOn.integrableOn_compact hK
  · rw [← Measure.restrict_univ (μ := Measure.pi fun _ => Q.splitQuotientMeasure), Measure.prod_restrict]
    have : SFinite ((mu Q.D r).prod (mu Q.D r)) := inferInstance
    have : IsFiniteMeasureOnCompacts ((mu Q.D r).prod (mu Q.D r)) := inferInstance
    have : IsFiniteMeasureOnCompacts (Measure.pi fun _ : QL.Tri n => Q.splitQuotientMeasure) := inferInstance
    refine IntegrableOn.of_forall_sdiff_eq_zero (hf.continuousOn.integrableOn_compact (hU.prod hK))
      (MeasurableSet.univ.prod hK.measurableSet) fun p hp => ?_
    by_contra hne
    refine hp.2 ⟨hsU p.2 hp.1.2 p.1 fun h0 => hne ?_, hp.1.2⟩
    simp [Function.uncurry, f, h0]

theorem fold [NeZero n] (S : AverageSequenceData Q.x r) {ω : Q.x.Kˣ →* ℂˣ} (l : List ℕ) :
    ∀ {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}, Q.Test ω Φ →
      Q.SplitWhittakerOfTestFunction (l.foldl (P Q S) Φ) = l.foldl (fun W i => O1 Q.D S (O2 Q.D S W i) i) (Q.SplitWhittakerOfTestFunction Φ) := by
  induction l with
  | nil => intros; rfl
  | cons a l ih => intro Φ h; rw [List.foldl_cons, List.foldl_cons, ih (test_P Q S h a), step Q S h a]

def stp (r' L : ℕ) (lv : ℕ → ℕ) : AverageSequenceData Q.x (r' + 1) where
  j i := r' + 1 + i
  hj i := Nat.le_add_right _ _
  l i := match i with | 0 => L | i + 1 => lv i
  a i z := match i with | 0 => (Q.D.ψ (-(z (Fin.last r'))) : ℂ) | _ + 1 => 1
  b i z := match i with | 0 => (Q.Dm.ψ (-(z (Fin.last r'))) : ℂ) | _ + 1 => 1
  ca i := by
    rcases i with _ | i
    · exact continuous_subtype_val.comp (Q.D.cont.comp (continuous_apply _).neg)
    · exact continuous_const
  cb i := by
    rcases i with _ | i
    · exact continuous_subtype_val.comp (Q.Dm.cont.comp (continuous_apply _).neg)
    · exact continuous_const

theorem main {m r' : ℕ} {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ} (hΦ : Q.Test ω Φ)
    (L : ℕ) (lv : ℕ → ℕ) (g₁ g₂ : Q.x.G (m + 1)) :
    Q.SplitWhittakerOfTestFunction (Q.natPhi (m + 1) (r' + 1) lv (Q.latAvg (m + 1) r' L Φ)) g₁ g₂ =
      splitWhittakerAverage Q.D Q.Dm (m + 1) r' L lv (Q.SplitWhittakerOfTestFunction Φ) g₁ g₂ := by
  set S := stp Q r' L lv
  set d := m + 1 - (r' + 1) - 1
  have e1 : Q.natPhi (m + 1) (r' + 1) lv (Q.latAvg (m + 1) r' L Φ) = (List.range (d + 1)).foldl (P Q S) Φ := by
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    have a0 : Q.latAvg (m + 1) r' L Φ = P Q S Φ 0 := by
      funext s
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show _ = (Q.D.ψ _ : ℂ) * (Q.Dm.ψ _ : ℂ) * _
      rw [Q.hDm.1, AddChar.inv_apply, neg_neg, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, neg_add_eq_sub]
      rfl
    rw [a0, QS.natPhi]
    congr 1
    funext Ψ i s
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show _ = (1 : ℂ) * 1 * _
    rw [one_mul, one_mul, show S.j (i + 1) = r' + 1 + 1 + i by simp [S, stp]; omega]
  rw [e1, fold Q S _ hΦ, both _ (lvW Q hΦ), foldl_fst_apply]
  have k : ∀ (E : LocalCorrespondence.Ms Q.x) (hE : E.dx = Q.D.dx) (w : ℕ → (Fin (r' + 1) → Q.x.K) → ℂ)
      (_ : ∀ z, w 0 z = (E.ψ (-(z (Fin.last r'))) : ℂ)) (_ : ∀ i z, w (i + 1) z = 1) (W : Q.x.G (m + 1) → ℂ),
      (List.range (d + 1)).foldl (fun V i => T Q.D (m + 1) (r' + 1) (S.j i) (S.hj i) (S.l i) (w i) V) W =
        iteratedColumnAverage E (m + 1) (r' + 1) lv (twistedColumnAverage E (m + 1) r' L W) := by
    intro E hE w w0 w1 W
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, iteratedColumnAverage]
    congr 1
    · funext V i g
      rw [columnAverage, hE]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show _ * V _ = _
      rw [w1, one_mul, ← ev_unit V, show r' + 1 + 1 + i = S.j (i + 1) by simp [S, stp]; omega]
      rfl
    · funext g
      rw [twistedColumnAverage, hE]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show _ * W _ = _
      rw [w0, ← ev_unit W]
      rfl
  refine (congrFun (k Q.D rfl S.a (fun _ => rfl) (fun _ _ => rfl) _) g₁).trans ?_
  unfold splitWhittakerAverage
  congr 2
  funext p
  rw [foldl_snd_apply]
  exact congrFun (k Q.Dm Q.hDm.2 S.b (fun _ => rfl) (fun _ _ => rfl) _) g₂

end ArtinGaloisProofs.SplitWhittakerFold

theorem ArtinGalois.EllipticWhittakerLocal.splitWhittakerOfAverageAllFields_holds : ArtinGalois.EllipticWhittakerLocal.SplitWhittakerOfAverageAllFields := by
  unfold ArtinGalois.EllipticWhittakerLocal.SplitWhittakerOfAverageAllFields
  intro F k _ _ _ _ _ G m r' _ Q ω Φ hΦ L lv g₁ g₂
  exact ArtinGaloisProofs.SplitWhittakerFold.main Q hΦ L lv g₁ g₂
