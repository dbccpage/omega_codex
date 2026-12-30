import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.LatticeAverages
import Gln.Functoriality.SmallRank.LocalFields.Completions.Extensions
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.TestFunctionAverage
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

theorem columnUnipotent_mul₂ {K : Type} [Field K] {n r c : ℕ} (hc : r ≤ c)
    (N : (Fin r → K) → Matrix (Fin n) (Fin n) K)
    (hN : ∀ z i j, N z i j = if i = j then 1 else if h : j.val = c ∧ i.val < r then z ⟨i.val, h.2⟩ else 0)
    (z w : Fin r → K) : N z * N w = N (z + w) := by
  have e : ∀ z, N z = 1 + (Matrix.of fun (i j : Fin n) =>
      if h : j.val = c ∧ i.val < r then z ⟨i.val, h.2⟩ else 0) := by
    intro z
    ext i j
    rw [hN, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, if_pos rfl, dif_neg (by omega), add_zero]
    · simp [h]
  rw [e, e, e, mul_add, mul_one, add_mul, one_mul]
  have z0 : (Matrix.of fun (i j : Fin n) => if h : j.val = c ∧ i.val < r then z ⟨i.val, h.2⟩ else 0) *
      (Matrix.of fun (i j : Fin n) => if h : j.val = c ∧ i.val < r then w ⟨i.val, h.2⟩ else 0) = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    simp only [Matrix.of_apply]
    by_cases h1 : l.val = c ∧ i.val < r
    · rw [dif_neg (c := j.val = c ∧ l.val < r) (by omega), mul_zero]
    · rw [dif_neg h1, zero_mul]
  rw [z0, add_zero]
  ext i j
  simp only [Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
  split_ifs <;> ring

theorem columnUnipotent_zero₃ {K : Type} [Field K] {n r c : ℕ}
    (N : (Fin r → K) → Matrix (Fin n) (Fin n) K)
    (hN : ∀ z i j, N z i j = if i = j then 1 else if h : j.val = c ∧ i.val < r then z ⟨i.val, h.2⟩ else 0) :
    N 0 = 1 := by
  ext i j
  rw [hN, Matrix.one_apply]
  split_ifs <;> simp

theorem columnUnipotent_inv₂ {K : Type} [Field K] {n r c : ℕ} (hc : r ≤ c)
    (N : (Fin r → K) → Matrix (Fin n) (Fin n) K)
    (hN : ∀ z i j, N z i j = if i = j then 1 else if h : j.val = c ∧ i.val < r then z ⟨i.val, h.2⟩ else 0)
    (z : Fin r → K) : (N z)⁻¹ = N (-z) ∧ N z * N (-z) = 1 ∧ N (-z) * N z = 1 := by
  have h1 : N z * N (-z) = 1 := by rw [columnUnipotent_mul₂ hc N hN, add_neg_cancel, columnUnipotent_zero₃ N hN]
  have h2 : N (-z) * N z = 1 := by rw [columnUnipotent_mul₂ hc N hN, neg_add_cancel, columnUnipotent_zero₃ N hN]
  exact ⟨Matrix.inv_eq_right_inv h1, h1, h2⟩

theorem continuous_columnUnipotent₆ {K : Type} [Field K] [TopologicalSpace K] {n r c : ℕ}
    (N : (Fin r → K) → Matrix (Fin n) (Fin n) K)
    (hN : ∀ z i j, N z i j = if i = j then 1 else if h : j.val = c ∧ i.val < r then z ⟨i.val, h.2⟩ else 0) :
    Continuous N := by
  refine continuous_matrix fun i j => ?_
  simp only [hN]
  by_cases h : i = j
  · simp only [if_pos h]; exact continuous_const
  · simp only [if_neg h]
    by_cases h' : j.val = c ∧ i.val < r
    · simp only [dif_pos h']; exact continuous_apply _
    · simp only [dif_neg h']; exact continuous_const

theorem box_cpt {x : LocalCorrespondence.LF} (r : ℕ) (R : ℝ) : IsCompact {z : Fin r → x.K | ∀ i, ‖z i‖ ≤ R} :=
  Metric.isCompact_of_isClosed_isBounded
    (by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le (continuous_apply i).norm continuous_const)
    ((Metric.isBounded_closedBall (x := (0 : Fin r → x.K)) (r := max R 0)).subset fun z hz =>
      mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i =>
        (hz i).trans (le_max_left _ _)))

theorem box_meas {x : LocalCorrespondence.LF} (r : ℕ) (R : ℝ) : MeasurableSet {z : Fin r → x.K | ∀ i, ‖z i‖ ≤ R} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i).norm measurable_const

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

section inert
variable (Q : QL G) {n : ℕ}

theorem σσ (a : Q.x.K) : Q.σ (Q.σ a) = a :=
  WeilDeligneTheory.F.dense_ext (f := fun a => Q.σ (Q.σ a)) (g := id) (Q.cont.comp Q.cont) continuous_id
    (fun a => by simp only [Q.ext, G.c.inv, id_eq]) a

theorem bar_mul (A B : Matrix (Fin n) (Fin n) Q.x.K) : Q.entrywiseConjugate (A * B) = Q.entrywiseConjugate A * Q.entrywiseConjugate B := Matrix.map_mul
theorem bar_one : Q.entrywiseConjugate (1 : Matrix (Fin n) (Fin n) Q.x.K) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem bar_bar (A : Matrix (Fin n) (Fin n) Q.x.K) : Q.entrywiseConjugate (Q.entrywiseConjugate A) = A := Matrix.ext fun _ _ => σσ Q _

theorem act_mul (s g h : Matrix (Fin n) (Fin n) Q.x.K) : Q.act (Q.act s g) h = Q.act s (g * h) := by
  simp only [QL.act, bar_mul, Matrix.mul_inv_rev, Matrix.mul_assoc]

theorem act_one (s : Matrix (Fin n) (Fin n) Q.x.K) : Q.act s 1 = s := by
  simp only [QL.act, bar_one, inv_one, one_mul, mul_one]

theorem act_mem_symmetricSpace₆ {s g : Matrix (Fin n) (Fin n) Q.x.K} (hg : g⁻¹ * g = 1) (h : Q.InLocalSymmetricSpace s) : Q.InLocalSymmetricSpace (Q.act s g) := by
  have hb : Q.entrywiseConjugate g * Q.entrywiseConjugate g⁻¹ = 1 := by rw [← bar_mul, mul_eq_one_comm.1 hg, bar_one]
  unfold QL.InLocalSymmetricSpace QL.act at *
  rw [bar_mul, bar_mul, bar_bar]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Q.entrywiseConjugate g), hb, Matrix.one_mul, ← Matrix.mul_assoc s, h, Matrix.one_mul, hg]

theorem test_weightedAverage_inert {r c : ℕ} (hc : r ≤ c) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}
    (hΦ : Q.Test ω Φ) {K : Set (Fin r → Q.x.K)} (hK : IsCompact K) (hKm : MeasurableSet K) (φ : (Fin r → Q.x.K) → ℂ)
    (μ : Measure (Fin r → Q.x.K)) :
    Q.Test ω (fun s => ∫ z in K, φ z * Φ (Q.act s (Q.nUp n r c z)) ∂μ) := by
  have hN : ∀ z i j, Q.nUp n r c z i j = if i = j then 1 else if h : j.val = c ∧ i.val < r then z ⟨i.val, h.2⟩ else 0 :=
    fun _ _ _ => rfl
  have hi := columnUnipotent_inv₂ hc _ hN
  have hct : Continuous (Q.nUp n r c) := continuous_columnUnipotent₆ _ hN
  obtain ⟨h0, ⟨V, hV, hinv⟩, hcs, hz⟩ := hΦ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    refine setIntegral_eq_zero_of_forall_eq_zero fun z _ => ?_
    rw [h0 _ fun h => hs ?_, mul_zero]
    have := act_mem_symmetricSpace₆ Q (g := Q.nUp n r c (-z)) (by rw [(hi (-z)).1, neg_neg, (hi z).2.1]) h
    rwa [act_mul, (hi z).2.1, act_one] at this
  · have f : Continuous fun p : Matrix (Fin n) (Fin n) Q.x.K × (Fin r → Q.x.K) =>
        Q.nUp n r c (-p.2) * p.1 * Q.nUp n r c p.2 :=
      ((hct.comp continuous_snd.neg).matrix_mul continuous_fst).matrix_mul (hct.comp continuous_snd)
    have ev := hK.eventually_forall_of_forall_eventually
      (x₀ := (1 : Matrix (Fin n) (Fin n) Q.x.K))
      (P := fun v z => Q.nUp n r c (-z) * v * Q.nUp n r c z ∈ V) fun z _ =>
        f.continuousAt.preimage_mem_nhds (by
          show V ∈ 𝓝 (Q.nUp n r c (-z) * 1 * Q.nUp n r c z)
          rwa [mul_one, (hi z).2.2])
    refine ⟨_, ev, fun s g hg => setIntegral_congr_fun hKm fun z hzK => ?_⟩
    rw [← hinv (Q.act s (Q.nUp n r c z)) _ (hg z hzK), act_mul, act_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      (hi z).2.1, one_mul]
  · refine HasCompactSupport.intro ((hcs.isCompact.prod hK).image (f := fun p : Matrix (Fin n) (Fin n) Q.x.K × (Fin r → Q.x.K) =>
      Q.act p.1 (Q.nUp n r c (-p.2))) ?_) fun s hs => setIntegral_eq_zero_of_forall_eq_zero fun z hzK => ?_
    · have : Continuous fun p : Matrix (Fin n) (Fin n) Q.x.K × (Fin r → Q.x.K) =>
          Q.nUp n r c p.2 * p.1 * Q.entrywiseConjugate (Q.nUp n r c (-p.2)) :=
        ((hct.comp continuous_snd).matrix_mul continuous_fst).matrix_mul
          ((hct.comp continuous_snd.neg).matrix_map Q.cont)
      refine this.congr fun p => ?_
      simp only [QL.act, (hi (-p.2)).1, neg_neg]
    · by_contra hne
      refine hs ⟨(Q.act s (Q.nUp n r c z), z), ⟨subset_tsupport _ ?_, hzK⟩, ?_⟩
      · exact fun e => hne (by rw [e, mul_zero])
      · simp only [act_mul, (hi z).2.1, act_one]
  · intro a s
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show φ z * Φ (Q.act (Q.act s ((a : Q.x.K) • 1)) (Q.nUp n r c z)) = _
    rw [act_mul, Matrix.smul_mul, one_mul, ← mul_one (Q.nUp n r c z), ← Matrix.mul_smul, ← act_mul, hz]
    ring

theorem foldI {α : Type} (P : α → Prop) (g : α → ℕ → α) (h : ∀ a i, P a → P (g a i)) :
    ∀ (l : List ℕ) (a : α), P a → P (l.foldl g a)
  | [], _, ha => ha
  | i :: l, a, ha => foldI P g h l _ (h a i ha)

theorem testFunction_average_inert : TestAvgISt (F := F) (k := k) := by
  intro G Q m r' ω Φ hΦ L lv
  refine foldI (Q.Test ω) _ (fun Ψ i hΨ => ?_) _ _ ?_
  · have h := test_weightedAverage_inert Q (r := r' + 1) (c := r' + 1 + 1 + i) (by omega) hΨ
      (box_cpt (x := Q.x) (r' + 1) ((Q.x.q : ℝ) ^ lv i)) (box_meas (x := Q.x) _ _) (fun _ => 1) (Measure.pi fun _ => Q.Dx.dx)
    simp only [one_mul] at h
    exact h
  · exact test_weightedAverage_inert Q le_rfl hΦ (box_cpt (x := Q.x) (r' + 1) _) (box_meas (x := Q.x) _ _) (fun z => (Q.Dx.ψ (-(z (Fin.last r'))) : ℂ))
      (Measure.pi fun _ => Q.Dx.dx)

end inert

section split
variable (Q : QS G) {n : ℕ}

theorem test_weightedAverage_split {r c : ℕ} (hc : r ≤ c) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}
    (hΦ : Q.Test ω Φ) {K : Set ((Fin r → Q.x.K) × (Fin r → Q.x.K))} (hK : IsCompact K) (hKm : MeasurableSet K)
    (φ : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ) (μ : Measure ((Fin r → Q.x.K) × (Fin r → Q.x.K))) :
    Q.Test ω (fun s => ∫ z in K, φ z * Φ ((Q.nUp n r c z.1)⁻¹ * s * Q.nUp n r c z.2) ∂μ) := by
  have hN : ∀ z i j, Q.nUp n r c z i j = if i = j then 1 else if h : j.val = c ∧ i.val < r then z ⟨i.val, h.2⟩ else 0 :=
    fun _ _ _ => rfl
  have hi := columnUnipotent_inv₂ hc _ hN
  have hct : Continuous (Q.nUp n r c) := continuous_columnUnipotent₆ _ hN
  have hu : ∀ z, IsUnit (Q.nUp n r c z).det := fun z => Matrix.isUnit_det_of_right_inverse (hi z).2.1
  obtain ⟨⟨V, hV, hinv⟩, ⟨C, hC, hCu, hsup⟩, hz⟩ := hΦ
  refine ⟨?_, ?_, ?_⟩
  · have f : Continuous fun p : Matrix (Fin n) (Fin n) Q.x.K × (Fin r → Q.x.K) =>
        Q.nUp n r c (-p.2) * p.1 * Q.nUp n r c p.2 :=
      ((hct.comp continuous_snd.neg).matrix_mul continuous_fst).matrix_mul (hct.comp continuous_snd)
    have ev : ∀ S : Set (Fin r → Q.x.K), IsCompact S →
        ∀ᶠ v in 𝓝 (1 : Matrix (Fin n) (Fin n) Q.x.K), ∀ z ∈ S, Q.nUp n r c (-z) * v * Q.nUp n r c z ∈ V :=
      fun S hS => hS.eventually_forall_of_forall_eventually
        (P := fun v z => Q.nUp n r c (-z) * v * Q.nUp n r c z ∈ V) fun z _ =>
          f.continuousAt.preimage_mem_nhds (by
            show V ∈ 𝓝 (Q.nUp n r c (-z) * 1 * Q.nUp n r c z)
            rwa [mul_one, (hi z).2.2])
    have ev' := ev _ ((hK.image continuous_fst).union (hK.image continuous_snd))
    refine ⟨_, ev', fun s g₁ g₂ h₁ h₂ u₁ u₂ => setIntegral_congr_fun hKm fun z hzK => ?_⟩
    have d : ∀ (w : Fin r → Q.x.K) (g : Matrix (Fin n) (Fin n) Q.x.K), IsUnit g.det →
        IsUnit (Q.nUp n r c (-w) * g * Q.nUp n r c w).det := fun w g hg => by
      rw [Matrix.det_mul, Matrix.det_mul]; exact ((hu _).mul hg).mul (hu _)
    have key : (Q.nUp n r c z.1)⁻¹ * (g₁⁻¹ * s * g₂) * Q.nUp n r c z.2 =
        (Q.nUp n r c (-z.1) * g₁ * Q.nUp n r c z.1)⁻¹ * ((Q.nUp n r c z.1)⁻¹ * s * Q.nUp n r c z.2) *
          (Q.nUp n r c (-z.2) * g₂ * Q.nUp n r c z.2) := by
      simp only [Matrix.mul_inv_rev, (hi z.1).1, (hi (-z.1)).1, neg_neg, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Q.nUp n r c z.1) (Q.nUp n r c (-z.1)), (hi z.1).2.1, one_mul,
        ← Matrix.mul_assoc (Q.nUp n r c z.2) (Q.nUp n r c (-z.2)), (hi z.2).2.1, one_mul]
    rw [key, hinv _ _ _ (h₁ _ (Or.inl ⟨z, hzK, rfl⟩)) (h₂ _ (Or.inr ⟨z, hzK, rfl⟩)) (d _ _ u₁) (d _ _ u₂)]
  · refine ⟨(fun p : Matrix (Fin n) (Fin n) Q.x.K × ((Fin r → Q.x.K) × (Fin r → Q.x.K)) =>
      Q.nUp n r c p.2.1 * p.1 * Q.nUp n r c (-p.2.2)) '' (C ×ˢ K), (hC.prod hK).image ?_, ?_, fun s hs => ?_⟩
    · exact ((hct.comp continuous_snd.fst).matrix_mul continuous_fst).matrix_mul
        (hct.comp continuous_snd.snd.neg)
    · rintro _ ⟨⟨t, z⟩, ⟨ht, -⟩, rfl⟩
      simp only [Matrix.det_mul]
      exact ((hu _).mul (hCu t ht)).mul (hu _)
    · obtain ⟨z, hzK, hne⟩ : ∃ z ∈ K, Φ ((Q.nUp n r c z.1)⁻¹ * s * Q.nUp n r c z.2) ≠ 0 := by
        by_contra h
        push Not at h
        exact hs (setIntegral_eq_zero_of_forall_eq_zero fun z hzK => by rw [h z hzK, mul_zero])
      obtain ⟨hd, a, ha⟩ := hsup _ hne
      refine ⟨?_, a, (_, z), ⟨ha, hzK⟩, ?_⟩
      · rw [Matrix.det_mul, Matrix.det_mul, IsUnit.mul_iff, IsUnit.mul_iff] at hd
        exact hd.1.2
      · simp only [Matrix.mul_smul, Matrix.smul_mul, (hi z.1).1]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (hi z.1).2.1, one_mul, Matrix.mul_assoc, (hi z.2).2.1, mul_one]
  · intro a s
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show φ z * Φ ((Q.nUp n r c z.1)⁻¹ * ((a : Q.x.K) • s) * Q.nUp n r c z.2) = _
    rw [Matrix.mul_smul, Matrix.smul_mul, hz]
    ring

theorem testFunction_average_split : TestAvgSSt (F := F) (k := k) := by
  intro G Q m r' ω Φ hΦ L lv
  have he : ∀ l : ℕ, {z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K) |
      ∀ i, ‖z.1 i‖ ≤ (Q.x.q : ℝ) ^ l ∧ ‖z.2 i‖ ≤ (Q.x.q : ℝ) ^ l} =
      {z | ∀ i, ‖z i‖ ≤ (Q.x.q : ℝ) ^ l} ×ˢ {z | ∀ i, ‖z i‖ ≤ (Q.x.q : ℝ) ^ l} := fun l => by
    ext z
    simp [forall_and]
  have hb : ∀ l : ℕ, IsCompact {z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K) |
      ∀ i, ‖z.1 i‖ ≤ (Q.x.q : ℝ) ^ l ∧ ‖z.2 i‖ ≤ (Q.x.q : ℝ) ^ l} := fun l => by
    rw [he]
    exact (box_cpt (x := Q.x) _ _).prod (box_cpt (x := Q.x) _ _)
  have hm : ∀ l : ℕ, MeasurableSet {z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K) |
      ∀ i, ‖z.1 i‖ ≤ (Q.x.q : ℝ) ^ l ∧ ‖z.2 i‖ ≤ (Q.x.q : ℝ) ^ l} := fun l => by
    rw [he]
    exact (box_meas (x := Q.x) _ _).prod (box_meas (x := Q.x) _ _)
  refine foldI (Q.Test ω) _ (fun Ψ i hΨ => ?_) _ _ ?_
  · have h := test_weightedAverage_split Q (r := r' + 1) (c := r' + 1 + 1 + i) (by omega) hΨ (hb (lv i)) (hm (lv i)) (fun _ => 1)
      ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))
    simp only [one_mul] at h
    exact h
  · exact test_weightedAverage_split Q le_rfl hΦ (hb L) (hm L) (fun z => (Q.D.ψ (z.2 (Fin.last r') - z.1 (Fin.last r')) : ℂ))
      ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))

end split
end ArtinGaloisProofs.TestFunctionAverage

theorem ArtinGalois.EllipticWhittakerLocal.testAvg_holds : ArtinGalois.EllipticWhittakerLocal.TestAvg := by
  unfold ArtinGalois.EllipticWhittakerLocal.TestAvg
  intro F k _ _ _ _ _
  exact ⟨ArtinGaloisProofs.TestFunctionAverage.testFunction_average_inert, ArtinGaloisProofs.TestFunctionAverage.testFunction_average_split⟩
