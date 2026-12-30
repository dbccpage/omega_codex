import Gln.AnabelianGeometry.RiemannExistence.DivisionStatements

noncomputable section

namespace NonPolarizableAndCovers

open Filter Topology

def radialBump (ε : ℝ) (c w : ℂ) : ℝ := max 0 (1 - ‖w - c‖ / ε)

theorem radialBump_nonneg (ε : ℝ) (c w : ℂ) : 0 ≤ radialBump ε c w := le_max_left _ _

theorem radialBump_le_one {ε : ℝ} (hε : 0 < ε) (c w : ℂ) : radialBump ε c w ≤ 1 := by
  unfold radialBump
  apply max_le zero_le_one
  have : 0 ≤ ‖w - c‖ / ε := div_nonneg (norm_nonneg _) hε.le
  linarith

theorem radialBump_self (ε : ℝ) (c : ℂ) : radialBump ε c c = 1 := by
  simp [radialBump]

theorem radialBump_far {ε : ℝ} (hε : 0 < ε) {c w : ℂ} (h : ε ≤ ‖w - c‖) : radialBump ε c w = 0 := by
  unfold radialBump
  apply max_eq_left
  have : 1 ≤ ‖w - c‖ / ε := by rw [le_div_iff₀ hε]; linarith
  linarith

theorem radialBump_lip {ε : ℝ} (hε : 0 < ε) (c w w' : ℂ) :
    |radialBump ε c w - radialBump ε c w'| ≤ ‖w - w'‖ / ε := by
  unfold radialBump
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  apply max_le (div_nonneg (norm_nonneg _) hε.le)
  have h1 : (1 - ‖w - c‖ / ε) - (1 - ‖w' - c‖ / ε) = (‖w' - c‖ - ‖w - c‖) / ε := by ring
  rw [h1, abs_div, abs_of_pos hε]
  have h2 : |‖w' - c‖ - ‖w - c‖| ≤ ‖w - w'‖ := by
    calc |‖w' - c‖ - ‖w - c‖| ≤ ‖(w' - c) - (w - c)‖ := abs_norm_sub_norm_le _ _
      _ = ‖w - w'‖ := by rw [← norm_neg]; congr 1; ring
  gcongr

theorem radialBump_continuous (ε : ℝ) (c : ℂ) : Continuous (radialBump ε c) :=
  continuous_const.max (continuous_const.sub
    ((continuous_norm.comp (continuous_id.sub continuous_const)).div_const ε))

def rootPerturbation {m a : ℕ} (r : Fin a → (Fin m → ℂ) → ℂ) (σ0 : Fin m → ℂ) (ε : ℝ) (σ : Fin m → ℂ) (w : ℂ) : ℂ :=
  ∑ i, (radialBump ε (r i σ0) w : ℂ) * (r i σ - r i σ0)

def fibreTransportMap {m a : ℕ} (r : Fin a → (Fin m → ℂ) → ℂ) (σ0 : Fin m → ℂ) (ε : ℝ) (σ : Fin m → ℂ) (w : ℂ) : ℂ :=
  w + rootPerturbation r σ0 ε σ w

def fibreTransportInv {m a : ℕ} (r : Fin a → (Fin m → ℂ) → ℂ) (σ0 : Fin m → ℂ) (ε : ℝ) (σ : Fin m → ℂ) (z : ℂ) : ℂ :=
  Function.invFun (fibreTransportMap r σ0 ε σ) z

def rootDisplacement {m a : ℕ} (r : Fin a → (Fin m → ℂ) → ℂ) (σ0 : Fin m → ℂ) (σ : Fin m → ℂ) : ℝ :=
  ∑ i, ‖r i σ - r i σ0‖

theorem rootPerturbation_lip {m a : ℕ} (r : Fin a → (Fin m → ℂ) → ℂ) (σ0 : Fin m → ℂ) {ε : ℝ} (hε : 0 < ε)
    (σ : Fin m → ℂ) (w w' : ℂ) :
    ‖rootPerturbation r σ0 ε σ w - rootPerturbation r σ0 ε σ w'‖ ≤ ‖w - w'‖ / ε * rootDisplacement r σ0 σ := by
  unfold rootPerturbation rootDisplacement
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (radialBump_lip hε _ _ _) (norm_nonneg _)

theorem rootPerturbation_sub_le {m a : ℕ} (r : Fin a → (Fin m → ℂ) → ℂ) (σ0 : Fin m → ℂ) {ε : ℝ} (hε : 0 < ε)
    (σ σ' : Fin m → ℂ) (w : ℂ) :
    ‖rootPerturbation r σ0 ε σ' w - rootPerturbation r σ0 ε σ w‖ ≤ ∑ i, ‖r i σ' - r i σ‖ := by
  unfold rootPerturbation
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radialBump_nonneg _ _ _)]
  have e : r i σ' - r i σ0 - (r i σ - r i σ0) = r i σ' - r i σ := by ring
  rw [e]
  exact mul_le_of_le_one_left (norm_nonneg _) (radialBump_le_one hε _ _)

theorem rootPerturbation_root {m a : ℕ} (r : Fin a → (Fin m → ℂ) → ℂ) (σ0 : Fin m → ℂ) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ i j, i ≠ j → ε ≤ ‖r i σ0 - r j σ0‖) (σ : Fin m → ℂ) (k : Fin a) :
    rootPerturbation r σ0 ε σ (r k σ0) = r k σ - r k σ0 := by
  unfold rootPerturbation
  rw [Finset.sum_eq_single k]
  · rw [radialBump_self]; simp
  · intro j _ hj
    rw [radialBump_far hε (hsep k j (Ne.symm hj))]; simp
  · intro h; exact absurd (Finset.mem_univ k) h

theorem rootPerturbation_zero {m a : ℕ} (r : Fin a → (Fin m → ℂ) → ℂ) (σ0 : Fin m → ℂ) {ε : ℝ} (hε : 0 < ε)
    (hfar0 : ∀ i, ε ≤ ‖r i σ0‖) (σ : Fin m → ℂ) : rootPerturbation r σ0 ε σ 0 = 0 := by
  unfold rootPerturbation
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [radialBump_far hε (by rw [zero_sub, norm_neg]; exact hfar0 i)]; simp

theorem fibreTransportMap_cont {m a : ℕ} (r : Fin a → (Fin m → ℂ) → ℂ) (σ0 : Fin m → ℂ) (ε : ℝ)
    (hr : ∀ i, Continuous (r i)) : Continuous (fun q : (Fin m → ℂ) × ℂ => fibreTransportMap r σ0 ε q.1 q.2) := by
  unfold fibreTransportMap rootPerturbation
  refine continuous_snd.add (continuous_finsetSum _ fun i _ => ?_)
  exact (Complex.continuous_ofReal.comp ((radialBump_continuous ε _).comp continuous_snd)).mul
    (((hr i).comp continuous_fst).sub continuous_const)

theorem exists_pos_le_norm_and_norm_sub {a : ℕ} (c : Fin a → ℂ) (hinj : Function.Injective c) (hne : ∀ i, c i ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ i, ε ≤ ‖c i‖) ∧ ∀ i j, i ≠ j → ε ≤ ‖c i - c j‖ := by
  let f : Fin a × Fin a → ℝ := fun p => if p.1 = p.2 then ‖c p.1‖ else min ‖c p.1‖ ‖c p.1 - c p.2‖
  have hf : ∀ p, 0 < f p := by
    intro p
    simp only [f]
    split_ifs with h
    · exact norm_pos_iff.2 (hne _)
    · exact lt_min (norm_pos_iff.2 (hne _)) (norm_pos_iff.2 (sub_ne_zero.2 (fun e => h (hinj e))))
  let s : Finset ℝ := insert 1 (Finset.univ.image f)
  have hs : s.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hle : ∀ p, s.min' hs ≤ f p := fun p =>
    s.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ p)))
  refine ⟨s.min' hs, ?_, fun i => ?_, fun i j hij => ?_⟩
  · rcases Finset.mem_insert.1 (s.min'_mem hs) with h | h
    · rw [h]; exact one_pos
    · obtain ⟨p, -, hp⟩ := Finset.mem_image.1 h
      rw [← hp]; exact hf p
  · calc s.min' hs ≤ f (i, i) := hle _
      _ = ‖c i‖ := by simp [f]
  · calc s.min' hs ≤ f (i, j) := hle _
      _ = min ‖c i‖ ‖c i - c j‖ := by simp [f, hij]
      _ ≤ ‖c i - c j‖ := min_le_right _ _

theorem continuous_of_dist_le_continuous {X : Type*} [TopologicalSpace X] (f : X → ℂ)
    (h : ∀ x, ∃ G : X → ℝ, Continuous G ∧ G x = 0 ∧ ∀ x', dist (f x') (f x) ≤ G x') :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨G, hG, hGx, hle⟩ := h x
  unfold ContinuousAt
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) hle ?_
  have := hG.tendsto x
  rwa [hGx] at this

theorem genericLine_trivialisation : P9b := by
  intro m a r hr σ0 hinj hne
  obtain ⟨ε, hε, hfar0, hsep⟩ := exists_pos_le_norm_and_norm_sub (fun i => r i σ0) hinj hne
  have hScont : Continuous (rootDisplacement r σ0) := by
    unfold rootDisplacement
    exact continuous_finsetSum _ fun i _ => ((hr i).sub continuous_const).norm
  have hS0 : rootDisplacement r σ0 σ0 = 0 := by simp [rootDisplacement]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt hScont continuous_const) σ0
    (show rootDisplacement r σ0 σ0 < ε / 2 by rw [hS0]; exact half_pos hε)
  have hSN : ∀ σ ∈ Metric.ball σ0 δ, rootDisplacement r σ0 σ < ε / 2 := fun σ hσ => hball hσ
  have hlip : ∀ σ ∈ Metric.ball σ0 δ, ∀ w w' : ℂ,
      ‖rootPerturbation r σ0 ε σ w - rootPerturbation r σ0 ε σ w'‖ ≤ ‖w - w'‖ / 2 := by
    intro σ hσ w w'
    refine (rootPerturbation_lip r σ0 hε σ w w').trans ?_
    have h1 := hSN σ hσ
    have h2 : 0 ≤ ‖w - w'‖ / ε := div_nonneg (norm_nonneg _) hε.le
    calc ‖w - w'‖ / ε * rootDisplacement r σ0 σ ≤ ‖w - w'‖ / ε * (ε / 2) := mul_le_mul_of_nonneg_left h1.le h2
      _ = ‖w - w'‖ / 2 := by
        rw [div_mul_div_comm, mul_comm ε 2, ← div_mul_div_comm, div_self hε.ne', mul_one]
  have hlow : ∀ σ ∈ Metric.ball σ0 δ, ∀ w w' : ℂ,
      ‖w - w'‖ ≤ 2 * ‖fibreTransportMap r σ0 ε σ w - fibreTransportMap r σ0 ε σ w'‖ := by
    intro σ hσ w w'
    have h := hlip σ hσ w w'
    have e : w - w' = (fibreTransportMap r σ0 ε σ w - fibreTransportMap r σ0 ε σ w') -
        (rootPerturbation r σ0 ε σ w - rootPerturbation r σ0 ε σ w') := by
      unfold fibreTransportMap; ring
    have h3 := norm_sub_le (fibreTransportMap r σ0 ε σ w - fibreTransportMap r σ0 ε σ w')
      (rootPerturbation r σ0 ε σ w - rootPerturbation r σ0 ε σ w')
    rw [← e] at h3
    linarith
  have hinjL : ∀ σ ∈ Metric.ball σ0 δ, Function.Injective (fibreTransportMap r σ0 ε σ) := by
    intro σ hσ w w' hw
    have := hlow σ hσ w w'
    rw [hw, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hsurj : ∀ σ ∈ Metric.ball σ0 δ, Function.Surjective (fibreTransportMap r σ0 ε σ) := by
    intro σ hσ z
    have hK : ContractingWith (1 / 2 : NNReal) (fun w => z - rootPerturbation r σ0 ε σ w) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w w' => ?_⟩
      show dist (z - rootPerturbation r σ0 ε σ w) (z - rootPerturbation r σ0 ε σ w') ≤ _ * dist w w'
      rw [dist_eq_norm, dist_eq_norm]
      have e : z - rootPerturbation r σ0 ε σ w - (z - rootPerturbation r σ0 ε σ w') =
          -(rootPerturbation r σ0 ε σ w - rootPerturbation r σ0 ε σ w') := by ring
      rw [e, norm_neg]
      refine (hlip σ hσ w w').trans (le_of_eq ?_)
      push_cast; ring
    refine ⟨ContractingWith.fixedPoint _ hK, ?_⟩
    have hfix : z - rootPerturbation r σ0 ε σ (ContractingWith.fixedPoint _ hK) =
        ContractingWith.fixedPoint _ hK := ContractingWith.fixedPoint_isFixedPt hK
    unfold fibreTransportMap
    linear_combination -hfix
  have hLLi : ∀ σ ∈ Metric.ball σ0 δ, ∀ z, fibreTransportMap r σ0 ε σ (fibreTransportInv r σ0 ε σ z) = z :=
    fun σ hσ z => Function.invFun_eq (hsurj σ hσ z)
  have hLiL : ∀ σ ∈ Metric.ball σ0 δ, ∀ w, fibreTransportInv r σ0 ε σ (fibreTransportMap r σ0 ε σ w) = w :=
    fun σ hσ w => Function.leftInverse_invFun (hinjL σ hσ) w
  have hroot : ∀ σ i, fibreTransportMap r σ0 ε σ (r i σ0) = r i σ := by
    intro σ i
    unfold fibreTransportMap
    rw [rootPerturbation_root r σ0 hε hsep σ i]; ring
  have hzero : ∀ σ, fibreTransportMap r σ0 ε σ 0 = 0 := by
    intro σ
    unfold fibreTransportMap
    rw [rootPerturbation_zero r σ0 hε hfar0 σ]; ring
  have hbound0 : ∀ σ ∈ Metric.ball σ0 δ, ∀ σ' : Fin m → ℂ, ∀ w w' : ℂ,
      ‖w' - w‖ ≤ 2 * (‖fibreTransportMap r σ0 ε σ' w' - fibreTransportMap r σ0 ε σ w‖ + ∑ i, ‖r i σ' - r i σ‖) := by
    intro σ hσ σ' w w'
    have e : fibreTransportMap r σ0 ε σ w' - fibreTransportMap r σ0 ε σ w =
        (fibreTransportMap r σ0 ε σ' w' - fibreTransportMap r σ0 ε σ w) - (rootPerturbation r σ0 ε σ' w' - rootPerturbation r σ0 ε σ w') := by
      unfold fibreTransportMap; ring
    have h1 := hlow σ hσ w' w
    rw [e] at h1
    have h2 := norm_sub_le (fibreTransportMap r σ0 ε σ' w' - fibreTransportMap r σ0 ε σ w)
      (rootPerturbation r σ0 ε σ' w' - rootPerturbation r σ0 ε σ w')
    have h3 := rootPerturbation_sub_le r σ0 hε σ σ' w'
    linarith
  refine ⟨Metric.ball σ0 δ, Metric.ball_mem_nhds σ0 hδ, convex_ball σ0 δ, ?_⟩
  let X := {q : (Fin m → ℂ) × ℂ // q.1 ∈ Metric.ball σ0 δ ∧ ∀ i, q.2 ≠ r i q.1}
  have hto : ∀ q : X, ∀ i, fibreTransportInv r σ0 ε q.1.1 q.1.2 ≠ r i σ0 := by
    intro q i heq
    apply q.2.2 i
    calc q.1.2 = fibreTransportMap r σ0 ε q.1.1 (fibreTransportInv r σ0 ε q.1.1 q.1.2) := (hLLi _ q.2.1 _).symm
      _ = fibreTransportMap r σ0 ε q.1.1 (r i σ0) := by rw [heq]
      _ = r i q.1.1 := hroot _ _
  have hinvmem : ∀ (σ : Metric.ball σ0 δ) (w : {z : ℂ // ∀ i, z ≠ r i σ0}),
      σ.1 ∈ Metric.ball σ0 δ ∧ ∀ i, fibreTransportMap r σ0 ε σ.1 w.1 ≠ r i σ.1 := by
    intro σ w
    refine ⟨σ.2, fun i heq => w.2 i ?_⟩
    exact hinjL σ.1 σ.2 (heq.trans (hroot σ.1 i).symm)
  have hcLi : Continuous (fun q : X => fibreTransportInv r σ0 ε q.1.1 q.1.2) := by
    refine continuous_of_dist_le_continuous _ fun q => ⟨fun q' : X =>
      2 * (dist q'.1.2 q.1.2 + ∑ i, dist (r i q'.1.1) (r i q.1.1)), ?_, ?_, ?_⟩
    · refine continuous_const.mul (Continuous.add ?_ (continuous_finsetSum _ fun i _ => ?_))
      · exact (continuous_snd.comp continuous_subtype_val).dist continuous_const
      · exact ((hr i).comp (continuous_fst.comp continuous_subtype_val)).dist continuous_const
    · simp
    · intro q'
      have hb := hbound0 q.1.1 q.2.1 q'.1.1 (fibreTransportInv r σ0 ε q.1.1 q.1.2) (fibreTransportInv r σ0 ε q'.1.1 q'.1.2)
      rw [hLLi _ q.2.1, hLLi _ q'.2.1] at hb
      simpa only [dist_eq_norm] using hb
  have c1 : Continuous (fun q : X => ((⟨q.1.1, q.2.1⟩ : Metric.ball σ0 δ),
      (⟨fibreTransportInv r σ0 ε q.1.1 q.1.2, hto q⟩ : {z : ℂ // ∀ i, z ≠ r i σ0}))) :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk (hcLi.subtype_mk _)
  have c2 : Continuous (fun p : Metric.ball σ0 δ × {z : ℂ // ∀ i, z ≠ r i σ0} =>
      (⟨(p.1.1, fibreTransportMap r σ0 ε p.1.1 p.2.1), hinvmem p.1 p.2⟩ : X)) := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_subtype_val.comp continuous_fst).prodMk ?_
    exact (fibreTransportMap_cont r σ0 ε hr).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  refine ⟨{ toFun := fun q => (⟨q.1.1, q.2.1⟩, ⟨fibreTransportInv r σ0 ε q.1.1 q.1.2, hto q⟩)
            invFun := fun p => ⟨(p.1.1, fibreTransportMap r σ0 ε p.1.1 p.2.1), hinvmem p.1 p.2⟩
            left_inv := fun q => Subtype.ext (Prod.ext rfl (hLLi _ q.2.1 _))
            right_inv := fun p => Prod.ext (Subtype.ext rfl) (Subtype.ext (hLiL _ p.1.2 _))
            continuous_toFun := c1
            continuous_invFun := c2 }, fun q => rfl, fun q hq => ?_⟩
  show fibreTransportInv r σ0 ε q.1.1 q.1.2 = 0
  have h0 := hLiL _ q.2.1 0
  rw [hzero] at h0
  rw [hq]
  exact h0

end NonPolarizableAndCovers
