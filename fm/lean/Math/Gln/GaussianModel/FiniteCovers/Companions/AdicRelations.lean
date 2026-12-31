import Gln.GaussianModel.FiniteCovers.Companions.Boxes.TranslatedBox
import Gln.GaussianModel.FiniteCovers.Companions.RamifiedPlaces.LiouvilleInequality

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Box
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology Matrix MeasureTheory Set Real
open Integers (HoldsForMostPlaces window placesOver PrimePlace)
open SlidingFunctions.Cells (Nearly onBand)
open GaussianFoundations.SlidingFunctions.Box

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z} {ℓ : ℕ} [Fact ℓ.Prime]
  (B : Box T ℓ) {ε δ h c : ℝ}

theorem autOfVec_congr {k n w w'} (e : residue k w = residue k w') (σ) : B.autOfVec k n (0, B.act σ *ᵥ w) = B.autOfVec k n (0, B.act σ *ᵥ w') := by
  simp only [autOfVec, gate, residue_mulVec, e]

theorem exists_residues (s J e : ℕ) : ∃ F : (Fin s → ZMod (ℓ ^ J)) → Fin s → ℤ_[ℓ], ∀ w, ‖w‖ ≤ (ℓ : ℝ) ^ (-e : ℤ) → ∃ i, residue (e + J) w = residue (e + J) (F i) := by
  refine ⟨fun i l => ℓ ^ e * (i l).val, fun w h => ?_⟩
  choose u hu using fun l => Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow ..).1 ((norm_le_pi_norm w l).trans h))
  refine ⟨residue J u, funext fun l => ?_⟩
  rw [residue_apply, residue_apply, ← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, hu, ← mul_sub, pow_add]
  exact mul_dvd_mul_left _ (by rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff, map_natCast, ZMod.natCast_zmod_val]; rfl)

theorem norm_mulVec_le {s : ℕ} {A : Matrix (Fin s) (Fin s) ℤ_[ℓ]} (p : 0 ≤ c) (h : ∀ i j, ‖A i j‖ ≤ c) (w) : ‖A *ᵥ w‖ ≤ c * ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => norm_mul_le_of_le (h i j) (norm_le_pi_norm w j)

theorem norm_act (σ w) : ‖B.act σ *ᵥ w‖ = ‖w‖ :=
  have l (σ w) : ‖B.act σ *ᵥ w‖ ≤ ‖w‖ := (norm_mulVec_le zero_le_one (fun _ _ => PadicInt.norm_le_one _) w).trans_eq (one_mul _)
  (l ..).antisymm (by simpa [← map_mul] using l σ⁻¹ (B.act σ *ᵥ w))

theorem nearly_sum {α β ι : Type} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : ι → α → β → ℝ} (s : Finset ι) (l : ∀ i, ∫ x, ∫ y, f i x y ∂ν ∂μ ≤ δ) (b : ∀ i, BddReal fun x : α × β => f i x.1 x.2) (n : ∀ i x y, 0 ≤ f i x y)
    (p : 0 < h) (q : 0 < c) (k : s.card * δ ≤ h * c * ε) : Nearly ν ε fun y => Nearly μ c fun x => ∑ i ∈ s, f i x y ≤ h := by
  have a (i y) : Integrable (f i · y) μ := ((b i).comp measurable_prodMk_right).integrable
  have d (i) : Integrable (fun y => ∫ x, f i x y ∂μ) ν := (BddReal.integral (f := fun y x => f i x y) ((b i).comp measurable_swap :)).integrable
  refine (Nearly.of_integral (integrable_finsetSum s fun i _ => d i) (.of_forall fun y => Finset.sum_nonneg fun i _ => integral_nonneg (n i · y)) (mul_pos p q) ?_).imp
    fun y k => .of_integral (integrable_finsetSum s fun i _ => a i y) (.of_forall fun x => Finset.sum_nonneg fun i _ => n i x y) p
      ((integral_finsetSum s fun i _ => a i y).trans_le k)
  grw [integral_finsetSum s fun i _ => d i, s.sum_le_card_nsmul _ δ fun i _ => (mean_swap (b i)).ge.trans (l i), nsmul_eq_mul, k]

theorem height_Y (N k n : ℕ) [NeZero N] (z) : (B.Y 1 N k n z).height ≤ .ofReal (4 * Real.exp (Z.pos z)) := by
  have := T.weigh_nonneg (unitLoads Z 1) (f := (‖B.marks N k n · ·‖)) z fun _ _ _ _ => Flag.norm_nonneg _
  refine (ENNReal.le_ofReal_iff_toReal_le (T.isAverage _ B.bddFlags_marks 0 z).finite (by positivity)).2 ((T.height_mixed_le _ B.bddFlags_marks 0 z).trans ?_)
  rw [unitLoads_price, max_self, sub_zero]; grw [B.weigh_norm_le]; linarith

theorem momentLE_Y (N k n : ℕ) [NeZero N] (z) : (B.Y 1 N k n z).MomentLE (4 ^ 4 * max 1 gauss4) :=
  have := T.burden_nonneg (unitLoads Z 1) z
  (T.momentLE_mixed _ B.bddFlags_marks 0 z B.constantMarks.moment).mono 
    ((mul_le_mul_of_nonneg_left (le_max_right 1 _) (by positivity)).trans (by gcongr; grw [burden_unitLoads, mass_le]))

variable [HasLieCurves T]

theorem crossing (N k : ℕ) [NeZero N] (ph : 0 < h) (pδ : 0 < δ) {p} (good : ∀ u ∈ T.inertia p, B.M.ρ u = 1 ∧ B.act (T.galois u) = 1) : ∀ᶠ n : ℕ in atTop,
    (∀ ξ ≥ √n, ∀ P ≥ √n, defect T (B.Y 1 N k n) h ξ P ≤ δ) → ∀ i : ℕ, ∫ z in unitBand Z √n,
      ∫ v, flagDist v (D.thick (δ * h / 16) (Z.pos z) (p, v)) (B.Y 1 N k n z) (B.Y 1 N k n (z * T.θ (p, v) ^ i)) ∂placesOver D p ≤ 100 * (2 * δ) := by
  obtain ⟨Z', _, q, ker, fine⟩ := B.exists_fine k
  have small {x : ℝ} (p : 0 < x) := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const p
  filter_upwards [fine, eventually_ge_atTop N, eventually_far 2, eventually_pow ((LieValues.crossing (T := T) q).and <| (eventually_cast_ge 1).and <|
    ((small (x := δ * h / 16) (by positivity)).and (eventually_cast_ge (δ * h / 16))).and (small (x := 2 * δ) (by positivity))) 2] with n fine a far ⟨cross, one, b, c⟩ d i
  have := cross _ (B.fineOn (fine N a _ 1 le_rfl one)) 0 _ b _ c (√n) (by linarith [sqrt_nonneg n])
  simp only [← B.Y_one, sub_zero] at this
  refine this (fun ξ l => (eventually_ge_atTop √n).frequently.mono fun P m => ?_) p
    (fun u i => (ker u).2 ⟨T.pos_inertia p u i, (good u i).1, (Arithmetic.mem_level _).2 (congrArg _ (good u i).2)⟩) i
  refine mean_le (fun z => ∫ ω, δ / 4 + rampDist ω.2 (D.thick h (Z.pos z) ω) (B.Y 1 N k n z) (B.Y 1 N k n (z * T.θ ω)) ∂window D 1 P)
    (.of_forall fun z => mean_mono (window_ae fun p => (ae_liesOver D p).mono fun v o => ?_)) ?_
  · have := Integers.log_prime_pos p; have := o.pos
    refine (reduced_le_rampDist₁ o.regular _ _ (thick_pos (ω := (p, v)) this ph (Z.pos z)) (thick_pos this (by positivity) _)).trans (add_le_add ?_ (rampDist₁_le ..))
    simp only [PrimeDivisors.thick]; field_simp; norm_num
  · have := d ξ l P m
    unfold defect at this; linear; grw [mass_le, this]; linarith

def residual (Q : Polynomial ℤ) (σ : GalQ) : Fin B.s → ℤ_[ℓ] := Q.aeval (B.act σ) *ᵥ B.y

theorem residual_eq (Q σ) : B.residual Q σ = ∑ i ∈ .range (Q.natDegree + 1), Q.coeff i • B.act (σ ^ i) *ᵥ B.y := by
  simp only [residual, Polynomial.aeval_eq_sum_range, sum_mulVec, smul_mulVec, map_pow]

variable [Values T]

theorem nearly_residual (pε : 0 < ε) : ∀ᶠ p in cofinite, (∀ u ∈ T.inertia p, B.M.ρ u = 1 ∧ B.act (T.galois u) = 1) → ∀ (Q : Polynomial ℤ) (e : ℕ), Q.natDegree ≤ B.r →
    Nearly (placesOver D p) ε fun v => Obeys (B.M.val B.x) (T.θ (p, v)) Q → ‖B.residual Q (T.galois (T.θ (p, v)))‖ ≠ (ℓ : ℝ) ^ (-e : ℤ) := by
  obtain ⟨c, pc, plain⟩ := B.exists_plain
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt (half_pos pc) (4 ^ 4 * max 1 gauss4 / (c / 6) ^ 2 * 4)
  have pτ : 0 < η * (c / 2) * (ε / 2) := by positivity
  obtain ⟨δ, pδ, tiny⟩ := exists_pos_mul_lt pτ ((B.r + 1) * 200)
  obtain ⟨N, pos, h, ph, J, plain⟩ := plain δ pδ
  have := NeZero.of_pos pos
  have pl := Rigid.base_pos (ℓ := ℓ)
  filter_upwards [eventually_primes_iff.2 <| ((((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (256 / (δ * h))).const_mul
    (Fintype.card (Fin B.s → ZMod (ℓ ^ J)) : ℝ)).eventually_le_const ((mul_zero _).trans_lt pτ)).mono fun _ h _ => h] with p big good Q e deg
  have pP := Integers.log_prime_pos p
  obtain ⟨defect, moves⟩ := plain (e + J)
  obtain ⟨F, all⟩ := exists_residues (ℓ := ℓ) B.s J e
  obtain ⟨W, sub, fin, onto⟩ := exists_subset_image_finite_and.1 ⟨_, subset_refl (residue (ℓ := ℓ) (s := B.s) (e + J) '' {w | ‖w‖ = (ℓ : ℝ) ^ (-e : ℤ)}), toFinite _, rfl⟩
  obtain ⟨n, one, defect, cross, moves, moved⟩ := ((tendsto_root.eventually_ge_atTop 1).and <| defect.and <| (B.crossing N (e + J) ph pδ good).and <|
    (fin.eventually_all.2 fun w m => moves w (by rw [sub m]; simp [pow_add]; field_simp; rfl)).and <|
      B.moved_le N (e + J) 1 (Q.natDegree * log p) (.range (Q.natDegree + 1)) Q.coeff pη).exists
  set Y := B.Y 1 N (e + J) n
  have y : BddFlags Y := B.bddFlags_Y measurable_id'
  have a := nearly_sum (.range (Q.natDegree + 1)) (ε := ε / 2) (cross defect) (by fun_prop) (fun _ _ _ => flagDist_nonneg ..) pη (half_pos pc)
    (by grw [Finset.card_range, deg]; push_cast; linarith)
  have b := nearly_sum (μ := onBand Z √n) (ν := placesOver D p) (f := fun i z v => dist (B.autOfVec (e + J) n (0, F i) • Y z) (Y z) -
    flagDist v (D.thick (δ * h / 16) (Z.pos z) (p, v)) (B.autOfVec (e + J) n (0, F i) • Y z) (Y z)) .univ (fun i => mean_le (fun _ => 256 / (δ * h) / log p)
      (.of_forall fun z => (Ramified.integral_loss_le p (Δ := δ * h / 16 * log p * Real.exp (Z.pos z)) (by positivity) (by positivity)
        ((height_aut ..).trans_le (B.height_Y ..)) (B.height_Y ..)).trans_eq (by field_simp; norm_num)) (by simp)) (by fun_prop)
    (fun _ _ _ => sub_nonneg.2 (flagDist_le_dist ..)) pη (half_pos pc) big
  refine (a.and b).mono_ae (by linarith) ((ae_liesOver D p).mono fun v o ⟨a, b⟩ rel eq => ?_)
  obtain ⟨w, mem, same⟩ := onto.le ⟨-B.residual Q (T.galois (T.θ (p, v))), (norm_neg _).trans eq, rfl⟩
  refine moves w mem _ le_rfl ((a.and b).mono_ae (by linarith) (ae_restrict_of_forall_mem (band_measurableSet ..) fun z m ⟨a, b⟩ => ?_))
  obtain ⟨i, hi⟩ := all (B.act (T.galois z) *ᵥ w) ((B.norm_act ..).trans (sub mem)).le
  replace b := (Finset.single_le_sum (fun _ _ => sub_nonneg.2 (flagDist_le_dist ..)) (Finset.mem_univ i)).trans b
  have := moved (T.θ (p, v) ^ ·) (fun i m => by simpa [T.pos_θ, pP, Nat.lt_succ_iff] using m) (by simpa only [one_mul] using rel.sum_eq B.injective 1) z
    ⟨m.1, by linarith [m.2]⟩ (flagDist v (D.thick (δ * h / 16) (Z.pos z) (p, v))) ⟨flagDist_comm _ _,
      fun _ _ _ => flagDist_triangle _ _ _ _ (thick_pos o.pos (by positivity) _), fun _ _ => (flagDist_le_dist ..).trans (Averages.dist_le_d2 ..), by simp⟩
  rw [← B.autOfVec_congr (w' := -∑ i ∈ .range (Q.natDegree + 1), Q.coeff i • B.act (T.galois (T.θ (p, v) ^ i)) *ᵥ B.y)
    (same.trans (by simp only [residual_eq, map_pow]))] at this
  rw [show B.autOfVec (e + J) n (0, F i) = B.autOfVec (e + J) n (0, B.act (T.galois z) *ᵥ w) by simp only [autOfVec, gate, hi]] at b
  refine (Ramified.d2_le_dist (s := c / 6) (by linarith [le_max_left 1 gauss4]) (by positivity)
    (by simpa [MomentLE] using B.momentLE_Y N (e + J) n z) (B.momentLE_Y ..)).trans ?_
  grw [show dist _ (Y z) ≤ 4 * η by linarith]; linarith

theorem obeys : ∀ᶠ p : Nat.Primes in cofinite, (∀ τ ∈ inertia p, B.act τ = 1) → ∀ Q : Polynomial ℤ, Q.natDegree ≤ B.r →
    (∀ z, T.InClass p z → Obeys (B.M.val B.x) z Q) → ∀ F, IsFrobMod p F → Obeys (B.val B.y) F Q := by
  let V (j) := {g | Z.pos g ∈ Ioo 0 (0 + 1) ∧ ‖B.act (T.galois g)⁻¹ *ᵥ B.y - Pi.single j 1‖ < 1}
  have sub (j) : V j ⊆ unitBand Z 0 := fun _ m => Ioo_subset_Ico_self m.1
  obtain ⟨ε, pε, small⟩ := (eventually_all.2 fun j => eventually_lt_nhds (ENNReal.toReal_pos (IsOpen.measure_ne_zero (U := V j) volume
    ((isOpen_Ioo.preimage (by fun_prop)).and (isOpen_lt (by fun_prop) continuous_const)) (by
      obtain ⟨z, e⟩ := T.surjective.exists.1 (B.basis' j)
      exact ⟨z⁻¹ * Z.real (Z.pos z + 2⁻¹), by norm_num, by simp [e]⟩)) (measure_ne_top_of_subset (sub j) (by simp)))).exists_gt
  filter_upwards [B.nearly_residual pε, B.eventually_good] with p near good un Q deg rel F frob x
  have conj (g σ u) (m : u ∈ inertia p) : B.residual Q (g * σ * g⁻¹ * u) = B.act g *ᵥ Q.aeval (B.act σ) *ᵥ B.act g⁻¹ *ᵥ B.y := by
    rw [residual, map_mul, un u m, mul_one, ← residual, residual_eq, Polynomial.aeval_eq_sum_range]
    simp only [conj_pow, sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul]; simp only [map_mul, map_pow, mulVec_mulVec, mul_assoc]
  set A := Q.aeval (B.act (T.galois (T.cls p))) with hA
  suffices A = 0 by
    obtain ⟨g, m⟩ := (Packets.isFrobMod_of_inClass (T := T) (p := p) (z := T.cls p) ⟨1, by simp⟩).exists_conj p.2 frob
    have e := conj g (T.galois (T.cls p)) _ m
    rw [mul_inv_cancel_left, ← hA, this, residual_eq] at e
    simpa [val, mulVec_sum, dotProduct_sum, mulVec_smul, -zsmul_eq_mul, ← zsmul_eq_mul] using congr(B.val $e x)
  by_contra ne
  obtain ⟨i, j, ne⟩ : ∃ i j, A i j ≠ 0 := by simpa [← Matrix.ext_iff] using ne
  have : Nonempty (Fin B.s) := ⟨i⟩
  obtain ⟨⟨i', j'⟩, top⟩ := Finite.exists_max fun x : _ × _ => ‖A x.1 x.2‖
  have pos : 0 < ‖A i' j'‖ := (norm_pos_iff.2 ne).trans_le (top (i, j))
  have into (u) (m : u ∈ T.inertia p) := T.galois_inertia p u m
  have := ((near (fun u m => ⟨good u m, un _ (into u m)⟩) Q (A i' j').valuation deg).mono_ae le_rfl ((Packets.ae_inClass T p).mono fun v i h => h (rel _ i)))
  simp only [Nearly, Measure.real, not_not, ← PadicInt.norm_eq_zpow_neg_valuation (norm_pos_iff.1 pos)] at this
  refine (small j').not_ge (le_trans (ENNReal.toReal_mono (by simp) ?_) this)
  refine (measure_mono fun g m => ?_).trans (T.law p (U := {z | ‖B.residual Q (T.galois z)‖ = ‖A i' j'‖})
    (isClosed_eq (by simp only [residual_eq]; fun_prop) continuous_const).measurableSet fun z h u m => by simpa [residual, un _ (into u m)] using h).ge
  have column : ‖A *ᵥ Pi.single j' 1‖ = ‖A i' j'‖ := by
    rw [mulVec_single_one]; exact ((pi_norm_le_iff_of_nonneg pos.le).2 fun i => top (i, j')).antisymm (norm_le_pi_norm (A.col j') i')
  have rest := ((norm_mulVec_le pos.le (top ⟨·, ·⟩) _).trans_lt (mul_lt_of_lt_one_right pos m.2)).trans_eq column.symm
  refine ⟨sub _ m, ?_⟩
  rw [mem_ofPred, ← mul_one (T.galois _), map_mul, map_mul, map_inv, conj _ _ _ (one_mem _), norm_act, ← sub_add_cancel (_ *ᵥ B.y) (Pi.single j' 1), mulVec_add,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm rest.ne, max_eq_right rest.le, column]

end FiniteCoverTheory.FrobeniusIntegralMatrices.Box
