import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightOrthogonality

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OrthogonalWeightsDouble
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {D : Type} [Group D] [TopologicalSpace D]

theorem weight_om_antisymm {W : Subgroup D} {g : ℕ} (a b : Fin g → W) (l l' : D → ℤ_[p]) :
    om p a b l l' = - om p a b l' l := by
  unfold om
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem weight_om_congr {W : Subgroup D} {g : ℕ} (a b : Fin g → W) {f f' h h' : D → ℤ_[p]}
    (hf : ∀ j, f (Sum.elim a b j : W) = f' (Sum.elim a b j : W))
    (hh : ∀ j, h (Sum.elim a b j : W) = h' (Sum.elim a b j : W)) :
    om p a b f h = om p a b f' h' := by
  unfold om
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := hf (.inl i)
  have h2 := hf (.inr i)
  have h3 := hh (.inl i)
  have h4 := hh (.inr i)
  simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2 h3 h4
  rw [h1, h2, h3, h4]

theorem weight_om_mul_right {W : Subgroup D} {g : ℕ} (a b : Fin g → W) (X m : D → ℤ_[p]) (d : ℤ_[p]) :
    om p a b X (fun z => d * m z) = d * om p a b X m := by
  unfold om
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem weight_om_mul_sub_mul_left {W : Subgroup D} {g : ℕ} (a b : Fin g → W) (f f' h : D → ℤ_[p]) (u v : ℤ_[p]) :
    om p a b (fun z => u * f z - v * f' z) h = u * om p a b f h - v * om p a b f' h := by
  unfold om
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem isHom_eq_zero_of_forall_form_eq_zero {W : Subgroup D} {g : ℕ} {a b : Fin g → W} (hS : SurfSys p W g a b)
    {X : D → ℤ_[p]} (hX : IsHom p W X) (h : ∀ m, IsHom p W m → om p a b X m = 0) :
    ∀ z ∈ W, X z = 0 := by
  classical
  have hG := gen_of_surf p hS
  have h0 : IsHom p W (fun _ : D => (0 : ℤ_[p])) := ⟨continuousOn_const, fun _ _ _ _ => by simp⟩
  refine fun z hz => isHom_ext_of_isAbelianPPowerBasis p hG hX h0 (fun k => ?_) z hz
  obtain ⟨lz, hlz, hdz⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_orthExists p hS (Sum.elim a b k).2
  have := hdz X hX
  rw [weight_om_antisymm, h lz hlz, neg_zero] at this
  exact this.symm

theorem form_eq_zero_of_orthogonal_pullback {W : Subgroup D} {g : ℕ} {a b : Fin g → W} (hS : SurfSys p W g a b)
    (φ : D → D) (hφW : ∀ z ∈ W, φ z ∈ W) (hφh : ∀ l, IsHom p W l → IsHom p W (fun z => l (φ z)))
    {χ : ℤ_[p]} (hχ : χ ≠ 0)
    (hrel : ∀ l l', IsHom p W l → IsHom p W l' →
      om p a b (fun z => l (φ z)) (fun z => l' (φ z)) = χ * om p a b l l')
    {X : D → ℤ_[p]} (hX : IsHom p W X)
    (h : ∀ m, IsHom p W m → om p a b X (fun z => m (φ z)) = 0) :
    ∀ m, IsHom p W m → om p a b X m = 0 := by
  classical
  have hG := gen_of_surf p hS
  obtain ⟨π, hπ, hπe⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_dual p hS
  let M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ_[p] :=
    fun j k => π k (φ ((Sum.elim a b j : W) : D))
  have hA : ∀ l, IsHom p W l → ∀ j, l (φ ((Sum.elim a b j : W) : D)) =
      (Matrix.mulVec M fun k => l ((Sum.elim a b k : W) : D)) j := by
    intro l hl j
    rw [AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_rep p hS hπ hπe hl _ (hφW _ (Sum.elim a b j).2)]
    simp only [Matrix.mulVec, dotProduct, M]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hinj : ∀ v : Fin g ⊕ Fin g → ℤ_[p], Matrix.mulVec M v = 0 → v = 0 := by
    intro v hv
    obtain ⟨l, hl, hlv⟩ := exists_isHom_of_isAbelianPPowerBasis p hG v
    have hlφ0 : ∀ m, IsHom p W m → om p a b l m = 0 := by
      intro m hm
      have h1 := hrel l m hl hm
      have h2 : om p a b (fun z => l (φ z)) (fun z => m (φ z)) = 0 := by
        rw [weight_om_congr p a b (f' := fun _ => 0) (h' := fun z => m (φ z)) (fun j => ?_)
          (fun j => rfl)]
        · unfold om; simp
        · show l (φ ((Sum.elim a b j : W) : D)) = 0
          rw [hA l hl j, show (fun k => l ((Sum.elim a b k : W) : D)) = v from funext hlv, hv]
          rfl
      rw [h2] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left hχ
    funext k
    rw [← hlv k]
    exact isHom_eq_zero_of_forall_form_eq_zero p hS hl hlφ0 _ (Sum.elim a b k).2
  have hdet : M.det ≠ 0 := by
    intro hd
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    exact hv0 (hinj v hv)
  intro m hm
  obtain ⟨l', hl', hl'v⟩ := exists_isHom_of_isAbelianPPowerBasis p hG (Matrix.mulVec M.adjugate fun k => m ((Sum.elim a b k : W) : D))
  have h1 := h l' hl'
  have h2 : om p a b X (fun z => l' (φ z)) = M.det * om p a b X m := by
    rw [← weight_om_mul_right]
    refine weight_om_congr p a b (fun j => rfl) (fun j => ?_)
    show l' (φ ((Sum.elim a b j : W) : D)) = M.det * m ((Sum.elim a b j : W) : D)
    rw [hA l' hl' j, show (fun k => l' ((Sum.elim a b k : W) : D)) = _ from funext hl'v,
      Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [h2] at h1
  exact (mul_eq_zero.1 h1).resolve_left hdet

theorem mul_sub_cyclotomic_mul_dual_eq_zero {W : Subgroup D} {g : ℕ} {a b : Fin g → W} (hS : SurfSys p W g a b)
    (φ : D → D) (hφW : ∀ z ∈ W, φ z ∈ W) (hφh : ∀ l, IsHom p W l → IsHom p W (fun z => l (φ z)))
    {χ : ℤ_[p]} (hχ : χ ≠ 0)
    (hrel : ∀ l l', IsHom p W l → IsHom p W l' →
      om p a b (fun z => l (φ z)) (fun z => l' (φ z)) = χ * om p a b l l')
    {y y' : D} (hy' : y' ∈ W) {u u' : ℤ_[p]}
    (hu : ∀ l, IsHom p W l → l (φ y) = u * l y) (hu' : ∀ l, IsHom p W l → l (φ y') = u' * l y')
    {l : D → ℤ_[p]} (hl : IsHom p W l) (hdual : ∀ l', IsHom p W l' → om p a b l l' = l' y) :
    (u * u' - χ) * l y' = 0 := by
  have hX : IsHom p W (fun z => u * l (φ z) - χ * l z) := by
    refine ⟨(continuousOn_const.mul (hφh l hl).1).sub (continuousOn_const.mul hl.1),
      fun z hz z' hz' => ?_⟩
    have e1 := (hφh l hl).2 z hz z' hz'
    try simp only at e1
    show u * l (φ (z * z')) - χ * l (z * z') =
      (u * l (φ z) - χ * l z) + (u * l (φ z') - χ * l z')
    rw [e1, hl.2 z hz z' hz']
    ring
  have hperp : ∀ m, IsHom p W m →
      om p a b (fun z => u * l (φ z) - χ * l z) (fun z => m (φ z)) = 0 := by
    intro m hm
    have e3 := hdual _ (hφh m hm)
    try simp only at e3
    rw [weight_om_mul_sub_mul_left, hrel l m hl hm, hdual m hm, e3, hu m hm]
    ring
  have h0 := isHom_eq_zero_of_forall_form_eq_zero p hS hX (form_eq_zero_of_orthogonal_pullback p hS φ hφW hφh hχ hrel hX hperp) y' hy'
  try simp only at h0
  rw [hu' l hl] at h0
  linear_combination h0
end

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

theorem mem_of_isLift {W : Subgroup D} {c y : D} (h : IsLift W c y) : y ∈ W := by
  obtain ⟨t, ht⟩ := h
  have hy : y ∈ Cyc y := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers y)
  rw [ht] at hy
  exact (Subgroup.mem_inf.mp hy).2

theorem isHom_map_conj₂ {W : Subgroup D} {l : D → ℤ_[p]} (hl : IsHom p W l) {q m : D} (hq : q ∈ W)
    (hm : m ∈ W) : l (q * m * q⁻¹) = l m := by
  have hqi : q⁻¹ ∈ W := W.inv_mem hq
  have e1 := hl.2 (q * m) (W.mul_mem hq hm) q⁻¹ hqi
  have e2 := hl.2 q hq m hm
  have e3 := hl.2 q hq q⁻¹ hqi
  rw [mul_inv_cancel] at e3
  have e4 := hl.2 1 W.one_mem 1 W.one_mem
  rw [mul_one] at e4
  linear_combination e1 + e2 - e3 - e4

theorem multiplier_conj_image_in_double {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F) (j : F →* D) (hj : Continuous j)
    {W : Subgroup D} (hWn : W.Normal) (φ : D →* D) (hφW : ∀ z, z⁻¹ * φ z ∈ W) {s0 : D}
    (hs0 : s0 ∈ W) (σ : H0) (hφj : ∀ z, φ (j z) = s0 * j (ρ σ z) * s0⁻¹) {y0 : F}
    (hy0 : y0 ∈ W.comap j) (s : D) {u : ℤ_[p]}
    (hu : ∀ l, IsHom p (W.comap j) l → l (ρ σ y0) = u * l y0) :
    ∀ l, IsHom p W l → l (φ (s * j y0 * s⁻¹)) = u * l (s * j y0 * s⁻¹) := by
  intro l hl
  have hφWm : ∀ z ∈ W, φ z ∈ W := fun z hz => by simpa using W.mul_mem hz (hφW z)
  have hjy0 : j y0 ∈ W := hy0
  have hm : j (ρ σ y0) ∈ W := by
    have h1 : φ (j y0) ∈ W := hφWm _ hjy0
    rw [hφj] at h1
    have e : j (ρ σ y0) = s0⁻¹ * (s0 * j (ρ σ y0) * s0⁻¹) * s0 := by group
    rw [e]
    exact W.mul_mem (W.mul_mem (W.inv_mem hs0) h1) hs0
  have hq : (s⁻¹ * φ s) * s0 ∈ W := W.mul_mem (hφW s) hs0
  have e1 : φ (s * j y0 * s⁻¹) =
      s * (((s⁻¹ * φ s) * s0) * j (ρ σ y0) * ((s⁻¹ * φ s) * s0)⁻¹) * s⁻¹ := by
    simp only [map_mul, map_inv, hφj]; group
  have e2 : ∀ q m : D, q ∈ W → m ∈ W → l (s * (q * m * q⁻¹) * s⁻¹) = l (s * m * s⁻¹) := by
    intro q m hq hm
    have : s * (q * m * q⁻¹) * s⁻¹ = (s * q * s⁻¹) * (s * m * s⁻¹) * (s * q * s⁻¹)⁻¹ := by group
    rw [this]
    exact isHom_map_conj₂ p hl (hWn.conj_mem _ hq s) (hWn.conj_mem _ hm s)
  have hcont : Continuous fun z => s * j z * s⁻¹ := (continuous_const.mul hj).mul continuous_const
  have hmaps : ∀ z ∈ W.comap j, s * j z * s⁻¹ ∈ W := fun z hz => hWn.conj_mem _ hz s
  have hls : IsHom p (W.comap j) (fun z => l (s * j z * s⁻¹)) := by
    refine ⟨hl.1.comp hcont.continuousOn (fun z hz => hmaps z hz), fun z hz z' hz' => ?_⟩
    show l (s * j (z * z') * s⁻¹) = l (s * j z * s⁻¹) + l (s * j z' * s⁻¹)
    rw [show s * j (z * z') * s⁻¹ = (s * j z * s⁻¹) * (s * j z' * s⁻¹) by
      simp only [map_mul]; group]
    exact hl.2 _ (hmaps z hz) _ (hmaps z' hz')
  rw [e1, e2 _ _ hq hm]
  exact hu _ hls
end

theorem tate_false_of_mul_eq_chiZ_of_weights_sum_ne_one {H0 : Subgroup (padicInertiaSubgroup p)} (hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p)
    {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hHH0 : H ≤ H0)
    {a a' : ℂ_[p]} (ha : a ≠ 0) (ha' : a' ≠ 0) {w w' : ℤ} (hww : w + w' ≠ 1)
    (h : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∃ u u' : ℤ_[p],
      (rankOneBaseCp p).ι u * a = (rankOneBaseCp p).ι ((inertiaCyclotomicChar p (σ : padicInertiaSubgroup p) ^ w : ℤ_[p]ˣ) : ℤ_[p]) *
        ((σ : padicInertiaSubgroup p) • a) ∧
      (rankOneBaseCp p).ι u' * a' = (rankOneBaseCp p).ι ((inertiaCyclotomicChar p (σ : padicInertiaSubgroup p) ^ w' : ℤ_[p]ˣ) : ℤ_[p]) *
        ((σ : padicInertiaSubgroup p) • a') ∧ u * u' = cyclotomicCharPadicInt₃ p σ) : False := by
  refine mul_ne_zero ha ha' (tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul hD0 H hH (1 - (w + w')) (by omega) (a * a') ?_)
  intro σ hσ
  obtain ⟨u, u', h1, h2, h3⟩ := h ⟨σ, hHH0 hσ⟩ hσ
  change (rankOneBaseCp p).ι u * a = cyclotomicCharPow p σ w * (σ • a) at h1
  change (rankOneBaseCp p).ι u' * a' = cyclotomicCharPow p σ w' * (σ • a') at h2
  have hχ : (rankOneBaseCp p).ι (cyclotomicCharPadicInt₃ p ⟨σ, hHH0 hσ⟩) = cyclotomicCharPow p σ 1 := by
    simp [cyclotomicCharPow, cyclotomicCharPadicInt₃]
  have inv : ∀ k, cyclotomicCharPow p σ (-k) * cyclotomicCharPow p σ k = 1 := fun k => by
    rw [chiPow_add, neg_add_cancel, chiPow_zero]
  have ea : σ • a = cyclotomicCharPow p σ (-w) * ((rankOneBaseCp p).ι u * a) := by
    rw [h1, ← mul_assoc, inv, one_mul]
  have ea' : σ • a' = cyclotomicCharPow p σ (-w') * ((rankOneBaseCp p).ι u' * a') := by
    rw [h2, ← mul_assoc, inv, one_mul]
  have hs : ∀ x : ℂ_[p], σ • x = MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ x :=
    fun x => rfl
  rw [hs, map_mul, ← hs, ← hs, ea, ea']
  have hu : (rankOneBaseCp p).ι u * (rankOneBaseCp p).ι u' = cyclotomicCharPow p σ 1 := by
    rw [← map_mul, h3, hχ]
  calc _ = (cyclotomicCharPow p σ (-w) * cyclotomicCharPow p σ (-w') * cyclotomicCharPow p σ 1) * (a * a') := by
        rw [← hu]; ring
    _ = _ := by
        rw [chiPow_add, chiPow_add, show -w + -w' + 1 = 1 - (w + w') by ring]

theorem weights_orthogonal_in_double : WeightsOrthogonalInDoubleOfSumNeOne p := by
  intro hGRP hPHI H0 F _ _ _ _ _ _ ρ g n α β x hM D _ _ _ _ _ _ G A B i i' r t c0 hD hn1
    c c' w w' hw hw' hww W hWn hWo g' a' b' hS y y' hy hy' l hl hdual
  have hPF : ProP p F := hM.1.2.2.1
  obtain ⟨-, -, hdesc⟩ := hGRP F g n α β x hPF hM.2.1 D G A B i i' r t c0 hD
  obtain ⟨s, y0, rfl, hy0⟩ := hdesc W c y hWn hWo hy
  obtain ⟨s', y0', rfl, hy0'⟩ := hdesc W c' y' hWn hWo hy'
  have hic : Continuous i := hD.2.2.1
  have hWn' : (W.comap i).Normal := hWn.comap i
  have hWo' : IsOpen ((W.comap i : Subgroup F) : Set F) := hWo.preimage hic
  obtain ⟨H1, a, hH1o, hH1H0, -, ha, h1⟩ := hw (W.comap i) hWn' hWo' y0 hy0
  obtain ⟨H2, a2, hH2o, hH2H0, -, ha2, h2⟩ := hw' (W.comap i) hWn' hWo' y0' hy0'
  obtain ⟨H3, hH3o, hH3H0, h3⟩ :=
    hPHI H0 F ρ g n α β x hM D G A B i i' r t c0 hD hn1 W hWn hWo g' a' b' hS
  have hmem0 : y0 ∈ W.comap i := mem_of_isLift hy0
  have hmem0' : y0' ∈ W.comap i := mem_of_isLift hy0'
  have hyW' : s' * i y0' * s'⁻¹ ∈ W := hWn.conj_mem _ hmem0' s'
  by_contra hne
  refine tate_false_of_mul_eq_chiZ_of_weights_sum_ne_one p (H0 := H0) (diffQuotientLimitZero_of_ne_two hM.1.1) (H := H1 ⊓ H2 ⊓ H3) ?_ ?_ ha ha2 hww ?_
  · simp only [Subgroup.coe_inf]; exact (hH1o.inter hH2o).inter hH3o
  · exact fun z hz => hH1H0 hz.1.1
  intro σ hσ
  obtain ⟨u, hua, hu⟩ := h1 σ hσ.1.1
  obtain ⟨u', hua', hu'⟩ := h2 σ hσ.1.2
  obtain ⟨φ, hφc, hφi, hφW, hφom⟩ := h3 σ hσ.2
  refine ⟨u, u', hua, hua', ?_⟩
  have hφWm : ∀ z ∈ W, φ z ∈ W := fun z hz => by
    have := W.mul_mem hz (hφW z); simpa using this
  have hφh : ∀ l, IsHom p W l → IsHom p W (fun z => l (φ z)) := fun l hl =>
    ⟨hl.1.comp hφc.continuousOn hφWm, fun z hz z' hz' => by
      simp only [map_mul]; exact hl.2 _ (hφWm z hz) _ (hφWm z' hz')⟩
  have hφj : ∀ z, φ (i z) = 1 * i (ρ σ z) * 1⁻¹ := fun z => by simp [hφi]
  have key := mul_sub_cyclotomic_mul_dual_eq_zero p hS φ hφWm hφh (Units.ne_zero _) hφom hyW'
    (multiplier_conj_image_in_double p ρ i hic hWn φ hφW W.one_mem σ hφj hmem0 s hu)
    (multiplier_conj_image_in_double p ρ i hic hWn φ hφW W.one_mem σ hφj hmem0' s' hu') hl hdual
  rcases mul_eq_zero.1 key with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h hne

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OrthogonalWeightsDouble
