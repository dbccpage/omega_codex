import Gln.AnabelianGeometry.TeichmullerForms.Theta.LagrangianHalf.Symmetries

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Half
open Matrix Siegel Series Metric States Filter Topology

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n] {δ : ℚ_[p]} {K : Subfield ℂ}

theorem isUltrametricDist_prod (X : Type*) [PseudoMetricSpace X] [IsUltrametricDist X] :
    IsUltrametricDist (X × X) :=
  ⟨fun x y z => (max_le_max (dist_triangle_max x.1 y.1 z.1) (dist_triangle_max x.2 y.2 z.2)).trans_eq
    (max_max_max_comm ..)⟩

theorem sum_halfTest {c : ℚ_[p]} (h0 : c ≠ 0) (h1 : ‖c‖ ≤ 1) {ξ : n → ℚ_[p]} (hξ : ‖ξ‖ ≤ 1)
    (a : n → ℚ_[p]) (x : (n → ℚ_[p]) × (n → ℚ_[p])) :
    ∑ b, stdChar p (-ξ ⬝ᵥ c⁻¹ • digits c b) * halfTest (Sum.elim (c⁻¹ • digits c b) (-a)) x =
      if ‖x.1 - ξ‖ ≤ ‖c‖ ∧ ‖x.2 - a‖ ≤ 1 then (modulus c : ℂ) ^ Fintype.card n else 0 := by
  simp only [halfTest, Sum.elim_comp_inl, Sum.elim_comp_inr, ← sub_eq_add_neg]
  by_cases h : ‖x.1‖ ≤ 1 ∧ ‖x.2 - a‖ ≤ 1
  · have := sum_stdChar_digits h0 h1 (ξ := c⁻¹ • (x.1 - ξ))
      (integral_combination 1 (-1) h.1 hξ (by simp) (by simp) (by rw [smul_inv_smul₀ h0]; module))
    simp only [norm_smul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 h0)] at this
    simp only [h, and_true, ite_true, ← this, ← AddChar.map_add_eq_mul, ← add_dotProduct, neg_add_eq_sub]
    simp only [dotProduct_smul, smul_dotProduct]
  · rw [ite_eq_right fun h' : _ ∧ _ =>
      h ⟨integral_combination 1 1 (h'.1.trans h1) hξ (by simp) (by simp) (by module), h'.2⟩]
    simp [h]

def summedIn {Λ X : Type*} (w : Λ → ℂ) (x : Λ → X) (S : Submodule K ℂ) : Submodule K (X → ℂ) where
  carrier := {Φ | ∃ s ∈ S, HasSum (fun v => w v * Φ (x v)) s}
  zero_mem' := ⟨0, S.zero_mem, by simp⟩
  add_mem' := fun ⟨s, hs, h⟩ ⟨t, ht, h'⟩ => ⟨s + t, S.add_mem hs ht, by simpa [mul_add] using h.add h'⟩
  smul_mem' := fun c _ ⟨s, hs, h⟩ =>
    ⟨c • s, S.smul_mem c hs, (h.mul_left c.1).congr_fun fun _ => mul_left_comm ..⟩

theorem mem_of_eq_sum {X I : Type*} [Fintype I] {T : Submodule K (X → ℂ)} {Φ : X → ℂ} {c : I → ℂ}
    {f : I → X → ℂ} (hc : ∀ i, c i ∈ K) (hf : ∀ i, f i ∈ T) (h : ∀ x, Φ x = ∑ i, c i * f i x) : Φ ∈ T := by
  rw [show Φ = ∑ i, (⟨c i, hc i⟩ : K) • f i from funext fun x => by rw [h, Finset.sum_apply]; rfl]
  exact T.sum_mem fun i _ => T.smul_mem _ (hf i)

section
variable {Λ : Type*} {w : Λ → ℂ} {x : Λ → (n → ℚ_[p]) × (n → ℚ_[p])} {S : Submodule K ℂ}
  (hs : HasSymmetries δ w x) (h0 : δ ≠ 0) (h1 : ‖δ‖ < 1) (hK : ∀ t, stdChar p t ∈ K)
  (hS : ∀ y, halfTest y ∈ summedIn w x S) {B : Set ((n → ℚ_[p]) × (n → ℚ_[p]))}
include hs h0 h1 hK hS

theorem HasSymmetries.ball_mem (j : ℕ) {z : (n → ℚ_[p]) × (n → ℚ_[p])} (hz : ‖δ ^ j • z.1‖ ≤ 1) :
    (fun v => if ‖v - z‖ ≤ ‖δ ^ j‖ then 1 else 0) ∈ summedIn w x S := by
  obtain ⟨σ, hσ⟩ := hs.exists_pow j
  replace h0 := pow_ne_zero j h0
  replace h1 : ‖δ ^ j‖ ≤ 1 := norm_pow δ j ▸ pow_le_one₀ (norm_nonneg _) h1.le
  generalize δ ^ j = ε at *
  obtain ⟨s, hs, h⟩ := (summedIn w x S).smul_mem ((modulus (ε * ε) : K) ^ Fintype.card n)⁻¹
    (mem_of_eq_sum (fun _ => hK _) (fun _ => hS _) fun v =>
      (sum_halfTest (mul_ne_zero h0 h0) (integral_mul h1 h1) hz (ε⁻¹ • z.2) v).symm)
  refine ⟨s, hs, σ.hasSum_iff.1 (h.congr_fun fun v => ?_)⟩
  have hpos := norm_pos_iff.2 h0
  have e₁ : ε⁻¹ • (x v).1 - z.1 = ε⁻¹ • ((x v).1 - ε • z.1) := by simp [smul_sub, h0]
  have e₂ : ε • (x v).2 - z.2 = ε • ((x v).2 - ε⁻¹ • z.2) := by simp [smul_sub, h0]
  simp only [Function.comp_apply, hσ, norm_prod_le_iff, Prod.fst_sub, Prod.snd_sub, e₁, e₂, norm_smul,
    norm_inv, inv_mul_le_iff₀ hpos, mul_le_iff_le_one_right hpos, norm_mul, Pi.smul_apply]
  split_ifs <;> simp [Subfield.smul_def, NeZero.ne p]

theorem HasSymmetries.indicator_one_mem (hB : IsCompactOpen B) :
    (B.indicator fun _ => 1) ∈ summedIn w x S := by
  have := isUltrametricDist_prod (n → ℚ_[p])
  obtain ⟨R, hR, hBR⟩ := hB.1.isBounded.exists_pos_norm_le
  obtain ⟨j, ⟨s, h⟩, hj⟩ := ((tendsto_norm_pow h0 h1).eventually ((eventually_exists_isTiling hB).and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (inv_pos.2 hR))))).exists
  refine mem_of_eq_sum (fun _ => K.one_mem) (fun a : s => hs.ball_mem h0 h1 hK hS j (z := a) ?_)
    fun v => by simp only [one_mul, ← h.sum_ite (F := fun _ => (1 : ℂ)) fun _ _ _ => rfl]
  rw [norm_smul, ← inv_mul_cancel₀ hR.ne']
  gcongr
  exact (norm_fst_le _).trans (hBR _ (h.mem a))

theorem HasSymmetries.indicator_mem (hB : IsCompactOpen B) {f : _ → ℚ_[p]} (hf : Continuous f) :
    (B.indicator fun v => stdChar p (f v)) ∈ summedIn w x S := by
  obtain ⟨R, hR, hBR⟩ := (hB.1.image hf).isBounded.subset_closedBall_lt 0 0
  obtain ⟨r, ⟨s, h⟩, hr⟩ := ((eventually_exists_isTiling (isCompactOpen_closedBall (0 : ℚ_[p]) hR)).and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds one_pos))).exists
  have hc (a : s) := (IsUltrametricDist.isClopen_closedBall a.1 h.pos.ne').preimage hf
  refine mem_of_eq_sum (fun a : s => hK a)
    (fun a => hs.indicator_one_mem h0 h1 hK hS ⟨hB.1.inter_right (hc a).1, hB.2.inter (hc a).2⟩) fun v => ?_
  by_cases hv : v ∈ B
  · have := h.sum_ite (fun _ _ h => stdChar_isUnramified.eq_of_sub (h.trans hr)) (f v)
    rw [Set.indicator_of_mem (hBR ⟨v, hv, rfl⟩)] at this
    simpa [Set.indicator, hv, dist_eq_norm] using this.symm
  · simp [hv]

end

theorem IsTwist.theta_mul_theta_mem {Q : Matrix n n ℤ} (hQ : IsTwist p Q) {τ : Matrix n n ℂ}
    (hτ : τ ∈ upperHalfSpace n) (hc : Commute τ (Q.map (↑))) (hK : ∀ t, stdChar p t ∈ K)
    {S : Submodule K ℂ} (hS : ∀ y, onGraph Q (theta (p := p) τ) y ∈ S) (y z : n ⊕ n → ℚ_[p]) :
    theta τ y * theta τ z ∈ S := by
  have := isUltrametricDist_prod (n → ℚ_[p])
  obtain ⟨g, hg⟩ : ∃ g : _ ≃L[ℚ_[p]] _, ∀ v, components (p := p) Q v = g v :=
    ⟨(LinearEquiv.ofInjectiveEndo _ hQ.injective_components).toContinuousLinearEquiv, fun _ => rfl⟩
  obtain ⟨s, hs, h⟩ := (hQ.hasSymmetries hτ.1 hc).indicator_mem (weilUnit_ne_zero p)
    (norm_weilUnit_lt_one p) hK (S := S)
    (fun y => ⟨_, S.smul_mem ⟨_, K.inv_mem (K.pow_mem (natCast_mem K _) _)⟩ (hS y), hQ.hasSum_onGraph hτ y⟩)
    ((isCompactOpen_closedBall (-y ∘ Sum.inr, -z ∘ Sum.inr) one_pos).image g)
    (f := fun v => (g.symm v).1 ⬝ᵥ y ∘ .inl + splitForm y / 2 + ((g.symm v).2 ⬝ᵥ z ∘ .inl + splitForm z / 2))
    (by fun_prop)
  rwa [(hasSum_theta_mul_theta hτ y z).unique (h.congr_fun fun v => congrArg _ ?_)]
  rw [position_apply, hg, Set.indicator_image g.injective, thetaTest, thetaTest, ite_zero_mul_ite_zero,
    ← AddChar.map_add_eq_mul]
  simp [Set.indicator, dist_eq_norm]

end MainClauses.AnabelianReciprocity.Forms.Theta.Half
