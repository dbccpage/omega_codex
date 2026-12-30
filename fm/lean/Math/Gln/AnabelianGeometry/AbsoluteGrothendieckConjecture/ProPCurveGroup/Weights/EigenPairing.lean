import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Weights.EigenCombination

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {g m : ℕ} {α β : Fin g → F} {x : Fin (m + 1) → F}
  {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}

theorem wt_w_span {K : Type} [Field K] {n : ℕ} (v : Fin n → K) {S : Set (Fin n → K)} {c : Fin n → K}
    (hc : c ∈ Submodule.span K S) (h : ∀ d ∈ S, ∑ i, d i * v i = 0) : ∑ i, c i * v i = 0 := by
  induction hc using Submodule.span_induction with
  | mem d hd => exact h d hd
  | zero => simp
  | add a b _ _ ha hb => simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha, hb, add_zero]
  | smul a b _ hb => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hb, mul_zero]

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem wt_w_comb {H : Subgroup (padicInertiaSubgroup p)} {n : ℕ} (d : Fin n → ℂ_[p])
    (ψ : Fin n → (⊤ : Subgroup F) → ℂ_[p]) (w : Fin n → ℤ) (k : ℤ) (hψ : ∀ i, isCyclotomicEigenHom p ρ ⊤ H (w i) (ψ i))
    (hfix : ∀ σ ∈ H, ∀ i, σ • d i = d i) (hk : ∀ i, d i ≠ 0 → w i = k) :
    isCyclotomicEigenHom p ρ ⊤ H k (fun u => ∑ i, d i * ψ i u) := by
  refine ⟨⟨continuous_finsetSum _ fun i _ => continuous_const.mul (hψ i).1.1, fun u v => ?_⟩, ?_⟩
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hψ i).1.2, mul_add]
  · intro σ hσ u h
    rw [padicInertia_smul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [padicInertia_smul_mul, hfix σ hσ i, (hψ i).2 σ hσ u h]
    by_cases hi : d i = 0
    · rw [hi, zero_mul, zero_mul, mul_zero]
    · rw [hk i hi]
      ring

theorem wt_w_orth (hyp : MarkedGaloisHypotheses p H0 F ρ α β x) {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hH0 : H ≤ H0) {k : ℤ} {φ : (⊤ : Subgroup F) → ℂ_[p]}
    (hφ : isCyclotomicEigenHom p ρ ⊤ H k φ) (hc : ∀ c : Fin m, φ (iso0_t (x c.succ)) = 0) {n : ℕ}
    (c : Fin n → ℂ_[p]) (ψ : Fin n → (⊤ : Subgroup F) → ℂ_[p]) (w : Fin n → ℤ)
    (hψ : ∀ i, isCyclotomicEigenHom p ρ ⊤ H (w i) (ψ i)) (hw : ∀ i, k + w i ≠ 1)
    (hc' : ∀ b : Fin m, ∑ i, c i * ψ i (iso0_t (x b.succ)) = 0) :
    ∑ i, c i * intersectionFormCp p (fun j => iso0_t (α j)) (fun j => iso0_t (β j)) φ (ψ i) = 0 := by
  classical
  have hcore := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.relations_mem_span_fixed_single_weight (diffQuotientLimitZero_of_ne_two hyp.1.1) H hH (X := Fin m) (fun i => w i - 1)
    (fun i b => ψ i (iso0_t (x b.succ)))
    (fun σ hσ b => ⟨b, fun i => wt_w_val hyp.2.2 hH0 (hψ i) σ hσ b.succ⟩) _ c le_rfl hc'
  refine wt_w_span (fun i => intersectionFormCp p (fun j => iso0_t (α j)) (fun j => iso0_t (β j)) φ (ψ i)) hcore ?_
  · rintro d ⟨hd, k0, hk0, hfix⟩
    by_cases hz : ∀ i, d i = 0
    · simp [hz]
    obtain ⟨i0, hi0⟩ := not_forall.1 hz
    have hE := wt_w_comb d ψ w (w i0) hψ hfix fun i hi => by
      have h1 : w i - 1 = k0 := hk0 i hi
      have h2 : w i0 - 1 = k0 := hk0 i0 hi0
      omega
    have h1 := form_eq_zero_of_eigen_weights_sum_ne_one p hyp hH hH0 hφ hE hc hd (hw i0)
    rw [intersectionFormCp_sum_right p _ _ φ _ d ψ (fun _ => rfl)] at h1
    exact h1

theorem wt_w_top (hyp : MarkedGaloisHypotheses p H0 F ρ α β x) (hL : HasHodgeTateWeightsLeOne p ρ ⊤) {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {k : ℤ} {φ : (⊤ : Subgroup F) → ℂ_[p]} (h0 : φ ≠ 0)
    (hφ : isCyclotomicEigenHom p ρ ⊤ H k φ) : k = 0 ∨ k = 1 := by
  classical
  obtain ⟨H2, hH2, hH20, -, hsp⟩ := hL
  have ho : IsOpen ((H ⊓ H2 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := hH.inter hH2
  have h0' : H ⊓ H2 ≤ H0 := inf_le_right.trans hH20
  have hφ' : isCyclotomicEigenHom p ρ ⊤ (H ⊓ H2) k φ := wt_w_mono inf_le_left hφ
  have hle : k ≤ 1 := by
    obtain ⟨n, c, ψ, w, hψ, he⟩ := hsp φ hφ.1
    obtain ⟨i, hi⟩ := wt_w_mem hyp.1.1 ho h0' h0 hφ' c ψ w (fun i => wt_w_mono inf_le_right (hψ i).1) he
    exact hi ▸ (hψ i).2
  by_contra hk
  have hneg : k < 0 := by omega
  have hc : ∀ c : Fin m, φ (iso0_t (x c.succ)) = 0 := fun c => by
    refine tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul (diffQuotientLimitZero_of_ne_two hyp.1.1) _ ho (1 - k) (by omega) _ fun σ hσ => ?_
    have h1 := congrArg (fun z => cyclotomicCharPow p σ (1 - k) * z) (wt_w_val hyp.2.2 h0' hφ' σ hσ c.succ)
    simp only [← mul_assoc, chiPow_add] at h1
    rw [h1, show 1 - k + (k - 1) = 0 by ring, chiPow_zero, one_mul]
  obtain ⟨π, hπ, hπe, -⟩ := exists_dual_homs p (iso0_mmgen p hyp.2.1)
  have hom : ∀ j : Fin g ⊕ Fin g, intersectionFormCp p (fun j => iso0_t (α j)) (fun j => iso0_t (β j)) φ
      (fun u => (rankOneBaseCp p).ι (π (.inl j) u)) = 0 := fun j => by
    obtain ⟨n, c, ψ, w, hψ, he⟩ := hsp _ (u0_h2_isHomC p (hπ (.inl j)))
    rw [intersectionFormCp_sum_right p _ _ φ _ c ψ (congrFun he)]
    refine wt_w_orth hyp ho h0' hφ' hc c ψ w (fun i => wt_w_mono inf_le_right (hψ i).1)
      (fun i => by have := (hψ i).2; omega) fun b => ?_
    have h1 := congrFun he (iso0_t (x b.succ))
    have h2 := hπe (.inl j) (.inr b)
    rw [if_neg (by simp)] at h2
    have h3 : π (.inl j) (iso0_t (x b.succ) : (⊤ : Subgroup F)) = 0 := h2
    rw [← h1, h3, map_zero]
  have ha : ∀ (j : Fin g ⊕ Fin g) (i : Fin g), π (.inl j) (iso0_t (α i) : (⊤ : Subgroup F)) =
      if (Sum.inl (Sum.inl i) : (Fin g ⊕ Fin g) ⊕ Fin m) = .inl j then 1 else 0 :=
    fun j i => hπe (.inl j) (.inl (.inl i))
  have hb : ∀ (j : Fin g ⊕ Fin g) (i : Fin g), π (.inl j) (iso0_t (β i) : (⊤ : Subgroup F)) =
      if (Sum.inl (Sum.inr i) : (Fin g ⊕ Fin g) ⊕ Fin m) = .inl j then 1 else 0 :=
    fun j i => hπe (.inl j) (.inl (.inr i))
  refine h0 (markSys_hom_eq_zero_of_generators p hyp.2.1 hφ.1 ?_)
  rintro ((i | i) | b)
  · have h := hom (.inr i)
    simp only [intersectionFormCp, ha, hb] at h
    simpa [apply_ite, iso0_gen] using h
  · have h := hom (.inl i)
    simp only [intersectionFormCp, ha, hb] at h
    simpa [apply_ite, iso0_gen] using h
  · exact hc b

end
end AbsoluteGrothendieck.CurveSurfaceGroup
