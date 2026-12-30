import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroups.EigenhomomorphismSpan
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CappedGroupWeights.Multiplicities
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CappedGroupWeights.Dimension

namespace AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
  [T2Space V] [TotallyDisconnectedSpace V] {H1 : Subgroup (padicInertiaSubgroup p)} {ρ1 : H1 →* MulAut V}
  {g m : ℕ} {α β : Fin g → V} {y : Fin (m + 1) → V}

theorem gr_cusp_fix (hyp : MarkedGaloisHypotheses p H1 V ρ1 α β y) {H : Subgroup (padicInertiaSubgroup p)} (hHH1 : H ≤ H1)
    {ψ : (⊤ : Subgroup V) → ℂ_[p]} (hψ : isCyclotomicEigenHom p ρ1 ⊤ H 1 ψ) (e : Fin (m + 1)) :
    ψ (iso0_t (y e)) ∈ gr_fix p H := by
  choose ee hee hee1 hex using hyp.2.2
  intro σ hσ
  set σ0 : H1 := ⟨σ, hHH1 hσ⟩ with hσ0
  obtain ⟨t, ht⟩ := hex e σ0
  have h1 := hψ.2 σ0 hσ (iso0_t (y e)) (Subgroup.mem_top _)
  obtain ⟨hu, h2⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights.hom_conj_padic_power_mul p ⊤ isOpen_univ hψ.1 (ee e) (hee e) t 1
    (Subgroup.mem_top _) (inertiaCyclotomicCharVal p σ)
  have e1 : ψ ⟨ρ1 σ0 (y e), Subgroup.mem_top _⟩ =
      (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * ψ (iso0_t (y e)) := by
    have ex : (⟨ρ1 σ0 (y e), Subgroup.mem_top _⟩ : (⊤ : Subgroup V)) =
        ⟨t * ee e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ * 1)) * t⁻¹, hu⟩ :=
      Subtype.ext (by rw [mul_one]; exact ht)
    rw [ex, h2]
    congr 1
    have ex2 : (⟨t * ee e (Multiplicative.ofAdd 1) * t⁻¹, Subgroup.mem_top _⟩ : (⊤ : Subgroup V)) =
        iso0_t t * iso0_t (y e) * (iso0_t t)⁻¹ := Subtype.ext (by simp [iso0_t, hee1])
    rw [ex2, gr_hom_conj p hψ.1]
  have key := h1.symm.trans e1
  have hpow : ((inertiaCyclotomicChar p (σ0 : padicInertiaSubgroup p) ^ (1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) = inertiaCyclotomicCharVal p σ := by
    simp [inertiaCyclotomicCharVal, hσ0]
  rw [hpow] at key
  have hne : (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ≠ 0 := fun h =>
    (inertiaCyclotomicChar p σ).ne_zero (u0_h2_iota_inj p h)
  exact mul_left_cancel₀ hne key

theorem gr_cusp_mem (e : Fin (m + 1)) : (iso0_t (y e) : V) ∈ Cusp y :=
  ⟨e, 1, by rw [one_mul, inv_one, mul_one]; exact AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.self_mem_cyc₃ _⟩

theorem gr_dec (hyp : MarkedGaloisHypotheses p H1 V ρ1 α β y) (hW : OnlyWeightsZeroOne p ρ1) {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hHH1 : H ≤ H1)
    (hsp : ∀ φ : (⊤ : Subgroup V) → ℂ_[p], isContinuousHomToCp p ⊤ φ →
      ∃ (n : ℕ) (c : Fin n → ℂ_[p]) (ψ : Fin n → (⊤ : Subgroup V) → ℂ_[p]) (k : Fin n → ℤ),
        (∀ i, isCyclotomicEigenHom p ρ1 ⊤ H (k i) (ψ i)) ∧ φ = fun u => ∑ i, c i * ψ i u)
    (f : (⊤ : Subgroup V) → ℂ_[p]) (hf : isContinuousHomToCp p ⊤ f) (hfy : ∀ e, f (iso0_t (y e)) = 0) :
    ∃ (n : ℕ) (c : Fin n → ℂ_[p]) (ψ0 : Fin n → (⊤ : Subgroup V) → ℂ_[p]) (r : ℕ)
      (bb : Fin r → ℂ_[p]) (φ : Fin r → (⊤ : Subgroup V) → ℂ_[p]),
      (∀ i, isCyclotomicEigenHom p ρ1 ⊤ H 0 (ψ0 i)) ∧ (∀ i e, ψ0 i (iso0_t (y e)) = 0) ∧
      (∀ j, isCyclotomicEigenHom p ρ1 ⊤ H 1 (φ j)) ∧ (∀ j e, φ j (iso0_t (y e)) = 0) ∧
      ∀ u, f u = ∑ i, c i * ψ0 i u + ∑ j, bb j * φ j u := by
  classical
  obtain ⟨n, c, ψ, k, hψ, hfe⟩ := hsp f hf
  let ψ0 : Fin n → (⊤ : Subgroup V) → ℂ_[p] := fun i => if k i = 0 then ψ i else fun _ => 0
  let ψ1 : Fin n → (⊤ : Subgroup V) → ℂ_[p] := fun i => if k i = 1 then ψ i else fun _ => 0
  have hψ0 : ∀ i, isCyclotomicEigenHom p ρ1 ⊤ H 0 (ψ0 i) := by
    intro i
    by_cases h : k i = 0
    · simp only [ψ0, if_pos h]
      exact h ▸ hψ i
    · simp only [ψ0, if_neg h]
      exact gr_eig_zero p ρ1 H 0
  have hψ1 : ∀ i, isCyclotomicEigenHom p ρ1 ⊤ H 1 (ψ1 i) := by
    intro i
    by_cases h : k i = 1
    · simp only [ψ1, if_pos h]
      exact h ▸ hψ i
    · simp only [ψ1, if_neg h]
      exact gr_eig_zero p ρ1 H 1
  have hsplit : ∀ i u, ψ i u = ψ0 i u + ψ1 i u := by
    intro i u
    by_cases h0 : k i = 0
    · have h1 : k i ≠ 1 := by omega
      simp [ψ0, ψ1, h0, h1]
    by_cases h1 : k i = 1
    · simp [ψ0, ψ1, h0, h1]
    · have hz : ψ i = 0 := by
        by_contra hne
        rcases hW ⊤ H (k i) (ψ i) isOpen_univ hH hHH1 hne (hψ i) with h | h
        · exact h0 h
        · exact h1 h
      simp [ψ0, ψ1, h0, h1, hz]
  have hψ0y : ∀ i e, ψ0 i (iso0_t (y e)) = 0 := by
    intro i e
    by_cases h : k i = 0
    · simp only [ψ0, if_pos h]
      exact AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights.eigen_hom_kills_cusp_of_weight_ne_one p hyp ⊤ isOpen_univ H hH hHH1 (k i) (by omega) (ψ i)
        (hψ i) (iso0_t (y e)) (gr_cusp_mem e)
    · simp only [ψ0, if_neg h]
  have hfe' : ∀ u, f u = ∑ i, c i * ψ0 i u + ∑ i, c i * ψ1 i u := by
    intro u
    rw [hfe, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsplit i u]
    ring
  have hkill : ∀ e, ∑ i, c i * ψ1 i (iso0_t (y e)) = 0 := by
    intro e
    have := hfe' (iso0_t (y e))
    rw [hfy e] at this
    simp only [hψ0y, mul_zero, Finset.sum_const_zero, zero_add] at this
    exact this.symm
  obtain ⟨r, bb, φ, hφ, hφy, hφe⟩ := gr_split p ρ1 c ψ1 hψ1 (fun e => iso0_t (y e))
    (fun i e => gr_cusp_fix p hyp hHH1 (hψ1 i) e) hkill
  exact ⟨n, c, ψ0, r, bb, φ, hψ0, hψ0y, hφ, hφy, fun u => by rw [hfe' u, hφe u]⟩

theorem cappedPairing_baseChange_dual (hyp : MarkedGaloisHypotheses p H1 V ρ1 α β y) (d : V) (l : V → ℤ_[p])
    (hdual : ∀ l', IsHom p ⊤ l' → (∀ e, l' (y e) = 0) →
      om p (fun j => iso0_t (α j)) (fun j => iso0_t (β j)) l l' = l' d)
    (φ : (⊤ : Subgroup V) → ℂ_[p]) (hφ : isContinuousHomToCp p ⊤ φ) (hφy : ∀ e, φ (iso0_t (y e)) = 0) :
    intersectionFormCp p (fun j => iso0_t (α j)) (fun j => iso0_t (β j))
      (fun u => (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (l u)) φ = φ (iso0_t d) := by
  obtain ⟨π, hπ, hπc, hrep⟩ := exists_dual_homs_killing_cusps p hyp.2.1
  have hπy : ∀ j e, π j (y e) = 0 := by
    intro j e
    have hs := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights.sum_cusps_eq_zero_of_relator_eq_one p α β y hyp.2.1.2.2.1
      (fun v => (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (π j v))
      (fun u v => by simp only [(hπ j).2 u (Subgroup.mem_top _) v (Subgroup.mem_top _), map_add])
    rw [Fin.sum_univ_succ] at hs
    simp only [hπc j, map_zero, Finset.sum_const_zero, add_zero] at hs
    exact Fin.cases (motive := fun e => π j (y e) = 0) (u0_h2_iota_inj p hs) (fun c => hπc j c) e
  have hrep' := hrep φ hφ (fun c => hφy c.succ)
  rw [intersectionFormCp_sum_right p _ _ _ φ (fun j => φ (iso0_gen α β y (.inl j)))
    (fun j u => (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (π j u)) hrep', hrep' (iso0_t d)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intersectionFormCp_coe, hdual (π j) (hπ j) (hπy j)]
  rfl

theorem cappedPairing_sub_left {W : Subgroup V} {q : ℕ} (a b : Fin q → W) (f f' ψ : W → ℂ_[p]) :
    intersectionFormCp p a b (fun u => f u - f' u) ψ = intersectionFormCp p a b f ψ - intersectionFormCp p a b f' ψ := by
  unfold intersectionFormCp
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
end

end
end AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups
