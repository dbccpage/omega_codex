import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroups.CappedPairingOrthogonality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.WeightOneMultiplicity.LowerBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroups.CappedPairing

namespace AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
  [T2Space V] [TotallyDisconnectedSpace V] {H1 : Subgroup (padicInertiaSubgroup p)} {ρ1 : H1 →* MulAut V}
  {g m : ℕ} {α β : Fin g → V} {y : Fin (m + 1) → V}

theorem isHom_eq_zero_of_cappedPairing_dual_atEveryPrime (hyp : MarkedGaloisHypothesesAtEveryPrime p H1 V ρ1 α β y) (hW : OnlyWeightsZeroOne p ρ1) (d d' : V)
    (hvan : ∀ (H : Subgroup (padicInertiaSubgroup p)) (φ : (⊤ : Subgroup V) → ℂ_[p]),
      IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H1 → isCyclotomicEigenHom p ρ1 ⊤ H 1 φ →
        (∀ e, φ (iso0_t (y e)) = 0) → φ (iso0_t d) = 0 ∧ φ (iso0_t d') = 0)
    (l : V → ℤ_[p]) (hl : IsHom p ⊤ l) (hly : ∀ e, l (y e) = 0)
    (hdual : ∀ l', IsHom p ⊤ l' → (∀ e, l' (y e) = 0) →
      om p (fun j => iso0_t (α j)) (fun j => iso0_t (β j)) l l' = l' d) : l d' = 0 := by
  classical
  obtain ⟨H, hH, hHH1, -, hsp⟩ := hyp.1.2.2.2.2.2 ⊤ isOpen_univ
  have hlamH : isContinuousHomToCp p ⊤ (fun u : (⊤ : Subgroup V) => (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (l u)) :=
    u0_h2_isHomC p hl
  have hlamy : ∀ e, (fun u : (⊤ : Subgroup V) => (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (l u)) (iso0_t (y e)) = 0 :=
    fun e => by simp [iso0_t, hly e]
  obtain ⟨n, c, ψ0, r, bb, φ, hψ0, hψ0y, hφ, hφy, hlame⟩ :=
    gr_dec_atEveryPrime p hyp hW hH hHH1 hsp _ hlamH hlamy
  obtain ⟨lam0, hlam0⟩ : ∃ f : (⊤ : Subgroup V) → ℂ_[p], f = fun u => ∑ i, c i * ψ0 i u := ⟨_, rfl⟩
  obtain ⟨lam1, hlam1⟩ : ∃ f : (⊤ : Subgroup V) → ℂ_[p], f = fun u => ∑ j, bb j * φ j u := ⟨_, rfl⟩
  have hlam0H : isContinuousHomToCp p ⊤ lam0 := by
    rw [hlam0]
    exact ⟨continuous_finset_sum _ (fun i _ => continuous_const.mul (hψ0 i).1.1), fun u v => by
      simp only [(hψ0 _).1.2, mul_add, Finset.sum_add_distrib]⟩
  have e0 : lam0 = fun u : (⊤ : Subgroup V) => (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (l u) - lam1 u := by
    funext u
    rw [hlam0, hlam1]
    have := hlame u
    rw [this]
    ring
  have horth : ∀ f : (⊤ : Subgroup V) → ℂ_[p], isContinuousHomToCp p ⊤ f → (∀ e, f (iso0_t (y e)) = 0) →
      intersectionFormCp p (fun j => iso0_t (α j)) (fun j => iso0_t (β j)) lam0 f = 0 := by
    intro f hf hfy
    obtain ⟨n', c', ψ0', r', bb', φ', hψ0', hψ0y', hφ', hφy', hfe⟩ :=
      gr_dec_atEveryPrime p hyp hW hH hHH1 hsp f hf hfy
    have hfs : ∀ u, f u = ∑ j : Fin n' ⊕ Fin r', (Sum.elim c' bb' j) * (Sum.elim ψ0' φ' j) u := by
      intro u
      rw [Fintype.sum_sum_type]
      simpa using hfe u
    rw [intersectionFormCp_sum_right p _ _ lam0 f _ _ hfs, Fintype.sum_sum_type]
    have h1 : ∀ i', intersectionFormCp p (fun j => iso0_t (α j)) (fun j => iso0_t (β j)) lam0 (ψ0' i') = 0 := by
      intro i'
      rw [intersectionFormCp_sum_left p _ _ lam0 (ψ0' i') c ψ0 (fun u => by rw [hlam0])]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [form_eq_zero_of_eigen_weights_sum_ne_one_atEveryPrime p hyp hH hHH1 (hψ0 i) (hψ0' i') (fun c => hψ0y i c.succ)
        (fun c => hψ0y' i' c.succ) (by norm_num), mul_zero]
    have h2 : ∀ j', intersectionFormCp p (fun j => iso0_t (α j)) (fun j => iso0_t (β j)) lam0 (φ' j') = 0 := by
      intro j'
      rw [e0, cappedPairing_sub_left, cappedPairing_baseChange_dual_atEveryPrime p hyp d l hdual (φ' j') (hφ' j').1 (hφy' j'),
        (hvan H (φ' j') hH hHH1 (hφ' j') (hφy' j')).1,
        intersectionFormCp_sum_left p _ _ lam1 (φ' j') bb φ (fun u => by rw [hlam1])]
      rw [Finset.sum_eq_zero fun j _ => by
        rw [form_eq_zero_of_eigen_weights_sum_ne_one_atEveryPrime p hyp hH hHH1 (hφ j) (hφ' j') (fun c => hφy j c.succ)
          (fun c => hφy' j' c.succ) (by norm_num), mul_zero]]
      ring
    simp [h1, h2]
  have hlam0z : lam0 = 0 := by
    apply markSys_hom_eq_zero_of_generators p hyp.2.1 hlam0H
    obtain ⟨π0, hπ0, hπ0e, -⟩ := AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_dual_homs p (iso0_mmgen p hyp.2.1)
    have hv : ∀ i₀ j, π0 i₀ (iso0_gen α β y j : V) = if j = i₀ then 1 else 0 := hπ0e
    have hπ0y : ∀ (i₀ : Fin g ⊕ Fin g) e, π0 (.inl i₀) (y e) = 0 := by
      intro i₀ e
      have hsc : ∀ c : Fin m, π0 (.inl i₀) (y c.succ) = 0 := fun c => by
        have := hv (.inl i₀) (.inr c)
        simpa [iso0_gen, iso0_t] using this
      have hs := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights.sum_cusps_eq_zero_of_relator_eq_one p α β y hyp.2.1.2.2.1
        (fun v => (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (π0 (.inl i₀) v))
        (fun u v => by simp only [(hπ0 _).2 u (Subgroup.mem_top _) v (Subgroup.mem_top _), map_add])
      rw [Fin.sum_univ_succ] at hs
      simp only [hsc, map_zero, Finset.sum_const_zero, add_zero] at hs
      exact Fin.cases (motive := fun e => π0 (.inl i₀) (y e) = 0) (u0_h2_iota_inj p hs) hsc e
    have hort : ∀ i₀ : Fin g ⊕ Fin g, intersectionFormCp p (fun j => iso0_t (α j)) (fun j => iso0_t (β j)) lam0
        (fun u => (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (π0 (.inl i₀) u)) = 0 := fun i₀ =>
      horth _ (u0_h2_isHomC p (hπ0 (.inl i₀))) (fun e => by simp [iso0_t, hπ0y i₀ e])
    intro j
    rcases j with (i | i) | c
    · have h := hort (.inr i)
      unfold intersectionFormCp at h
      have hv1 : ∀ i', (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (π0 (.inl (.inr i)) ((iso0_t (β i') : (⊤ : Subgroup V)) : V)) =
          if i' = i then 1 else 0 := fun i' => by
        have := hv (.inl (.inr i)) (.inl (.inr i'))
        simp only [iso0_gen, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq] at this
        rw [this]
        split_ifs <;> simp
      have hv2 : ∀ i', (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (π0 (.inl (.inr i)) ((iso0_t (α i') : (⊤ : Subgroup V)) : V)) = 0 :=
        fun i' => by
        have := hv (.inl (.inr i)) (.inl (.inl i'))
        simp only [iso0_gen, Sum.elim_inl, reduceCtorEq, Sum.inl.injEq, if_false] at this
        rw [this, map_zero]
      simp only [hv1, hv2, mul_ite, mul_one, mul_zero, sub_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at h
      exact h
    · have h := hort (.inl i)
      unfold intersectionFormCp at h
      have hv1 : ∀ i', (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (π0 (.inl (.inl i)) ((iso0_t (α i') : (⊤ : Subgroup V)) : V)) =
          if i' = i then 1 else 0 := fun i' => by
        have := hv (.inl (.inl i)) (.inl (.inl i'))
        simp only [iso0_gen, Sum.elim_inl, Sum.inl.injEq] at this
        rw [this]
        split_ifs <;> simp
      have hv2 : ∀ i', (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (π0 (.inl (.inl i)) ((iso0_t (β i') : (⊤ : Subgroup V)) : V)) = 0 :=
        fun i' => by
        have := hv (.inl (.inl i)) (.inl (.inr i'))
        simp only [iso0_gen, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, Sum.inl.injEq, if_false] at this
        rw [this, map_zero]
      simp only [hv1, hv2, mul_ite, mul_one, mul_zero, zero_sub, Finset.sum_neg_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_eq_zero] at h
      exact h
    · show lam0 (iso0_gen α β y (.inr c)) = 0
      rw [hlam0]
      simp only [iso0_gen, Sum.elim_inr]
      exact Finset.sum_eq_zero fun i _ => by rw [hψ0y i c.succ, mul_zero]
  have h := hlame (iso0_t d')
  have h0 : ∑ i, c i * ψ0 i (iso0_t d') = 0 := by
    have := congrFun hlam0z (iso0_t d')
    rw [hlam0] at this
    exact this
  rw [h0, zero_add] at h
  simp only [fun j => (hvan H (φ j) hH hHH1 (hφ j) (hφy j)).2, mul_zero, Finset.sum_const_zero] at h
  exact u0_h2_iota_inj p h

end

end

end AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups
