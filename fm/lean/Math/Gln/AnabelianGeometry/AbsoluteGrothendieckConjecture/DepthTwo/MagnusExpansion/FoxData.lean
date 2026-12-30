import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FoxMatrices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Statement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SenOperatorDepthTwo
  MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem mem_closed_subgroup_of_basis_mem {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (hF1 : ∀ N : Subgroup F, IsOpen (N : Set F) → N.Normal → ∃ n : ℕ, N.index = p ^ n)
    {V : Subgroup F} (hV : IsOpen (V : Set F)) {d : ℕ} {g : Fin d → V} (hg : IsFreeProPBasis p V d g)
    (K : Subgroup V) (hK : IsClosed (K : Set V)) (hgK : ∀ i, g i ∈ K) (v : V) : v ∈ K := by
  classical
  have hle : Subgroup.closure (Set.range g) ≤ K := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hgK i
  have hd : v ∈ closure (Subgroup.closure (Set.range g) : Set V) := by
    rw [mem_closure_iff]
    intro W hW hvW
    set W' : Set F := Subtype.val '' W with hW'
    have hW'o : IsOpen W' := hV.isOpenMap_subtype_val W hW
    set u : F := (v : F) with hu
    have hU' : IsOpen ((fun w => u * w) ⁻¹' W') := hW'o.preimage (continuous_const_mul u)
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU'
      (by simp only [Set.mem_preimage, mul_one]; exact ⟨v, hvW, rfl⟩)
    set N' : Subgroup F := N.toOpenSubgroup.toSubgroup with hN'
    have : N'.Normal := N.isNormal'
    have hNo : IsOpen (N' : Set F) := N.toOpenSubgroup.isOpen'
    obtain ⟨n, hn⟩ := hF1 N' hNo inferInstance
    have hcard : Nat.card (F ⧸ N') = p ^ n := hn
    have : Finite (F ⧸ N') :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    have hpg : IsPGroup p (F ⧸ N') := IsPGroup.of_card hcard
    set q : F →* F ⧸ N' := QuotientGroup.mk' N' with hqdef
    have hq : IsLocallyConstant (q : F → F ⧸ N') := by
      rw [IsLocallyConstant.iff_exists_open]
      intro a
      refine ⟨(fun w => a⁻¹ * w) ⁻¹' N', hNo.preimage (continuous_const_mul _), ?_, fun w hw => ?_⟩
      · simp [N'.one_mem]
      · exact (QuotientGroup.eq.2 hw).symm
    set φ : V →* F ⧸ N' := q.comp V.subtype with hφ
    have hφlc : IsLocallyConstant (φ : V → F ⧸ N') := by
      rw [MonoidHom.coe_comp]; exact hq.comp_continuous continuous_subtype_val
    set Q : Subgroup (F ⧸ N') := φ.range with hQ
    have hQp : IsPGroup p Q := hpg.to_subgroup Q
    set q' : V →* Q := φ.rangeRestrict with hq'
    have hq'lc : IsLocallyConstant (q' : V → Q) :=
      IsLocallyConstant.desc _ (Subtype.val : Q → F ⧸ N') hφlc Subtype.val_injective
    set K' : Subgroup Q := Subgroup.closure (Set.range fun i => q' (g i)) with hK'
    have hK'p : IsPGroup p K' := hQp.to_subgroup K'
    obtain ⟨f, hf, hfg⟩ := (hg K' hK'p fun i => ⟨q' (g i), Subgroup.subset_closure ⟨i, rfl⟩⟩).exists
    have hlc : IsLocallyConstant (K'.subtype.comp f : V → Q) := by
      rw [MonoidHom.coe_comp]; exact hf.comp _
    have hval : ∀ i, K'.subtype.comp f (g i) = q' (g i) := fun i => by
      show ((f (g i) : K') : Q) = q' (g i)
      rw [hfg i]
    have huniq : q' = K'.subtype.comp f :=
      (hg Q hQp fun i => q' (g i)).unique ⟨hq'lc, fun i => rfl⟩ ⟨hlc, hval⟩
    have hvK : q' v ∈ K' := by rw [huniq]; exact (f v).2
    have hvK' : q' v ∈ (Subgroup.closure (Set.range g)).map q' := by
      rw [MonoidHom.map_closure, ← Set.range_comp]
      exact hvK
    obtain ⟨w, hw, hwq⟩ := Subgroup.mem_map.1 hvK'
    have hφw : q (w : F) = q (v : F) := congrArg Subtype.val hwq
    have hmem : (v : F)⁻¹ * (w : F) ∈ N' := QuotientGroup.eq.1 hφw.symm
    have hWw : (w : F) ∈ W' := by
      have := hN hmem
      simpa [hu] using this
    obtain ⟨w0, hw0, hw0w⟩ := hWw
    have : w0 = w := Subtype.ext hw0w
    exact ⟨w, this ▸ hw0, hw⟩
  exact closure_minimal (fun w hw => hle hw) hK hd

theorem crossedHom_eq_sum_basis_evalPadicIntSeries {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (hF1 : ∀ N : Subgroup F, IsOpen (N : Set F) → N.Normal → ∃ n : ℕ, N.index = p ^ n)
    {V : Subgroup F} (hV : IsOpen (V : Set F)) {d : ℕ} {g : Fin d → V} (hg : IsFreeProPBasis p V d g)
    (D : V → Fin d → padicIntMvPowerSeries p d) (θ : V →* padicIntMvPowerSeries p d)
    (hD : ∀ v w i, D (v * w) i = D v i + θ v * D w i)
    (hDg : ∀ j, D (g j) = Pi.single j 1) (hθg : ∀ j, θ (g j) = 1 + X j)
    (hDlc : ∀ k i, IsLocallyConstant fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (D v i))
    (hθlc : ∀ k, IsLocallyConstant fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (θ v))
    (ψ : V →* ℂ_[p]ˣ) (hψ : IsPPowerOrderChar p V ψ) (φ : V → ℂ_[p]) (hφ : φ ∈ crossedHomSubmodule p V ψ) (v : V) :
    φ v = ∑ i, φ (g i) * evalPadicIntSeries p (fun k => (ψ (g k) : ℂ_[p]) - 1) (D v i) := by
  set z : Fin d → ℂ_[p] := fun k => (ψ (g k) : ℂ_[p]) - 1 with hzdef
  obtain ⟨n, hn⟩ := hψ.2
  have hz : ∀ k, ‖z k‖ < 1 := fun k =>
    norm_sub_one_lt_one_of_pow_prime_pow_eq_one₃ p (n := n) (by rw [← Units.val_pow_eq_pow_val, hn, Units.val_one])
  have ev : ∀ f, evalPadicIntSeries p z f = seriesEvalRingHom p z hz f := fun f => rfl
  have hψc : Continuous fun v => (ψ v : ℂ_[p]) := Units.continuous_val.comp hψ.1.continuous
  have h1 : ∀ v, evalPadicIntSeries p z (θ v) = ψ v := by
    let K : Subgroup V :=
      { carrier := {v | evalPadicIntSeries p z (θ v) = ψ v}
        mul_mem' := fun {a b} (ha : evalPadicIntSeries p z (θ a) = ψ a) (hb : evalPadicIntSeries p z (θ b) = ψ b) => by
          show evalPadicIntSeries p z (θ (a * b)) = ψ (a * b)
          rw [map_mul, ev, map_mul, ← ev, ← ev, ha, hb, map_mul, Units.val_mul]
        one_mem' := by
          show evalPadicIntSeries p z (θ 1) = ψ 1
          rw [map_one, ev, map_one, map_one, Units.val_one]
        inv_mem' := fun {a} (ha : evalPadicIntSeries p z (θ a) = ψ a) => by
          show evalPadicIntSeries p z (θ a⁻¹) = ψ a⁻¹
          have e1 : evalPadicIntSeries p z (θ a) * evalPadicIntSeries p z (θ a⁻¹) = 1 := by
            rw [ev, ev, ← map_mul, ← map_mul θ, mul_inv_cancel, map_one, map_one]
          have e2 : (ψ a : ℂ_[p]) * ψ a⁻¹ = 1 := by
            rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
          rw [ha] at e1
          exact mul_left_cancel₀ (Units.ne_zero (ψ a)) (e1.trans e2.symm) }
    have hKc : IsClosed (K : Set V) := isClosed_eq (continuous_evalPadicIntSeries_of_locallyConstant p z hz _ hθlc) hψc
    refine fun v => mem_closed_subgroup_of_basis_mem p hF1 hV hg K hKc (fun i => ?_) v
    show evalPadicIntSeries p z (θ (g i)) = ψ (g i)
    rw [hθg, ev, map_add, map_one, ← ev, evalPadicIntSeries_X]
    simp [hzdef]
  have hval : ∀ v w i, evalPadicIntSeries p z (D (v * w) i) =
      evalPadicIntSeries p z (D v i) + ψ v * evalPadicIntSeries p z (D w i) := by
    intro v w i
    rw [hD, ev, map_add, map_mul, ← ev, ← ev, ← ev, h1]
  set S : V → ℂ_[p] := fun v => ∑ i, φ (g i) * evalPadicIntSeries p z (D v i) with hSdef
  have hS : ∀ v w, S (v * w) = S v + ψ v * S w := by
    intro v w
    simp only [hSdef, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hval]; ring
  set δ : V → ℂ_[p] := fun v => φ v - S v with hδdef
  have hδ : ∀ v w, δ (v * w) = δ v + ψ v * δ w := by
    intro v w
    simp only [hδdef, hφ.2, hS]; ring
  have hδ1 : δ 1 = 0 := by
    have := hδ 1 1
    rw [mul_one, map_one, Units.val_one, one_mul] at this
    linear_combination -this
  let K' : Subgroup V :=
    { carrier := {v | δ v = 0}
      mul_mem' := fun {a b} (ha : δ a = 0) (hb : δ b = 0) => by
        show δ (a * b) = 0
        rw [hδ, ha, hb, mul_zero, add_zero]
      one_mem' := hδ1
      inv_mem' := fun {a} (ha : δ a = 0) => by
        show δ a⁻¹ = 0
        have := hδ a⁻¹ a
        rw [inv_mul_cancel, hδ1, ha, mul_zero, add_zero] at this
        exact this.symm }
  have hSc : Continuous S := by
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    exact continuous_evalPadicIntSeries_of_locallyConstant p z hz (fun v => D v i) fun k => hDlc k i
  have hKc : IsClosed (K' : Set V) := isClosed_eq (hφ.1.sub hSc) continuous_const
  have hv := mem_closed_subgroup_of_basis_mem p hF1 hV hg K' hKc (fun j => ?_) v
  · exact sub_eq_zero.mp hv
  show φ (g j) - ∑ i, φ (g i) * evalPadicIntSeries p z (D (g j) i) = 0
  rw [hDg, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, ev, map_one, mul_one, sub_self]
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij, ev, map_zero, mul_zero]
  · simp


theorem exists_foxData_freeBasis : existsFoxDataFreeBasis p := by
  intro H0 V _ _ _ _ _ _ g gen ρ e _ hyp
  obtain ⟨hH0, -, hF1, hg, hAct, -⟩ := hyp
  have hV : IsOpen ((⊤ : Subgroup V) : Set V) := by
    rw [Subgroup.coe_top]; exact isOpen_univ
  have hK : actionPreservesSubgroup p ρ H0 (⊤ : Subgroup V) := fun _ _ _ =>
    iff_of_true (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hHH0 : H0 ≤ H0 := le_rfl
  refine ⟨H0, abelianizationMatrix hg hK, foxMatrix hg hK, hH0, le_rfl, ⟨hH0, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro σ hσ τ hτ
    exact abelianizationMatrix_mul hg hK hAct hHH0 hσ hτ
  · intro k
    filter_upwards [eventually_fixes_truncatedFoxDerivative hg hK hAct hH0 hV k] with σ hσn hσH i j
    have h0 := hHH0 hσH
    rw [← toZModPow_eq_iff_pow_dvd_sub₂, abelianizationMatrix_apply' hg hK σ h0 hσH, padicAbelianization_spec,
      (hσn h0 hσH i).1, abelianizationModPow_gen, Matrix.one_apply]
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h, Ne.symm h]
  · intro σ hσ τ hτ
    exact foxMatrix_mul hg hK hAct hHH0 hσ hτ
  · intro k
    filter_upwards [eventually_fixes_truncatedFoxDerivative hg hK hAct hH0 hV k] with σ hσn hσH i j
    have h0 := hHH0 hσH
    rw [foxMatrix_apply' hg hK σ h0 hσH, ← Ideal.Quotient.eq, padicFoxDerivative_spec,
      (hσn h0 hσH j).2, truncatedFoxDerivative_gen, Matrix.one_apply]
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h]
  · intro σ hσ f hf i
    change f (restrictedAutomorphism hK σ hσ (surfaceBasisTop gen i)) = _
    rw [hom_eq_sum_mul_padicAbelianization hg f hf.2 (fun k => (isLocallyConstant_toZModPow₃ k).comp_continuous hf.1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [abelianizationMatrix_apply hg hK σ hσ, mul_comm]
  · intro σ hσ ψ hψ φ hφ j
    change φ (restrictedAutomorphism hK σ hσ (surfaceBasisTop gen j)) = _
    rw [crossedHom_eq_sum_basis_evalPadicIntSeries p hF1 hV hg (padicFoxDerivative hg) (binomialAbelianization hg) (padicFoxDerivative_crossed hg)
      (padicFoxDerivative_gen hg) (binomialAbelianization_gen hg) (padicFoxDerivative_lc hg) (binomialAbelianization_lc hg) ψ hψ φ hφ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [foxMatrix_apply hg hK σ hσ]

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
