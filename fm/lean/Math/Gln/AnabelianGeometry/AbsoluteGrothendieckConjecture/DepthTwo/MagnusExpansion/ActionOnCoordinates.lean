import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.NoncommutativeSubstitution

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem mem_closed_subgroup_of_contains_free_basis {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (hidx : ∀ N : Subgroup F, IsOpen (N : Set F) → N.Normal → ∃ n : ℕ, N.index = p ^ n)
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
    obtain ⟨n, hn⟩ := hidx N' hNo inferInstance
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

def magnusImageSubOne {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] {g : ℕ} (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (μ : V → List (Fin (g * 2)) → ℤ_[p]) (σ : H0) :
    Fin (g * 2) → List (Fin (g * 2)) → ℤ_[p] :=
  fun i u => μ (ρ σ (surfaceBasisTop gen i : V)) u - wordSeriesOne u

open Classical in
def magnusActionMatrix (H0 : Subgroup (padicInertiaSubgroup p)) {V : Type} [Group V] {g : ℕ} (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (μ : V → List (Fin (g * 2)) → ℤ_[p]) (n : ℕ) :
    padicInertiaSubgroup p → Matrix (nonemptyWordLe (g * 2) n) (nonemptyWordLe (g * 2) n) ℤ_[p] :=
  fun σ => if hσ : σ ∈ H0 then
    Matrix.of fun w w' => wordSeriesProd (magnusImageSubOne p gen ρ μ ⟨σ, hσ⟩) w'.1 w.1 else 1

section Act

variable {p} {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V]
  [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] {g : ℕ}
  {gen : Fin g × Fin 2 → V} {ρ : H0 →* MulAut V} {μ : V → List (Fin (g * 2)) → ℤ_[p]}

theorem magnusImageSubOne_nil (hM : isMagnusSeries p gen μ) (σ : H0) (i : Fin (g * 2)) :
    magnusImageSubOne p gen ρ μ σ i [] = 0 := by
  simp [magnusImageSubOne, hM.2.1, wordSeriesOne]

theorem magnus_one_eq_wordSeriesOne (hM : isMagnusSeries p gen μ) : μ 1 = wordSeriesOne := by
  refine wordSeriesMul_left_cancel (hM.2.1 1) ?_
  rw [← hM.2.2.1, mul_one, wordSeriesMul_one]

theorem magnus_action_eq_wordSeriesSubst
    (hidx : ∀ N : Subgroup V, IsOpen (N : Set V) → N.Normal → ∃ n : ℕ, N.index = p ^ n)
    (hPicZeroTorsionFree : IsFreeProPBasis p (⊤ : Subgroup V) (g * 2) (surfaceBasisTop gen)) (hAct : isJointlyContinuousAction p H0 V ρ)
    (hM : isMagnusSeries p gen μ) (σ : H0) (v : V) :
    μ (ρ σ v) = wordSeriesSubst (magnusImageSubOne p gen ρ μ σ) (μ v) := by
  have ha := magnusImageSubOne_nil (ρ := ρ) hM σ
  have hone := magnus_one_eq_wordSeriesOne hM
  have h1 : wordSeriesSubst (magnusImageSubOne p gen ρ μ σ) (μ 1) = μ 1 := by
    rw [hone, wordSeriesSubst_one]
  let K : Subgroup (⊤ : Subgroup V) :=
    { carrier := {v | μ (ρ σ (v : V)) = wordSeriesSubst (magnusImageSubOne p gen ρ μ σ) (μ (v : V))}
      mul_mem' := by
        intro u v hu hv
        simp only [Set.mem_ofPred_eq, Subgroup.coe_mul, map_mul] at hu hv ⊢
        rw [hM.2.2.1, hM.2.2.1, hu, hv, wordSeriesSubst_mul ha]
      one_mem' := by
        simp only [Set.mem_ofPred_eq, OneMemClass.coe_one, map_one, h1]
      inv_mem' := by
        intro v hv
        simp only [Set.mem_ofPred_eq, InvMemClass.coe_inv, map_inv] at hv ⊢
        refine wordSeriesMul_left_cancel (x := μ (ρ σ (v : V))) (hM.2.1 _) ?_
        rw [← hM.2.2.1, mul_inv_cancel, hv, ← wordSeriesSubst_mul ha, ← hM.2.2.1, mul_inv_cancel,
          h1] }
  have hρc : Continuous fun v : V => ρ σ v :=
    hAct.comp (Continuous.prodMk continuous_const continuous_id)
  have hKc : IsClosed (K : Set (⊤ : Subgroup V)) := by
    refine isClosed_eq ?_ ?_
    · exact continuous_pi fun w => (hM.1 w).comp (hρc.comp continuous_subtype_val)
    · refine continuous_pi fun w => ?_
      show Continuous fun v : (⊤ : Subgroup V) => ∑ u ∈ wordsLengthLe (g * 2) w.length,
        μ (v : V) u * wordSeriesProd (magnusImageSubOne p gen ρ μ σ) u w
      exact continuous_finsetSum _ fun u _ =>
        ((hM.1 u).comp continuous_subtype_val).mul continuous_const
  have hgK : ∀ i, surfaceBasisTop gen i ∈ K := by
    intro i
    show μ (ρ σ (surfaceBasisTop gen i : V)) = wordSeriesSubst (magnusImageSubOne p gen ρ μ σ) (μ (surfaceBasisTop gen i : V))
    rw [hM.2.2.2 i, wordSeriesSubst_gen ha]
    funext w
    simp only [magnusImageSubOne]
    ring
  exact mem_closed_subgroup_of_contains_free_basis p hidx isOpen_univ hPicZeroTorsionFree K hKc hgK ⟨v, Subgroup.mem_top v⟩

theorem wordSeriesSubst_wordSeriesProd_magnusImageSubOne
    (hidx : ∀ N : Subgroup V, IsOpen (N : Set V) → N.Normal → ∃ n : ℕ, N.index = p ^ n)
    (hPicZeroTorsionFree : IsFreeProPBasis p (⊤ : Subgroup V) (g * 2) (surfaceBasisTop gen)) (hAct : isJointlyContinuousAction p H0 V ρ)
    (hM : isMagnusSeries p gen μ) (σ τ : H0) :
    ∀ u, wordSeriesSubst (magnusImageSubOne p gen ρ μ σ) (wordSeriesProd (magnusImageSubOne p gen ρ μ τ) u) =
      wordSeriesProd (magnusImageSubOne p gen ρ μ (σ * τ)) u
  | [] => wordSeriesSubst_one _
  | i :: u => by
    simp only [wordSeriesProd]
    rw [wordSeriesSubst_mul (magnusImageSubOne_nil hM σ), wordSeriesSubst_wordSeriesProd_magnusImageSubOne hidx hPicZeroTorsionFree hAct hM σ τ u]
    congr 1
    have : magnusImageSubOne p gen ρ μ τ i = μ (ρ τ (surfaceBasisTop gen i : V)) - wordSeriesOne := rfl
    rw [this, wordSeriesSubst_sub, wordSeriesSubst_one, ← magnus_action_eq_wordSeriesSubst hidx hPicZeroTorsionFree hAct hM]
    funext w
    simp only [magnusImageSubOne, Pi.sub_apply, map_mul, MulAut.mul_apply]

end Act

theorem eventually_pow_dvd_sub_apply_one {G : Type} [Group G] [TopologicalSpace G] {H : Subgroup G}
    (hH : IsOpen (H : Set G)) (f : H → ℤ_[p]) (hf : Continuous f) (k : ℕ) :
    ∀ᶠ σ in 𝓝 (1 : G), ∀ hσ : σ ∈ H, (p : ℤ_[p]) ^ k ∣ f ⟨σ, hσ⟩ - f 1 := by
  have hr : ((p : ℝ) ^ (-(k : ℤ))) ≠ 0 :=
    zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  set O : Set H := f ⁻¹' Metric.closedBall (f 1) ((p : ℝ) ^ (-(k : ℤ))) with hO
  have hOo : IsOpen O := (IsUltrametricDist.isOpen_closedBall _ hr).preimage hf
  have h1 : (1 : H) ∈ O := Metric.mem_closedBall_self (by positivity)
  have hmem : Subtype.val '' O ∈ 𝓝 (1 : G) :=
    (hH.isOpenMap_subtype_val O hOo).mem_nhds ⟨1, h1, rfl⟩
  filter_upwards [hmem] with σ hσ' hσ
  obtain ⟨τ, hτ, hτσ⟩ := hσ'
  have e : (⟨σ, hσ⟩ : H) = τ := Subtype.ext hτσ.symm
  rw [e, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
  exact hτ

theorem magnusActionIsRep_holds : magnusActionIsRep p := by
  intro H0 V _ _ _ _ _ _ g gen ρ e _ hH μ hM n
  obtain ⟨hH0, -, hidx, hPicZeroTorsionFree, hAct, -⟩ := hH
  classical
  refine ⟨magnusActionMatrix p H0 gen ρ μ n, ?_, ?_, ?_, ?_⟩
  · intro σ v w
    simp only [magnusActionMatrix, dif_pos σ.2, Matrix.of_apply, Subtype.coe_eta]
    rw [magnus_action_eq_wordSeriesSubst hidx hPicZeroTorsionFree hAct hM σ v]
    show ∑ u ∈ wordsLengthLe (g * 2) w.1.length, μ v u * wordSeriesProd (magnusImageSubOne p gen ρ μ σ) u w.1 = _
    rw [sum_Wd w (μ v) (wordSeriesProd (magnusImageSubOne p gen ρ μ σ))
      (fun u hu => wordSeriesProd_low (magnusImageSubOne_nil hM σ) u w.1 hu) ?_]
    · exact Finset.sum_congr rfl fun u _ => mul_comm _ _
    · have : w.1 ≠ [] := by
        intro h0; have := w.2.1; rw [h0] at this; simp at this
      simp [wordSeriesProd, wordSeriesOne, this]
  · intro σ w w' hl
    by_cases hσ : σ ∈ H0
    · simp only [magnusActionMatrix, dif_pos hσ, Matrix.of_apply]
      exact wordSeriesProd_low (magnusImageSubOne_nil hM _) _ _ hl
    · simp only [magnusActionMatrix, dif_neg hσ]
      exact Matrix.one_apply_ne (fun h0 => by rw [h0] at hl; exact lt_irrefl _ hl)
  · intro σ hσ τ hτ
    · ext w w'
      simp only [magnusActionMatrix, dif_pos hσ, dif_pos hτ, dif_pos (H0.mul_mem hσ hτ), Matrix.of_apply,
        Matrix.mul_apply]
      have e : (⟨σ * τ, H0.mul_mem hσ hτ⟩ : H0) = ⟨σ, hσ⟩ * ⟨τ, hτ⟩ := rfl
      rw [e, ← wordSeriesSubst_wordSeriesProd_magnusImageSubOne hidx hPicZeroTorsionFree hAct hM]
      show ∑ u ∈ wordsLengthLe (g * 2) w.1.length, _ * _ = _
      rw [sum_Wd w (wordSeriesProd (magnusImageSubOne p gen ρ μ ⟨τ, hτ⟩) w'.1)
        (wordSeriesProd (magnusImageSubOne p gen ρ μ ⟨σ, hσ⟩))
        (fun u hu => wordSeriesProd_low (magnusImageSubOne_nil hM _) u w.1 hu)
        (by rw [wordSeriesProd_low (magnusImageSubOne_nil hM _) w'.1 [] (by exact w'.2.1), zero_mul])]
      exact Finset.sum_congr rfl fun u _ => mul_comm _ _
  · intro k
    · have hev : ∀ iu : Fin (g * 2) × {u : List (Fin (g * 2)) // u.length ≤ n},
          ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), ∀ hσ : σ ∈ H0, (p : ℤ_[p]) ^ k ∣
            (fun τ : H0 => μ (ρ τ (surfaceBasisTop gen iu.1 : V)) iu.2.1) ⟨σ, hσ⟩ -
            (fun τ : H0 => μ (ρ τ (surfaceBasisTop gen iu.1 : V)) iu.2.1) 1 := by
        intro iu
        have hc : Continuous fun τ : H0 => μ (ρ τ (surfaceBasisTop gen iu.1 : V)) iu.2.1 :=
          (hM.1 iu.2.1).comp (hAct.comp (Continuous.prodMk continuous_id continuous_const))
        exact eventually_pow_dvd_sub_apply_one p hH0 _ hc k
      have : Finite {u : List (Fin (g * 2)) // u.length ≤ n} :=
        Set.Finite.to_subtype (List.finite_length_le _ n)
      filter_upwards [Filter.eventually_all.2 hev] with σ hall hσ i j
      simp only [magnusActionMatrix, dif_pos hσ, Matrix.of_apply, Matrix.one_apply]
      have hc : ∀ l, wordSeriesCongMod ((p : ℤ_[p]) ^ k) n (magnusImageSubOne p gen ρ μ ⟨σ, hσ⟩ l)
          (wordSeriesX l) := by
        intro l u hu
        have h2 := hall ⟨l, ⟨u, hu⟩⟩ hσ
        simp only [map_one, MulAut.one_apply, hM.2.2.2 l] at h2
        rw [gen1_eq] at h2
        have e2 : magnusImageSubOne p gen ρ μ ⟨σ, hσ⟩ l u - wordSeriesX l u =
            μ (ρ ⟨σ, hσ⟩ (surfaceBasisTop gen l : V)) u - (wordSeriesOne u + wordSeriesX l u) := by
          simp only [magnusImageSubOne]; ring
        rw [e2]; exact h2
      have h3 := wordSeriesProd_cong hc j.1 i.1 i.2.2
      rw [wordSeriesProd_X] at h3
      by_cases hij : i = j
      · rw [if_pos hij]; rw [if_pos (congrArg Subtype.val hij)] at h3; exact h3
      · rw [if_neg hij]; rw [if_neg (fun h0 => hij (Subtype.ext h0))] at h3; exact h3

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
