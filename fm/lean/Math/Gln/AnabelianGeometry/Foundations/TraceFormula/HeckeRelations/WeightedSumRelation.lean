import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.WeightOnFamilies
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open Cv.WhittakerUnfolding B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem exists_eq_cst_of_mem_cG_top {x : Fam ka K k} (h : x ∈ cG ka (⊤ : Subgroup (GL (Fin k) K))) : ∃ γ, x = cst γ := by
  induction h using Subgroup.closure_induction with
  | mem x h => obtain ⟨γ, -, e⟩ := h; exact ⟨γ, e.symm⟩
  | one => exact ⟨1, rfl⟩
  | mul _ _ _ _ a b => obtain ⟨a, rfl⟩ := a; obtain ⟨b, rfl⟩ := b; exact ⟨a * b, rfl⟩
  | inv _ _ a => obtain ⟨a, rfl⟩ := a; exact ⟨a⁻¹, rfl⟩

theorem divisor_apply_eq_zero_of_not_mem_support {N : B.HDiv ka K} {V : P ka K} (h : V.1 ∉ Pl' N.support) : N V = 0 := by
  by_contra e; exact h ⟨V, Finsupp.mem_support_iff.2 e, rfl⟩

theorem ev_neg_eq_pow_mul_ev_inv (sq : Om) (A : Sat ka K Om) (a : P ka K × ℤ) {n : ℤ} (h : a.1.deg * a.2 = n) :
    ev k sq A (a.1, -a.2) = sq ^ ((k - 1) * n.natAbs) * ev 1 sq A.inv a := by
  simp [ev, Sat.inv, ← h, Int.natAbs_mul, mul_assoc]

theorem heckeWeightedSumRelation_of_premises : DoubleCosetMass.MassHeckeAdjoint → B2.G0 → B2.FiniteCuspDataOfLevel → B2.CuspFormDualInvolution → B2.CuspFormTwistsAndAdjoints → ConstantExtensionBaseChange.TwoPlaceOperatorRelation → ConstantExtensionBaseChange.LegRelationSecondReduction := by
  intro hA hG hC _ _ hE ka K Om _ _ _ _ gen K0 om ψ k F sq N hs hN hk ⟨M, A0, h1, h2⟩
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  by_cases hV : ∀ V : P ka K, V.deg = 0
  · refine rl_of_fintype_index Empty Empty.elim (fun i => i.elim) fun I _ la a n φ hn ha _ _ g _ => ?_
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => (hn (by simpa [hV] using (ha i).2.symm)).elim
  obtain ⟨V, hV⟩ := not_forall.1 hV
  have := F.2.2.1
  obtain ⟨t, ht⟩ := F.2.2.2.2.1.2.2.1 V
  lift t to Kˣ using IsUnit.mk0 t fun e => B.Voc_unif_ne_zero V ht (by rw [e, map_zero])
  obtain ⟨g1, g2, g3⟩ := hG ka K Om gen K0 om ψ (k + 1) F
  obtain ⟨hJ, -, g3, -⟩ := g3 N hN
  obtain ⟨m, f, f', A, E, -, c1, c2, c3⟩ := hC ka K Om gen K0 om ψ k F sq N ((k + 1) * V.deg) (CentralElementAtPlace V t 1) hs hN
    (Nat.one_le_iff_ne_zero.2 (by positivity)) (isAdelicFamily_centralElementAtPlace _ _ _) (Subgroup.mem_center_iff.2 fun g => (centralElementAtPlace_mul_comm _ _ _ _).symm)
    (by simpa using isDeg_centralElementAtPlace (k := k + 1) V t ht 1)
  refine rl_of_fintype_index (Fin M ⊕ Fin m) (Sum.elim A0 fun i => (A i).inv) ?_ fun I _ la a n φ hn ha hr hφ g hg => ?_
  · rintro (i | i)
    · obtain ⟨j, a, b⟩ := h1 i
      exact ⟨j, by omega, b⟩
    · refine ⟨k + 1, by omega, by omega, f' i, N, (c3 i).2.1, ?_, fun W hW => ⟨divisor_apply_eq_zero_of_not_mem_support hW, ((c3 i).2.2.2 W (divisor_apply_eq_zero_of_not_mem_support hW)).2.1⟩⟩
      by_contra e
      have := c1 i i
      rw [if_pos rfl, Finset.sum_eq_zero] at this
      · exact zero_ne_one this
      · refine fun d _ => finsum_eq_zero_of_forall_eq_zero fun c => ?_
        rw [finsum_eq_if, ite_eq_right_iff]
        intro hc
        have : f' i (Quot.out c) = 0 := by by_contra e'; exact e ⟨_, hc.1, e'⟩
        simp [this]
  have hj : ∀ i, (a i).2 ≠ 0 := fun i e => hn (by simpa [e] using (ha i).2.symm)
  have hf := finite_cosets_fj_ne_zero hE F (k + 1)
  have kill : ∀ χ : Fam ka K (k + 1) → Om, IsCuspFormWithoutCentralCharacter N χ → ∀ g, IsAdelicFamily g → (∑ i, la i • ConstantExtensionBaseChange.hk (a i).1 (-(a i).2) χ) g = 0 := fun χ hχ g hg => by
    obtain ⟨d, hd, -⟩ := (g1 g g hg hg).2.1
    obtain ⟨χ', k1, k2, k3⟩ := exists_isC0_central_invariant_extension (fun g a => (g1 g g a a).2.1) (fun γ => (g2 γ).2) ht (by positivity) hχ (d + -n)
    obtain ⟨c, hc⟩ := c2 χ' k1 k2
    have : ∀ i, ConstantExtensionBaseChange.hk (a i).1 (-(a i).2) χ g = ∑ b, c b * (sq ^ ((k + 1 - 1) * n.natAbs) * ev 1 sq (A b).inv (a i) * f b g) := fun i => by
      rw [hk_congr_on_fj_support (φ' := fun g => ∑ b, c b * f b g) (g' := g), hk_sum_mul (hf _ _)]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [hk_eq_ev_mul_of_eigAt hE F (ha i).1 (c3 b).1.2.2.1 hs (neg_ne_zero.2 (hj i)) ((c3 b).2.2.2 _ (ha i).1).1 hg, ev_neg_eq_pow_mul_ev_inv _ _ _ (ha i).2]
      · intro x hx
        have e := ad_mul hg (ad_single (a i).1 x)
        rw [← hc _ e, k3 _ e]
        rw [← (ha i).2, ← mul_neg]
        exact deg_mul hd (isDeg_mulSingle_of_fj_ne_zero hx)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, this, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have := congrArg (· * (c b * sq ^ ((k + 1 - 1) * n.natAbs) * f b g)) (hr (.inr b))
    simp only [Finset.sum_mul, zero_mul, Sum.elim_inr] at this
    exact (Finset.sum_congr rfl fun i _ => by ring).trans this
  have s1 := weightedCosetSum_sum_eq_sum_heckeOperator hJ la (fun i => (a i).1) (fun i => (a i).2) (fun i => (ha i).1) fun i => hf _ _
  have s2 := weightedCosetSum_sum_eq_sum_heckeOperator hJ la (fun i => (a i).1) (fun i => -(a i).2) (fun i => (ha i).1) fun i => hf _ _
  have iv : ∀ f : Fam ka K (k + 1) → Om, DoubleCosetMass.IsBiInvariant₂ (cG ka ⊤) (AdelicCongruenceSubgroup (k + 1) N) f → ∀ g, ∀ h ∈ AdelicCongruenceSubgroup (k + 1) N, f (g * h) = f g :=
    fun f hf g h hh => by simpa using hf g 1 (one_mem _) h hh
  have hi : DoubleCosetMass.IsBiInvariant₂ (cG ka ⊤) (AdelicCongruenceSubgroup (k + 1) N) fun g => if IsAdelicFamily g then φ g else 0 := fun g γ hγ h hh => by
    obtain ⟨γ, rfl⟩ := exists_eq_cst_of_mem_cG_top hγ
    have := (hJ h).1 hh
    simp only [ad_mul_iff (ad_K fun V => (this V).1), ad_mul_iff' (g2 γ).1]
    split_ifs with e
    · rw [(hφ _ (ad_mul (g2 γ).1 e)).2 h this, (hφ g e).1]
    · rfl
  have key := weightedCosetSum_inv_eq_zero (Γ := cG ka ⊤) hA (fun y => ∑ i, la i * LocalWeightOnFamilies N (a i).1 (-(a i).2) y)
    (fun y h hh => by simp only [fun V j => localWeightOnFamilies_biinvariant (Om := Om) (V := V) (j := j) hJ y h hh, and_self]) s2.1
    (by simpa only [localWeightOnFamilies_neg_inv (hj _)] using s1.1) IsAdelicFamily (fun g a => (g3 g a).1) (fun f hf l χ e hχ g hg => by
      simp only [localWeightOnFamilies_neg_inv (hj _), s1.2 f (iv f hf)] at e
      rw [s2.2 χ (iv χ hχ), e]
      refine kill _ (isC0_map (h2 I la a n f hn ha (fun i => hr (.inl i)) fun g _ => ⟨fun γ => ?_, fun h hh => iv f hf g h ((hJ h).2 hh)⟩)
        ((Rat.castHom Om).toAddMonoidHom.comp l.toAddMonoidHom)) g hg
      simpa using hf g (cst γ) (Subgroup.subset_closure ⟨γ, trivial, rfl⟩) 1 (one_mem _))
    _ hi (fun g h => by by_contra e; exact h (if_neg e)) g
  simp only [localWeightOnFamilies_neg_inv (hj _), s1.2 _ (iv _ hi)] at key
  rw [← key, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (la i * ·) (hk_congr_on_fj_support fun c _ => (if_pos (ad_mul hg (ad_single _ _))).symm)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
