import Gln.Functoriality.SmallRank.PadicGroups.Exponents.Symplectic
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G2
open AdelicSymplecticBasics G1 G4
open Polynomial
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem mem_leviSp_one_iff_exists_mSH (g : Sp n (Fv F v)) : g ∈ leviSp v (fun _ => 1) ↔ ∃ a, siegelLeviHom₂ a = g := by
  rw [mem_leviSp]
  constructor
  · intro h
    obtain ⟨a, b, rfl⟩ := exists_eq_siegelLevi_mul_siegelUnipotent (g := g) (Matrix.ext fun i j => h (.inr i) (.inl j) (by simp [wtL]))
    refine ⟨a, Subtype.ext ?_⟩
    change (mS a).val = _
    rw [siegelLevi_mul_siegelUnipotent_val, siegelLevi_val, show a.val * b.1 = 0 from Matrix.ext fun i j => by
      have := h (.inl i) (.inr j) (by simp [wtL])
      rw [siegelLevi_mul_siegelUnipotent_val] at this; exact this]
  · rintro ⟨a, rfl⟩ (i | i) (j | j) h
    · simp [wtL] at h
    · rfl
    · rfl
    · simp [wtL] at h
theorem isClosedEmbedding_mSH : IsClosedEmbedding (siegelLeviHom₂ : GL (Fin n) (Fv F v) → Sp n (Fv F v)) := by
  refine ⟨IsEmbedding.of_comp continuous_siegelLevi₂ (g := fun x : Sp n (Fv F v) => (x.val.toBlocks₁₁, x.val.toBlocks₂₂ᵀ))
    ((continuous_matrix fun i j => continuous_symplectic_entry _ _).prodMk (continuous_matrix fun i j => continuous_symplectic_entry _ _))
    gl_closedEmb.isEmbedding, ?_⟩
  convert leviSp_closed (v := v) (n := n) fun _ => 1 using 1
  ext g; exact (mem_leviSp_one_iff_exists_mSH g).symm
theorem siegelLevi_mem_unipotentRadical_iff_radGL {μ : Fin n → ℤ} {u : GL (Fin n) (Fv F v)} : mS u ∈ localUnipotentRadicalSp v μ ↔ u ∈ unipotentRadicalGL μ _ := by
  rw [mem_uSp]
  refine ⟨fun h => mem_unipotentRadicalGL.2 fun a b c => by simpa [one_apply, siegelLevi_val] using h (.inl a) (.inl b) c, fun h => ?_⟩
  rintro (a | a) (b | b) c
  · simpa [one_apply, siegelLevi_val] using mem_unipotentRadicalGL.1 h a b c
  · simp [siegelLevi_val]
  · simp [siegelLevi_val]
  · simpa [one_apply, eq_comm (a := a), siegelLevi_val] using mem_unipotentRadicalGL.1 (inv_mem h) b a (neg_le_neg_iff.1 c)
variable (𝔣 : Fam n v)
theorem aeval_dl_tB_mem_span_radGL_sub (hc : CasselmanCriterionGL v) (hm : StMod n v) (μ : Fin n → ℤ) {lam : Fin n → ℤ} (h1 : ∀ a, 0 < lam a)
    (h2 : ∀ a b, lam a = lam b ↔ 𝔣.β.blk a = 𝔣.β.blk b) : ∃ p : ℂ[X],
    (∀ x, p.eval x = 0 → ‖x‖ ≤ qv v ^ (-(ModulusRootSum μ 0 lam μ : ℝ) / 4)) ∧
    ∀ y, aeval (dl 𝔣 (tB 𝔣 μ)) p y ∈ Submodule.span ℂ {x | ∃ u : LL 𝔣,
      (∀ i, u i ∈ unipotentRadicalGL (fun a => μ a.1) (Fv F v)) ∧ ∃ y', x = dl 𝔣 u y' - y'} := by
  let φ : Multiplicative 𝔣.Ch →* LL 𝔣 :=
    { toFun := fun e i => tB 𝔣 μ i ^ e.toAdd i
      map_one' := by funext i; simp
      map_mul' := fun a b => by funext i; simp [_root_.zpow_add] }
  let ρ : Representation ℂ (Multiplicative 𝔣.Ch) 𝔣.Y := (dl 𝔣).comp φ
  let e : Fin 𝔣.β.r → Multiplicative 𝔣.Ch := fun i => .ofAdd (Pi.single i 1)
  have e1 : ρ.asAlgebraHom (∏ i, MonoidAlgebra.of ℂ _ (e i)) = dl 𝔣 (tB 𝔣 μ) := by
    rw [← map_prod, Representation.asAlgebraHom_of]
    change dl 𝔣 (φ _) = _
    congr 1; funext i
    change tB 𝔣 μ i ^ (∏ i, e i).toAdd i = _
    simp [e, toAdd_prod, Pi.single_apply]
  have e3 : qv v ^ (-(ModulusRootSum μ 0 lam μ : ℝ) / 4) = ∏ i, qv v ^ (-((∑ a : 𝔣.β.B i, ∑ b : 𝔣.β.B i,
      if μ b.1 < μ a.1 then μ a.1 - μ b.1 else 0 : ℤ) : ℝ) / 2) := by
    rw [prod_residueCard_rpow, SM_eq_two_mul_sum_blocks 𝔣.β h1 h2, ← Finset.sum_div, Finset.sum_neg_distrib, ← Int.cast_sum]
    congr 1; push_cast; ring
  rw [← e1, e3]
  refine ann_prod' _ _ _ _ fun i => ?_
  obtain ⟨c, mc, ec⟩ := hm.2 _ (fun a : 𝔣.β.B i => μ a.1) (tB 𝔣 μ i) rfl
  obtain ⟨p, hp, hr, h⟩ := hc _ (𝔣.δ i) _ _ c rfl mc
  have e2 : ρ (e i) = dl 𝔣 (Pi.mulSingle i (tB 𝔣 μ i)) := by
    change dl 𝔣 (φ _) = _
    congr 1; funext j
    change tB 𝔣 μ j ^ (e i).toAdd j = _
    by_cases h : j = i
    · subst h; simp [e]
    · simp [e, h]
  refine ⟨p, hp, fun x hx => (hr x hx).2.trans_eq ?_, fun y => ?_⟩
  · have : (c : ℝ) = qv v ^ (-∑ a : 𝔣.β.B i, ∑ b : 𝔣.β.B i, if μ b.1 < μ a.1 then μ a.1 - μ b.1 else 0) := by
      rw [ec, ← Finset.sum_neg_distrib, ← q_prod]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib, ← q_prod]
      refine Finset.prod_congr rfl fun b _ => ?_
      split_ifs <;> simp
    rw [this, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul (residueCard_pos₃ v).le, Int.cast_neg]
    congr 1; ring
  rw [Representation.asAlgebraHom_of, e2]
  induction y using PiTensorProduct.induction_on with
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul_tprod r x =>
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    let A := (PiTensorProduct.tprod ℂ (s := fun j => (𝔣.δ j).V)).toLinearMap x i
    have : PiTensorProduct.tprod ℂ x = A (x i) := by simp [A]
    rw [this, aeval_inter A (fun y => tensorRep_mulSingle_tprod_update 𝔣 i _ x y)]
    refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_) (Submodule.mem_map_of_mem (h _))
    rintro _ ⟨u, hu, y, rfl⟩
    refine Submodule.subset_span ⟨Pi.mulSingle i u, fun j => ?_, A y, ?_⟩
    · by_cases h : j = i
      · subst h; simpa using hu
      · simp [h]
    · rw [map_sub]; exact congrArg (· - A y) (tensorRep_mulSingle_tprod_update 𝔣 i u x y).symm
abbrev lm : Fin n → ℤ := 𝔣.up (𝔣.l0 false)
theorem lm_eq (a) : lm 𝔣 a = (𝔣.β.r : ℤ) - 𝔣.β.blk a := rfl
theorem lm_pos (a) : 0 < lm 𝔣 a := by have := (𝔣.β.blk a).2; rw [lm_eq]; omega
theorem lm_lt (a b) : lm 𝔣 a < lm 𝔣 b ↔ 𝔣.β.blk b < 𝔣.β.blk a := by simp [lm_eq]
theorem regular_baseChamber : 𝔣.Reg (𝔣.l0 false) := fun i j => by
  have := i.2; have := j.2
  refine ⟨by simp only [Fam.l0]; simp; omega, fun h => by simpa [Fam.l0, Fin.ext_iff] using h⟩
variable {𝔣}
theorem siegelLevi_mem_parabolicSp_of_blockParabolic {l p} (h : 𝔣.β.HasLeviComponent l p) : mS p ∈ parabolicSp v (lm 𝔣) := mem_parabolicSp.2 <| by
  rintro (a | a) (b | b) c
  · exact h.1 a b ((lm_lt 𝔣 a b).1 c)
  · rfl
  · rfl
  · exact h.inv.1 b a ((lm_lt 𝔣 b a).1 (neg_lt_neg_iff.1 c))
theorem blockParabolic_of_siegelLevi_mem_parabolicSp {p} (h : mS p ∈ parabolicSp v (lm 𝔣)) : 𝔣.β.HasLeviComponent (bl 𝔣 (mS p)) p := by
  obtain ⟨l, hl⟩ := Blocks.exists_hasLeviComponent (β := 𝔣.β) (p := p) fun a b c =>
    mem_parabolicSp.1 h (.inl a) (.inl b) ((lm_lt 𝔣 a b).2 c)
  rwa [bl_mS_eq_of_inQ hl]
variable (𝔣) in
def InducingRepresentation₂ (z : 𝔣.Z) : Representation ℂ ((parabolicSp v (lm 𝔣)).comap siegelLeviHom₂) 𝔣.Y where
  toFun p := ch 𝔣 z (mS p.1) • dl 𝔣 (bl 𝔣 (mS p.1))
  map_one' := by
    change ch 𝔣 z (siegelLeviHom₂ 1) • dl 𝔣 (bl 𝔣 (siegelLeviHom₂ 1)) = 1
    rw [map_one, (isCh_ch_of_reg (regular_baseChamber 𝔣) z).2 1 (one_mem _) (one_mem _), leviBlock_eq_one_of_mem_radical (regular_baseChamber 𝔣) (one_mem _), map_one, one_smul]
  map_mul' a b := by
    rw [smul_mul_smul_comm, ← map_mul, Subgroup.coe_mul, siegelLevi_mul, (isCh_ch_of_reg (regular_baseChamber 𝔣) z).1 (mS a.1) a.2 (mS b.1) b.2,
      leviBlock_mul (regular_baseChamber 𝔣) (g := mS a.1) (h := mS b.1) a.2 b.2]
theorem EG_eq_ch_smul_dl (z p) : InducingRepresentation₂ 𝔣 z p = ch 𝔣 z (mS p.1) • dl 𝔣 (bl 𝔣 (mS p.1)) := rfl
theorem smooth_EG (z) : Smooth (InducingRepresentation₂ 𝔣 z) := smooth_of fun ξ => by
  have c : Continuous fun p : (parabolicSp v (lm 𝔣)).comap siegelLeviHom₂ => mS p.1 := continuous_siegelLevi₂.comp continuous_subtype_val
  have c1 : Tendsto (fun p : (parabolicSp v (lm 𝔣)).comap siegelLeviHom₂ => mS p.1) (𝓝 1) (𝓝[parabolicSp v (lm 𝔣)] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨c.tendsto' _ _ (map_one siegelLeviHom₂), .of_forall fun p => p.2⟩
  filter_upwards [((tendsto_bl_nhdsWithin_one (regular_baseChamber 𝔣)).comp c1).eventually (tensorRep_eventually_fixes 𝔣 ξ),
    (c1.mono_right nhdsWithin_le_nhds).eventually (isOpen_Kv.mem_nhds (one_mem _))] with p h1 h2
  rw [EG_eq_ch_smul_dl, (isCh_ch_of_reg (regular_baseChamber 𝔣) z).2 (mS p.1) p.2 h2, one_smul]; exact h1
theorem coe_Pi_eq_cind_EG (z) : (𝔣.InducedFamilySpace z : Set _) = compactInductionSubmodule₂ _ (InducingRepresentation₂ 𝔣 (z + 𝔣.β.rho)) Set.univ := by
  ext f
  rw [SetLike.mem_coe, Fam.mem_Pi]
  refine ⟨fun h => ⟨h.1, fun p g => ?_, ⟨_, integralGLSubgroup_compact, fun g _ => ?_⟩, fun _ _ => trivial⟩,
    fun h => ⟨h.1, fun l p g hp => ?_⟩⟩
  · rw [h.2 _ _ g (blockParabolic_of_siegelLevi_mem_parabolicSp p.2), EG_eq_ch_smul_dl, ch_eq_prod_norm_det_bl_cpow (regular_baseChamber 𝔣) (g := mS p.1) p.2]; rfl
  · obtain ⟨u, μ, k, hk, hu, e⟩ := iwasawa_GL g
    obtain ⟨l, hl⟩ := Blocks.exists_hasLeviComponent (β := 𝔣.β) (p := u) fun a b c => by
      have := 𝔣.β.mono.reflect_lt c
      rw [hu a b this.le, one_apply_ne this.ne']
    refine ⟨_, ?_, k, hk, e.symm⟩
    change mS _ ∈ parabolicSp v _
    rw [siegelLevi_mul]; exact mul_mem (siegelLevi_mem_parabolicSp_of_blockParabolic hl) (tt_par μ)
  · rw [h.2.1 ⟨p, siegelLevi_mem_parabolicSp_of_blockParabolic hp⟩ g, EG_eq_ch_smul_dl, ch_eq_prod_norm_det_bl_cpow (regular_baseChamber 𝔣) (siegelLevi_mem_parabolicSp_of_blockParabolic hp), bl_mS_eq_of_inQ hp]; rfl
theorem sqrtModulusGL_fundamentalWeight (i : ℕ) : δnh v (om n i) = qv v ^ (-(ModulusRootSum (om n i) 0 (fun _ => 1) (om n i) : ℝ) / 4) := by
  rw [δnh, prod_residueCard_rpow, SM_om_zero_one_eq_sum]
  congr 1; push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem exponentsGL_of_primitiveLocalInputs (h5 : PrimitiveLocalInputs v n) (hm : StMod n v) : InExpGL 𝔣 := by
  intro z i c _ hi hc
  have eU : unipotentRadicalGL (om n i) (Fv F v) = (localUnipotentRadicalSp v (om n i)).comap siegelLeviHom₂ := by ext u; exact siegelLevi_mem_unipotentRadical_iff_radGL.symm
  have h2 : ∀ a b, lm 𝔣 a = lm 𝔣 b ↔ 𝔣.β.blk a = 𝔣.β.blk b := fun a b => by simp [lm_eq, Fin.ext_iff]
  obtain ⟨p, hp, hp'⟩ := core h5.1 h5.2.1 hm isClosedEmbedding_mSH (lam := lm 𝔣) (μ := om n i) mem_leviSp_one_iff_exists_mSH
    (by
      rintro (a | a) (b | b) h <;> have := lm_pos 𝔣 a <;> have := lm_pos 𝔣 b <;>
        simp only [wtL, Sum.elim_inl, Sum.elim_inr] at h ⊢ <;> omega)
    (t := tμ n v (om n i)) rfl (InducingRepresentation₂ 𝔣 (z + 𝔣.β.rho)) (smooth_EG _)
    (fun x => ∃ I : Finset (Fin n), I.card = i ∧ ‖x‖ ≤ δnh v (om n i) * qv v ^ (-∑ a ∈ I, (z (𝔣.β.blk a)).re))
    (fun π μ t hν hπ ht => by
      have ht : mS t.1 = tt v μ := ht
      have h01 : ∀ x, μ x = 0 ∨ μ x = 1 := fun x => by
        have a := hν (.inl x); have b := hπ (.inl x)
        rcases e : π (.inl x) with y | y <;> rw [e] at a b
        · simp only [wtL, Sum.elim_inl, om] at b; split_ifs at b <;> simp [b]
        · simp [wtL] at a
      obtain ⟨p, a, b⟩ := aeval_dl_tB_mem_span_radGL_sub 𝔣 h5.2.2.1 hm μ (lm_pos 𝔣) h2
      obtain ⟨q, a', b'⟩ := scale ((isCh_ch_of_reg (regular_baseChamber 𝔣) (z + 𝔣.β.rho)).ne (tt_par μ)) a b
      refine ⟨q, fun x hx => ⟨Finset.univ.filter (μ · = 1), ?_, ?_⟩, fun y => ?_⟩
      · have := abs_sum hπ
        rw [Finset.sum_congr rfl fun x _ => abs_of_nonneg (a := om n i x) (by unfold om; positivity),
          sum_fundamentalWeight hi, Finset.sum_congr rfl fun x _ => show |μ x| = if μ x = 1 then 1 else 0 by
            rcases h01 x with e | e <;> simp [e]] at this
        simpa using this
      · have q0 := residueCard_pos₃ v
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        refine (mul_le_mul_of_nonneg_left (a' x hx) (by positivity)).trans_eq ?_
        rw [blockCharacter_torusElement, Complex.norm_cpow_eq_rpow_re_of_pos q0, sqrtModulusGL_fundamentalWeight, ← Real.rpow_add q0, ← Real.rpow_add q0,
          ← Real.rpow_add q0]
        congr 1
        have k : (ModulusRootSum (lm 𝔣) 0 (fun _ => 1) μ : ℝ) / 4 +
            (-∑ x, (μ x : ℂ) * (z + 𝔣.β.rho) (𝔣.β.blk x)).re =
            -∑ a ∈ Finset.univ.filter (μ · = 1), (z (𝔣.β.blk a)).re := by
          rw [SM_zero_one_eq_sum_card_sub, Complex.neg_re, Complex.re_sum, Finset.sum_filter]; push_cast
          rw [Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [lm_lt]
          rcases h01 x with e | e <;> simp [e, Blocks.rho]
          ring
        linarith
      · rw [EG_eq_ch_smul_dl, ht, bl_tt_eq_tB]
        refine Submodule.span_mono ?_ (b' y)
        rintro _ ⟨u, hu, y', rfl⟩
        have hu' : mS (𝔣.β.levi u) ∈ localUnipotentRadicalSp v μ := siegelLevi_mem_unipotentRadical_iff_radGL.2 (mem_unipotentRadicalGL.2 fun a b c => by
          by_cases e : 𝔣.β.blk b = 𝔣.β.blk a
          · have := mem_unipotentRadicalGL.1 (hu (𝔣.β.blk a)) ⟨a, rfl⟩ ⟨b, e⟩ c
            rw [(Blocks.hasLeviComponent_levi u).2 _ ⟨a, rfl⟩ ⟨b, e⟩, this]; simp [one_apply]
          · rw [levi_off u a b (Ne.symm e), one_apply_ne fun h : a = b => e (h ▸ rfl)])
        refine ⟨⟨_, siegelLevi_mem_parabolicSp_of_blockParabolic (Blocks.hasLeviComponent_levi u)⟩, y', hu', ?_⟩
        rw [EG_eq_ch_smul_dl, (isCh_ch_of_reg (regular_baseChamber 𝔣) _).u (siegelLevi_mem_parabolicSp_of_blockParabolic (Blocks.hasLeviComponent_levi u)) hu', bl_mS_eq_of_inQ (Blocks.hasLeviComponent_levi u),
          one_smul])
  rw [← coe_Pi_eq_cind_EG, ← eU] at hp'
  refine hp c (jacEig_root (p := p) (𝔣.isRightInvariantSpace_inducedFamilySpace z) (fun u hu => ?_) hp' hc)
  rw [← siegelLevi_mem_unipotentRadical_iff_radGL] at hu ⊢
  rw [siegelLevi_mul, siegelLevi_mul, siegelLevi_inv]; exact u_conj (tt_par _) hu
end SymplecticTransfer.G2
