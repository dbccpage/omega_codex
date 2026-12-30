import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.HeightFunctions
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G4
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {𝔣 : Fam n v} {l l' : 𝔣.Ch}
theorem S_closed : IsClosed (𝔣.S l l' : Set (Sp n (Fv F v))) := (uSp_closed _).inter (uSp_closed _)
instance S_lc : LocallyCompactSpace (𝔣.S l l') := locallyCompactSpace_closed_subgroup S_closed
variable (𝔣 l l') in
abbrev μS : Measure (𝔣.S l l') := normalizedHaar _ {u | u.1 ∈ Kv n v}
instance μS_haar : (μS 𝔣 l l').IsHaarMeasure :=
  (normalizedHaar_spec_of_isCompact_isOpen (H := 𝔣.S l l') (S_closed.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_integralSp)
    (isOpen_Kv.preimage continuous_subtype_val) ⟨1, one_mem (Kv n v)⟩).1
theorem μS_K : μS 𝔣 l l' {u | u.1 ∈ Kv n v} = 1 :=
  (normalizedHaar_spec_of_isCompact_isOpen (H := 𝔣.S l l') (S_closed.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_integralSp)
    (isOpen_Kv.preimage continuous_subtype_val) ⟨1, one_mem (Kv n v)⟩).2
theorem cpt_conj {lam : Fin n → ℤ} {C : Set (Sp n (Fv F v))} (hC : IsCompact C) (h : C ⊆ localUnipotentRadicalSp v lam) :
    ∃ k : ℤ, ∀ g ∈ C, tt v (k • lam) * g * (tt v (k • lam))⁻¹ ∈ Kv n v := by
  obtain ⟨B, hB⟩ := (hC.image (f := fun g : Sp n (Fv F v) => matrixEntrySupNorm g.val)
    (mnorm_cont.comp continuous_subtype_val)).bddAbove
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B (one_lt_residueCard₇ v)
  refine ⟨m, fun g hg => mem_integralSp_iff.2 fun a b => ?_⟩
  rw [tt_conj, norm_mul, norm_unif_zpow, doubledWeight_smul, doubledWeight_smul]
  rcases le_or_gt (wtL lam a) (wtL lam b) with e | e
  · rw [mem_uSp.1 (h hg) a b e]
    by_cases d : a = b
    · subst d; rw [one_apply_eq, norm_one]; simp
    · simp [one_apply_ne d]
  · have h1 : ‖g.val a b‖ ≤ qv v ^ (m : ℤ) := by
      simpa using (le_mnorm g.val a b).trans ((hB ⟨g, hg, rfl⟩).trans hm.le)
    refine (mul_le_mul_of_nonneg_left h1 (zpow_pos (residueCard_pos₃ v) _).le).trans ?_
    rw [← zpow_add₀ (residueCard_ne_zero₄ v)]
    exact zpow_le_one_of_nonpos₀ (one_lt_residueCard₇ v).le (by nlinarith)
theorem cpt_comap {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {V K : Subgroup G}
    (hV : IsClosed (V : Set G)) (hK : IsCompact (K : Set G)) (t : G) :
    IsCompact ((K.comap (MulAut.conj t).toMonoidHom).subgroupOf V : Set V) :=
  hV.isClosedEmbedding_subtypeVal.isCompact_preimage
    (((Homeomorph.mulLeft t).trans (Homeomorph.mulRight t⁻¹)).isCompact_preimage.2 hK)
theorem open_conj {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {V K : Subgroup G}
    (hK : IsOpen (K : Set G)) (t t' : G) : IsOpen {u : V | t * u.1 * t' ∈ K} :=
  hK.preimage (f := fun u : V => t * u.1 * t') (by fun_prop)
theorem isExhausted_of_conj_into_compactOpen {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {V K : Subgroup G}
    (hV : IsClosed (V : Set G)) (hK : IsCompact (K : Set G)) (ho : IsOpen (K : Set G))
    (h : ∀ C : Set G, IsCompact C → C ⊆ V → ∃ t, ∀ g ∈ C, t * g * t⁻¹ ∈ K) : IsExhaustedByCompactOpenSubgroups V := fun C hC => by
  obtain ⟨t, ht⟩ := h _ (hC.image continuous_subtype_val) (by rintro _ ⟨u, -, rfl⟩; exact u.2)
  exact ⟨(K.comap (MulAut.conj t).toMonoidHom).subgroupOf _, open_conj ho t t⁻¹, cpt_comap hV hK t,
    fun u hu => ht _ ⟨u, hu, rfl⟩⟩
theorem isExhausted_radical_inf_opposite : IsExhaustedByCompactOpenSubgroups (𝔣.S l l') := isExhausted_of_conj_into_compactOpen S_closed isCompact_integralSp isOpen_Kv fun C hC h =>
  let ⟨_, hk⟩ := cpt_conj (lam := 𝔣.up l') hC fun _ a => (h a).1; ⟨_, hk⟩
def cA {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (V : Subgroup G) (t : G)
    (h : ∀ x ∈ V, t⁻¹ * x * t ∈ V) (h' : ∀ x ∈ V, t * x * t⁻¹ ∈ V) : V ≃ₜ* V where
  toFun x := ⟨_, h x.1 x.2⟩
  invFun x := ⟨_, h' x.1 x.2⟩
  left_inv x := Subtype.ext (by simp [mul_assoc])
  right_inv x := Subtype.ext (by simp [mul_assoc])
  map_mul' x y := Subtype.ext (by simp [mul_assoc])
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem doubledWeight_eq_of_regular_eq (hl : 𝔣.Reg l) (l' : 𝔣.Ch) {a b} (e : wtL (𝔣.up l) a = wtL (𝔣.up l) b) :
    wtL (𝔣.up l') a = wtL (𝔣.up l') b := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [wtL, Fam.up, Sum.elim_inl, Sum.elim_inr, neg_inj] at e ⊢ <;>
    obtain ⟨h1, h2⟩ := hl (𝔣.β.blk a) (𝔣.β.blk b)
  · rw [of_not_not (mt h2 (not_not.2 e))]
  · omega
  · omega
  · rw [of_not_not (mt h2 (not_not.2 e))]
theorem S_conj (hl : 𝔣.Reg l) {m} (h : m ∈ leviSp v (𝔣.up l)) : ∀ x ∈ 𝔣.S l l', m * x * m⁻¹ ∈ 𝔣.S l l' :=
  fun x hx => ⟨u_conj (leviSp_le _ (lev_lev hl l' h)) hx.1,
    u_conj (leviSp_le _ (lev_lev hl (-l) h)) hx.2⟩
theorem S_conj' (hl : 𝔣.Reg l) {m} (h : m ∈ leviSp v (𝔣.up l)) : ∀ x ∈ 𝔣.S l l', m⁻¹ * x * m ∈ 𝔣.S l l' :=
  fun x hx => by simpa using S_conj hl (inv_mem h) x hx
theorem S_eq (hl : 𝔣.Reg l) : localUnipotentRadicalSp v (𝔣.up l') ⊓ parabolicSp v (-𝔣.up l) ⊓ leviSp v 0 = 𝔣.S l l' := by
  refine le_antisymm (fun g h => ⟨h.1.1, mem_uSp.2 fun a b e => ?_⟩) fun g h =>
    ⟨⟨h.1, uSp_le _ h.2⟩, mem_leviSp.2 fun a b e => absurd (by cases a <;> cases b <;> simp [wtL]) e⟩
  rcases e.lt_or_eq with e | e
  · rw [mem_parabolicSp.1 h.1.2 a b e, one_apply_ne fun c => by simp [c] at e]
  · rw [doubledWeight_neg, doubledWeight_neg, neg_inj] at e
    exact mem_uSp.1 h.1.1 a b (doubledWeight_eq_of_regular_eq hl l' e).le
variable (𝔣) in
def RR (l : 𝔣.Ch) (i : Fin 𝔣.β.r) : ℤ := ∑ a ∈ Finset.univ.filter fun a => 𝔣.β.blk a ≠ i,
    ((l i - 𝔣.up l a).sign + (l i + 𝔣.up l a).sign) + (l i).sign * (Fintype.card (𝔣.β.B i) + 1)
theorem rho_eq (l : 𝔣.Ch) (i) : 𝔣.rhoL l i = (RR 𝔣 l i : ℂ) / 2 := rfl
theorem sign_ite (x : ℤ) : x.sign = if 0 < x then 1 else if x = 0 then 0 else -1 := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h, if_neg h.not_gt, if_neg h.ne]
  · simp [h]
  · rw [Int.sign_eq_one_of_pos h, if_pos h]
theorem sign_sum (l : 𝔣.Ch) (a) : (∑ b, (wtL (𝔣.up l) a - wtL (𝔣.up l) b).sign *
    if b = a.swap then 2 else 1) = wtL (fun x => RR 𝔣 l (𝔣.β.blk x)) a := by
  have d : ∀ x : ℤ, (x + x).sign = x.sign := fun x => by
    simp only [sign_ite]; split_ifs <;> omega
  have i2 : ∀ (x y : Fin n) (c : ℤ), (c * if y = x then 2 else 1) = c + if y = x then c else 0 :=
    fun x y c => by split_ifs <;> ring
  have H : ∀ x, ∑ y, ((𝔣.up l x - 𝔣.up l y).sign + (𝔣.up l x + 𝔣.up l y).sign) + (𝔣.up l x).sign =
      RR 𝔣 l (𝔣.β.blk x) := fun x => by
    rw [RR, ← Finset.sum_filter_add_sum_filter_not Finset.univ fun a => 𝔣.β.blk a ≠ 𝔣.β.blk x, add_assoc]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => (𝔣.up l x).sign) fun y hy => by
      have : 𝔣.β.blk y = 𝔣.β.blk x := by simpa using hy
      simp [Fam.up, this, d]]
    simp [Fintype.card_subtype, Fam.up]; ring
  rcases a with x | x
  · simp only [Fintype.sum_sum_type, wtL, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl, reduceCtorEq,
      if_false, mul_one, Sum.inr.injEq, i2, sub_neg_eq_add, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, d, ← H]
    ring
  · have e1 : ∀ y, (-𝔣.up l x - 𝔣.up l y).sign = -(𝔣.up l x + 𝔣.up l y).sign := fun y => by
      rw [← Int.sign_neg]; congr 1; ring
    have e2 : ∀ y, (-𝔣.up l x - -𝔣.up l y).sign = -(𝔣.up l x - 𝔣.up l y).sign := fun y => by
      rw [← Int.sign_neg]; congr 1; ring
    simp only [Fintype.sum_sum_type, wtL, Sum.elim_inl, Sum.elim_inr, Sum.swap_inr, reduceCtorEq,
      if_false, mul_one, Sum.inl.injEq, i2, e1, e2, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, d, ← H, Finset.sum_neg_distrib]
    ring
theorem mod_arith (hl : 𝔣.Reg l) (hl' : 𝔣.Reg l') (μ : Fin n → ℤ) :
    (∑ a, ∑ b, if wtL (𝔣.up l') b < wtL (𝔣.up l') a ∧ wtL (-𝔣.up l) b ≤ wtL (-𝔣.up l) a ∧
      wtL (0 : Fin n → ℤ) a = wtL 0 b then -(wtL μ a - wtL μ b) * (if b = a.swap then 2 else 1) else 0) =
    -∑ x, μ x * (RR 𝔣 l' (𝔣.β.blk x) - RR 𝔣 l (𝔣.β.blk x)) := by
  have z : ∀ a : DoubledIndex₂ n, wtL (0 : Fin n → ℤ) a = 0 := fun a => by cases a <;> simp [wtL]
  let I : DoubledIndex₂ n → DoubledIndex₂ n → ℤ := fun a b =>
    if wtL (𝔣.up l') b < wtL (𝔣.up l') a ∧ wtL (𝔣.up l) a ≤ wtL (𝔣.up l) b then 1 else 0
  let m : DoubledIndex₂ n → DoubledIndex₂ n → ℤ := fun a b => if b = a.swap then 2 else 1
  have ms : ∀ a b, m b a = m a b := fun a b => if_congr ⟨fun e => by simp [e], fun e => by simp [e]⟩ rfl rfl
  have hI : ∀ a b, 2 * (I a b - I b a) =
      (wtL (𝔣.up l') a - wtL (𝔣.up l') b).sign - (wtL (𝔣.up l) a - wtL (𝔣.up l) b).sign := fun a b => by
    have h1 := doubledWeight_eq_of_regular_eq hl l' (a := a) (b := b); have h2 := doubledWeight_eq_of_regular_eq hl' l (a := a) (b := b)
    simp only [I, sign_ite]
    generalize wtL (𝔣.up l') a = x, wtL (𝔣.up l') b = y, wtL (𝔣.up l) a = x', wtL (𝔣.up l) b = y' at *
    split_ifs <;> omega
  refine mul_left_cancel₀ two_ne_zero ?_
  calc _ = 2 * (∑ a, ∑ b, I a b * m a b * wtL μ b - ∑ a, ∑ b, I a b * m a b * wtL μ a) := by
        simp only [← Finset.sum_sub_distrib, z, and_true, doubledWeight_neg, neg_le_neg_iff]
        congr 1
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [I, m]; split_ifs <;> ring
    _ = -∑ a, wtL μ a * ∑ b, 2 * (I a b - I b a) * m a b := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [ms]; ring
    _ = _ := by
        simp only [hI, sub_mul, Finset.sum_sub_distrib, m, sign_sum]
        simp only [Fintype.sum_sum_type, wtL, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib,
          Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
theorem mod_S (hm : StMod n v) (hl : 𝔣.Reg l) (hl' : 𝔣.Reg l') {m} (h : m ∈ leviSp v (𝔣.up l)) :
    ∃ α : 𝔣.S l l' ≃ₜ* 𝔣.S l l', (∀ u, (α u).1 = m⁻¹ * u.1 * m) ∧ ∃ c : ℝ≥0,
      (μS 𝔣 l l').map α = c • μS 𝔣 l l' ∧ ((c : ℝ) : ℂ) = ch 𝔣 (𝔣.rhoL l' - 𝔣.rhoL l) m := by
  have mc : ∀ m : Sp n (Fv F v), MeasurableSet {u : 𝔣.S l l' | m⁻¹ * u.1 * m ∈ Kv n v} := fun m =>
    (open_conj isOpen_Kv m⁻¹ m).measurableSet
  have mK : MeasurableSet {u : 𝔣.S l l' | u.1 ∈ Kv n v} := by simpa using mc 1
  have key : ∀ m (h : m ∈ leviSp v (𝔣.up l)), ∃ c : ℝ≥0,
      (μS 𝔣 l l').map (cA _ m (S_conj' hl h) (S_conj hl h)) = c • μS 𝔣 l l' ∧
      ∀ s, MeasurableSet s → μS 𝔣 l l' (cA _ m (S_conj' hl h) (S_conj hl h) ⁻¹' s) = c * μS 𝔣 l l' s :=
    fun m h => by
      obtain ⟨c, -, e⟩ := haar_eq_smul ((μS 𝔣 l l').map (cA _ m (S_conj' hl h) (S_conj hl h))) (μS 𝔣 l l')
      exact ⟨c, e, fun s hs => by rw [← Measure.map_apply (map_continuous _).measurable hs, e]; rfl⟩
  let N : Sp n (Fv F v) → ENNReal := fun m => μS 𝔣 l l' {u | m⁻¹ * u.1 * m ∈ Kv n v}
  have kN : ∀ m (h : m ∈ leviSp v (𝔣.up l)), ∀ m', N (m * m') = N m * N m' := fun m h m' => by
    obtain ⟨c, -, e⟩ := key m h
    have e1 := e _ mK
    rw [μS_K, mul_one] at e1
    rw [show N m = c from e1, ← e _ (mc m')]
    simp only [N]; congr 1; ext u; simp [cA, mul_assoc]
  have ch1 : IsCh (𝔣.up l) fun g => ((N (pj (𝔣.up l) g)).toReal : ℂ) := by
    refine ⟨fun g a g' b => by
      simp only; rw [leviProjection_mul a b, kN _ (leviProjection_mem_leviSp a), ENNReal.toReal_mul, Complex.ofReal_mul],
      fun k a b => ?_⟩
    have := leviProjection_mem_maximalCompact a b
    have e : N (pj (𝔣.up l) k) = 1 := by
      rw [← μS_K (𝔣 := 𝔣) (l := l) (l' := l')]
      simp only [N, (Kv n v).mul_mem_cancel_right this, (Kv n v).mul_mem_cancel_left (inv_mem this)]
    simp [e]
  have := ch1.ext (isCh_ch_of_reg hl (𝔣.rhoL l' - 𝔣.rhoL l)) (fun μ => ?_) (leviSp_le _ h)
  · obtain ⟨c, e, e'⟩ := key m h
    refine ⟨_, fun _ => rfl, c, e, ?_⟩
    have e1 := e' _ mK
    rw [μS_K, mul_one] at e1
    rw [← this, pj_eq_self_of_mem_leviSp h, show N m = c from e1]; rfl
  obtain ⟨c, hc, e⟩ := hm.1 (𝔣.up l') (-𝔣.up l) 0 μ
  rw [S_eq hl] at hc
  obtain ⟨ν, hν, hc⟩ := hc
  obtain ⟨d, d0, rfl⟩ := haar_eq_smul ν (μS 𝔣 l l')
  have e1 := hc _ isOpen_Kv.measurableSet
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, SetLike.mem_coe, μS_K, mul_one] at e1
  rw [mul_comm, ENNReal.mul_left_inj (by simpa using d0) (by simp)] at e1
  rw [pj_eq_self_of_mem_leviSp (tt_lev μ), show N (tt v μ) = c from e1, blockCharacter_torusElement]
  simp only [← fun (p : Prop) [Decidable p] (k : ℤ) => (show qv v ^ (if p then k else 0) =
    if p then qv v ^ k else 1 by split_ifs <;> simp), q_prod, mod_arith hl hl'] at e
  generalize hN : (-∑ x, μ x * (RR 𝔣 l' (𝔣.β.blk x) - RR 𝔣 l (𝔣.β.blk x))) = N' at e
  have : (c : ℝ) = qv v ^ ((N' : ℝ) / 2) := by
    refine (pow_left_inj₀ c.coe_nonneg (Real.rpow_nonneg (residueCard_pos₃ v).le _) two_ne_zero).1 ?_
    rw [e, ← Real.rpow_natCast, ← Real.rpow_mul (residueCard_pos₃ v).le, ← Real.rpow_intCast]
    congr 1; push_cast; ring
  rw [ENNReal.coe_toReal, this, Complex.ofReal_cpow (residueCard_pos₃ v).le, ← hN]
  congr 1
  simp only [Pi.sub_apply, rho_eq]
  push_cast
  rw [neg_div, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring
theorem exists_mod {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {V : Subgroup G} (hV : IsClosed (V : Set G)) {t : G} (h : ∀ x, x ∈ V ↔ t * x * t⁻¹ ∈ V) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ IsMod V t c := by
  have := locallyCompactSpace_closed_subgroup hV
  let α := cA V t (fun x hx => (h _).2 (by simpa [mul_assoc] using hx)) fun x => (h x).1
  obtain ⟨c, c0, e⟩ := haar_eq_smul ((Measure.haar : Measure V).map α) Measure.haar
  refine ⟨c, c0, Measure.haar, inferInstance, fun s hs => ?_⟩
  have := congrArg (fun μ : Measure V => μ {x | x.1 ∈ s}) e
  rw [Measure.map_apply (map_continuous _).measurable (show MeasurableSet {x : V | x.1 ∈ s} from measurable_subtype_coe hs)] at this
  exact this
end SymplecticTransfer.G4
