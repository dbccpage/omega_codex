import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.WeightOfLifts.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.WeightOfLifts
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}

theorem sc_eig_atEveryPrime (hG : FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ) {d : F} (hd1 : d ≠ 1) :
    ∃ (N V0 : Subgroup F) (hdV : d ∈ V0) (H : Subgroup (padicInertiaSubgroup p)) (w : ℤ) (ψ : V0 → ℂ_[p]),
      N.Normal ∧ IsOpen (N : Set F) ∧ (∀ x ∈ N, x ∈ V0) ∧ IsOpen (V0 : Set F) ∧
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ actionPreservesSubgroup p ρ H V0 ∧ isCyclotomicEigenHom p ρ V0 H w ψ ∧
      ψ ⟨d, hdV⟩ ≠ 0 := by
  have hP : ProP p F := hG.2.2.1
  have hFr : IsFreeProP p (⊤ : Subgroup F) := hG.2.2.2.1
  have hG1 := hG.2.2.2.2.2
  obtain ⟨N, hNo, hNn, hdN⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.exists_open_normal_not_mem_of_ne_one hd1
  obtain ⟨lam, hlam, hl⟩ := sc_prim p hP hFr N hNo hNn hdN
  have hdV : d ∈ Subgroup.closure ({d} ∪ (N : Set F)) := Subgroup.subset_closure (Or.inl rfl)
  have hV0o := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.isOpen_closure_singleton_union N hNo d
  obtain ⟨H, hHo, hHle, hK, hdec⟩ := hG1 _ hV0o
  obtain ⟨n, cc, ψ, k, hψ, heq⟩ := hdec _ (u0_h2_isHomC p hlam)
  have hne : ∃ i, ψ i ⟨d, hdV⟩ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 := congrFun heq ⟨d, hdV⟩
    simp only [hall, mul_zero, Finset.sum_const_zero] at h1
    exact u0_tr_iota_ne p _ hl h1
  obtain ⟨i, hi⟩ := hne
  exact ⟨N, _, hdV, H, k i, ψ i, hNn, hNo, fun x hx => Subgroup.subset_closure (Or.inr hx),
    hV0o, hHo, hHle, hK, hψ i, hi⟩

theorem sc_rel_atEveryPrime (hG : FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ) {d : F} (hd : d ∈ GaloisEigenclassElements p ρ) (hd1 : d ≠ 1) {c : F}
    (hdc : d ∈ Cyc c) {W : Subgroup F} (hWn : W.Normal) (hWo : IsOpen (W : Set F)) {y t : F}
    (ht : Cyc y = Cyc (t * c * t⁻¹) ⊓ W) {W1 : Subgroup F} [W1.Normal]
    (hW1o : IsOpen (W1 : Set F)) (hW1 : W1 ≤ W) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ actionPreservesSubgroup p ρ H W ∧
      actionPreservesSubgroup p ρ H (u0_tr_V W1 d) ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∃ u : ℤ_[p],
        (∀ lam, IsHom p (u0_tr_V W1 d) lam → lam (ρ σ d) = u * lam d) ∧
        ∀ l, IsHom p W l → l (ρ σ y) = u * l y := by
  classical
  have hA : isJointlyContinuousAction p H0 F ρ := hG.2.2.2.2.1
  have hH0o : IsOpen (H0 : Set (padicInertiaSubgroup p)) := hG.2.1
  have hP : ProP p F := hG.2.2.1
  have hFr : IsFreeProP p (⊤ : Subgroup F) := hG.2.2.2.1
  have hG1 := hG.2.2.2.2.2
  obtain ⟨H1, hH1o, -, hK1, -⟩ := hG1 W1 hW1o
  obtain ⟨HW, hHWo, -, hKW, -⟩ := hG1 W hWo
  have hfinQ : Finite (F ⧸ W1) := Subgroup.quotient_finite_of_isOpen W1 hW1o
  letI : Fintype (u0_tr_C W1 d) := Fintype.ofFinite _
  have hfin : IsOfFinOrder (d : F ⧸ W1) := isOfFinOrder_of_finite _
  have hdV : d ∈ u0_tr_V W1 d := (mem_preimage_iff_mk_mem d).2 (Subgroup.mem_zpowers _)
  have hWV : W1 ≤ u0_tr_V W1 d := fun x hx => (mem_preimage_iff_mk_mem x).2 (by
    rw [(QuotientGroup.eq_one_iff x).2 hx]
    exact Subgroup.one_mem _)
  have hVo : IsOpen (u0_tr_V W1 d : Set F) := Subgroup.isOpen_mono hWV hW1o
  obtain ⟨HZ, hHZo, hHZle, hKZ, hZrel⟩ := hd _ hVo hdV
  let H3 : Subgroup (padicInertiaSubgroup p) :=
    u0_tr_S p H1 W1 hK1 t ⊓ u0_tr_S p H1 W1 hK1 d ⊓ HZ ⊓ HW
  have hH3o : IsOpen (H3 : Set (padicInertiaSubgroup p)) := by
    simp only [H3, Subgroup.coe_inf]
    exact (((u0_tr_S_open p hA hH0o H1 hH1o W1 hW1o hK1 t).inter
      (u0_tr_S_open p hA hH0o H1 hH1o W1 hW1o hK1 d)).inter hHZo).inter hHWo
  refine ⟨H3, hH3o, fun x hx => hHZle (Subgroup.mem_inf.mp (Subgroup.mem_inf.mp hx).1).2,
    fun σ hσ => hKW σ (Subgroup.mem_inf.mp hσ).2,
    fun σ hσ => hKZ σ (Subgroup.mem_inf.mp (Subgroup.mem_inf.mp hσ).1).2, fun σ hσ => ?_⟩
  have hσ1 := Subgroup.mem_inf.mp hσ
  have hσ2 := Subgroup.mem_inf.mp hσ1.1
  have hσ3 := Subgroup.mem_inf.mp hσ2.1
  have hσW := hσ1.2
  have hσZ := hσ2.2
  obtain ⟨h0t, hσH1, hσt'⟩ := hσ3.1
  obtain ⟨h0d, hσH1', hσd'⟩ := hσ3.2
  have hσt2 : t⁻¹ * ρ σ t ∈ W1 := hσt'
  have hσd2 : d⁻¹ * ρ σ d ∈ W1 := hσd'
  obtain ⟨u, hu⟩ := hZrel σ hσZ
  refine ⟨u, hu, fun l hl => ?_⟩
  have hKW1 : ∀ x ∈ W1, ρ σ x ∈ W1 := fun x hx => (hK1 σ hσH1 x).2 hx
  have hconjW : ∀ x ∈ W, t * x * t⁻¹ ∈ W := fun x hx => hWn.conj_mem x hx t
  have hl' : ∀ x ∈ W, ∀ x' ∈ W, l (x * x') = l x + l x' := hl.2
  have hl_conj : ∀ g ∈ W, ∀ x ∈ W, l (g * x * g⁻¹) = l x := by
    intro g hg x hx
    rw [hl' _ (W.mul_mem hg hx) _ (W.inv_mem hg), hl' _ hg _ hx, u0_tr_m_inv hl' hg]
    abel
  let m : F → ℤ_[p] := fun x => l (t * x * t⁻¹)
  have hmA : ∀ x ∈ W1, ∀ y ∈ W1, m (x * y) = m x + m y := by
    intro x hx y hy
    show l (t * (x * y) * t⁻¹) = l (t * x * t⁻¹) + l (t * y * t⁻¹)
    rw [← hl' _ (hconjW x (hW1 hx)) _ (hconjW y (hW1 hy))]
    congr 1
    group
  have hmC : ContinuousOn m W1 :=
    hl.1.comp (by fun_prop : Continuous fun x : F => t * x * t⁻¹).continuousOn
      (fun x hx => hconjW x (hW1 hx))
  let m' : F → ℤ_[p] := fun x => m (ρ σ x)
  have hm'A : ∀ x ∈ W1, ∀ y ∈ W1, m' (x * y) = m' x + m' y := by
    intro x hx y hy
    show m (ρ σ (x * y)) = m (ρ σ x) + m (ρ σ y)
    rw [map_mul]
    exact hmA _ (hKW1 x hx) _ (hKW1 y hy)
  have hout : ∀ q : u0_tr_C W1 d, (((q : F ⧸ W1).out : F) : F ⧸ W1) = q := fun q =>
    QuotientGroup.out_eq' _
  let trm : u0_tr_V W1 d → ℤ_[p] := u0_tr_sum W1 d m (fun q => (q : F ⧸ W1).out)
  let lV : F → ℤ_[p] := fun x => if h : x ∈ u0_tr_V W1 d then trm ⟨x, h⟩ else 0
  have hlV : IsHom p (u0_tr_V W1 d) lV := by
    refine ⟨?_, fun x hx y hy => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have e : (fun v : u0_tr_V W1 d => lV v) = trm := funext fun v => dif_pos v.2
      show Continuous fun v : u0_tr_V W1 d => lV v
      rw [e]
      exact u0_tr_sum_cont hW1o hmC _ hout
    · simp only [lV, dif_pos hx, dif_pos hy, dif_pos ((u0_tr_V W1 d).mul_mem hx hy)]
      exact u0_tr_sum_mul hmA _ hout ⟨x, hx⟩ ⟨y, hy⟩
  have hval : ∀ m'' : F → ℤ_[p], (∀ x ∈ W1, ∀ y ∈ W1, m'' (x * y) = m'' x + m'' y) →
      u0_tr_sum W1 d m'' (fun q => (q : F ⧸ W1).out) ⟨d, hdV⟩ =
        m'' (d ^ orderOf (d : F ⧸ W1)) := by
    intro m'' hm''
    rw [u0_tr_sum_sec hm'' _ (fun q => d ^ (((finEquivZPowers hfin).symm q : Fin _) : ℕ)) hout ?_]
    · exact u0_tr_sum_d hm'' hfin hdV
    · intro q
      rw [QuotientGroup.mk_pow]
      exact pow_finEquivZPowers_symm_apply hfin q
  have hx : ρ σ d ∈ u0_tr_V W1 d := (hKZ σ hσZ d).2 hdV
  have hZ := hu lV hlV
  have e1 : lV (ρ σ d) = m' (d ^ orderOf (d : F ⧸ W1)) := by
    show (if h : ρ σ d ∈ u0_tr_V W1 d then trm ⟨ρ σ d, h⟩ else 0) = _
    rw [dif_pos hx]
    have hn := sc_tr_nat hmA ((ρ σ : MulAut F) : F →* F) hKW1 hσd2 (m' := m')
      (fun x _ => rfl) ⟨d, hdV⟩ hx
    exact hn.trans (hval m' hm'A)
  have e2 : lV d = m (d ^ orderOf (d : F ⧸ W1)) := by
    show (if h : d ∈ u0_tr_V W1 d then trm ⟨d, h⟩ else 0) = _
    rw [dif_pos hdV]
    exact hval m hmA
  have hdnW1 : d ^ orderOf (d : F ⧸ W1) ∈ W1 := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, pow_orderOf_eq_one]
  have hdn1 : d ^ orderOf (d : F ⧸ W1) ≠ 1 := fun h => hd1 (sc_tors p hP hFr d _ hfin.orderOf_pos h)
  rw [e1, e2] at hZ
  generalize orderOf (d : F ⧸ W1) = n at hZ hdnW1 hdn1
  have hg : ρ σ t * t⁻¹ ∈ W := by
    have e : ρ σ t * t⁻¹ = t * (t⁻¹ * ρ σ t) * t⁻¹ := by group
    rw [e]
    exact hconjW _ (hW1 hσt2)
  have hz0 : l (ρ σ (t * d ^ n * t⁻¹)) = u * l (t * d ^ n * t⁻¹) := by
    have e : ρ σ (t * d ^ n * t⁻¹) =
        (ρ σ t * t⁻¹) * (t * ρ σ (d ^ n) * t⁻¹) * (ρ σ t * t⁻¹)⁻¹ := by
      simp only [map_mul, map_inv]
      group
    rw [e, hl_conj _ hg _ (hconjW _ (hW1 (hKW1 _ hdnW1)))]
    exact hZ
  have hz1 : t * d ^ n * t⁻¹ ≠ 1 := by
    intro h
    apply hdn1
    calc d ^ n = t⁻¹ * (t * d ^ n * t⁻¹) * t := by group
      _ = 1 := by rw [h]; group
  have hzy : t * d ^ n * t⁻¹ ∈ Cyc y := by
    rw [ht]
    exact Subgroup.mem_inf.mpr ⟨conj_mem_cyc_conj_of_mem₂ t ((Cyc c).pow_mem hdc _), hconjW _ (hW1 hdnW1)⟩
  have hyW' : Cyc y ≤ W := by rw [ht]; exact inf_le_right
  obtain ⟨ey, hey, hey1, heyr⟩ := exists_padicInt_hom_range_cyc₂ p hP y
  obtain ⟨s, hs⟩ := (heyr _).1 hzy
  have hs0 : Multiplicative.toAdd s ≠ 0 := by
    intro h0
    apply hz1
    rw [← hs, show s = 1 from h0, map_one]
  have hmem : ∀ x, ey x ∈ W := fun x => hyW' ((heyr _).2 ⟨x, rfl⟩)
  have hmem2 : ∀ x, ρ σ (ey x) ∈ W := fun x => (hKW σ hσW _).2 (hmem x)
  let f1 : ℤ_[p] → ℤ_[p] := fun a => l (ey (Multiplicative.ofAdd a))
  let f2 : ℤ_[p] → ℤ_[p] := fun a => l (ρ σ (ey (Multiplicative.ofAdd a)))
  have hf1c : Continuous f1 :=
    hl.1.comp_continuous (hey.comp continuous_ofAdd) (fun a => hmem _)
  have hf2c : Continuous f2 :=
    hl.1.comp_continuous ((continuous_action_mulAut p hA σ).comp (hey.comp continuous_ofAdd))
      (fun a => hmem2 _)
  have hf1a : ∀ a b, f1 (a + b) = f1 a + f1 b := fun a b => by
    show l (ey (Multiplicative.ofAdd (a + b))) =
      l (ey (Multiplicative.ofAdd a)) + l (ey (Multiplicative.ofAdd b))
    rw [ofAdd_add, map_mul]
    exact hl' _ (hmem _) _ (hmem _)
  have hf2a : ∀ a b, f2 (a + b) = f2 a + f2 b := fun a b => by
    show l (ρ σ (ey (Multiplicative.ofAdd (a + b)))) =
      l (ρ σ (ey (Multiplicative.ofAdd a))) + l (ρ σ (ey (Multiplicative.ofAdd b)))
    rw [ofAdd_add, map_mul, map_mul]
    exact hl' _ (hmem2 _) _ (hmem2 _)
  have hlin1 := sc_lin p f1 hf1c hf1a (Multiplicative.toAdd s)
  have hlin2 := sc_lin p f2 hf2c hf2a (Multiplicative.toAdd s)
  have hf1s : f1 (Multiplicative.toAdd s) = l (t * d ^ n * t⁻¹) := by
    show l (ey (Multiplicative.ofAdd (Multiplicative.toAdd s))) = _
    rw [ofAdd_toAdd, hs]
  have hf2s : f2 (Multiplicative.toAdd s) = l (ρ σ (t * d ^ n * t⁻¹)) := by
    show l (ρ σ (ey (Multiplicative.ofAdd (Multiplicative.toAdd s)))) = _
    rw [ofAdd_toAdd, hs]
  have hf11 : f1 1 = l y := by
    show l (ey (Multiplicative.ofAdd 1)) = l y
    rw [hey1]
  have hf21 : f2 1 = l (ρ σ y) := by
    show l (ρ σ (ey (Multiplicative.ofAdd 1))) = _
    rw [hey1]
  rw [hf1s, hf11] at hlin1
  rw [hf2s, hf21] at hlin2
  rw [hlin2, hlin1] at hz0
  have hfin0 : Multiplicative.toAdd s * (l (ρ σ y) - u * l y) = 0 := by
    linear_combination hz0
  exact sub_eq_zero.1 ((mul_eq_zero.1 hfin0).resolve_left hs0)

theorem sc_weight_atEveryPrime (hG : FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ) {d : F} (hd : d ∈ GaloisEigenclassElements p ρ) (hd1 : d ≠ 1) :
    ∃ w : ℤ, ∀ c, d ∈ Cyc c → WtC p ρ c w := by
  have hP : ProP p F := hG.2.2.1
  have hFr : IsFreeProP p (⊤ : Subgroup F) := hG.2.2.2.1
  obtain ⟨N, V0, hdV, H, w, ψ, hNn, hNo, hNV, hV0o, hHo, hHle, hK, hψ, hψd⟩ := sc_eig_atEveryPrime p hG hd1
  refine ⟨w, fun c hdc W hWn hWo y hy => ?_⟩
  obtain ⟨t, ht⟩ := hy
  have := hWn
  have := hNn
  have hW1o : IsOpen ((W ⊓ N : Subgroup F) : Set F) := by
    rw [Subgroup.coe_inf]; exact hWo.inter hNo
  obtain ⟨H2, hH2o, hyp174, hK2W, hK2V, hrel⟩ :=
    sc_rel_atEveryPrime p hG hd hd1 hdc hWn hWo ht hW1o inf_le_left
  have hVle : u0_tr_V (W ⊓ N) d ≤ V0 :=
    adjoin_le_of_mem_of_forall_mem hdV (fun x hx => hNV x (Subgroup.mem_inf.mp hx).2)
  have hdV1 : d ∈ u0_tr_V (W ⊓ N) d := (mem_preimage_iff_mk_mem d).2 (Subgroup.mem_zpowers _)
  have hWV : W ⊓ N ≤ u0_tr_V (W ⊓ N) d := fun x hx => (mem_preimage_iff_mk_mem x).2 (by
    rw [(QuotientGroup.eq_one_iff x).2 hx]
    exact Subgroup.one_mem _)
  have hVo : IsOpen (u0_tr_V (W ⊓ N) d : Set F) := Subgroup.isOpen_mono hWV hW1o
  refine ⟨H ⊓ H2, ψ ⟨d, hdV⟩, ?_, fun x hx => hHle (Subgroup.mem_inf.mp hx).1,
    fun σ hσ => hK2W σ (Subgroup.mem_inf.mp hσ).2, hψd, fun σ hσ => ?_⟩
  · rw [Subgroup.coe_inf]; exact hHo.inter hH2o
  obtain ⟨u, hu1, hu2⟩ := hrel σ (Subgroup.mem_inf.mp hσ).2
  refine ⟨u, ?_, hu2⟩
  have hx : ρ σ d ∈ u0_tr_V (W ⊓ N) d := (hK2V σ (Subgroup.mem_inf.mp hσ).2 d).2 hdV1
  let φ : u0_tr_V (W ⊓ N) d → ℂ_[p] := fun v => ψ ⟨v, hVle v.2⟩
  have hφ : isContinuousHomToCp p (u0_tr_V (W ⊓ N) d) φ :=
    ⟨hψ.1.1.comp (Continuous.subtype_mk continuous_subtype_val _),
      fun a b => hψ.1.2 ⟨a, hVle a.2⟩ ⟨b, hVle b.2⟩⟩
  have e1 := sc_ext p hP hFr hVo hdV1 hx hu1 hφ
  have hx0 : ρ σ d ∈ V0 := hVle hx
  have e2 := hψ.2 σ (Subgroup.mem_inf.mp hσ).1 ⟨d, hdV⟩ hx0
  rw [← e2]
  exact e1.symm

theorem sc_move_atEveryPrime (hG : FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ) (τ : H0) (c : F) (w : ℤ) (h : WtC p ρ c w) :
    WtC p ρ (ρ τ c) w := by
  have hA : isJointlyContinuousAction p H0 F ρ := hG.2.2.2.2.1
  have hH0o : IsOpen (H0 : Set (padicInertiaSubgroup p)) := hG.2.1
  intro W hWn hWo y hy
  obtain ⟨t, ht⟩ := hy
  let W' : Subgroup F := W.comap ((ρ τ : MulAut F) : F →* F)
  have memW' : ∀ u : F, u ∈ W' ↔ ρ τ u ∈ W := fun u => Iff.rfl
  have hWn' : W'.Normal := hWn.comap _
  have hWo' : IsOpen (W' : Set F) := hWo.preimage (continuous_action_mulAut p hA τ)
  have hlift : IsLift W' c (ρ τ⁻¹ y) := by
    refine ⟨ρ τ⁻¹ t, ?_⟩
    have e : ρ τ⁻¹ t * c * (ρ τ⁻¹ t)⁻¹ = ρ τ⁻¹ (t * ρ τ c * t⁻¹) := by
      simp [map_mul, map_inv]
    ext z
    rw [e, Subgroup.mem_inf, u0_tr_cyc_iff p hA, u0_tr_cyc_iff p hA, ht, Subgroup.mem_inf]
    rfl
  obtain ⟨H, a, hHo, hHle, hK, ha, hrel⟩ := h W' hWn' hWo' _ hlift
  set τ' : padicInertiaSubgroup p := ((τ : H0) : padicInertiaSubgroup p) with hτ'
  let H' : Subgroup (padicInertiaSubgroup p) := H.comap (MulAut.conj τ'⁻¹).toMonoidHom ⊓ H0
  have memH' : ∀ x : padicInertiaSubgroup p, x ∈ H' ↔ τ'⁻¹ * x * τ'⁻¹⁻¹ ∈ H ∧ x ∈ H0 := fun x => Iff.rfl
  have hH'o : IsOpen (H' : Set (padicInertiaSubgroup p)) := by
    have hc : Continuous fun x : padicInertiaSubgroup p => τ'⁻¹ * x * τ'⁻¹⁻¹ := by fun_prop
    exact IsOpen.inter (hHo.preimage hc) hH0o
  have hW'iff : ∀ u, u ∈ W ↔ ρ τ⁻¹ u ∈ W' := fun u => by rw [memW', action_apply_inv_apply₂]
  have hconj : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H' → ((τ⁻¹ * σ * τ : H0) : padicInertiaSubgroup p) ∈ H := by
    intro σ hσ
    have h1 := ((memH' _).1 hσ).1
    rw [inv_inv] at h1
    simpa [hτ'] using h1
  have hrho : ∀ (σ : H0) (u : F), ρ τ⁻¹ (ρ σ u) = ρ (τ⁻¹ * σ * τ) (ρ τ⁻¹ u) := by
    intro σ u
    simp only [map_mul, MulAut.mul_apply, action_apply_inv_apply₂]
  refine ⟨H', τ' • a, hH'o, fun x hx => hx.2, ?_, (smul_ne_zero_iff_ne _).2 ha, ?_⟩
  · intro σ hσ u
    rw [hW'iff, hW'iff u, hrho]
    exact hK _ (hconj σ hσ) _
  · intro σ hσ
    obtain ⟨u, h1, h2⟩ := hrel _ (hconj σ hσ)
    refine ⟨u, ?_, ?_⟩
    · have hc : inertiaCyclotomicChar p ((τ⁻¹ * σ * τ : H0) : padicInertiaSubgroup p) = inertiaCyclotomicChar p (σ : padicInertiaSubgroup p) := by
        have := u0_tr_chi_conj p τ'⁻¹ (σ : padicInertiaSubgroup p)
        rw [inv_inv] at this
        simpa [hτ'] using this
      rw [hc] at h1
      have step : ∀ (c : ℤ_[p]) (a b : padicInertiaSubgroup p) (z : ℂ_[p]),
          a • ((rankOneBaseCp p).ι c * b • z) = (rankOneBaseCp p).ι c * ((a * b) • z) := by
        intro c a b z
        have h1 : a • ((rankOneBaseCp p).ι c * b • z) =
            a • (rankOneBaseCp p).ι c * a • b • z := smul_mul' a _ _
        have h2 : a • (rankOneBaseCp p).ι c = (rankOneBaseCp p).ι c :=
          AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) a c
        have h3 : a • b • z = (a * b) • z := smul_smul a b z
        rw [h1, h2, h3]
      have h3 := congrArg (fun z => τ' • z) h1
      have hl : τ' • ((rankOneBaseCp p).ι u * a) = (rankOneBaseCp p).ι u * (τ' • a) := by
        have hfix : τ' • (rankOneBaseCp p).ι u = (rankOneBaseCp p).ι u := AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) τ' u
        rw [show τ' • ((rankOneBaseCp p).ι u * a) = τ' • (rankOneBaseCp p).ι u * τ' • a from smul_mul' τ' _ _,
          hfix]
      rw [hl, step] at h3
      rw [h3]
      have h5 : (σ : padicInertiaSubgroup p) • (τ' • a) = ((σ : padicInertiaSubgroup p) * τ') • a := smul_smul _ _ _
      rw [h5, show τ' * ((τ⁻¹ * σ * τ : H0) : padicInertiaSubgroup p) = (σ : padicInertiaSubgroup p) * τ' by
        simp [hτ', mul_assoc]]
    · intro l hl
      let l' : F → ℤ_[p] := fun x => l (ρ τ x)
      have hl' : IsHom p W' l' := by
        refine ⟨hl.1.comp (continuous_action_mulAut p hA τ).continuousOn (fun x hx => (memW' x).1 hx),
          fun x hx x' hx' => ?_⟩
        show l (ρ τ (x * x')) = l (ρ τ x) + l (ρ τ x')
        rw [map_mul]
        exact hl.2 _ hx _ hx'
      have h4 := h2 l' hl'
      simp only [l'] at h4
      rw [← hrho, action_apply_inv_apply₂, action_apply_inv_apply₂] at h4
      exact h4

end

theorem sc_main_atEveryPrime : SC_Cut_atEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ hG
  refine ⟨fun d hd hd1 c hdc => ?_, fun τ c w h => sc_move_atEveryPrime p hG τ c w h⟩
  obtain ⟨w, hw⟩ := sc_weight_atEveryPrime p hG hd hd1
  exact ⟨w, hw c hdc⟩

end

end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.WeightOfLifts
