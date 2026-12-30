import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.WeightOfLifts.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.MaximalExistence

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.StableClasses
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.WeightOfLifts
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cs_tors {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (hP : ProP p F) (hS : Surf p (⊤ : Subgroup F)) (x : F)
    (n : ℕ) (hn : 0 < n) (hxn : x ^ n = 1) : x = 1 := by
  obtain ⟨g, a, b, hS⟩ := hS
  exact (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.procyclicSubgroupProperties_holds p).1 F g a b hP hS x n hn hxn

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}

theorem cs_rel (hG : GalHypS p H0 F ρ) {d : F} (hd : d ∈ GaloisEigenclassElements p ρ) (hd1 : d ≠ 1) {c : F}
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
  have hdn1 : d ^ orderOf (d : F ⧸ W1) ≠ 1 := fun h => hd1 (cs_tors p hP hG.2.2.2.1 d _ hfin.orderOf_pos h)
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

end
end
end AbsoluteGrothendieck.ClosedSurfaceGroups.StableClasses
