import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.OpenSubgroupIndicators

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {C : Subgroup F}

theorem comap_translation_apply (g : F) (f : locallyConstantModP p (F ⧸ C)) (q : F ⧸ C) :
    LocallyConstant.comap (smulContinuousMap (X := F ⧸ C) g) f q = f (g • q) := rfl

theorem smul_quotient_mk_eq_mk_mul (g x : F) : g • (x : F ⧸ C) = ((g * x : F) : F ⧸ C) :=
  MulAction.Quotient.smul_mk C g x

theorem crossed_pow_apply_eq_sum (u : F → measureModP p (F ⧸ C)) (hu : ∀ g h, u (g * h) = u g + measureSmul p g (u h))
    (c : F) (n : ℕ) : ∀ h : locallyConstantModP p (F ⧸ C),
    u (c ^ n) h = ∑ j ∈ Finset.range n, u c (LocallyConstant.comap (smulContinuousMap (X := F ⧸ C) (c ^ j)) h) := by
  induction n with
  | zero => intro h; simp [map_one_eq_zero_of_crossed p u hu]
  | succ n ih =>
    intro h
    rw [pow_succ', hu, LinearMap.add_apply, Finset.sum_range_succ']
    have e1 : measureSmul p c (u (c ^ n)) h = u (c ^ n) (LocallyConstant.comap (smulContinuousMap (X := F ⧸ C) c) h) := rfl
    rw [e1, ih]
    have e2 : LocallyConstant.comap (smulContinuousMap (X := F ⧸ C) (c ^ 0)) h = h := by
      ext q; rw [comap_translation_apply, pow_zero, one_smul]
    rw [e2, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ext q
    rw [comap_translation_apply, comap_translation_apply, comap_translation_apply, pow_succ', mul_smul]

end

open scoped Classical in
theorem invariantFunctionsKilled_holds : coboundaryOrbitLemma p := by
  intro F _ _ _ _ _ _ C u hu c H f hf
  classical
  have hev := eventually_comap_translation p C f 1
  obtain ⟨v0, hv0, hv0P⟩ := hev.exists_mem
  obtain ⟨U, hUv, hUo, hU1⟩ := mem_nhds_iff.1 hv0
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUo hU1
  have hWn : W.toSubgroup.Normal := W.isNormal'
  have hfW : ∀ w ∈ W.toSubgroup, ∀ q : F ⧸ C, f (w • q) = f q := by
    intro w hw q
    have h1 := hv0P w (hUv (hW hw))
    have h2 := congrArg (fun g : locallyConstantModP p (F ⧸ C) => g q) h1
    simp only [comap_translation_apply, one_smul] at h2
    exact h2
  set V : Subgroup F := W.toSubgroup ⊔ C with hVdef
  have hVo : IsOpen (V : Set F) := Subgroup.isOpen_mono le_sup_left W.isOpen'
  have hCV : C ≤ V := le_sup_right
  have hWV : W.toSubgroup ≤ V := le_sup_left
  obtain ⟨fV, hfV⟩ := openSubgroupIndicators_holds p F C V hVo hCV
  have hfinV : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hVo
  have hfinW : Finite (F ⧸ W.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ W.isOpen'
  letI : Fintype (F ⧸ V) := Fintype.ofFinite _
  let CI : locallyConstantModP p (F ⧸ C) → Prop := fun g => ∀ q : F ⧸ C, g (c • q) = g q
  let VC : locallyConstantModP p (F ⧸ C) → Prop := fun g => ∀ x v : F, v ∈ V → g ((x * v : F) : F ⧸ C) = g (x : F ⧸ C)
  let s : locallyConstantModP p (F ⧸ C) → Finset (F ⧸ V) := fun g =>
    Finset.univ.filter (fun q : F ⧸ V => g ((q.out : F) : F ⧸ C) ≠ 0)
  have hs : ∀ g, VC g → ∀ x : F, (g (x : F ⧸ C) ≠ 0 ↔ (x : F ⧸ V) ∈ s g) := by
    intro g hg x
    obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul V x
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hw, hg x w w.2]
  have hVCf : VC f := by
    intro x v hv
    rw [← SetLike.mem_coe, hVdef, Subgroup.normal_mul, Set.mem_mul] at hv
    obtain ⟨w, hw, c', hc', rfl⟩ := hv
    have e1 : ((x * (w * c') : F) : F ⧸ C) = ((x * w : F) : F ⧸ C) := by
      rw [QuotientGroup.eq]
      have : (x * (w * c'))⁻¹ * (x * w) = c'⁻¹ := by group
      rw [this]; exact C.inv_mem hc'
    have e2 : ((x * w : F) : F ⧸ C) = (x * w * x⁻¹) • (x : F ⧸ C) := by
      rw [smul_quotient_mk_eq_mk_mul]; congr 1; group
    rw [e1, e2, hfW _ (hWn.conj_mem w hw x)]
  have hCIpow : ∀ g, CI g → ∀ (j : ℕ) (q : F ⧸ C), g (c ^ j • q) = g q := by
    intro g hg j
    induction j with
    | zero => intro q; rw [pow_zero, one_smul]
    | succ j ih => intro q; rw [pow_succ', mul_smul, hg, ih]
  have key : ∀ n : ℕ, ∀ g : locallyConstantModP p (F ⧸ C), CI g → VC g → (s g).card ≤ n → u c g = 0 := by
    intro n
    induction n with
    | zero =>
      intro g _ hgV hcard
      have hg0 : g = 0 := by
        ext q
        induction q using QuotientGroup.induction_on with
        | H x =>
          by_contra hx
          have := (hs g hgV x).1 hx
          rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)] at this
          simp at this
      rw [hg0, map_zero]
    | succ n ih =>
      intro g hgC hgV hcard
      by_cases hne : (s g).Nonempty
      swap
      · have hg0 : g = 0 := by
          ext q
          induction q using QuotientGroup.induction_on with
          | H x =>
            by_contra hx
            exact hne ⟨_, (hs g hgV x).1 hx⟩
        rw [hg0, map_zero]
      obtain ⟨q₀, hq₀⟩ := hne
      set t : F := q₀.out with ht
      have htq : (t : F ⧸ V) = q₀ := QuotientGroup.out_eq' q₀
      set a : ZMod p := g (t : F ⧸ C) with ha
      have ha0 : a ≠ 0 := (hs g hgV t).2 (by rw [htq]; exact hq₀)
      have hex : ∃ n : ℕ, 0 < n ∧ t⁻¹ * c ^ n * t ∈ V := by
        refine ⟨Nat.card (F ⧸ W.toSubgroup), Nat.card_pos, hWV ?_⟩
        have h1 : c ^ Nat.card (F ⧸ W.toSubgroup) ∈ W.toSubgroup := by
          rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
          exact pow_card_eq_one'
        have := hWn.conj_mem _ h1 t⁻¹
        rwa [inv_inv] at this
      set m := Nat.find hex with hm
      have hmspec := Nat.find_spec hex
      have hmmin : ∀ j < m, ¬ (0 < j ∧ t⁻¹ * c ^ j * t ∈ V) := fun j hj => Nat.find_min hex hj
      have hzero := H V hVo hCV fV hfV t m hmspec.2
      let ht' : locallyConstantModP p (F ⧸ C) := LocallyConstant.comap (smulContinuousMap (X := F ⧸ C) t⁻¹) fV
      have hht : ∀ x : F, ht' (x : F ⧸ C) = if t⁻¹ * x ∈ V then 1 else 0 := by
        intro x; rw [comap_translation_apply, smul_quotient_mk_eq_mk_mul, hfV]
      let S : locallyConstantModP p (F ⧸ C) :=
        ∑ j ∈ Finset.range m, LocallyConstant.comap (smulContinuousMap (X := F ⧸ C) (c ^ j)) ht'
      have hS : ∀ x : F, S (x : F ⧸ C) =
          ∑ j ∈ Finset.range m, if t⁻¹ * (c ^ j * x) ∈ V then 1 else 0 := by
        intro x
        show (LocallyConstant.evalRingHom (x : F ⧸ C)) S = _
        simp only [S, map_sum, LocallyConstant.evalRingHom_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [comap_translation_apply, smul_quotient_mk_eq_mk_mul, hht]
      have hperV : ∀ x : F, (t⁻¹ * (c ^ m * x) ∈ V ↔ t⁻¹ * x ∈ V) := by
        intro x
        have e : t⁻¹ * (c ^ m * x) = (t⁻¹ * c ^ m * t) * (t⁻¹ * x) := by group
        rw [e]
        constructor
        · intro h
          have := V.mul_mem (V.inv_mem hmspec.2) h
          rwa [← mul_assoc, inv_mul_cancel, one_mul] at this
        · intro h; exact V.mul_mem hmspec.2 h
      have huS : u c S = 0 := by
        have h1 : u c S = u (c ^ m) ht' := by
          rw [crossed_pow_apply_eq_sum p u hu.1 c m ht']
          simp only [S, map_sum]
        rw [h1]
        have h2 : u (t⁻¹ * c ^ m * t) fV = u (c ^ m) ht' := by
          rw [mul_assoc, hu.1, hu.1, map_inv_of_crossed p u hu.1 t]
          have e3 : LocallyConstant.comap (smulContinuousMap (X := F ⧸ C) (c ^ m)) ht' = ht' := by
            ext q
            induction q using QuotientGroup.induction_on with
            | H x =>
              rw [comap_translation_apply, smul_quotient_mk_eq_mk_mul, hht, hht]
              simp only [hperV x]
          simp only [LinearMap.add_apply, LinearMap.neg_apply]
          show -(u t ht') + ((u (c ^ m)) ht' + u t (LocallyConstant.comap (smulContinuousMap (X := F ⧸ C) (c ^ m)) ht')) = _
          rw [e3]
          ring
        rw [← h2, hzero]
      have hSC : CI S := by
        intro q
        induction q using QuotientGroup.induction_on with
        | H x =>
          rw [smul_quotient_mk_eq_mk_mul, hS, hS]
          have e1 := Finset.sum_range_succ (fun j => if t⁻¹ * (c ^ j * x) ∈ V then (1 : ZMod p) else 0) m
          have e2 := Finset.sum_range_succ' (fun j => if t⁻¹ * (c ^ j * x) ∈ V then (1 : ZMod p) else 0) m
          have e3 : (fun j => if t⁻¹ * (c ^ j * (c * x)) ∈ V then (1 : ZMod p) else 0) =
              fun j => if t⁻¹ * (c ^ (j + 1) * x) ∈ V then (1 : ZMod p) else 0 := by
            funext j; rw [pow_succ, mul_assoc]
          rw [e3]
          simp only [pow_zero, one_mul] at e2
          have e4 : (if t⁻¹ * (c ^ m * x) ∈ V then (1 : ZMod p) else 0) =
              if t⁻¹ * x ∈ V then 1 else 0 := by simp only [hperV x]
          rw [e4] at e1
          have := e1.symm.trans e2
          exact add_right_cancel this.symm
      have hSV : VC S := by
        intro x v hv
        rw [hS, hS]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : t⁻¹ * (c ^ j * (x * v)) = t⁻¹ * (c ^ j * x) * v := by group
        rw [this]
        simp only [V.mul_mem_cancel_right hv]
      have huniq : ∀ (x : F) (j j' : ℕ), j < j' → j' < m → t⁻¹ * (c ^ j * x) ∈ V →
          t⁻¹ * (c ^ j' * x) ∈ V → False := by
        intro x j j' hjj' hj' h1 h2
        apply hmmin (j' - j) (by omega)
        refine ⟨by omega, ?_⟩
        have e : t⁻¹ * c ^ (j' - j) * t = (t⁻¹ * (c ^ j' * x)) * (t⁻¹ * (c ^ j * x))⁻¹ := by
          rw [pow_sub c hjj'.le]; group
        rw [e]; exact V.mul_mem h2 (V.inv_mem h1)
      have hSval : ∀ x : F, (∃ j < m, t⁻¹ * (c ^ j * x) ∈ V) → S (x : F ⧸ C) = 1 := by
        rintro x ⟨j, hj, hjx⟩
        rw [hS, Finset.sum_eq_single j]
        · rw [if_pos hjx]
        · intro j' hj' hne'
          rw [if_neg]
          intro h'
          rcases lt_or_gt_of_ne hne' with hlt | hlt
          · exact huniq x j' j hlt hj h' hjx
          · exact huniq x j j' hlt (Finset.mem_range.1 hj') hjx h'
        · intro h'; exact absurd (Finset.mem_range.2 hj) h'
      have hSval0 : ∀ x : F, (¬ ∃ j < m, t⁻¹ * (c ^ j * x) ∈ V) → S (x : F ⧸ C) = 0 := by
        intro x hx
        rw [hS]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [if_neg]
        intro h'; exact hx ⟨j, Finset.mem_range.1 hj, h'⟩
      let g' : locallyConstantModP p (F ⧸ C) := g - a • S
      have hg'v : ∀ x : F, g' (x : F ⧸ C) = g (x : F ⧸ C) - a * S (x : F ⧸ C) := fun x => rfl
      have hg'C : CI g' := by
        intro q
        show g (c • q) - a * S (c • q) = g q - a * S q
        rw [hgC, hSC]
      have hg'V : VC g' := by
        intro x v hv
        rw [hg'v, hg'v, hgV x v hv, hSV x v hv]
      have hsub : s g' ⊆ s g := by
        intro q hq
        have hq' : g' ((q.out : F) : F ⧸ C) ≠ 0 := (Finset.mem_filter.1 hq).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        by_cases hx : ∃ j < m, t⁻¹ * (c ^ j * q.out) ∈ V
        · exfalso
          apply hq'
          rw [hg'v, hSval _ hx, mul_one]
          obtain ⟨j, _, hjx⟩ := hx
          have e1 : g ((q.out : F) : F ⧸ C) = g (c ^ j • ((q.out : F) : F ⧸ C)) :=
            (hCIpow g hgC j _).symm
          have e2 : c ^ j • ((q.out : F) : F ⧸ C) = ((t * (t⁻¹ * (c ^ j * q.out)) : F) : F ⧸ C) := by
            rw [smul_quotient_mk_eq_mk_mul]; congr 1; group
          rw [e1, e2, hgV t _ hjx, sub_self]
        · rw [hg'v, hSval0 _ hx, mul_zero, sub_zero] at hq'
          exact hq'
      have htnot : (t : F ⧸ V) ∉ s g' := by
        intro h
        apply (hs g' hg'V t).2 h
        rw [hg'v, hSval t ⟨0, hmspec.1, by simp⟩, mul_one, ← ha, sub_self]
      have htin : (t : F ⧸ V) ∈ s g := (hs g hgV t).1 ha0
      have hlt : (s g').card < (s g).card :=
        Finset.card_lt_card ⟨hsub, fun h => htnot (h htin)⟩
      have h1 := ih g' hg'C hg'V (by omega)
      have h2 : u c g = u c g' + a * u c S := by
        show u c g = u c (g - a • S) + a * u c S
        rw [map_sub, map_smul, smul_eq_mul]; ring
      rw [h2, h1, huS, mul_zero, add_zero]
  exact key _ f hf hVCf le_rfl

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
