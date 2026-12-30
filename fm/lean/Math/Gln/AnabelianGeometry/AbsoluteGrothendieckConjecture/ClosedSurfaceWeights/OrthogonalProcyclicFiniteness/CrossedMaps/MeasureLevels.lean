import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.SingleClassCrossedMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Shapiro.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Shapiro.PushforwardTransfer
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.EdgeCount.VertexExtension

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section base
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {C U : Subgroup F}

theorem isLocallyConstant_quotient_of_comp_mk {Y : Type} (θ : F ⧸ C → Y) (h : IsLocallyConstant fun x : F => θ x) :
    IsLocallyConstant θ :=
  fun s => (QuotientGroup.isQuotientMap_mk C).isOpen_preimage.mp (h s)

theorem isLocallyConstant_comp_quotientMapOfLE (hU : IsOpen (U : Set F)) (hCU : C ≤ U) (φ : F ⧸ U → ZMod p) :
    IsLocallyConstant fun x : F ⧸ C => φ (Subgroup.quotientMapOfLE hCU x) := by
  apply isLocallyConstant_quotient_of_comp_mk
  apply isLocallyConstant_of_right_invariant_open p hU
  intro x u hu
  simp only [Subgroup.quotientMapOfLE_apply_mk]
  congr 1
  rw [QuotientGroup.eq]
  simpa [mul_assoc] using U.inv_mem hu

def cosetFunctionPullback (hU : IsOpen (U : Set F)) (hCU : C ≤ U) (φ : F ⧸ U → ZMod p) : locallyConstantModP p (F ⧸ C) :=
  ⟨fun x => φ (Subgroup.quotientMapOfLE hCU x), isLocallyConstant_comp_quotientMapOfLE p hU hCU φ⟩

variable (hU : IsOpen (U : Set F)) (hCU : C ≤ U)

theorem levelPullback_mk (φ : F ⧸ U → ZMod p) (x : F) :
    cosetFunctionPullback p hU hCU φ (x : F ⧸ C) = φ (x : F ⧸ U) := by
  show φ (Subgroup.quotientMapOfLE hCU (x : F ⧸ C)) = _
  rw [Subgroup.quotientMapOfLE_apply_mk]

theorem comap_levelPullback (φ : F ⧸ U → ZMod p) (g : F) :
    LocallyConstant.comap (smulContinuousMap (X := F ⧸ C) g) (cosetFunctionPullback p hU hCU φ) =
      cosetFunctionPullback p hU hCU (fun q => φ (g • q)) := by
  ext x
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective x
  simp only [LocallyConstant.coe_comap, Function.comp_apply, smulContinuousMap, ContinuousMap.coe_mk]
  show φ (Subgroup.quotientMapOfLE hCU (g • (t : F ⧸ C))) =
    φ (g • Subgroup.quotientMapOfLE hCU (t : F ⧸ C))
  rw [quotientMapOfLE_smul]

theorem levelPullback_of_le {V : Subgroup F} (hV : IsOpen (V : Set F)) (hCV : C ≤ V) (hVU : V ≤ U)
    (φ : F ⧸ U → ZMod p) :
    cosetFunctionPullback p hU hCU φ = cosetFunctionPullback p hV hCV (fun q => φ (Subgroup.quotientMapOfLE hVU q)) := by
  ext x
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective x
  rw [levelPullback_mk, levelPullback_mk, Subgroup.quotientMapOfLE_apply_mk]

open scoped Classical in
def cosetIndicatorOnQuotient (q : F ⧸ U) : locallyConstantModP p (F ⧸ C) :=
  cosetFunctionPullback p hU hCU (fun q' => if q' = q then 1 else 0)

def measureCosetLevel (μ : measureModP p (F ⧸ C)) : F ⧸ U → ZMod p := fun q => μ (cosetIndicatorOnQuotient p hU hCU q)

open scoped Classical in
theorem levelIndicator_one_apply (x : F) :
    cosetIndicatorOnQuotient p hU hCU ((1 : F) : F ⧸ U) (x : F ⧸ C) = if x ∈ U then 1 else 0 := by
  simp only [cosetIndicatorOnQuotient, levelPullback_mk]
  by_cases hx : x ∈ U
  · rw [if_pos (quotient_mk_eq_mk_one_iff_mem.2 hx), if_pos hx]
  · rw [if_neg (fun h => hx (quotient_mk_eq_mk_one_iff_mem.1 h)), if_neg hx]

theorem levelPullback_eq_sum_levelIndicator [Fintype (F ⧸ U)] (φ : F ⧸ U → ZMod p) :
    cosetFunctionPullback p hU hCU φ = ∑ q, φ q • cosetIndicatorOnQuotient p hU hCU q := by
  classical
  ext x
  rw [locallyConstant_zmod_sum_apply]
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective x
  simp only [LocallyConstant.coe_smul, Pi.smul_apply, smul_eq_mul, cosetIndicatorOnQuotient, levelPullback_mk]
  rw [Finset.sum_eq_single (t : F ⧸ U)]
  · simp
  · intro q _ hq
    rw [if_neg (Ne.symm hq), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem measure_levelPullback_eq_sum [Fintype (F ⧸ U)] (μ : measureModP p (F ⧸ C)) (φ : F ⧸ U → ZMod p) :
    μ (cosetFunctionPullback p hU hCU φ) = ∑ q, φ q * measureCosetLevel p hU hCU μ q := by
  rw [levelPullback_eq_sum_levelIndicator, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

theorem comap_levelIndicator (g : F) (q : F ⧸ U) :
    LocallyConstant.comap (smulContinuousMap (X := F ⧸ C) g) (cosetIndicatorOnQuotient p hU hCU q) =
      cosetIndicatorOnQuotient p hU hCU (g⁻¹ • q) := by
  unfold cosetIndicatorOnQuotient
  rw [comap_levelPullback]
  congr 1
  funext q'
  by_cases h : g • q' = q
  · have h' : q' = g⁻¹ • q := by rw [← h, inv_smul_smul]
    rw [if_pos h, if_pos h']
  · have h' : ¬ q' = g⁻¹ • q := fun h2 => h (by rw [h2, smul_inv_smul])
    rw [if_neg h, if_neg h']

theorem levelMeasure_measureSmul (g : F) (μ : measureModP p (F ⧸ C)) (q : F ⧸ U) :
    measureCosetLevel p hU hCU (measureSmul p g μ) q = measureCosetLevel p hU hCU μ (g⁻¹ • q) := by
  show μ (LocallyConstant.comap (smulContinuousMap (X := F ⧸ C) g) (cosetIndicatorOnQuotient p hU hCU q)) = _
  rw [comap_levelIndicator]
  rfl

def crossedMapCosetLevel (u : F → measureModP p (F ⧸ C)) : F → F ⧸ U → ZMod p := fun g => measureCosetLevel p hU hCU (u g)

theorem crossed_level_of_crossed {u : F → measureModP p (F ⧸ C)} (hu : isCrossedMeasureMap p u) : isCosetCrossedMap p U (crossedMapCosetLevel p hU hCU u) := by
  refine ⟨fun q => hu.2 _, fun g h => ?_⟩
  funext q
  show u (g * h) (cosetIndicatorOnQuotient p hU hCU q) = u g (cosetIndicatorOnQuotient p hU hCU q) + measureCosetLevel p hU hCU (u h) (g⁻¹ • q)
  rw [hu.1 g h, LinearMap.add_apply, ← levelMeasure_measureSmul]
  rfl

theorem level_coboundary_of_hom_eq_zero [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {u : F → measureModP p (F ⧸ C)} (hu : isCrossedMeasureMap p u)
    (h0 : ∀ h ∈ U, u h (cosetIndicatorOnQuotient p hU hCU ((1 : F) : F ⧸ U)) = 0) :
    ∃ m : measureModP p (F ⧸ C), ∀ (g : F) (φ : F ⧸ U → ZMod p),
      u g (cosetFunctionPullback p hU hCU φ) = measureCoboundary p m g (cosetFunctionPullback p hU hCU φ) := by
  classical
  let _ : Fintype (F ⧸ U) := @Fintype.ofFinite _ (Subgroup.quotient_finite_of_isOpen U hU)
  obtain ⟨φ0, hφ0⟩ := ((shapiroModP_holds (p := p) F U hU).2.1 _ (crossed_level_of_crossed p hU hCU hu)).2
    (fun h hh => h0 h hh)
  let m : measureModP p (F ⧸ C) :=
    -∑ q : F ⧸ U, φ0 q • LocallyConstant.evalₗ (ZMod p) (((Quotient.out q : F) : F ⧸ C))
  have hm : ∀ ψ : F ⧸ U → ZMod p, m (cosetFunctionPullback p hU hCU ψ) = -∑ q, φ0 q * ψ q := by
    intro ψ
    simp only [m, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LocallyConstant.evalₗ_apply, levelPullback_mk, QuotientGroup.out_eq', smul_eq_mul]
  refine ⟨m, fun g φ => ?_⟩
  show u g (cosetFunctionPullback p hU hCU φ) = m (cosetFunctionPullback p hU hCU φ) -
    m (LocallyConstant.comap (smulContinuousMap (X := F ⧸ C) g) (cosetFunctionPullback p hU hCU φ))
  rw [comap_levelPullback, hm, hm, measure_levelPullback_eq_sum]
  have hl : ∀ q, measureCosetLevel p hU hCU (u g) q = φ0 (g⁻¹ • q) - φ0 q := fun q => congrFun (hφ0 g) q
  have hsw : ∑ q, φ q * φ0 (g⁻¹ • q) = ∑ q, φ0 q * φ (g • q) :=
    Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ (fun q => by
      simp only [MulAction.toPerm_apply, smul_inv_smul, mul_comm])
  have e1 : ∑ q, φ q * measureCosetLevel p hU hCU (u g) q = ∑ q, φ0 q * φ (g • q) - ∑ q, φ0 q * φ q := by
    rw [← hsw, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hl]; ring
  rw [e1]; ring

theorem exists_eq_levelPullback [CompactSpace F] (f : locallyConstantModP p (F ⧸ C)) :
    ∃ (V : Subgroup F) (hV : IsOpen (V : Set F)) (hCV : C ≤ V) (φ : F ⧸ V → ZMod p),
      f = cosetFunctionPullback p hV hCV φ := by
  let S : Subgroup F :=
    { carrier := {w | ∀ x : F, f ((x * w : F) : F ⧸ C) = f (x : F ⧸ C)}
      mul_mem' := by
        intro a b ha hb x
        show f ((x * (a * b) : F) : F ⧸ C) = f (x : F ⧸ C)
        rw [← mul_assoc, hb, ha]
      one_mem' := by intro x; simp
      inv_mem' := by
        intro a ha x
        have := ha (x * a⁻¹)
        rw [inv_mul_cancel_right] at this
        exact this.symm }
  have hCS : C ≤ S := by
    intro w hw x
    congr 1
    rw [QuotientGroup.eq]
    simpa [mul_assoc] using C.inv_mem hw
  have key : ∀ᶠ w in 𝓝 (1 : F), ∀ x ∈ (Set.univ : Set F),
      f ((x * w : F) : F ⧸ C) = f (x : F ⧸ C) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually (fun x _ => ?_)
    have hlc : IsLocallyConstant fun z : F × F => f ((z.2 * z.1 : F) : F ⧸ C) :=
      f.isLocallyConstant.comp_continuous
        (QuotientGroup.continuous_mk.comp (continuous_snd.mul continuous_fst))
    have hlc2 : IsLocallyConstant fun z : F × F => f ((z.2 : F) : F ⧸ C) :=
      f.isLocallyConstant.comp_continuous (QuotientGroup.continuous_mk.comp continuous_snd)
    have e1 := (IsLocallyConstant.iff_eventually_eq _).1 hlc ((1 : F), x)
    have e2 := (IsLocallyConstant.iff_eventually_eq _).1 hlc2 ((1 : F), x)
    filter_upwards [e1, e2] with z h1 h2
    simp only [mul_one] at h1
    rw [h1, h2]
  have hSo : IsOpen (S : Set F) := by
    apply Subgroup.isOpen_of_mem_nhds S (g := 1)
    exact Filter.mem_of_superset key (fun w hw x => hw x (Set.mem_univ x))
  refine ⟨S, hSo, hCS, fun q => f ((Quotient.out q : F) : F ⧸ C), ?_⟩
  ext x
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective x
  rw [levelPullback_mk]
  obtain ⟨⟨s, hs⟩, hseq⟩ := QuotientGroup.mk_out_eq_mul S t
  show f (t : F ⧸ C) = f ((Quotient.out (QuotientGroup.mk t : F ⧸ S) : F) : F ⧸ C)
  rw [hseq]
  exact (hs t).symm

theorem coboundary_of_forall_level_coboundary [CompactSpace F] (u : F → measureModP p (F ⧸ C)) (U0 : Subgroup F)
    (hU0 : IsOpen (U0 : Set F)) (hC0 : C ≤ U0)
    (h : ∀ (V : Subgroup F) (hV : IsOpen (V : Set F)) (hCV : C ≤ V), V ≤ U0 →
      ∃ m : measureModP p (F ⧸ C), ∀ (g : F) (φ : F ⧸ V → ZMod p),
        u g (cosetFunctionPullback p hV hCV φ) = measureCoboundary p m g (cosetFunctionPullback p hV hCV φ)) :
    ∃ m : measureModP p (F ⧸ C), ∀ g, u g = measureCoboundary p m g := by
  classical
  let ι := {V : Subgroup F // IsOpen (V : Set F) ∧ C ≤ V ∧ V ≤ U0}
  let t : ι → Set (locallyConstantModP p (F ⧸ C) → ZMod p) := fun i =>
    {m | (∀ f f', m (f + f') = m f + m f') ∧ (∀ (s : ZMod p) f, m (s • f) = s * m f) ∧
      ∀ (g : F) (φ : F ⧸ i.1 → ZMod p), u g (cosetFunctionPullback p i.2.1 i.2.2.1 φ) =
        m (cosetFunctionPullback p i.2.1 i.2.2.1 φ) -
          m (LocallyConstant.comap (smulContinuousMap (X := F ⧸ C) g) (cosetFunctionPullback p i.2.1 i.2.2.1 φ))}
  have : Nonempty ι := ⟨⟨U0, hU0, hC0, le_rfl⟩⟩
  have hinf : ∀ i j : ι, IsOpen ((i.1 ⊓ j.1 : Subgroup F) : Set F) := fun i j => by
    rw [Subgroup.coe_inf]; exact i.2.1.inter j.2.1
  have hdir : Directed (· ⊇ ·) t := by
    intro i j
    refine ⟨⟨i.1 ⊓ j.1, hinf i j, le_inf i.2.2.1 j.2.2.1, inf_le_left.trans i.2.2.2⟩, ?_, ?_⟩
    · rintro m ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun g φ => ?_⟩
      rw [levelPullback_of_le p i.2.1 i.2.2.1 (hinf i j) (le_inf i.2.2.1 j.2.2.1) inf_le_left φ]
      exact h3 g _
    · rintro m ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun g φ => ?_⟩
      rw [levelPullback_of_le p j.2.1 j.2.2.1 (hinf i j) (le_inf i.2.2.1 j.2.2.1) inf_le_right φ]
      exact h3 g _
  have hne : ∀ i, (t i).Nonempty := by
    intro i
    obtain ⟨m, hm⟩ := h i.1 i.2.1 i.2.2.1 i.2.2.2
    refine ⟨m, fun f f' => map_add m f f', fun s f => by rw [map_smul, smul_eq_mul], fun g φ => ?_⟩
    rw [hm g φ]
    rfl
  have hcl : ∀ i, IsClosed (t i) := by
    intro i
    simp only [t, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun f => isClosed_iInter fun f' =>
        isClosed_eq (continuous_apply (f + f')) ((continuous_apply f).add (continuous_apply f'))
    · exact isClosed_iInter fun s => isClosed_iInter fun f =>
        isClosed_eq (continuous_apply (s • f)) (continuous_const.mul (continuous_apply f))
    · exact isClosed_iInter fun g => isClosed_iInter fun φ =>
        isClosed_eq continuous_const ((continuous_apply (cosetFunctionPullback p i.2.1 i.2.2.1 φ)).sub
          (continuous_apply (LocallyConstant.comap (smulContinuousMap (X := F ⧸ C) g) (cosetFunctionPullback p i.2.1 i.2.2.1 φ))))
  obtain ⟨m, hm⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hdir hne
    (fun i => (hcl i).isCompact) hcl
  rw [Set.mem_iInter] at hm
  let i0 : ι := ⟨U0, hU0, hC0, le_rfl⟩
  let M : measureModP p (F ⧸ C) :=
    { toFun := m
      map_add' := (hm i0).1
      map_smul' := fun s f => by rw [(hm i0).2.1 s f]; rfl }
  refine ⟨M, fun g => ?_⟩
  apply LinearMap.ext
  intro f
  obtain ⟨V, hV, hCV, φ, rfl⟩ := exists_eq_levelPullback p f
  have hVo : IsOpen ((V ⊓ U0 : Subgroup F) : Set F) := by rw [Subgroup.coe_inf]; exact hV.inter hU0
  let i : ι := ⟨V ⊓ U0, hVo, le_inf hCV hC0, inf_le_right⟩
  rw [levelPullback_of_le p hV hCV hVo (le_inf hCV hC0) inf_le_left φ]
  rw [(hm i).2.2 g _]
  rfl
end base
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
