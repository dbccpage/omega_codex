import Gln.AnabelianGeometry.PadicSection.Excision.GaussPoints
import Gln.AnabelianGeometry.PadicSection.Excision.Patching

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open SectionsAndComplements.FunctionField₂ Curve Filter Topology
open scoped Pointwise IntermediateField ENNReal NNReal

theorem HasPatching.exists_glue {G Y M : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    (hY : HasPatching Y M) {y₀ : Y} {c : G → M} {τ : Y → M} {U : Set Y}
    (hU : ∀ᶠ y in 𝓝 y₀, y ∉ MulAction.orbit G y₀ → y ∈ U) (hτ : ContinuousOn τ U)
    (hc : ∀ σ : G, ∀ y ∈ U, σ • y ∈ U ∧ τ (σ • y) = c σ + τ y) :
    ∃ (c' : G → M) (ε : Y → M), (∀ σ, σ • y₀ = y₀ → c' σ = c σ) ∧
      ContinuousOn ε (MulAction.orbit G y₀)ᶜ ∧
      ∀ σ, ∀ y ∉ MulAction.orbit G y₀, ε (σ • y) = c' σ + ε y := by
  classical
  obtain ⟨N, hN, hNc, hNU⟩ := exists_mem_nhds_isClosed_subset hU
  let A : Set Y := (Set.univ : Set G) • N
  let B := (interior A)ᶜ
  have hA : IsClosed A := (isCompact_univ.smul_set hNc.isCompact).isClosed
  have hNA : N ⊆ A := fun y hy => ⟨1, trivial, y, hy, one_smul _ _⟩
  have smulA (σ : G) : Set.MapsTo (σ • ·) A A := by
    rintro _ ⟨ρ, -, y, hy, rfl⟩
    exact ⟨σ * ρ, trivial, y, hy, mul_smul _ _ _⟩
  have smulI (σ : G) := (isOpenMap_smul σ).mapsTo_interior (smulA σ)
  have smulB (σ : G) : Set.MapsTo (σ • ·) B B := fun y hy h => hy (by simpa using smulI σ⁻¹ h)
  have hAU (y) (hy : y ∈ A) (h : y ∉ MulAction.orbit G y₀) : y ∈ U := by
    obtain ⟨σ, -, y, hy, rfl⟩ := hy
    exact (hc σ y (hNU hy fun h' => h (MulAction.mem_orbit_of_mem_orbit σ h'))).1
  have hABU : A ∩ B ⊆ U := fun y hy => hAU y hy.1 fun ⟨σ, h⟩ =>
    hy.2 (h ▸ smulI σ (mem_interior_iff_mem_nhds.2 (mem_of_superset hN hNA)))
  obtain ⟨g, h, hg, hh, hsum⟩ := hY A B τ hA isOpen_interior.isClosed_compl
    (Set.eq_univ_of_forall fun y => (em (y ∈ interior A)).imp_left (interior_subset ·)) (hτ.mono hABU)
  have glue {S : Set Y} {a b : Y → M} (ha : ContinuousOn a (S ∩ A)) (hb : ContinuousOn b B)
      (hab : ∀ y ∈ A ∩ B, a y = b y) : ContinuousOn (A.piecewise a b) S :=
    .piecewise (fun y hy => hab y (hA.frontier_eq.subset hy.2)) (by rwa [hA.closure_eq])
      (hb.mono (by rw [closure_compl]; exact Set.inter_subset_right))
  let d (σ : G) : Y → M := A.piecewise (fun y => c σ - (g (σ • y) - g y)) fun y => h (σ • y) - h y
  have hd (σ : G) (y : Y) : d σ y₀ = d σ y := by
    refine isPreconnected_univ.constant (glue ?_ ?_ fun y hy => ?_) trivial trivial
    · exact (continuousOn_const.sub
        ((hg.comp (continuous_const_smul σ).continuousOn (smulA σ)).sub hg)).mono Set.inter_subset_right
    · exact (hh.comp (continuous_const_smul σ).continuousOn (smulB σ)).sub hh
    · rw [eq_sub_of_add_eq (hc σ y (hABU hy)).2.symm, hsum y hy, hsum _ ⟨smulA σ hy.1, smulB σ hy.2⟩]
      abel
  refine ⟨fun σ => d σ y₀, A.piecewise (fun y => τ y - g y) h,
    fun σ hσ => by simp [d, hNA (mem_of_mem_nhds hN), hσ],
    glue ((hτ.mono fun y hy => hAU y hy.2 hy.1).sub (hg.mono Set.inter_subset_right)) hh
      fun y hy => by simp [hsum y hy], fun σ y hy => ?_⟩
  simp only [hd σ y]
  by_cases hyA : y ∈ A
  · simp only [d, A.piecewise_eq_of_mem _ _ hyA, A.piecewise_eq_of_mem _ _ (smulA σ hyA),
      (hc σ y (hAU y hyA hy)).2]
    abel
  · have : σ • y ∉ A := fun h => hyA (by simpa using smulA σ⁻¹ h)
    simp [d, hyA, this]

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {W Z : X.Cover} [FiniteDimensional X.F Z]
  {v : ValuationSubring X.Ω} {x₀ : BerkovichPoint X} {n : ℕ} {s : X.Ω}

theorem IsUnramifiedAt.exists_finset (hs : IsUnramifiedAt W x₀.ring n s) :
    ∃ H : Finset W, ∀ᶠ x in 𝓝 x₀, ∃ h ∈ H, x (s / h) = 1 := by
  classical
  by_contra! H
  obtain ⟨u, hu⟩ := exists_ultrafilter_iff.2 <| iInf_neBot_of_directed'
    (f := fun H : Finset W => 𝓝 x₀ ⊓ 𝓟 {x | ∀ h ∈ H, x (s / h) ≠ 1})
    (Antitone.directed_ge fun _ _ hle =>
      inf_le_inf_left _ (principal_mono.2 fun _ hx h hh => hx h (Finset.mem_of_subset hle hh)))
    fun T => frequently_iff_neBot.1 (H T)
  simp only [le_iInf_iff, le_inf_iff, le_principal_iff] at hu
  let w : ValuationSubring X.Ω :=
    { carrier := {f | ∀ᶠ x : BerkovichPoint X in u, f ∈ x.ring}
      zero_mem' := .of_forall fun _ => zero_mem _
      one_mem' := .of_forall fun _ => one_mem _
      neg_mem' h := Eventually.mono h fun _ h => neg_mem h
      add_mem' h h' := (Eventually.and h h').mono fun _ h => add_mem h.1 h.2
      mul_mem' h h' := (Eventually.and h h').mono fun _ h => mul_mem h.1 h.2
      mem_or_inv_mem' f := Ultrafilter.eventually_or.1 (.of_forall fun x => x.ring.mem_or_inv_mem f) }
  obtain ⟨h, hW, e⟩ := hs.valuation w fun f hf =>
    le_of_tendsto (((BerkovichPoint.continuous_apply f).tendsto x₀).mono_left (hu ∅).1) hf
  have e : w.valuation (s / h) = 1 := by rw [map_div₀, ← e, div_self (by simpa using hs.ne_zero)]
  have h₁ : ∀ᶠ x : BerkovichPoint X in u, x (s / h) ≤ 1 := w.mem_of_valuation_le_one _ e.le
  have h₂ : ∀ᶠ x : BerkovichPoint X in u, x (s / h)⁻¹ ≤ 1 :=
    w.mem_of_valuation_le_one _ (by rw [map_inv₀, e, inv_one])
  obtain ⟨x, h₁, h₂, h₃⟩ := (h₁.and (h₂.and (hu {⟨h, hW⟩}).2)).exists
  rw [x.map_inv fun h0 => by simp [h0] at e, ENNReal.inv_le_one] at h₂
  exact h₃ _ (Finset.mem_singleton_self _) (h₁.antisymm h₂)

theorem IsUnramifiedAt.exists_section (hn : ¬ p ∣ n) (hs : IsUnramifiedAt (Z ⊔ X.geometric) x₀.ring n s) :
    ∃ (U : Set (BerkovichPoint X)) (r : BerkovichPoint X → X.Ω),
      (∀ᶠ x in 𝓝 x₀, x ∉ pointsOver (Z ⊔ X.geometric) x₀.ring → x ∈ U) ∧
      ∀ x ∈ U, r x ^ n = s ^ n ∧ (∀ᶠ y in 𝓝 x, r y = r x) ∧
        ∀ σ ∈ (Z ⊔ X.geometric).fixingSubgroup, σ • x ∈ U ∧ r (σ • x) = σ (r x) := by
  obtain ⟨H, hH⟩ := hs.exists_finset
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => hn (h ▸ dvd_zero p)
  have hR : {r : X.Ω | r ^ n = s ^ n}.Finite :=
    (Polynomial.nthRootsFinset n (s ^ n)).finite_toSet.subset fun _ => (Polynomial.mem_nthRootsFinset hn0 _).2
  let P (x : BerkovichPoint X) (i : ↥(Z ⊔ X.geometric) × X.Ω) (r : X.Ω) : Prop :=
    i.1 ∈ H ∧ IsAlgebraic X.k i.2 ∧ x₀ i.2 = 1 ∧ r ^ n = s ^ n ∧ x (r / i.1 - i.2) < 1
  let index (x : BerkovichPoint X) := Classical.epsilon fun i => ∃ r, P x i r
  let root (x : BerkovichPoint X) := Classical.epsilon (P x (index x))
  have spec {x} (h : ∃ i r, P x i r) : P x (index x) (root x) :=
    Classical.epsilon_spec (Classical.epsilon_spec h)
  have unique {x i r r'} (h : P x i r) (h' : P x i r') : r = r' := by
    obtain ⟨-, hc, h1, hr, h⟩ := h
    obtain ⟨-, -, -, hr', h'⟩ := h'
    rw [x₀.apply_eq_of_isAlgebraic x hc] at h1
    have unit : x (r' / i.1) = 1 := by simpa [h1] using x.map_add_eq_of_lt (h'.trans_eq h1.symm)
    refine (div_left_inj' (c := (i.1 : X.Ω)) fun h0 => by simp [h0] at unit).1
      (eq_of_pow_eq_of_valuation_lt x.isPadic_ring hn (by rw [div_pow, div_pow, hr, hr']) ?_)
    rw [x.valuation_eq_one_iff.2 unit, x.valuation_lt_one_iff]
    simpa using (x.map_sub_le _ _).trans_lt (max_lt h h')
  have smulP {σ : X.Galois} (hσ : σ ∈ (Z ⊔ X.geometric).fixingSubgroup) (x) :
      P (σ • x) = fun i r => P x i (σ⁻¹ r) := by
    have fix (a) (ha : a ∈ Z ⊔ X.geometric) : σ⁻¹ a = a := inv_mem hσ ⟨a, ha⟩
    ext i r
    refine and_congr_right fun _ => and_congr_right fun hc => and_congr_right fun _ => ?_
    rw [BerkovichPoint.smul_apply, map_sub, map_div₀, fix _ i.1.2,
      fix i.2 (le_sup_right (a := Z) (mem_geometric_of_isAlgebraic hc)), ← map_pow,
      σ⁻¹.injective.eq_iff' (fix _ hs.pow_mem)]
  refine ⟨{x | (∃ i r, P x i r) ∧ ∀ᶠ y in 𝓝 x, P y = P x}, root, ?_, fun x hx =>
    ⟨(spec hx.1).2.2.2.1, hx.2.mono fun y hy => by simp only [root, index, hy], fun σ hσ => ?_⟩⟩
  · filter_upwards [hH, H.eventually_all.2 fun h _ => hR.eventually_all.2 fun r _ =>
      eventually_mem_pointsOver Z x₀ (r / h)] with x ⟨h, hh, h1⟩ hG hx
    constructor
    · obtain ⟨c, hc, hlt⟩ := exists_residue_of_not_mapsToGauss (mt (hG h hh s rfl) hx) h1.le
      refine ⟨(h, c), s, hh, hc, ?_, rfl, hlt⟩
      rw [x.map_sub_comm, ← h1] at hlt
      simpa [h1, x₀.apply_eq_of_isAlgebraic x hc] using x.map_add_eq_of_lt hlt
    · filter_upwards [H.eventually_all.2 fun h hh => hR.eventually_all.2 fun r hr =>
        eventually_residue_iff (mt (hG h hh r hr) hx)] with y hy
      ext i r
      exact and_congr_right fun hi => and_congr_right fun hc => and_congr_right fun h1 =>
        and_congr_right fun hr => hy _ hi r hr _ hc ((x.apply_eq_of_isAlgebraic x₀ hc).trans h1).le
  · have hi : index (σ • x) = index x := by
      simp only [index, smulP hσ, ← σ⁻¹.surjective.exists]
    have h : P (σ • x) (index (σ • x)) (σ (root x)) := by
      rw [hi, smulP hσ]
      simpa using spec hx.1
    refine ⟨⟨⟨_, _, h⟩, ?_⟩, unique (spec ⟨_, _, h⟩) h⟩
    filter_upwards [smul_mem_nhds_smul σ hx.2]
    rintro _ ⟨y, hy : P y = P x, rfl⟩
    rw [smulP hσ, smulP hσ, hy]

theorem IsUnramifiedAt.of_character_eq (hv : X.IsTypeTwo v) (hW : X.geometric ≤ W) (hn : ¬ p ∣ n)
    (hs : IsUnramifiedAt W v n s) {s' : X.Ω} (h0 : s' ≠ 0) (hpow : s' ^ n ∈ W)
    (h : ∀ σ ∈ decomposition W v, σ s' / s' = σ s / s) : IsUnramifiedAt W v n s' := by
  obtain ⟨g, hg, hlt⟩ := (forall_apply_eq_iff hv hW hn (div_ne_zero h0 hs.ne_zero)
    (div_pow s' s n ▸ div_mem hpow hs.pow_mem)).1 fun σ hσ => by
      rw [map_div₀, div_eq_div_iff (by simpa using hs.ne_zero) hs.ne_zero,
        (div_eq_div_iff h0 hs.ne_zero).1 (h σ hσ), mul_comm]
  refine ⟨h0, hpow, fun w hw => ?_⟩
  obtain ⟨f, hf, e⟩ := hs.valuation w hw
  have : w.valuation (s' / s - g) < w.valuation (s' / s) := (w.monotone_mapOfLE v hw).reflect_lt hlt
  rw [Valuation.map_sub_swap] at this
  refine ⟨g * f, mul_mem hg hf, ?_⟩
  rw [map_mul, w.valuation.map_eq_of_sub_lt this, ← e, ← map_mul, div_mul_cancel₀ _ hs.ne_zero]

theorem exists_lift (hv : X.IsTypeTwo v) (hn : ¬ p ∣ n) (hs : IsUnramifiedAt (Z ⊔ X.geometric) v n s) :
    ∃ s', IsUnramifiedAt (Z ⊔ X.geometric) v n s' ∧ HasRootOff (Z ⊔ X.geometric) v n (s' ^ n) ∧
      ∀ σ ∈ decomposition (Z ⊔ X.geometric) v, σ s' / s' = σ s / s := by
  obtain ⟨x₀, rfl⟩ := BerkovichPoint.exists_ring_eq hv
  obtain ⟨U, r, hU, hr⟩ := hs.exists_section hn
  have hW : X.geometric ≤ Z ⊔ X.geometric := le_sup_right
  generalize Z ⊔ X.geometric = W at *
  have : NeZero n := ⟨fun h => hn (h ▸ dvd_zero p)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot X.Ω n
  let e := AddChar.zmodChar n hζ.pow_eq_one
  have e_pow (i) : e i ^ n = 1 := by simp [← AddChar.map_nsmul_eq_pow]
  have e_inj : Function.Injective e := fun i j h =>
    ZMod.val_injective n (hζ.pow_inj i.val_lt j.val_lt h)
  have e_fix (σ : W.fixingSubgroup) (i) : σ.1 (e i) = e i :=
    σ.2 ⟨_, hW (mem_geometric_of_isAlgebraic (isAlgebraic_of_pow_eq_one (NeZero.ne n) (e_pow i)))⟩
  have e_surj (a : X.Ω) (ha : a ^ n = s ^ n) : ∃ i, e i = a / s := by
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := a / s) (by simp [div_pow, ha, hs.ne_zero])
    exact ⟨i, by rw [AddChar.zmodChar_apply', hi]⟩
  choose! ι hι using e_surj
  have hσs (σ : W.fixingSubgroup) := hι (σ.1 s) ((map_pow ..).symm.trans (σ.2 ⟨_, hs.pow_mem⟩))
  have hG := InfiniteGalois.fixingSubgroup_isClosed W
  have : CompactSpace W.fixingSubgroup := isCompact_iff_compactSpace.1 hG.isCompact
  have hV : MulAction.orbit W.fixingSubgroup x₀ = pointsOver W x₀.ring := Set.ext fun x =>
    ⟨fun ⟨σ, h⟩ => mem_pointsOver_iff.2 ⟨σ, σ.2, h⟩,
      fun h => let ⟨σ, hσ, h⟩ := mem_pointsOver_iff.1 h; ⟨⟨σ, hσ⟩, h⟩⟩
  obtain ⟨c, ε, hc, hε, hcε⟩ := (hasPatching_zmod X hn).exists_glue (y₀ := x₀) (U := U)
    (c := fun σ : W.fixingSubgroup => ι (σ.1 s)) (τ := fun x => ι (r x)) (hV ▸ hU)
    (fun x hx => (EventuallyEq.continuousAt
      ((hr x hx).2.1.mono fun _ h => congrArg ι h)).continuousWithinAt) fun σ x hx => by
      obtain ⟨hσx, h⟩ := (hr x hx).2.2 σ σ.2
      refine ⟨hσx, e_inj ((hι _ (hr _ hσx).1).trans ?_)⟩
      rw [AddChar.map_add_eq_mul, hσs, ← e_fix σ, hι _ (hr x hx).1, h, map_div₀,
        div_mul_div_cancel₀' (by simpa using hs.ne_zero)]
  rw [hV] at hε hcε
  obtain ⟨w, hw⟩ := X.exists_isPlace
  obtain ⟨x₁, h₁, -⟩ := exists_fixed_notMem_pointsOver hv W hw
  have off (σ : W.fixingSubgroup) : σ • x₁ ∉ pointsOver W x₀.ring := mt (smul_mem_pointsOver σ.2).1 h₁
  have c_eq (σ) : c σ = ε (σ • x₁) - ε x₁ := eq_sub_of_add_eq (hcε σ x₁ h₁).symm
  let χ : W.fixingSubgroup →* X.Ω :=
    { toFun σ := e (c σ)
      map_one' := by simp [c_eq]
      map_mul' σ ρ := by
        rw [c_eq, mul_smul, hcε _ _ (off ρ), add_sub_assoc, ← c_eq, AddChar.map_add_eq_mul] }
  have hcont : Continuous c :=
    ((hε.comp_continuous (by fun_prop) off).sub continuous_const).congr fun σ => (c_eq σ).symm
  obtain ⟨s', h0, hs' : ∀ σ : W.fixingSubgroup, σ.1 s' = e (c σ) * s'⟩ :=
    exists_eigenvector hG (le_iff_fixingSubgroup_le.1 hW) χ
      (((IsLocallyConstant.iff_continuous c).2 hcont).comp e)
  have hD (σ) (hσ : σ ∈ decomposition W x₀.ring) : σ s' / s' = σ s / s := by
    rw [hs' ⟨σ, hσ.1⟩, mul_div_cancel_right₀ _ h0,
      hc ⟨σ, hσ.1⟩ (BerkovichPoint.ring_injective ((x₀.ring_smul σ).trans hσ.2)), hσs]
  refine ⟨s', hs.of_character_eq hv hW hn h0 (mem_iff_forall_fixed.2 fun σ hσ => ?_) hD,
    ⟨fun x => e (ε x) * s', fun x hx => ⟨by simp [mul_pow, e_pow], ?_, fun σ hσ => ?_⟩⟩, hD⟩
  · rw [map_pow, hs' ⟨σ, hσ⟩, mul_pow, e_pow, one_mul]
  · filter_upwards [hε.continuousAt ((isClosed_pointsOver _ _).isOpen_compl.mem_nhds hx)
      ((isOpen_discrete {ε x}).mem_nhds rfl)] with y (hy : ε y = ε x)
    rw [hy]
  · beta_reduce
    rw [show ε (σ • x) = _ from hcε ⟨σ, hσ⟩ x hx, map_mul, e_fix ⟨σ, hσ⟩, hs' ⟨σ, hσ⟩,
      AddChar.map_add_eq_mul]
    ring

end MainClauses.AnabelianReciprocity.PadicSection.Excision
