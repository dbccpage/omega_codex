import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.FunctionalEquation
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinBlocks.InducedSubquotients
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.GeneralLinear
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.HeightFunctions
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SeparationLemma
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Ja
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB MirabolicRankinSelberg Jac
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {χ : AddChar (Fv F v) Circle}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {Λ : V →ₗ[ℂ] ℂ}
  {τ : Representation ℂ (GG n v) V} {σ : Representation ℂ (GG n v) W} {J : Subgroup (GG n v)}
theorem exists_N : ∃ N : ℕ → Subgroup (GG n v), (∀ k, N k ≤ WhittakerFunctionals.UpperUnipotentGroup n v ∧ IsCompact (N k : Set (GG n v))) ∧
    ∀ S : Set (GG n v), S.Finite → S ⊆ WhittakerFunctionals.UpperUnipotentGroup n v → ∃ k, S ⊆ N k := by
  obtain ⟨μ, hw⟩ := exists_strictAnti (Fin n)
  let D := glD v (Fin n)
  have e : D.U μ = WhittakerFunctionals.UpperUnipotentGroup n v := Subgroup.ext fun u => mem_unipotentRadicalGL.trans (isUnitriangular_iff_radical hw).symm
  refine ⟨fun k => D.U μ ⊓ (D.J 1).comap (MulAut.conj (D.t (k • μ))).toMonoidHom,
    fun k => ⟨inf_le_left.trans e.le, (D.isCompact_conj_congruenceSubgroup _ 1).inter_left (D.U_closed μ)⟩, fun S f hS => ?_⟩
  rw [← e] at hS
  obtain ⟨k, hk⟩ := D.shrink f.isCompact hS one_pos
  exact ⟨k, fun u hu => ⟨hS hu, hk _ trivial (D.gap_nsmul μ k) u hu⟩⟩
abbrev ka (χ : AddChar (Fv F v) Circle) (g : GG n v) : ℂ := χ⁻¹ (supA g.val)
theorem kill {N : ℕ → Subgroup (GG n v)} (hN : ∀ S : Set (GG n v), S.Finite → S ⊆ WhittakerFunctionals.UpperUnipotentGroup n v → ∃ k, S ⊆ N k)
    (A : ∀ k, GelfandKazhdan.AD τ (N k) (ka χ)) {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (Φ : E →ₗ[ℂ] V)
    (h : ∀ l, IsWhittakerFunctionalGL τ χ l → ∀ x, l (Φ x) = 0) : ∃ k, ∀ x, GelfandKazhdan.av (A k) (Φ x) = 0 := by
  classical
  let S : Set V := {w | ∃ u ∈ WhittakerFunctionals.UpperUnipotentGroup n v, ∃ η, w = ka χ u • τ u η - η}
  have : LinearMap.range Φ ≤ Submodule.span ℂ S := by
    rintro _ ⟨x, rfl⟩
    by_contra c
    obtain ⟨l, a, b⟩ := Submodule.exists_dual_map_eq_bot_of_notMem c inferInstance
    refine a (h l (fun u hu y => ?_) x)
    have : l (ka χ u • τ u y - y) = 0 := b.le ⟨_, Submodule.subset_span ⟨u, hu, y, rfl⟩, rfl⟩
    rw [map_sub, map_smul, sub_eq_zero, smul_eq_mul] at this
    rw [← this, ← mul_assoc, mul_comm (χ _ : ℂ), inv_mul_val, one_mul]
  obtain ⟨s, hs1, hs2⟩ : ∃ s : Finset V, ↑s ⊆ S ∧ LinearMap.range Φ ≤ Submodule.span ℂ s := by
    obtain ⟨t, ht⟩ := (Module.Finite.iff_fg.1 inferInstance : (LinearMap.range Φ).FG)
    choose! f a b using fun x (hx : x ∈ t) => Submodule.mem_span_finite_of_mem_span (this (ht.le (Submodule.subset_span hx)))
    exact ⟨t.biUnion f, fun y hy => let ⟨x, p, q⟩ := Finset.mem_biUnion.1 hy; a x p q, ht.ge.trans (Submodule.span_le.2
      fun x hx => Submodule.span_mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem f hx)) (b x hx))⟩
  choose! u hu η hη using hs1
  obtain ⟨k, c⟩ := hN (u '' s) (s.finite_toSet.image _) (by rintro _ ⟨w, hw, rfl⟩; exact hu hw)
  exact ⟨k, fun x => (Submodule.span_le (p := LinearMap.ker (GelfandKazhdan.av (A k)))).2 (fun w hw => by
    rw [SetLike.mem_coe, LinearMap.mem_ker, hη hw, map_sub, GelfandKazhdan.average_smul_action _ (c ⟨w, hw, rfl⟩), sub_self]) (hs2 ⟨x, rfl⟩)⟩
def ev (τ : Representation ℂ (GG n v) V) (z : GG n v ⧸ J →₀ ℂ) : Module.End ℂ V := ∑ q ∈ z.support, z q • τ q.out
theorem ev_eq (z : GG n v ⧸ J →₀ ℂ) (x) : ev τ z x = φJ J τ x z := by
  simp [ev, φJ, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
theorem ev_L (z : GG n v ⧸ J →₀ ℂ) (x) (l : V →ₗ[ℂ] ℂ) : l (ev τ z x) = ∑ q ∈ z.support, z q * l (τ q.out x) := by
  simp [ev, LinearMap.sum_apply]
theorem ev_map {T : V →ₗ[ℂ] W} (z : GG n v ⧸ J →₀ ℂ) {x y} (h : ∀ g, T (τ g x) = σ g y) : T (ev τ z x) = ev σ z y := by
  simp [ev, LinearMap.sum_apply, h]
theorem eval_gelfandKazhdan_average {N κ} (A : GelfandKazhdan.AD (CosetPermutationRep₂ J) N κ) (A' : GelfandKazhdan.AD τ N κ) (z) {x} (hx : x ∈ fx τ J) :
    ev τ (GelfandKazhdan.av A z) x = GelfandKazhdan.av A' (ev τ z x) := GelfandKazhdan.dual_ext fun ℓ => by
  rw [ev_eq, ev_eq, show ℓ (φJ J τ x _) = _ from GelfandKazhdan.linear_av_eq_integral A z (ℓ ∘ₗ φJ J τ x), GelfandKazhdan.linear_av_eq_integral]
  simp only [LinearMap.comp_apply, φJ_eq J hx _ _ trivial]
theorem baire (hc : Continuous χ) (𝔤 : Fam n v) (ho : IsOpen (J : Set (GG n v))) (hK : J ≤ IntegralGLSubgroup v _) (z0 : GG n v ⧸ J →₀ ℂ)
    (h : ∀ z l, IsWhittakerFunctionalGL (𝔤.isRightInvariantSpace_inducedFamilySpace z).rep χ l → ∀ x ∈ fx (𝔤.isRightInvariantSpace_inducedFamilySpace z).rep J, l (ev (𝔤.isRightInvariantSpace_inducedFamilySpace z).rep z0 x) = 0) :
    ∃ (N : Subgroup (GG n v)) (A : GelfandKazhdan.AD (CosetPermutationRep₂ J) N (ka χ)), N ≤ WhittakerFunctionals.UpperUnipotentGroup n v ∧
      ∀ z, ∀ x ∈ fx (𝔤.isRightInvariantSpace_inducedFamilySpace z).rep J, ev (𝔤.isRightInvariantSpace_inducedFamilySpace z).rep (GelfandKazhdan.av A z0) x = 0 := by
  obtain ⟨N, h1, h2⟩ := exists_N (n := n) (v := v)
  have A : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ (GG n v) V}, Smooth τ → ∀ k,
    GelfandKazhdan.AD τ (N k) (ka χ) := fun s k => ⟨s, (h1 k).2, (GelfandKazhdan.chr_GL (cont_inv hc)).mono (h1 k).1⟩
  let c := fun k => GelfandKazhdan.av (A (smooth_VJ J ho) k) z0
  let f := fun k (x : 𝔤.InducedFamilySpace 0) g (ℓ : 𝔤.Y →ₗ[ℂ] ℂ) (z : 𝔤.Z) => ℓ ((ev (𝔤.isRightInvariantSpace_inducedFamilySpace z).rep (c k) (Tm 𝔤 0 z x)).1 g)
  have d : ∀ k x g ℓ, Differentiable ℂ (f k x g ℓ) := fun k x g ℓ => by
    have : f k x g ℓ = fun z => ∑ q ∈ (c k).support, c k q *
        (((qv v : ℝ) : ℂ) ^ (∑ i, (LA.ee 𝔤.β (g * q.out) i : ℂ) * z i) * ℓ (x.1 (g * q.out))) := funext fun z => by
      refine (ev_L (c k) _ (ℓ ∘ₗ LinearMap.proj g ∘ₗ (𝔤.InducedFamilySpace z).subtype)).trans ?_
      simp [Tm, rt, G4.mono_eq]
    rw [this]
    exact .fun_sum fun q _ => (((Differentiable.fun_sum fun i _ => by fun_prop).const_cpow (.inl LA.ofReal_residueCard_ne_zero)).mul_const _).const_mul _
  have fxT : ∀ z z', ∀ x ∈ fx (𝔤.isRightInvariantSpace_inducedFamilySpace z).rep J, Tm 𝔤 z z' x ∈ fx (𝔤.isRightInvariantSpace_inducedFamilySpace z').rep J := fun z z' x hx j hj =>
    Subtype.ext (funext fun g => by
      have := congrFun (congrArg Subtype.val (hx j hj)) g
      simp only [IsRightInvariantSpace.rep_val, rt] at this
      simp [Tm, rt, LA.ee_mul_of_mem_integralGL g (hK hj), this])
  let Z := fun k => ⋂ x ∈ fx (𝔤.isRightInvariantSpace_inducedFamilySpace 0).rep J, ⋂ g, ⋂ ℓ, f k x g ℓ ⁻¹' {0}
  obtain ⟨k, w, hw⟩ := nonempty_interior_of_iUnion_of_closed (f := Z) (fun k => isClosed_biInter fun x _ =>
    isClosed_iInter fun g => isClosed_iInter fun ℓ => isClosed_singleton.preimage (d k x g ℓ).continuous)
    (Set.eq_univ_of_forall fun z => by
      have := fd_adm (Pi_admis 𝔤 z) ho
      obtain ⟨k, hk⟩ := kill h2 (A (Pi_admis 𝔤 z).1) (E := fx (𝔤.isRightInvariantSpace_inducedFamilySpace z).rep J)
        ((ev (𝔤.isRightInvariantSpace_inducedFamilySpace z).rep z0).domRestrict _)
        fun l hl x => h z l hl x x.2
      refine Set.mem_iUnion.2 ⟨k, ?_⟩
      simp only [Z, Set.mem_iInter]
      intro x hx g ℓ
      show ℓ _ = 0
      rw [(eval_gelfandKazhdan_average _ (A (Pi_admis 𝔤 z).1 k) _ (fxT _ _ x hx)).trans (hk ⟨_, fxT _ _ x hx⟩)]; simp)
  refine ⟨N k, A (smooth_VJ J ho) k, (h1 k).1, fun z x hx => Subtype.ext (funext fun g => GelfandKazhdan.dual_ext fun ℓ => ?_)⟩
  have dl : Differentiable ℂ fun s : ℂ => w + s • (z - w) := by fun_prop
  have := (((d k (Tm 𝔤 z 0 x) g ℓ).comp dl).differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ 0) (mem_of_superset ((dl.continuous.tendsto' 0 w (by simp))
      (mem_interior_iff_mem_nhds.1 hw)) fun y hy => by
      simp only [Z, Set.mem_preimage, Set.mem_iInter] at hy; exact hy _ (fxT _ _ x hx) g ℓ) (Set.mem_univ 1)
  rw [Function.comp_apply, one_smul, add_sub_cancel] at this
  simpa [f, parameterTransfer_parameterTransfer] using this
def IsHeckeActionValue (τ : Representation ℂ (GG n v) V) (φ : GG n v → ℂ) (x u : V) : Prop :=
  ∀ ℓ : V →ₗ[ℂ] ℂ, ℓ u = ∫ g, φ g * ℓ (τ g x) ∂localHaarGL n v
instance : (localHaarGL n v).IsHaarMeasure := haarGL_haar
variable {φ : GG n v → ℂ} {x u : V}
theorem ex_ac (hs : Smooth τ) (h : IsLocallyConstantCompactSupport₃ φ) (x) : ∃ u, IsHeckeActionValue τ φ x u := by
  simpa [IsHeckeActionValue] using ex_int' (φ := fun g => φ g • τ g x) ((h.1.prodMk (GelfandKazhdan.orb_lc hs x)).comp fun p => p.1 • p.2)
    (h.2.mono fun u hu c => hu (by simp [c])) (localHaarGL n v)
theorem IsHeckeActionValue.map (a : IsHeckeActionValue τ φ x u) {T : V →ₗ[ℂ] W} {y} (h : ∀ g, T (τ g x) = σ g y) : IsHeckeActionValue σ φ y (T u) := fun ℓ => by
  simpa [h] using a (ℓ ∘ₗ T)
theorem IsHeckeActionValue.uniq {u'} (a : IsHeckeActionValue τ φ x u) (b : IsHeckeActionValue τ φ x u') : u = u' := GelfandKazhdan.dual_ext fun ℓ => (a ℓ).trans (b ℓ).symm
theorem IsHeckeActionValue.fn {𝒱 : Submodule ℂ (FnL n v)} {h : IsRightInvariantSpace 𝒱} {f u} (a : IsHeckeActionValue h.rep φ f u) : u.1 = rightConvolution₂ φ f.1 :=
  funext fun g => a (LinearMap.proj g ∘ₗ 𝒱.subtype)
theorem IsHeckeActionValue.lt (a : IsHeckeActionValue τ φ x u) (k) : IsHeckeActionValue τ (fun g => φ (k⁻¹ * g)) x (τ k u) := fun ℓ => by
  rw [show ℓ (τ k u) = _ from a (ℓ ∘ₗ τ k), ← integral_mul_left_eq_self _ k⁻¹]
  simp only [LinearMap.comp_apply, ← pi_mul, mul_inv_cancel_left]
def finsuppCosetConvolution (z : GG n v ⧸ J →₀ ℂ) (φ : GG n v → ℂ) (g : GG n v) : ℂ := ∑ q ∈ z.support, z q * φ (q.out⁻¹ * g)
theorem cc_lt (h : IsLocallyConstantCompactSupport₃ φ) (k : GG n v) : IsLocallyConstantCompactSupport₃ fun g => φ (k * g) :=
  ⟨h.1.comp_continuous (continuous_const_mul k), h.2.comp_homeomorph (Homeomorph.mulLeft k)⟩
theorem convolution_preserves_compactSupport (h : IsLocallyConstantCompactSupport₃ φ) (z : GG n v ⧸ J →₀ ℂ) : IsLocallyConstantCompactSupport₃ (finsuppCosetConvolution z φ) := by
  rw [show finsuppCosetConvolution z φ = ∑ q ∈ z.support, z q • fun g => φ (q.out⁻¹ * g) from funext fun g => by simp [finsuppCosetConvolution]]
  exact Finset.sum_induction _ IsLocallyConstantCompactSupport₃ (fun _ _ => IsLocallyConstantCompactSupport₃.add) IsLocallyConstantCompactSupport₃.zero fun q _ => (cc_lt h _).smul _
theorem IsHeckeActionValue.ev (hs : Smooth τ) (h : IsLocallyConstantCompactSupport₃ φ) (a : IsHeckeActionValue τ φ x u) (z : GG n v ⧸ J →₀ ℂ) : IsHeckeActionValue τ (finsuppCosetConvolution z φ) x (ev τ z u) := fun ℓ => by
  simp only [ev_L, finsuppCosetConvolution, Finset.sum_mul, a.lt _ ℓ, mul_assoc, ← integral_const_mul]
  refine (integral_finsetSum _ fun q _ => Integrable.const_mul ?_ _).symm
  exact ((cc_lt h _).1.continuous.mul ((GelfandKazhdan.orb_lc hs x).comp ℓ).continuous).integrable_of_hasCompactSupport
    (cc_lt h _).2.mul_right
theorem exists_fn (hs : Smooth τ) (hi : Irred τ) : ∃ (𝒱 : Submodule ℂ (FnL n v)) (h : IrrAdmFn 𝒱) (T : V →ₗ[ℂ] 𝒱),
    Function.Surjective T ∧ EqOn τ h.1.rep ⊤ T := by
  have := hi.1
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℂ hx
  let Φ : V →ₗ[ℂ] FnL n v := LinearMap.pi fun g => ℓ ∘ₗ τ g
  have Φr : ∀ g f, Φ (τ g f) = rt g (Φ f) := fun g f => funext fun x => by simp [Φ, rt]
  refine ⟨LinearMap.range Φ, irrAdmFn_of (by rintro g _ ⟨f, rfl⟩; exact ⟨_, Φr g f⟩)
    (fun e => hℓ (by simpa [Φ] using congrFun (e.le ⟨x, rfl⟩ : Φ x = 0) 1)) (by
      rintro _ ⟨f, rfl⟩
      exact smooth_of_eventually_rightTranslate_eq ((smooth_iff.1 hs f).mono fun j hj => (Φr j f).symm.trans (congrArg Φ hj))) fun W hW rW => ?_,
    Φ.rangeRestrict, Φ.surjective_rangeRestrict, fun g y _ => Subtype.ext (Φr g y)⟩
  rcases hi.2 (W.comap Φ) fun g f hf => by rw [Submodule.mem_comap, Φr]; exact rW g _ hf with e | e
  · exact .inl (by rw [← Submodule.map_comap_eq_self hW, e, Submodule.map_bot])
  · exact .inr (by rw [← Submodule.map_comap_eq_self hW, e, Submodule.map_top])
theorem sq_of {𝔤 : Fam n v} {z} {𝒱 : Submodule ℂ (FnL n v)} (h : IsRightInvariantSpace 𝒱) (q : 𝔤.SubQ z 𝒱) :
    SubQ (𝔤.isRightInvariantSpace_inducedFamilySpace z).rep h.rep := by
  obtain ⟨A, a, b, T, c, d⟩ := q
  obtain ⟨r, hr⟩ := 𝒱.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have h' : ∀ y (hy : y ∈ 𝒱), r y = ⟨y, hy⟩ := fun y hy => LinearMap.congr_fun hr ⟨y, hy⟩
  refine ⟨A.comap (𝔤.InducedFamilySpace z).subtype, r ∘ₗ T ∘ₗ (𝔤.InducedFamilySpace z).subtype, fun g y hy => b g _ hy, eq_top_iff.2 fun y _ => ?_,
    fun g y hy => ?_⟩
  · obtain ⟨x, p, e⟩ := c.ge y.2
    exact ⟨⟨x, a p⟩, p, by simp [e, h' _ y.2]⟩
  · have m : T y.1 ∈ 𝒱 := c.le ⟨_, hy, rfl⟩
    show r (T (rt g y.1)) = h.rep g (r (T y.1))
    rw [d g y.1 hy, h' _ m, h' _ (h g _ m)]; rfl
def IsFiniteSumOnLevels (L : FnL n v → ℂ) : Prop := ∀ (a : GG n v) (m : ℕ), ∃ z : GG n v ⧸ PrincipalCongruenceSubgroupGL v (Fin n) m →₀ ℂ, ∀ W : FnL n v,
  (∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, rt j W = W) → L (rt a W) = ∑ q ∈ z.support, z q * W q.out
theorem complete (hc : Continuous χ) {L : FnL n v → ℂ} (hL : IsFiniteSumOnLevels L)
    (h0 : ∀ 𝔤 : Fam n v, 𝔤.IsSupercuspidalFamily₂ → ∀ z l, IsWhittakerFunctionalGL (𝔤.isRightInvariantSpace_inducedFamilySpace z).rep χ l → ∀ x, L (Wf (𝔤.isRightInvariantSpace_inducedFamilySpace z).rep l x) = 0)
    (hs : Smooth τ) (hΛ : IsWhittakerFunctionalGL τ χ Λ) (x) : L (Wf τ Λ x) = 0 := by
  choose z0 hz using hL
  have key : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ (GG n v) V} (l : V →ₗ[ℂ] ℂ) a m,
      ∀ x ∈ fx τ (PrincipalCongruenceSubgroupGL v _ m), L (Wf τ l (τ a x)) = l (ev τ (z0 a m) x) := fun l a m x hx => by
    rw [← rt_Wf_eq_Wf_apply, hz a m _ fun j hj => by rw [rt_Wf_eq_Wf_apply, hx j hj], ev_L]; rfl
  have lv : ∀ x y, ∃ m, x ∈ fx τ (PrincipalCongruenceSubgroupGL v _ m) ∧ y ∈ fx τ (PrincipalCongruenceSubgroupGL v _ m) := fun x y =>
    let ⟨m, h⟩ := exists_principalCongruenceSubgroupGL ((smooth_iff.1 hs x).and (smooth_iff.1 hs y)); ⟨m, fun j e => (h j e).1, fun j e => (h j e).2⟩
  let X0 : Submodule ℂ V :=
    { carrier := {x | ∀ a, L (Wf τ Λ (τ a x)) = 0}
      zero_mem' := fun a => by rw [key Λ a 0 0 (zero_mem _)]; simp
      add_mem' := fun {x y} p q a => by
        obtain ⟨m, b, c⟩ := lv x y
        rw [key Λ a m _ (add_mem b c), map_add, map_add, ← key Λ a m x b, ← key Λ a m y c, p, q, add_zero]
      smul_mem' := fun r x p a => by
        obtain ⟨m, b, -⟩ := lv x x
        rw [key Λ a m _ (Submodule.smul_mem _ r b), map_smul, map_smul, ← key Λ a m x b, p, smul_zero] }
  have i0 : Jac.Inv τ X0 := fun g x hx a => by rw [← pi_mul]; exact hx _
  suffices X0 = ⊤ by simpa using (this.ge Submodule.mem_top : x ∈ X0) 1
  by_contra ne
  have := Submodule.Quotient.nontrivial_iff.2 ne
  obtain ⟨Y, _, _, ρ, hi, q⟩ := exists_irreducible_subquotient (quo τ X0 i0)
  obtain ⟨𝒱, h𝒱, T, T1, T2⟩ := exists_fn (q.smooth (smooth_quo hs i0)) hi
  obtain ⟨𝔤, sc, z, sq⟩ := inSupp1 v n 𝒱 h𝒱
  obtain ⟨N, π, c, J, -, -, -, -, h1, h2⟩ := inBern0 v n 𝔤 sc
  obtain ⟨h, c1, c2, H⟩ := h2 (fun _ => 1) (.const _) fun _ _ => rfl
  have cc : IsLocallyConstantCompactSupport₃ h := ⟨c1, c2⟩
  obtain ⟨m, hm⟩ := exists_principalCongruenceSubgroupGL (WhittakerFunctionals.exists_biinv c1 c2)
  have fxu : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ (GG n v) V} {x u}, IsHeckeActionValue τ h x u →
      u ∈ fx τ (PrincipalCongruenceSubgroupGL v _ m) := fun a j hj => (a.lt j).uniq (by simpa only [fun g => (hm _ (inv_mem hj) g).2] using a)
  have main : ∀ x u, IsHeckeActionValue τ h x u → u ∈ X0 := fun x u ac a => by
    obtain ⟨N, A, hN, hA⟩ := baire hc 𝔤 (principalCongruenceSubgroupGL_open m) (principalCongruenceSubgroupGL_le₄ m) (z0 a m) fun z l hl x hx => by
      rw [← key l a m x hx]; exact h0 𝔤 sc z l hl _
    have cF := convolution_preserves_compactSupport cc (GelfandKazhdan.av A (z0 a m))
    have z : finsuppCosetConvolution (GelfandKazhdan.av A (z0 a m)) h = 0 := (WhittakerFunctionals.sepAdm F n v (inIrrAdm v)).1 _ cF.1 cF.2 fun 𝒲 hW f hf => by
      have sW := rep_smooth hW.1 hW.2.2.1
      obtain ⟨u, ac⟩ := ex_ac sW cc ⟨f, hf⟩
      rw [← (ac.ev sW cc _).fn]
      by_cases e : ∃ z, 𝔤.SubQ z 𝒲
      · obtain ⟨z, e⟩ := e
        obtain ⟨B, S, b1, b2, b3⟩ := sq_of hW.1 e
        obtain ⟨y, y1, y2, rfl⟩ := b3.fx (Pi_admis 𝔤 z).1 (principalCongruenceSubgroupGL_compact m) b1 sW (fxu ac) (b2.ge trivial)
        rw [← ev_map (T := S) _ fun g => b3 g y y1, hA z y y2, map_zero]; rfl
      · rw [show u = 0 from Subtype.ext (ac.fn.trans ((H 𝒲 hW).2 (by simpa using e) f hf)), map_zero]; rfl
    have A' : GelfandKazhdan.AD τ N (ka χ) := ⟨hs, A.c, A.k⟩
    have := ac.ev hs cc (GelfandKazhdan.av A (z0 a m)) Λ
    rw [z, eval_gelfandKazhdan_average A A' _ (fxu ac), GelfandKazhdan.map_average_eq_of_forall A' Λ (z := Λ (ev τ (z0 a m) u)) fun j hj => by
      rw [map_smul, hΛ j (hN hj), smul_eq_mul, ← mul_assoc, inv_mul_val, one_mul]] at this
    rw [key Λ a m u (fxu ac), this]; simp
  obtain ⟨f, hf, f0⟩ := h1 z 𝒱 h𝒱 sq
  obtain ⟨y, hy⟩ := T1 ⟨f, hf⟩
  obtain ⟨B, S, b1, b2, b3⟩ := q
  obtain ⟨y, y1, rfl⟩ := b2.ge (Submodule.mem_top (x := y))
  obtain ⟨y, rfl⟩ := X0.mkQ_surjective y
  obtain ⟨u, ac⟩ := ex_ac hs cc y
  have := (ac.map (σ := h𝒱.1.rep) (T := T ∘ₗ S ∘ₗ X0.mkQ) (y := ⟨f, hf⟩) fun g => by
    rw [← hy, ← T2 _ _ trivial, ← b3 g _ y1]; rfl).fn
  rw [(H 𝒱 h𝒱).1 z sq f hf, one_smul] at this
  refine f0 (this.symm.trans ?_)
  simp [(Submodule.Quotient.mk_eq_zero _).2 (main y u ac)]
end LocalHarmonicAnalysis.Ja
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Ja
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg Jac
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m k : ℕ} {ψ χ : AddChar (Fv F v) Circle} {c : ℤ}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {Λ : V →ₗ[ℂ] ℂ} {Λ' : V' →ₗ[ℂ] ℂ}
  {H H' : GG m v → ℂ}
theorem integralModUnipotent_eq_finite_sum {S : Finset (Fin m → ℤ)} (h : ∀ μ, ∀ k ∈ IntegralGLSubgroup v (Fin m), H (tμ m v μ * k) ≠ 0 → μ ∈ S) :
    intN H = ∑ μ ∈ S, ((δnh v μ ^ 2)⁻¹ : ℝ) * ∫ k : IntegralGLSubgroup v (Fin m), H (tμ m v μ * k.1) ∂normalizedHaar _ Set.univ :=
  tsum_eq_sum fun μ e => by
    have : ∀ k : IntegralGLSubgroup v (Fin m), H (tμ m v μ * k) = 0 := fun k => by_contra fun z => e (h μ k k.2 z)
    simp [this]
instance : CompactSpace (IntegralGLSubgroup v (Fin m)) := isCompact_iff_compactSpace.1 integralGLSubgroup_compact
theorem int_K (h : Continuous H) (μ) : Integrable (fun k : IntegralGLSubgroup v (Fin m) => H (tμ m v μ * k.1)) (normalizedHaar _ Set.univ) :=
  (h.comp (by fun_prop)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem HasCompactSupportModN.sub (h : HasCompactSupportModN H) (h' : HasCompactSupportModN H') : HasCompactSupportModN fun g => H g - H' g := ⟨h.1.sub h'.1, (h.2.union h'.2).subset
  fun μ ⟨k, a, b⟩ => by
    by_cases e : H (tμ m v μ * k) = 0
    · exact .inr ⟨k, a, fun z => b (by simp [e, z])⟩
    · exact .inl ⟨k, a, e⟩⟩
theorem integralModUnipotent_sub (h : HasCompactSupportModN H) (h' : HasCompactSupportModN H') : intN (fun g => H g - H' g) = intN H - intN H' := by
  classical
  let S := h.2.toFinset ∪ h'.2.toFinset
  have a : ∀ μ, ∀ k ∈ IntegralGLSubgroup v (Fin m), H (tμ m v μ * k) ≠ 0 → μ ∈ S := fun μ k a b =>
    Finset.mem_union_left _ (h.2.mem_toFinset.2 ⟨k, a, b⟩)
  have b : ∀ μ, ∀ k ∈ IntegralGLSubgroup v (Fin m), H' (tμ m v μ * k) ≠ 0 → μ ∈ S := fun μ k a b =>
    Finset.mem_union_right _ (h'.2.mem_toFinset.2 ⟨k, a, b⟩)
  rw [integralModUnipotent_eq_finite_sum a, integralModUnipotent_eq_finite_sum b, integralModUnipotent_eq_finite_sum (S := S) fun μ k p q => by
    by_contra c
    exact q (by rw [not_not.1 (mt (a μ k p) c), not_not.1 (mt (b μ k p) c), sub_self]), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun μ _ => by rw [integral_sub (int_K h.1 μ) (int_K h'.1 μ), mul_sub]
theorem integralModUnipotent_mul_conj_ne_zero (h : HasCompactSupportModN H) (h1 : H 1 ≠ 0) : intN (fun g => H g * starRingEnd ℂ (H g)) ≠ 0 := by
  rw [integralModUnipotent_eq_finite_sum (S := h.2.toFinset) fun μ k a b => h.2.mem_toFinset.2 ⟨k, a, left_ne_zero_of_mul b⟩]
  simp only [Complex.mul_conj, integral_complex_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  refine Complex.ofReal_ne_zero.2 (Finset.sum_pos' (fun μ _ => mul_nonneg (by positivity)
    (integral_nonneg fun k => Complex.normSq_nonneg _)) ⟨0, h.2.mem_toFinset.2 ⟨1, one_mem _, by simpa⟩,
    mul_pos (inv_pos.2 (pow_pos (Sph.δnh_pos _) _)) ?_⟩).ne'
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
    (Complex.continuous_normSq.comp (h.1.comp (by fun_prop))) (HasCompactSupport.of_compactSpace _)
    (fun k => Complex.normSq_nonneg _) (by simpa)
theorem fs_int (h : HasCompactSupportModN H) (hl : IsLocallyConstant H) {θ : GG m v → GG m v} (hθ : Continuous θ) :
    IsFiniteSumOnLevels fun W => intN fun g => H g * W (θ g) := fun a j => by
  choose z hz using fun μ => GelfandKazhdan.ex_int (φ := fun k : IntegralGLSubgroup v (Fin m) => H (tμ m v μ * k.1) •
    CosetPermutationRep₂ (PrincipalCongruenceSubgroupGL v (Fin m) j) (θ (tμ m v μ * k.1) * a) (δJ _)) (((hl.prodMk ((GelfandKazhdan.orb_lc (smooth_VJ _ (principalCongruenceSubgroupGL_open j)) _).comp_continuous
      (hθ.mul continuous_const))).comp fun p => p.1 • p.2).comp_continuous (by fun_prop)) (normalizedHaar _ Set.univ) isCompact_univ
  refine ⟨∑ μ ∈ h.2.toFinset, (((δnh v μ ^ 2)⁻¹ : ℝ) : ℂ) • z μ, fun W hW => ?_⟩
  refine Eq.trans ?_ (Finsupp.linearCombination_apply ℂ (v := fun q : GG m v ⧸ PrincipalCongruenceSubgroupGL v (Fin m) j => W q.out) _)
  beta_reduce
  rw [integralModUnipotent_eq_finite_sum (S := h.2.toFinset) fun μ k a b => h.2.mem_toFinset.2 ⟨k, a, left_ne_zero_of_mul b⟩, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, hz, Measure.restrict_univ, smul_eq_mul]
  congr 2; funext k
  obtain ⟨i, e⟩ := QuotientGroup.mk_out_eq_mul (PrincipalCongruenceSubgroupGL v (Fin m) j) (θ (tμ m v μ * k.1) * a)
  rw [map_smul, VJ_deltaJ_eq_single, Finsupp.linearCombination_single, one_smul, e, smul_eq_mul]
  exact congrArg _ (congrFun (hW i i.2) _).symm
def SmoothWhittakerSpace (m : ℕ) (χ : AddChar (Fv F v) Circle) : Submodule ℂ (FnL m v) where
  carrier := {W | FSmooth W ∧ ∀ u, UniT u → ∀ g, W (u * g) = χ (supA u.val) * W g}
  zero_mem' := ⟨FSmooth.zero, by simp⟩
  add_mem' := fun a b => ⟨a.1.add b.1, fun u hu g => by simp [a.2 u hu, b.2 u hu, mul_add]⟩
  smul_mem' := fun c _ a => ⟨a.1.smul c, fun u hu g => by simp [a.2 u hu, mul_left_comm]⟩
theorem rInv_XS : IsRightInvariantSpace (SmoothWhittakerSpace m χ) := fun g _ a => ⟨a.1.rt g, fun u hu x => by simp [rt, mul_assoc, a.2 u hu]⟩
theorem smooth_XS : Smooth (rInv_XS (m := m) (χ := χ)).rep := rep_smooth _ fun _ h => h.1
def ev1 : SmoothWhittakerSpace m χ →ₗ[ℂ] ℂ := LinearMap.proj 1 ∘ₗ Submodule.subtype _
theorem wl_XS : IsWhittakerFunctionalGL (rInv_XS (m := m) (χ := χ)).rep χ ev1 := fun u hu W => by simpa [ev1, rt] using W.2.2 u hu 1
theorem conj_mem_XS_inv (h : H ∈ SmoothWhittakerSpace m χ) : (fun g => starRingEnd ℂ (H g)) ∈ SmoothWhittakerSpace m χ⁻¹ := ⟨h.1.comp _, fun u hu g => by
  simp only [h.2 u hu, map_mul, AddChar.inv_apply', Circle.coe_inv_eq_conj]⟩
theorem eq_zero_of_orthogonal_whittaker_functions (hc : Continuous χ) (h : HasCompactSupportModN H) (hX : H ∈ SmoothWhittakerSpace m χ) (h0 : ∀ 𝔤 : Fam m v, 𝔤.IsSupercuspidalFamily₂ → ∀ z l,
    IsWhittakerFunctionalGL (𝔤.isRightInvariantSpace_inducedFamilySpace z).rep χ⁻¹ l → ∀ x, intN (fun g => H g * Wf (𝔤.isRightInvariantSpace_inducedFamilySpace z).rep l x g) = 0) : H 1 = 0 :=
  by_contra fun c => integralModUnipotent_mul_conj_ne_zero h c (by
    simpa [Wf, ev1, rt] using complete (cont_inv hc) (fs_int h hX.1.isLocallyConstant continuous_id) h0 smooth_XS wl_XS
      ⟨_, conj_mem_XS_inv hX⟩)
theorem inverseTranspose_antidiagonal₂ : invTranspose (Jn n (Fv F v)) = Jn n _ := Units.ext (by rw [← Jn_transpose_eq_self]; simp only [invTranspose, Jn_inv_eq_self])
theorem eq_zero_of_orthogonal_tilde_whittaker_functions (hc : Continuous χ) (h : HasCompactSupportModN H) (hX : H ∈ SmoothWhittakerSpace m χ⁻¹) (h0 : ∀ 𝔤 : Fam m v, 𝔤.IsSupercuspidalFamily₂ → ∀ z l,
    IsWhittakerFunctionalGL (𝔤.isRightInvariantSpace_inducedFamilySpace z).rep χ⁻¹ l → ∀ x, intN (fun g => H g * tilde (Wf (𝔤.isRightInvariantSpace_inducedFamilySpace z).rep l x) g) = 0) : H 1 = 0 :=
  by_contra fun c => integralModUnipotent_mul_conj_ne_zero h c (by
    have e : ∀ (W : GG m v → ℂ) g, tilde W g = W (Jn m _ * invTranspose g) := fun W g => by
      rw [tilde, toGL_eq (M := (g⁻¹).valᵀ) (g := invTranspose g) rfl]
    have := complete (cont_inv hc) (fs_int h hX.1.isLocallyConstant (θ := fun g => Jn m _ * invTranspose g)
      (continuous_const.mul (Units.continuous_iff.2
        ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩)))
      (by simpa only [e] using h0) (contragredient_smooth smooth_XS) (contragredient_whittaker wl_XS) ⟨_, inv_inv χ ▸ conj_mem_XS_inv hX⟩
    have i : ∀ g : GG m v, invTranspose (invTranspose g) = g := fun _ => rfl
    simpa [Wf, ev1, rt, tΛ, tρ_app, inverseTranspose_mul₃, inverseTranspose_antidiagonal₂, i, ← mul_assoc, Jn_mul_self_eq_one] using this)
theorem vecMul_tv_eq_add_single {a b : Fin n} (h : a ≠ b) (t : Fv F v) (ξ : Fin n → Fv F v) :
    ξ ᵥ* (WhittakerFunctionals.tv h t).val = ξ + Pi.single b (ξ a * t) := funext fun q => by
  simp only [vecMul, dotProduct, WhittakerFunctionals.transvectionGL_val_apply, mul_add, Finset.sum_add_distrib, one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.add_apply, Pi.single_apply]
  by_cases e : b = q <;> simp [e, eq_comm]
theorem gen_GL (hk : 0 < k) (Q : GG (k + 1) v → Prop) (qm : ∀ a b, Q a → Q b → Q (a * b))
    (q1 : ∀ p : GG (k + 1) v, eA _ _ ᵥ* p.val = eA _ _ → Q p) (q2 : ∀ p : GG (k + 1) v, p.val *ᵥ eA _ _ = eA _ _ → Q p) (g) :
    Q g := by
  let R := fun ξ : Fin (k + 1) → Fv F v => ∃ γ, Q γ ∧ eA _ _ ᵥ* γ.val = ξ
  have r0 : ∀ ξ γ, R ξ → Q γ → R (ξ ᵥ* γ.val) := by
    rintro _ γ ⟨a, p, rfl⟩ q; exact ⟨a * γ, qm _ _ p q, by rw [Units.val_mul, vecMul_vecMul]⟩
  have r1 : ∀ ξ, ξ (Fin.last k) = 1 → R ξ := fun ξ e => by
    obtain ⟨γ, a, b⟩ := tr0 (ξ := ξ) (by rw [e]; exact one_ne_zero)
    exact ⟨γ, q2 γ (by rw [a, add_mulVec, one_mulVec, vecMulVec_mulVec, dotProduct_eA_eq_last]; simp [e, lastBasisVector_last]), b⟩
  have r2 : ∀ ξ (i : Fin (k + 1)), i < Fin.last k → ξ i ≠ 0 → R ξ := fun ξ i l e => by
    have := r0 _ _ (r1 (Function.update ξ (Fin.last k) 1) (by simp)) (q1 (WhittakerFunctionals.tv l.ne ((ξ (Fin.last k) - 1) / ξ i))
      (SymplecticTransfer.lastBasisVector_vecMul (GelfandKazhdan.unitriangular_transvection l _)))
    rwa [vecMul_tv_eq_add_single, Function.update_of_ne l.ne, mul_div_cancel₀ _ e, show _ + _ = ξ from funext fun q => by
      by_cases c : q = Fin.last k <;> simp [c]] at this
  obtain ⟨γ, a, b⟩ : R (eA _ _ ᵥ* g.val) := by
    generalize e : eA (k + 1) (Fv F v) ᵥ* g.val = ξ
    have l : (0 : Fin (k + 1)) < Fin.last k := by simpa [Fin.lt_def] using hk
    by_cases c : ∃ i < Fin.last k, ξ i ≠ 0
    · exact let ⟨i, a, b⟩ := c; r2 ξ i a b
    push Not at c
    have z : ξ (Fin.last k) ≠ 0 := fun z => by
      have : ξ = 0 := funext fun i => (Fin.le_last i).lt_or_eq.elim (c i) fun e => e ▸ z
      have := congrArg (· ᵥ* (g⁻¹).val) (e.trans this)
      simp only [vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one, zero_vecMul] at this
      exact one_ne_zero (lastBasisVector_last.symm.trans (congrFun this _))
    have := r0 _ _ (r2 (ξ + Pi.single 0 (ξ (Fin.last k))) 0 l (by simpa [c 0 l])) (q2 (WhittakerFunctionals.tv l.ne' (-1)) (funext fun q => by
      rw [mulVec, dotProduct_eA_eq_last, WhittakerFunctionals.transvectionGL_val_apply, if_neg (fun e => l.ne e.2), add_zero]; simp [eA, one_apply, Fin.ext_iff]))
    rwa [vecMul_tv_eq_add_single, Pi.add_apply, Pi.single_eq_of_ne l.ne', add_zero, mul_neg_one, Pi.single_neg, add_neg_cancel_right] at this
  rw [← inv_mul_cancel_right g γ]
  exact qm _ _ (q1 _ (by rw [Units.val_mul, ← vecMul_vecMul, ← b, vecMul_vecMul, ← Units.val_mul]; simp)) a
variable {ρ : Representation ℂ (GG n v) V} {ρ' : Representation ℂ (GG n v) V'}
theorem kirillov_exists_whittaker_restrict_eq (h : Cond ψ c) (hs : Smooth ρ) (hs' : Smooth ρ') (w : IsWhittakerFunctionalGL ρ ψ Λ) (w' : IsWhittakerFunctionalGL ρ' ψ Λ') {y1 y1'}
    (e : Λ y1 = 1) (e' : Λ' y1' = 1) (k : ℕ) : ∀ hn : k < n, ∃ y y', Λ y = 1 ∧
      ∀ g : GG k v, Wf ρ Λ y (emb hn.le g) = Wf ρ' Λ' y' (emb hn.le g) := by
  induction k with
  | zero => exact fun hn => ⟨y1, y1', e, fun g => by
      rw [show g = 1 from Units.ext (Subsingleton.elim _ _)]; simp [Wf, e, e']⟩
  | succ k ih =>
    intro hn
    obtain ⟨y, y', a, b⟩ := ih hn.le
    obtain ⟨j, s⟩ := (eventually_isCommonLevel (smooth_comp hs _ (emb_cont hn.le)) (smooth_comp hs' _ (emb_cont hn.le)) y y').exists
    have key : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {Λ : V →ₗ[ℂ] ℂ} {ρ : Representation ℂ (GG n v) V} (hs : Smooth ρ),
        IsWhittakerFunctionalGL ρ ψ Λ → ∀ y g, Wf ρ Λ ((XD_xk_of_smooth hn hs).act h y (bl (eA _ _) (-j))) (emb hn.le g) =
          (bl (eA _ _) (-j)).1 (eA _ _ ᵥ* g.val) * Wf ρ Λ y (emb hn.le g) := fun {V _ _ Λ ρ} hs w y g =>
      (XD_xk_of_smooth hn hs).functional_act_eq_apply_mul h y _ (Λ ∘ₗ ρ (emb hn.le g)) _ fun u _ => by
        rw [LinearMap.comp_apply, ← pi_mul, embed_mul_columnUnipotent, pi_mul, w _ (uniT_xk _ _), supA_xk_eq_dotProduct, dotProduct_comm,
          dotProduct_mulVec, dotProduct_comm]; rfl
    refine ⟨_, _, ?_, fun g => (key hs w y g).trans (Eq.trans ?_ (key hs' w' y' g).symm)⟩
    · have := key hs w y 1
      simp only [Wf, map_one, Module.End.one_apply, Units.val_one, vecMul_one, ballIndicator_apply, sub_self, a] at this
      rwa [if_pos (norm_zero.le.trans (residueCard_zpow_pos _).le), one_mul] at this
    by_cases q : ‖eA _ _ ᵥ* g.val - eA _ _‖ ≤ qv v ^ (-(j : ℤ))
    swap; · rw [ballIndicator_apply, if_neg q, zero_mul, zero_mul]
    obtain ⟨κ, k1, k2⟩ := trK s.1 q
    obtain ⟨g', u, e⟩ := mirabolic_decomposition₂ (p := g * κ⁻¹) (by
      rw [Units.val_mul, ← vecMul_vecMul, ← k2, vecMul_vecMul, ← Units.val_mul]; simp)
    rw [mul_inv_eq_iff_eq_mul] at e
    have s1 : ρ (emb hn.le κ) y = y := (s.2 κ k1).1
    have s2 : ρ' (emb hn.le κ) y' = y' := (s.2 κ k1).2
    have := b g'
    simp only [e, Wf, map_mul, Module.End.mul_apply, s1, s2, emb_emb, emb_xk'] at this ⊢
    rw [w _ (uniT_xk _ _), w' _ (uniT_xk _ _), this]
theorem iso_of {G : Type} [Group G] [TopologicalSpace G] {ρ ρ' : AutomorphicComparison.Rp G} (g : ρ.Good) (g' : ρ'.Good)
    (S : Submodule ℂ (ρ.Y × ρ'.Y)) (i : ∀ a, ∀ x ∈ S, (ρ.π a x.1, ρ'.π a x.2) ∈ S) {l : ρ.Y →ₗ[ℂ] ℂ} {l' : ρ'.Y →ₗ[ℂ] ℂ}
    (h : ∀ x ∈ S, l x.1 = l' x.2) (h1 : ∃ x ∈ S, l x.1 = 1) : IsIsomorphicRep ρ ρ' := by
  obtain ⟨x, x1, x2⟩ := h1
  have a : S.comap (LinearMap.inl ℂ _ _) = ⊥ := (g.2.2 _ fun a y hy => by simpa using i a _ hy).resolve_right fun e => by
    simpa [x2] using h _ (e.ge (Submodule.mem_top (x := x.1)))
  have b : S.comap (LinearMap.inr ℂ _ _) = ⊥ := (g'.2.2 _ fun a y hy => by simpa using i a _ hy).resolve_right fun e => by
    simpa [x2, ← h x x1] using h _ (e.ge (Submodule.mem_top (x := x.2)))
  have c : S.map (LinearMap.fst ℂ _ _) = ⊤ := (g.2.2 _ (by rintro a _ ⟨y, hy, rfl⟩; exact ⟨_, i a y hy, rfl⟩)).resolve_left
    fun e => by simp [show x.1 = 0 from e.le ⟨x, x1, rfl⟩] at x2
  have d : S.map (LinearMap.snd ℂ _ _) = ⊤ := (g'.2.2 _ (by rintro a _ ⟨y, hy, rfl⟩; exact ⟨_, i a y hy, rfl⟩)).resolve_left
    fun e => by simp [show x.2 = 0 from e.le ⟨x, x1, rfl⟩, h x x1] at x2
  let p := LinearEquiv.ofBijective ((LinearMap.fst ℂ _ _).domRestrict S) ⟨(injective_iff_map_eq_zero _).2 fun y e =>
    Subtype.ext (Prod.ext e (b.le (show (0, y.1.2) ∈ S from (show y.1.1 = 0 from e) ▸ y.2))),
    fun y => let ⟨z, p, q⟩ := c.ge (Submodule.mem_top (x := y)); ⟨⟨z, p⟩, q⟩⟩
  let q := LinearEquiv.ofBijective ((LinearMap.snd ℂ _ _).domRestrict S) ⟨(injective_iff_map_eq_zero _).2 fun y e =>
    Subtype.ext (Prod.ext (a.le (show (y.1.1, 0) ∈ S from (show y.1.2 = 0 from e) ▸ y.2)) e),
    fun y => let ⟨z, p, q⟩ := d.ge (Submodule.mem_top (x := y)); ⟨⟨z, p⟩, q⟩⟩
  refine ⟨p.symm.trans q, fun a y => ?_⟩
  obtain ⟨y, rfl⟩ := p.surjective y
  rw [show ρ.π a (p y) = p ⟨_, i a _ y.2⟩ from rfl]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]; rfl
end LocalHarmonicAnalysis.Ja
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Ja
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg Jac
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n a b : ℕ} {ψ : AddChar (Fv F v) Circle}
  {V : Type} [AddCommGroup V] [Module ℂ V]
theorem exists_whittaker_functional_extension (hc : Continuous ψ) {ρ : Representation ℂ (GG n v) V} (hs : Smooth ρ) (A : Submodule ℂ V) (l : A →ₗ[ℂ] ℂ)
    (h : ∀ u, UniT u → ∀ x : A, ∃ m : ρ u x ∈ A, l ⟨_, m⟩ = ψ (supA u.val) * l x) :
    ∃ Λ, IsWhittakerFunctionalGL ρ ψ Λ ∧ ∀ x : A, Λ x = l x := by
  classical
  let S : Set V := {w | ∃ u ∈ WhittakerFunctionals.UpperUnipotentGroup n v, ∃ η, w = ka ψ u • ρ u η - η}
  obtain ⟨l', rfl⟩ := LinearMap.exists_extend l
  obtain ⟨Λ, hΛ⟩ : l' ∘ₗ A.subtype ∈ LinearMap.range ((Submodule.span ℂ S).mkQ ∘ₗ A.subtype).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro x hx
    obtain ⟨s, hs1, hs2⟩ := Submodule.mem_span_finite_of_mem_span ((Submodule.Quotient.mk_eq_zero _).1 hx)
    choose! u hu η hη using hs1
    obtain ⟨J, p, q, c⟩ := exhausted_unipotent (s.image u) (by
      rintro _ h; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h; exact hu hw)
    have B : GelfandKazhdan.AD ρ J (ka ψ) := ⟨hs, q, (GelfandKazhdan.chr_GL (cont_inv hc)).mono p⟩
    have z : GelfandKazhdan.av B x = 0 := (Submodule.span_le (p := LinearMap.ker (GelfandKazhdan.av B))).2 (fun w hw => by
      rw [SetLike.mem_coe, LinearMap.mem_ker, hη hw, map_sub,
        GelfandKazhdan.average_smul_action B (c (Finset.mem_image_of_mem u hw)), sub_self]) hs2
    rw [LinearMap.comp_apply, Submodule.subtype_apply, ← GelfandKazhdan.map_average_eq_of_forall B l' (y := x) (z := l' x) fun j hj => by
      rw [map_smul, show l' (ρ j x) = _ from (h j (p hj) x).2, smul_eq_mul, ← mul_assoc, inv_mul_val, one_mul]; rfl, z, map_zero]
  refine ⟨Λ ∘ₗ (Submodule.span ℂ S).mkQ, fun u hu η => ?_, fun x => LinearMap.congr_fun hΛ x⟩
  have : (Submodule.span ℂ S).mkQ (ka ψ u • ρ u η - η) = 0 := (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.subset_span ⟨u, hu, η, rfl⟩)
  have := congrArg Λ this
  rw [map_sub, map_sub, map_smul, map_smul, map_zero, sub_eq_zero, smul_eq_mul] at this
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← this, ← mul_assoc, mul_comm (ψ _ : ℂ), inv_mul_val, one_mul]
def sw (a b : ℕ) : Equiv.Perm (Fin (a + b)) where
  toFun i := ⟨if i.val < a then i + b else i - a, by split_ifs <;> omega⟩
  invFun i := ⟨if i.val < b then i + a else i - b, by split_ifs <;> omega⟩
  left_inv i := Fin.ext (by simp only; split_ifs <;> omega)
  right_inv i := Fin.ext (by simp only; split_ifs <;> omega)
theorem blockSwap_val₂ (i : Fin (a + b)) : (sw a b i).val = if i.val < a then i.val + b else i - a := rfl
def cj (a b : ℕ) : GG (a + b) v →* GG (a + b) v := (MulAut.conj (permGL _ (sw a b))⁻¹).toMonoidHom
theorem blockSwapConj_eq (g : GG (a + b) v) : cj a b g = (permGL _ (sw a b))⁻¹ * g * permGL _ (sw a b) := by simp [cj]
theorem blockSwapConj_val (g : GG (a + b) v) (i j) : (cj a b g).val i j = g.val (sw a b i) (sw a b j) := by
  rw [blockSwapConj_eq, mul_permGL, permGL_inv_mul]
def low (a : ℕ) : GG b v →* GG (a + b) v := (cj a b).comp (emb (Nat.le_add_left b a))
theorem low_val (h : GG b v) (i j) : (low a h).val i j = if e : a ≤ i.val ∧ a ≤ j.val then
    h.val ⟨i - a, by omega⟩ ⟨j - a, by omega⟩ else (1 : Matrix _ _ (Fv F v)) i j := by
  rw [low, MonoidHom.comp_apply, blockSwapConj_val, emb_val, upperLeftEmbedMatrix_apply]
  have := i.2; have := j.2
  by_cases p : i.val < a <;> by_cases q : j.val < a <;>
    simp only [blockSwap_val₂, one_apply, EmbeddingLike.apply_eq_iff_eq, p, q, if_true, if_false] <;>
    split_ifs <;> first | rfl | omega | (congr 2 <;> simp [blockSwap_val₂, p, q])
theorem low_cont : Continuous (low a : GG b v → GG (a + b) v) := by
  show Continuous fun h => cj a b (emb _ h)
  simp only [blockSwapConj_eq]; exact (continuous_const.mul (emb_cont _)).mul continuous_const
theorem lowerUnipotent_mul_lowerBlock (h : GG b v) (x : Matrix (Fin b) (Fin a) (Fv F v)) :
    lw (Nat.le_add_right a b) x * low a h = low a h * lw (Nat.le_add_right a b) ((h⁻¹).val * x) := by
  have e3 : ((low a h).val * ShiftedInclusionMatrix (Fv F v) (a + b) a b : Matrix _ (Fin b) _) = ShiftedInclusionMatrix (Fv F v) (a + b) a b * h.val :=
    Matrix.ext fun i j => by
      rw [mul_apply, Finset.sum_eq_single (Fin.natAdd a j) (fun i _ e => by
        rw [ShiftedInclusionMatrix, of_apply, if_neg (show ¬ i.val = a + j from fun c => e (Fin.ext c)), mul_zero]) (by simp), shiftedInclusionMatrix_mul_apply, low_val]
      simp only [ShiftedInclusionMatrix, of_apply, Fin.val_natAdd, if_true, mul_one, one_apply, Fin.ext_iff, Nat.add_sub_cancel_left]
      split_ifs <;> first | rfl | omega
  simpa using emb_mul_lw_mul_eq_mul_emb_mul_lw (Nat.le_add_right a b) (N := low a h) (B := (h⁻¹).val) (Matrix.ext fun i j => by
    rw [leadingInclusionMatrix_transpose_mul_apply (Nat.le_add_right a b), low_val, dif_neg (by simp)]; simp [LeadingInclusionMatrix, one_apply, Fin.ext_iff, eq_comm])
    (Matrix.ext fun i j => by
      rw [mul_leadingInclusionMatrix_apply (Nat.le_add_right a b), low_val, dif_neg (by simp)]; simp [LeadingInclusionMatrix, one_apply, Fin.ext_iff])
    (by rw [e3, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]) 1 x
theorem int_left' {j m : ℕ} (g : GG j v) (f : Matrix (Fin j) (Fin m) (Fv F v) → ℂ) :
    ∫ x, f (g.val * of x) ∂mM v j m = ((‖g.val.det‖ ^ m)⁻¹ : ℝ) * ∫ x, f (of x) ∂mM v j m := by
  have := int_scale (v := v) (j := j) (m := m)
    (fun g => AddMonoidHom.mk' (fun x => of.symm (g.val * of x : Matrix (Fin j) (Fin m) (Fv F v))) fun x y => Matrix.mul_add _ (of x) (of y))
    (fun g => by
      show Continuous fun x : Matrix (Fin j) (Fin m) (Fv F v) => g.val * x
      fun_prop) (fun x => by
      show (1 : GG j v).val * of x = of x
      rw [Units.val_one, Matrix.one_mul])
    (fun g h x => Matrix.mul_assoc _ _ (of x))
    (fun κ hκ x hx a b => by
      exact (norm_mul_entry_le_nonarchimedean (h := of x) zero_le_one (residueCard_zpow_pos (v := v) 0).le (mem_integralGLSubgroup.1 hκ).1 hx a b).trans_eq (one_mul _))
    m 1 (by ring) (fun x => by
      show (tμ j v fun _ => 1).val * of x = _
      rw [t1_val, Matrix.smul_mul, Matrix.one_mul]; rfl) g fun x => f (of x)
  exact this.trans (by simp)
def cornerEntry (x : Matrix (Fin (b + 1)) (Fin (a + 1)) (Fv F v)) : Fv F v := x (Fin.last b) 0
variable {ρ : Representation ℂ (GG (a + 1 + (b + 1)) v) V} {L : V →ₗ[ℂ] ℂ}
variable (ψ ρ L) in
def jacquetIntegrand (y : V) (x : Matrix (Fin (b + 1)) (Fin (a + 1)) (Fv F v)) : ℂ :=
  L (ρ (lw (Nat.le_add_right _ _) x) y) * ψ⁻¹ (cornerEntry x)
theorem cs_iso {j m : ℕ} {f : (Fin j → Fin m → Fv F v) → ℂ} (h : HasCompactSupport f) (c : ℂ)
    (T T' : (Fin j → Fin m → Fv F v) → Fin j → Fin m → Fv F v) (c' : Continuous T') (e : ∀ x, T' (T x) = x) :
    HasCompactSupport fun x => c * f (T x) :=
  HasCompactSupport.intro (h.isCompact.image c') fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun m => hx ⟨_, m, e x⟩, mul_zero]
theorem jac_int (hc : Continuous ψ) (hs : Smooth ρ)
    (h1 : ∀ u, UniT u → ∀ y, L (ρ (emb (Nat.le_add_right _ _) u) y) = ψ (supA u.val) * L y)
    (h2 : ∀ u, UniT u → ∀ y, L (ρ (low _ u) y) = ψ (supA u.val) * L y) : ∃ Λ, IsWhittakerFunctionalGL ρ ψ Λ ∧ ∀ y,
      HasCompactSupport (fun x => jacquetIntegrand ψ ρ L y (of x)) →
        Λ (ρ (permGL _ (sw _ _)) y) = ∫ x, jacquetIntegrand ψ ρ L y (of x) ∂mM v (b + 1) (a + 1) := by
  have ct : ∀ y, Continuous fun x => jacquetIntegrand ψ ρ L y (of x) := fun y =>
    (((GelfandKazhdan.orb_lc hs y).comp L).continuous.comp (continuous_lowerUnipotent₃ _)).mul (continuous_subtype_val.comp ((cont_inv hc).comp
      (show Continuous fun x : Fin (b + 1) → Fin (a + 1) → Fv F v => x (Fin.last b) 0 by fun_prop)))
  let A : Submodule ℂ V :=
    { carrier := {y | HasCompactSupport fun x => jacquetIntegrand ψ ρ L y (of x)}
      zero_mem' := HasCompactSupport.intro isCompact_empty fun x _ => by simp [jacquetIntegrand]
      add_mem' := fun p q => by convert HasCompactSupport.add p q using 2; simp [jacquetIntegrand, add_mul]; rfl
      smul_mem' := fun c y p => by simpa [jacquetIntegrand, mul_assoc] using cs_iso p c id id continuous_id fun _ => rfl }
  let l : A →ₗ[ℂ] ℂ := mkL (fun y => ∫ x, jacquetIntegrand ψ ρ L y (of x) ∂mM v (b + 1) (a + 1)) fun p q x y => by
    simp only [smul_eq_mul, ← integral_const_mul]
    rw [← integral_add (((ct x).integrable_of_hasCompactSupport x.2).const_mul p)
      (((ct y).integrable_of_hasCompactSupport y.2).const_mul q)]
    simp [jacquetIntegrand, add_mul, mul_assoc]
  have key : ∀ u, UniT u → ∀ x : A, ∃ m : ρ (cj _ _ u) x ∈ A, l ⟨_, m⟩ = ψ (supA u.val) * l x := fun u hu => by
    refine isUnipotentTrivialColumns_induction (k := 1) (fun u => ∀ x : A, ∃ m : ρ (cj _ _ u) x ∈ A, l ⟨_, m⟩ = ψ (supA u.val) * l x) (by simp)
      (fun u u' p q r s x => ?_) (fun p q h t _ y => ?_) (Yk_one_of_uniT hu)
    · obtain ⟨m, e⟩ := s x
      obtain ⟨m', e'⟩ := r ⟨_, m⟩
      simp only [map_mul, Module.End.mul_apply]
      exact ⟨m', by rw [e', e, superdiagonalSum_mul p q, AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]⟩
    have h' : p.val < q.val := h
    have := q.2
    by_cases c : q.val < b + 1
    · have l' : (⟨p, by omega⟩ : Fin (b + 1)) < ⟨q, c⟩ := h
      have U := GelfandKazhdan.unitriangular_transvection l' t
      have e : WhittakerFunctionals.tv h.ne t = emb (Nat.le_add_left _ _) (WhittakerFunctionals.tv l'.ne t) := Units.ext (Matrix.ext fun i j => by
        rw [emb_val, upperLeftEmbedMatrix_apply]; simp only [WhittakerFunctionals.transvectionGL_val_apply, one_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega | simp)
      have k : ∀ x, jacquetIntegrand ψ ρ L (ρ (cj _ _ (WhittakerFunctionals.tv h.ne t)) y) x =
          ψ (supA (WhittakerFunctionals.tv h.ne t).val) * jacquetIntegrand ψ ρ L y (((WhittakerFunctionals.tv l'.ne t)⁻¹).val * x) := fun x => by
        rw [jacquetIntegrand, jacquetIntegrand, e, ← pi_mul, show cj _ _ (emb _ _) = low _ _ from rfl, lowerUnipotent_mul_lowerBlock, pi_mul, h2 _ U, emb_sup, mul_assoc, cornerEntry, cornerEntry,
          ← MirabolicRankinSelberg.lastBasisVector_vecMul₂ (_ * x), ← MirabolicRankinSelberg.lastBasisVector_vecMul₂ x, ← vecMul_vecMul, SymplecticTransfer.lastBasisVector_vecMul U.inv]
      refine ⟨?_, ?_⟩
      · show HasCompactSupport _
        simp only [k]
        exact cs_iso y.2 _ (fun x => of.symm (((WhittakerFunctionals.tv l'.ne t)⁻¹).val * of x)) (fun x => of.symm ((WhittakerFunctionals.tv l'.ne t).val * of x))
          (show Continuous fun x : Matrix _ _ (Fv F v) => (WhittakerFunctionals.tv l'.ne t).val * x by fun_prop) fun x => by
            simp [← Matrix.mul_assoc, ← Units.val_mul, -coe_units_inv]
      · simp only [l, mkL, LinearMap.coe_mk, AddHom.coe_mk, k, integral_const_mul]
        rw [int_left _ (by rw [U.inv.det, norm_one])]
    by_cases c' : p.val < b + 1
    · let z : Fin (b + 1) → Fin (a + 1) → Fv F v := Pi.single ⟨p, c'⟩ (Pi.single ⟨q - (b + 1), by omega⟩ t)
      have e : cj _ _ (WhittakerFunctionals.tv h.ne t) = lw (Nat.le_add_right _ _) (of z) := Units.ext (Matrix.ext fun i j => by
        rw [blockSwapConj_val, lowerUnipotent_val₃, Matrix.add_apply, lowerBlockMatrix_apply, WhittakerFunctionals.transvectionGL_val_apply]
        simp only [one_apply, EmbeddingLike.apply_eq_iff_eq, z, of_apply, Pi.single_apply, Fin.ext_iff, ite_apply, Pi.zero_apply, blockSwap_val₂]
        have := i.2; have := j.2
        split_ifs <;> first | rfl | omega)
      have k : ∀ x, jacquetIntegrand ψ ρ L (ρ (cj _ _ (WhittakerFunctionals.tv h.ne t)) y) (of x) =
          ψ (supA (WhittakerFunctionals.tv h.ne t).val) * jacquetIntegrand ψ ρ L y (of (x + z)) := fun x => by
        rw [jacquetIntegrand, jacquetIntegrand, e, ← pi_mul, ← lowerUnipotent_add₃, show of x + of z = of (x + z) from rfl, show supA (WhittakerFunctionals.tv h.ne t).val = cornerEntry (of z) by
          rw [GelfandKazhdan.supA_tv_eq_ite_mul]
          simp only [cornerEntry, z, of_apply, Pi.single_apply, Fin.ext_iff, ite_apply, Pi.zero_apply, Fin.val_last, Fin.val_zero]
          split_ifs <;> first | omega | simp, show cornerEntry (of (x + z)) = cornerEntry (of x) + cornerEntry (of z) from rfl,
          AddChar.map_add_eq_mul, Circle.coe_mul]
        linear_combination (-(L (ρ (lw _ (of (x + z))) y) * ψ⁻¹ (cornerEntry (of x)))) * inv_mul_val (ψ := ψ) (cornerEntry (of z))
      refine ⟨?_, ?_⟩
      · show HasCompactSupport _
        simp only [k]
        exact cs_iso y.2 _ (· + z) (· - z) (by fun_prop) fun x => by simp
      · simp only [l, mkL, LinearMap.coe_mk, AddHom.coe_mk, k, integral_const_mul]
        rw [integral_add_right_eq_self (fun x => jacquetIntegrand ψ ρ L y (of x))]
    have l' : (⟨p - (b + 1), by omega⟩ : Fin (a + 1)) < ⟨q - (b + 1), by omega⟩ := by simp; omega
    have U := GelfandKazhdan.unitriangular_transvection l' t
    have e : cj _ _ (WhittakerFunctionals.tv h.ne t) = emb (Nat.le_add_right _ _) (WhittakerFunctionals.tv l'.ne t) := Units.ext (Matrix.ext fun i j => by
      rw [blockSwapConj_val, emb_val, upperLeftEmbedMatrix_apply]
      simp only [WhittakerFunctionals.transvectionGL_val_apply, one_apply, EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff, blockSwap_val₂]
      have := i.2; have := j.2
      split_ifs <;> first | rfl | omega | simp)
    have k : ∀ x, jacquetIntegrand ψ ρ L (ρ (cj _ _ (WhittakerFunctionals.tv h.ne t)) y) x =
        ψ (supA (WhittakerFunctionals.tv h.ne t).val) * jacquetIntegrand ψ ρ L y (x * (WhittakerFunctionals.tv l'.ne t).val) := fun x => by
      rw [jacquetIntegrand, jacquetIntegrand, e, ← pi_mul, lw_mul_emb, pi_mul, h1 _ U, mul_assoc, GelfandKazhdan.supA_tv_eq_ite_mul, GelfandKazhdan.supA_tv_eq_ite_mul, if_congr (show _ ↔ q.val = p + 1 by
        simp only; omega) rfl rfl, show cornerEntry (x * (WhittakerFunctionals.tv l'.ne t).val) = cornerEntry x by
          have := congrFun (vecMul_tv_eq_add_single l'.ne t (x (Fin.last b))) 0
          rwa [Pi.add_apply, Pi.single_eq_of_ne (by simp [Fin.ext_iff]; omega), add_zero] at this]
    refine ⟨?_, ?_⟩
    · show HasCompactSupport _
      simp only [k]
      exact cs_iso y.2 _ (fun x => of.symm (of x * (WhittakerFunctionals.tv l'.ne t).val)) (fun x => of.symm (of x * ((WhittakerFunctionals.tv l'.ne t)⁻¹).val))
        (show Continuous fun x : Matrix _ _ (Fv F v) => x * ((WhittakerFunctionals.tv l'.ne t)⁻¹).val by fun_prop) fun x => by
          simp [Matrix.mul_assoc, ← Units.val_mul, -coe_units_inv]
    · simp only [l, mkL, LinearMap.coe_mk, AddHom.coe_mk, k, integral_const_mul]
      rw [int_right, U.det]; simp
  obtain ⟨Λ, p, q⟩ := exists_whittaker_functional_extension hc (ρ := ρ.comp (cj _ _)) (smooth_comp hs _ (by
    simp only [funext blockSwapConj_eq]; fun_prop)) A l key
  refine ⟨Λ ∘ₗ ρ (permGL _ (sw _ _))⁻¹, fun u hu y => ?_, fun y hy => by
    rw [LinearMap.comp_apply, pi_inv]; exact q ⟨y, hy⟩⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← p u hu, MonoidHom.comp_apply, blockSwapConj_eq, ← pi_mul, ← pi_mul,
    mul_inv_cancel_right]
end LocalHarmonicAnalysis.Ja
end
end
