import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.ProPElementsInLayers
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Pro2SurfaceAutomorphisms
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.WeilPairingMultiplier
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Existence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
namespace ProTwo
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology Matrix Weights.Filling

section quotient
variable (p : ℕ) (G : Type) [Group G] [TopologicalSpace G]

def residual : Subgroup G :=
  ⨅ (P : Type) (_ : Group P) (_ : IsPGroup p P) (t : G →* P) (_ : IsLocallyConstant t), t.ker

variable {p G}

theorem mem_residual {x : G} : x ∈ residual p G ↔
    ∀ (P : Type) [Group P], IsPGroup p P → ∀ t : G →* P, IsLocallyConstant t → t x = 1 := by
  simp [residual]

instance instNormalResidual : (residual p G).Normal :=
  ⟨fun x hx g => mem_residual.2 fun P _ hP t ht => by simp [mem_residual.1 hx P hP t ht]⟩

instance isClosed_residual : IsClosed (residual p G : Set G) := by
  simp only [residual, Subgroup.coe_iInf]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun ht => ht.isClosed_fiber 1

theorem surfSys_quotient {g : ℕ} {a b : Fin g → (⊤ : Subgroup G)} (h : SurfSys p ⊤ g a b) :
    SurfSys p (⊤ : Subgroup (G ⧸ residual p G)) g (fun i => ⟨(a i).1, trivial⟩)
      fun i => ⟨(b i).1, trivial⟩ := by
  let q : (⊤ : Subgroup G) →* (⊤ : Subgroup (G ⧸ residual p G)) :=
    ((QuotientGroup.mk' _).comp (Subgroup.subtype ⊤)).codRestrict ⊤ fun _ => trivial
  refine ⟨h.1, ?_, fun P _ _ hP α β hrel => ?_⟩
  · have := congrArg q h.2.1
    rwa [map_list_prod, List.map_ofFn] at this
  obtain ⟨t, ⟨ht, hab⟩, unique⟩ := h.2.2 P hP α β hrel
  let t' := t.comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom
  have ht' : IsLocallyConstant t' := ht.comp_continuous (continuous_id.subtype_mk _)
  let s := QuotientGroup.lift (residual p G) t' fun x hx => mem_residual.1 hx P hP t' ht'
  have hs : IsLocallyConstant s := fun U => (QuotientGroup.isQuotientMap_mk _).isOpen_preimage.1 (ht' U)
  refine ⟨s.comp (Subgroup.subtype ⊤), ⟨hs.comp_continuous continuous_subtype_val, hab⟩,
    fun u ⟨hu, hab⟩ => MonoidHom.ext ?_⟩
  rintro ⟨⟨x⟩, _⟩
  exact DFunLike.congr_fun (unique (u.comp q) ⟨hu.comp_continuous
    ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _), hab⟩) ⟨x, trivial⟩

theorem exists_hom_quotient [Fact p.Prime] {g : ℕ} {a b : Fin g → (⊤ : Subgroup G)}
    (h : SurfSys p ⊤ g a b) {l : G → ℤ_[p]} (hl : IsHom p ⊤ l) :
    ∃ l' : G ⧸ residual p G → ℤ_[p], IsHom p ⊤ l' ∧ l = fun x : G => l' x := by
  obtain ⟨π, hπ, hdual⟩ := ProcyclicUniformWeights.UniformWeights₂.u0_h2_dual p (surfSys_quotient h)
  refine ⟨fun x => ∑ j, l (Sum.elim a b j).1 * π j x,
    ⟨continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hπ j).1, fun x hx y hy => by
      simp only [(hπ _).2 x hx y hy, mul_add, Finset.sum_add_distrib]⟩, funext fun x => ?_⟩
  exact ProcyclicUniformWeights.UniformWeights₂.u0_h2_rep p h (π := fun j (x : G) => π j x)
    (fun j => ⟨(hπ j).1.comp QuotientGroup.continuous_mk.continuousOn fun _ _ => trivial,
      fun x _ y _ => (hπ j).2 x trivial y trivial⟩)
    (fun j k => .trans (by cases k <;> rfl) (hdual j k)) hl x trivial

variable [CompactSpace G]

theorem exists_aut_quotient [T2Space G] (φ : MulAut G) (hφ : Continuous φ) :
    ∃ ψ : MulAut (G ⧸ residual p G), Continuous ψ ∧ ∀ x : G, ψ x = φ x := by
  have keep (φ : MulAut G) (hφ : Continuous φ) (x) (hx : x ∈ residual p G) : φ x ∈ residual p G :=
    mem_residual.2 fun P _ hP t ht => mem_residual.1 hx P hP (t.comp φ) (ht.comp_continuous hφ)
  exact ⟨QuotientGroup.congr _ _ φ (le_antisymm (Subgroup.map_le_iff_le_comap.2 (keep φ hφ))
      fun x hx => ⟨_, keep φ.symm (hφ.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv)) x hx,
        φ.apply_symm_apply x⟩),
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (QuotientGroup.continuous_mk.comp hφ),
    fun _ => rfl⟩

theorem proP_quotient [Fact p.Prime] [IsTopologicalGroup G] : ProP p (G ⧸ residual p G) := by
  intro N hN _
  have := N.quotient_finite_of_isOpen hN
  refine IsPGroup.iff_card.1 (QuotientGroup.mk_surjective.forall.2
    (QuotientGroup.mk_surjective.forall.2 fun x => ?_))
  obtain ⟨z, hz⟩ : ∃ z, MapClusterPt z atTop fun k : ℕ => x ^ p ^ k := exists_clusterPt_of_compactSpace _
  have h1 : (z : G ⧸ residual p G) = 1 := (QuotientGroup.eq_one_iff _).2 <|
    mem_residual.2 fun P _ hP t ht => by
      obtain ⟨k, hk⟩ := hP (t x)
      obtain ⟨m, hm, h⟩ := (hz.frequently (ht.eventually_eq z)).forall_exists_of_atTop k
      obtain ⟨m, rfl⟩ := exists_add_of_le hm
      simp [← h, pow_add, pow_mul, hk]
  obtain ⟨k, hk⟩ := (hz.frequently ((hN.preimage QuotientGroup.continuous_mk).eventually_mem
    (by simp [h1]))).exists
  exact ⟨k, (QuotientGroup.eq_one_iff _).2 hk⟩

end quotient

variable {K : Type} [Field K] [NumberField K] {X : Extension K}

def IsKept (y : X.E) : Prop :=
  ∀ U ∈ 𝓝 (1 : X.E), ∀ᶠ σ in 𝓝 1, ∃ e ∈ U, X.proj e = σ ∧ Commute (e * y * e⁻¹) y

theorem isKept_of_isPeriodic {y : X.Δ} (h : X.IsPeriodic y) : IsKept (y : X.E) := by
  intro U hU
  let N := lineNormalizer y
  have hopen : IsOpen (N.map X.proj : Set (GaloisGroup K)) := by
    have := X.isOpenMap_proj _ (isPeriodic_iff_isOpen.1 h).2.2
    rwa [← Subgroup.coe_map, classStabilizer, Subgroup.map_sup, (Subgroup.map_eq_bot_iff _).2 le_rfl,
      bot_sup_eq] at this
  have hN := (isClosed_lineNormalizer y).isCompact
  have : CompactSpace N := isCompact_iff_compactSpace.1 hN
  have : CompactSpace (N.map X.proj) := isCompact_iff_compactSpace.1 (hN.image X.continuous)
  have := (hopen.isOpenMap_subtype_val.comp ((X.proj.subgroupMap N).isOpenMap_of_sigmaCompact
    (X.proj.subgroupMap_surjective N) ((X.continuous.comp continuous_subtype_val).subtype_mk _))
    ).image_mem_nhds (x := 1) (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
  rw [← map_one X.proj]
  filter_upwards [this] with σ ⟨e, he, hσ⟩
  exact ⟨e, he, hσ, (commute_of_mem_procyclicClosure e.2 (mem_procyclicClosure_self y)).map X.Δ.subtype⟩

theorem exists_coinvariants {p : ℕ} [Fact p.Prime] (hX : X.IsClosedSurface) {O : Subgroup X.Δ}
    {l : X.Δ → ℤ_[p]} (hl : IsHom p O l) {x₀ : X.Δ} (hx₀ : x₀ ∈ O) (h0 : l x₀ ≠ 0)
    (R : OpenSubgroup X.E) (hR : ∀ x : X.Δ, x.1 ∈ R → x ∈ O)
    (h : ∀ᶠ σ in 𝓝 1, ∃ e ∈ R, X.proj e = σ ∧ ∀ x ∈ O, l (MulAut.conjNormal e x) = l x) :
    ∃ (Y : X.Level) (V : Y.Layer p), HasCoinvariants V.ρ := by
  obtain ⟨H, hH⟩ := exists_openNormal h
  obtain ⟨Y, hY⟩ := X.exists_level (R ⊓ H.toOpenSubgroup.comap X.proj X.continuous)
  obtain ⟨V⟩ := hX.isHyperbolic.nonempty_layer Y p
  let i (x : Y.proj.ker) : X.Δ := ⟨x.1.1, (Y.mem_ker_proj _).1 x.2⟩
  have hi (x) : i x ∈ O := hR _ (hY.le x.1.2).1
  obtain ⟨c, hc⟩ : ∃ c, ∀ x : X.Δ, x.1 ∈ Y.R → (l x : ℚ_[p]) = c ⬝ᵥ V.cls x :=
    let f : Y.H1 p := ⟨fun x => l (i x),
      continuous_subtype_val.comp (hl.1.comp_continuous (f := i) (by fun_prop) hi),
      fun x y => congrArg Subtype.val (hl.2 _ (hi x) _ (hi y)),
      by simp [Extension.cuspidal, hX.cuspGroups]⟩
    ⟨_, fun x hx => Layers.Classes.apply_eq_dotProduct_cls V f ⟨⟨x, hx⟩, (Y.mem_ker_proj _).2 x.2⟩⟩
  refine ⟨Y, V, c, ?_, Y.surjective.forall.2 fun r => ?_⟩
  · rintro rfl
    obtain ⟨n, hn, -, hmem⟩ := Y.R.toSubgroup.exists_pow_mem_of_index_ne_zero
      Subgroup.index_ne_zero_of_finite x₀.1
    simpa [hom_pow hl hx₀, hn.ne', h0] using hc (x₀ ^ n) hmem
  obtain ⟨e, heR, her, he⟩ := hH (X.proj r) (hY.le r.2).2
  have heY : e ∈ Y.R := hY.ge ⟨heR, show X.proj e ∈ H from her ▸ (hY.le r.2).2⟩
  rw [show Y.proj r = Y.proj ⟨e, heY⟩ from Y.restrict_injective (by simp only [Y.restrict_proj, her])]
  refine (dotProductEquiv ℚ_[p] (Fin V.N)).injective
    (Layers.Classes.linearMap_ext_cls V fun x hx => ?_)
  change c ᵥ* (V.ρ _).val ⬝ᵥ V.cls x = c ⬝ᵥ V.cls x
  rw [← dotProduct_mulVec, ← V.cls_conj, ← hc ⟨x, hx.2⟩ hx.1, ← he _ (hR _ (hY.le hx.1).1),
    hc _ (mul_mem (mul_mem heY hx.1) (inv_mem heY))]
  rfl

theorem exists_coinvariants_of_isKept (hX : X.IsClosedSurface) (hW : ∀ v, X.WeightsAt v)
    (V : X.topLevel.Layer 2) {y : X.Δ} (hy : V.cls y ≠ 0) (kept : IsKept (y : X.E)) :
    ∃ (Y : X.Level) (V : Y.Layer 2), HasCoinvariants V.ρ := by
  obtain ⟨g, a, b, hS⟩ : ∃ g a b, SurfSys 2 (⊤ : Subgroup X.Δ) g a b := by
    obtain ⟨g, hg, _, _, _, h, -⟩ := hX
    exact ⟨g, _, _, DeRham.Duality.surfSys 2 hg h⟩
  have := CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ (residual 2 X.Δ) isClosed_residual
  let q := QuotientGroup.mk' (residual 2 X.Δ)
  have hq : Continuous q := QuotientGroup.continuous_mk
  choose φ hφ hφq using fun e : X.E => exists_aut_quotient (p := 2) _ (continuous_conjNormal e)
  obtain ⟨W, cases⟩ := sq_or_class proP_quotient (surfSys_quotient hS) (y := (y : X.Δ ⧸ _))
    fun h => hy <| funext fun i => by
      obtain ⟨d, l, hl, hd⟩ := exists_integral_cls V i
      obtain ⟨l, hl', rfl⟩ := exists_hom_quotient hS hl
      simp [hd, h, hom_one hl']
  obtain ⟨Y₀, hY₀⟩ := X.exists_level_geom (W.toOpenSubgroup.comap q hq)
  obtain ⟨N, hN⟩ := exists_openNormal (P := (· ∈ Y₀.R)) Y₀.R.mem_nhds_one
  have hNW (x : X.Δ) (hx : x.1 ∈ N) : q x ∈ W := (hY₀ x).1 (hN _ hx)
  have small {e} (he : e ∈ N) : ∀ x, φ e x * x⁻¹ ∈ W := QuotientGroup.mk_surjective.forall.2 fun x =>
    hφq e x ▸ hNW (MulAut.conjNormal e x * x⁻¹)
      (by simpa [mul_assoc] using mul_mem he (N.isNormal'.conj_mem _ (inv_mem he) x))
  have comm {e : X.E} (he : Commute (e * y * e⁻¹) y) : Commute (φ e y) y :=
    hφq e y ▸ Commute.map (x := MulAut.conjNormal e y) (y := y) (Subtype.ext he) q
  obtain square | ⟨l, hl, hadd, ⟨x₀, hx₀, h0⟩, hsign⟩ := cases
  · refine (not_eventually_sq V hX.cuspGroups hW hS hy ((kept _ N.mem_nhds_one).mono ?_)).elim
    rintro σ ⟨e, he, hσ, hc⟩
    obtain ⟨α, hμ, hα⟩ := square _ (hφ e) (comm hc) (small he)
    refine ⟨e, α, hσ, fun l m hl hm => ?_, fun l hl => ?_⟩ <;>
      obtain ⟨l, hl', rfl⟩ := exists_hom_quotient hS hl
    · obtain ⟨m, hm', rfl⟩ := exists_hom_quotient hS hm
      simpa only [SecondMomentModules.om, hφq] using hμ l m hl' hm'
    · simpa only [hφq] using hα l hl'
  obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective x₀
  have near : ∀ᶠ e : X.E in 𝓝 1, l (q (MulAut.conjNormal e x₀)) ≠ -l x₀ :=
    (hl.comp (hq.comp (f := fun e => MulAut.conjNormal e x₀) (Continuous.subtype_mk
      (f := fun e : X.E => e * x₀ * e⁻¹) (by fun_prop) _))).continuousAt.eventually_ne
      (by simpa [q, self_eq_neg] using h0)
  refine exists_coinvariants hX (O := W.toSubgroup.comap q) (l := fun x => l x)
    ⟨(hl.comp hq).continuousOn, fun x hx y _ => hadd x hx y⟩ hx₀ h0 N.toOpenSubgroup hNW
    ((kept _ (inter_mem N.mem_nhds_one near)).mono ?_)
  rintro σ ⟨e, ⟨he, hne⟩, hσ, hc⟩
  obtain ⟨s, rfl | rfl, hs⟩ := hsign _ (hφ e) (comm hc) (small he)
  · exact ⟨e, he, hσ, fun x hx => by simpa only [hφq, one_mul] using hs x hx⟩
  · exact (hne (by simpa [hφq, q] using hs _ hx₀)).elim

theorem exists_coinvariants_of_periodic (hX : X.IsHyperbolic) (hW : ∀ v, X.WeightsAt v) {y : X.Δ}
    (hy : y ∈ X.periodic 2) : ∃ (Y : X.Level) (V : Y.Layer 2), HasCoinvariants V.ρ := by
  obtain ⟨R, hR⟩ := exists_pow_class hX hy.1 hy.2.ne_one hy.2.not_cuspidal
  obtain ⟨Y, X', hY, ⟨F⟩, hX'⟩ := Weights.fillingsExist K X hX R
  obtain ⟨k, x, f, hx, hf⟩ := hR Y hY
  obtain ⟨V⟩ := hX'.isHyperbolic.nonempty_layer X'.topLevel 2
  suffices ∃ (Z : X'.Level) (V : Z.Layer 2), HasCoinvariants V.ρ from
    have ⟨_, V, h⟩ := this
    ⟨_, pullbackLayer F V, h⟩
  refine exists_coinvariants_of_isKept hX' (fun w => (Weights.fillingsInherit K X hX Y X' F).weights w
    ⟨w.under _, hW _, ⟨rfl⟩⟩) V (y := ⟨F.map x, (F.proj_map x).trans x.2⟩) (fun h => hf ?_)
    fun U hU => ?_
  · rw [← (topQuotient F).equiv_symm_apply, Layers.Classes.apply_eq_dotProduct_cls V]
    exact (congrArg _ h).trans (dotProduct_zero _)
  have := isKept_of_isPeriodic hy.2 _ (Y.R.isOpen.isOpenMap_subtype_val.image_mem_nhds
    (F.continuous.tendsto' 1 1 (map_one _) hU))
  filter_upwards [(Y.isOpenEmbedding_restrict.continuous.tendsto' 1 1 (map_one _)).eventually this]
  rintro σ ⟨_, ⟨r : Y.R, hr, rfl⟩, hσ, hc⟩
  refine ⟨F.map r, hr, (F.proj_map r).trans (Y.restrict_injective ((Y.restrict_proj r).trans hσ)), ?_⟩
  replace hc := hc.pow_pow k k
  rw [conj_pow, ← hx] at hc
  simpa using Commute.map (x := r * x.1 * r⁻¹) (y := x.1) (Subtype.ext hc) F.map

end ProTwo

theorem noPeriodicTwo_of (weights : Step.WeightsOfCurve)
    (coinvariants : ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
      X.Model K → ∀ (Y : X.Level) (V : Y.Layer 2), ¬ HasCoinvariants V.ρ) : NoPeriodicTwo :=
  fun K _ _ X hX M => Set.eq_empty_of_forall_notMem fun _ hy =>
    have ⟨Y, V, h⟩ := ProTwo.exists_coinvariants_of_periodic hX (weights K X hX M) hy
    coinvariants K X hX M Y V h

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
