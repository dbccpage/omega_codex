import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.VertexCharacters
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.AxSenTate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.OpenSubgroupType.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.SurfaceGroups.ProfiniteMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Vertex
open Filter Topology AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll)

variable {p : ℕ} [Fact p.Prime]

section surface
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] {g n : ℕ} {a b : Fin g → G} {c : Fin n → G}

private theorem surfaceWord_comm {A : Type} [CommGroup A] (a b : Fin g → A) (c : Fin n → A) :
    surfaceWord a b c = ∏ i, c i := by
  simp [surfaceWord, List.prod_ofFn]

theorem exists_lift_of_presentation (h : PreAll a b c) (f : G →* Multiplicative (ZMod p))
    (hf : IsLocallyConstant f) : ∃ F ∈ characters ℤ_[p] G, ∀ x, PadicInt.toZMod (F x) = (f x).toAdd := by
  let r : Multiplicative ℤ_[p] →* Multiplicative (ZMod p) := PadicInt.toZMod.toAddMonoidHom.toMultiplicative
  have hr : Function.Surjective r := ZMod.ringHom_surjective (PadicInt.toZMod (p := p))
  choose s hs using hr
  have hw : surfaceWord (f ∘ a) (f ∘ b) (f ∘ c) = 1 :=
    (Layers.Cusps.map_surfaceWord f).symm.trans ((congrArg f h.1).trans f.map_one)
  obtain ⟨c', h1, hc'⟩ : ∃ c' : Fin n → Multiplicative ℤ_[p], ∏ i, c' i = 1 ∧ ∀ i, r (c' i) = f (c i) := by
    rw [surfaceWord_comm] at hw
    cases n with
    | zero => exact ⟨1, rfl, (·.elim0)⟩
    | succ n =>
      rw [Fin.prod_univ_succ] at hw
      refine ⟨Fin.cons (∏ i : Fin n, s (f (c i.succ)))⁻¹ fun i => s (f (c i.succ)), by simp,
        Fin.cases ?_ fun i => hs _⟩
      simpa [hs] using inv_eq_of_mul_eq_one_left hw
  have : T2Space (Multiplicative ℤ_[p]) := inferInstanceAs (T2Space ℤ_[p])
  obtain ⟨F, hF, ha, hb, hc⟩ := ClosedProfiniteNodalTheorem.ProfiniteSurfaceGroups.exists_continuous_hom_of_rel_eq_one h ((surfaceWord_comm (s ∘ f ∘ a) (s ∘ f ∘ b) c').trans h1)
  have he : r.comp F = f := (h.2 _ _ _ _ hw).unique
    ⟨isLocallyConstant_toZMod.comp_continuous hF, by simp [ha, hb, hc, hs, hc']⟩ ⟨hf, by simp⟩
  exact ⟨fun x => (F x).toAdd, ⟨hF, by simp⟩, DFunLike.congr_fun he⟩

theorem charactersLift (h : PreAll a b c) (hg : 2 < 2 * g + n) : CharactersLift p G := by
  intro O hO
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen hO).isCompact
  obtain rfl | hn := n.eq_zero_or_pos
  · obtain ⟨_, _, h', -⟩ := ProfiniteSurfaceLocalTheorem.OpenSubgroupType.openSubgroupIsSurfaceGroup_of_hasType CurveGroupType.openSubgroupHasType_holds G g a b O (by omega)
      (Subsingleton.elim c (ClosedSurfaceTowers.nil G) ▸ h) hO
    exact exists_lift_of_presentation h'
  · obtain ⟨m, base, t, hl⟩ := ProfiniteSurfaceGroupLocal.ProPQuotientSignature.exists_lst_of_isOpen (x := c) hO
    obtain ⟨_, _, _, _, -, h', -⟩ := CurveGroupType.openSubgroupHasType_holds G g n a b c O m base t hn h hO hl
    exact exists_lift_of_presentation h'

end surface

private theorem tendsto_appr (x : ℤ_[p]) : Tendsto (fun m => (x.appr m : ℤ_[p])) atTop (𝓝 x) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℤ_[p]))
      ((PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl)))
  rw [norm_sub_rev, ← norm_pow, PadicInt.norm_p_pow, PadicInt.norm_le_pow_iff_mem_span_pow]
  exact PadicInt.appr_spec m x

variable {Γ Γ' : Subgroup (padicAbsGaloisGroup p)} {E E' : Type} [Group E] [TopologicalSpace E]
  [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E']
  [TotallyDisconnectedSpace E'] {π : E →* Γ} {π' : E' →* Γ'}

def HasWeight {V : Subgroup π.ker} (ψ : V → ℂ_[p]) (k : ℤ) : Prop :=
  ∃ U : Subgroup E, IsOpen (U : Set E) ∧ ∀ e ∈ U, ∀ (u : V) (y : π.ker), (y : E) = e * u.1.1 * e⁻¹ →
    ∃ hy : y ∈ V, ψ ⟨y, hy⟩ = L0.chi p (π e) ^ k * (π e).1 • ψ u

section restriction
variable {j : E' →* E} (hj : Continuous j) (hπ : ∀ e, (π (j e)).1 = (π' e).1)

def kerMap : π'.ker →* π.ker :=
  (j.comp π'.ker.subtype).codRestrict _ fun x => Subtype.ext ((hπ x).trans (congrArg Subtype.val x.2))

include hj hπ

theorem HasWeight.comp {V : Subgroup π.ker} {V' : Subgroup π'.ker} {ψ : V → ℂ_[p]} {k : ℤ}
    (h : HasWeight ψ k) (hV' : IsOpen (V' : Set π'.ker)) (i : V' → V) (hi : ∀ u, (i u).1.1 = j u.1.1) :
    HasWeight (ψ ∘ i) k := by
  obtain ⟨U, hU, h⟩ := h
  obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.1 hV'
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW (hWV.ge V'.one_mem)
  refine ⟨U.comap j ⊓ N.toSubgroup, (hU.preimage hj).inter N.isOpen, fun e he u y hy => ?_⟩
  have hyV : y ∈ V' := (V'.mul_mem_cancel_right (V'.inv_mem u.2)).1 <| hWV.le <| hN <|
    show y.1 * u.1.1⁻¹ ∈ N.toSubgroup by
      simpa only [hy, mul_assoc] using
        N.toSubgroup.mul_mem he.2 (N.isNormal'.conj_mem _ (N.toSubgroup.inv_mem he.2) u.1.1)
  obtain ⟨_, h⟩ := h (j e) he.1 (i u) (i ⟨y, hyV⟩) (by simp [hi, hy])
  rw [hπ] at h
  exact ⟨hyV, h⟩

theorem weights_of_embedding [IsTopologicalGroup E] [T2Space E] [TotallyDisconnectedSpace E]
    [CompactSpace π.ker] [CompactSpace π'.ker] (hi : Function.Injective j)
    (hG : CharactersLift p π.ker) (S : Finset π'.ker)
    (hS : Dense (Subgroup.closure (S : Set π'.ker) : Set π'.ker)) (hW : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π) : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π' := by
  intro V hV φ hφ
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  obtain ⟨T, hT, hd⟩ := Layers.Existence.exists_finite_dense_of_isOpenEmbedding V.subtype
    hV.isOpenEmbedding_subtypeVal S hS
  have hc : Continuous ((kerMap hπ).comp V.subtype) :=
    ((hj.comp continuous_subtype_val).subtype_mk _).comp continuous_subtype_val
  obtain ⟨O, h, hO, F, hF, rfl⟩ := hG.characters_le hc
    (fun x y h => Subtype.ext (Subtype.ext (hi (congrArg Subtype.val h)))) hT hd hφ
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span
    (LinearMap.funLeft ℂ_[p] ℂ_[p] (MonoidHom.codRestrict _ O h)) (hW O hO F hF))
  rintro _ ⟨ψ, ⟨hψ, k, U, hk, hU⟩, rfl⟩
  obtain ⟨U', hU'⟩ := HasWeight.comp hj hπ (ψ := ψ) ⟨U, hU⟩ hV (MonoidHom.codRestrict _ O h) fun _ => rfl
  exact ⟨comp_mem_characters (R := ℂ_[p]) hψ (hc.subtype_mk _), k, U', hk, hU'⟩

end restriction

variable [IsTopologicalGroup E]

def IsCyclotomic (y : π.ker) : Prop :=
  ∀ᶠ e : E in 𝓝 1, ∃ d : π.ker, Tendsto (fun m => y ^ (padicCyclotomicChar (π e).1).val.appr m) atTop
    (𝓝 (d * MulAut.conjNormal e y * d⁻¹))

theorem IsCyclotomic.pow {y : π.ker} (h : IsCyclotomic y) (n : ℕ) : IsCyclotomic (y ^ n) :=
  h.mono fun _ ⟨d, hd⟩ => ⟨d, by simpa only [pow_right_comm _ n, map_pow, conj_pow] using hd.pow n⟩

variable [CompactSpace π.ker] (hc : Continuous π) (ho : IsOpenMap fun e => (π e).1)
include hc ho

theorem IsCyclotomic.eq_zero {V : Subgroup π.ker} [V.Normal] (hV : IsOpen (V : Set π.ker)) {u : V}
    (hu : IsCyclotomic u.1) {ψ : V → ℂ_[p]} (hψ : ψ ∈ characters ℂ_[p] V) (h0 : HasWeight ψ 0) :
    ψ u = 0 := by
  have hz : Continuous (GaussFieldAbelConverse.zc p) := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
  have hχ (s) : L0.chi p s ≠ 0 := ((padicCyclotomicChar s).isUnit.map (GaussFieldAbelConverse.zc p)).ne_zero
  have hfin : (Set.range fun d : π.ker => ψ (MulAut.conjNormal d u)).Finite := by
    refine ((IsLocallyConstant.iff_eventually_eq _).2 fun d => ?_).range_finite
    filter_upwards [(hV.preimage (f := (· * d⁻¹)) (by fun_prop)).mem_nhds (x := d) (by simp)] with d' hd'
    refine add_right_cancel (b := ψ ⟨_, hd'⟩) ?_
    rw [← hψ.2, add_comm, ← hψ.2]
    exact congrArg ψ (Subtype.ext (by simp [mul_assoc]))
  let f (s : padicAbsGaloisGroup p) := s • ψ u / L0.chi p s
  have hf : Tendsto (fun e => f (π e)) (𝓝 1) (𝓝 (ψ u)) :=
    (((continuous_id.smul continuous_const).div (hz.comp padicCyclotomicChar_cont) hχ).comp
      (continuous_subtype_val.comp hc)).tendsto' _ _
        (by simpa [-one_smul] using! one_smul (padicAbsGaloisGroup p) (ψ u))
  obtain ⟨U, hU, h0⟩ := h0
  have h : ∀ᶠ e in 𝓝 (1 : E), f (π e) = ψ u := by
    filter_upwards [hu, hU.mem_nhds U.one_mem, hf.eventually_mem
      ((hfin.inter_of_left {ψ u}ᶜ).isClosed.compl_mem_nhds fun h => h.2 rfl)] with e ⟨d, hd⟩ he hn
    refine by_contra fun hne => hn ⟨⟨d⁻¹, ?_⟩, hne⟩
    obtain ⟨hy, h⟩ := h0 e he u (MulAut.conjNormal e u.1) rfl
    have ht : Tendsto (fun m => MulAut.conjNormal d⁻¹ u ^ (padicCyclotomicChar (π e).1).val.appr m) atTop
        (𝓝 ⟨_, hy⟩) := by
      rw [tendsto_subtype_rng]
      simp only [Subgroup.coe_pow, MulAut.conjNormal_apply, conj_pow]
      simpa only [mul_assoc, inv_inv, inv_mul_cancel, mul_one, inv_mul_cancel_left] using
        (hd.const_mul d⁻¹).mul_const d
    rw [zpow_zero, one_mul] at h
    rw [eq_div_iff (hχ _), ← h, mul_comm]
    refine tendsto_nhds_unique (((hz.tendsto _).comp (tendsto_appr _)).mul_const _) ?_
    simpa only [Function.comp_def, character_pow hψ, map_natCast] using (hψ.1.tendsto _).comp ht
  obtain ⟨W, hW, hWo, hW1⟩ := mem_nhds_iff.1 (ho.image_mem_nhds h)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hWo (by simpa using hW1)
  refine (DeRham.axSenTate p).twisted N.toOpenSubgroup (-1) _ (by decide) fun s hs => ?_
  obtain ⟨e, he, rfl⟩ := hW (hN hs)
  rw [Algebra.smul_def, zpow_neg_one, map_inv₀, inv_mul_eq_div]
  exact he

theorem weightOne_of_embedding [TotallyDisconnectedSpace E] {j : E' →* E} (hj : Continuous j)
    (hπ : ∀ e, (π (j e)).1 = (π' e).1) (hG : CharactersLift p π.ker) (hW : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π) (y : π'.ker)
    (hp : IsProP p (kerMap hπ y)) (h1 : kerMap hπ y ≠ 1) (hy : IsCyclotomic (kerMap hπ y)) :
    CharacterOnH2FromWeights.W1E p π' := by
  obtain ⟨V, n, hn, φ, hφ, h0⟩ := hG.exists_ne_zero hp h1
  obtain ⟨ψ, ⟨hψ, k, U, hk, hU⟩, hne⟩ := Set.not_subset.1 fun h =>
    h0 ((Submodule.span_le (p := LinearMap.ker (LinearMap.proj (R := ℂ_[p])
      (φ := fun _ : V.toSubgroup => ℂ_[p]) ⟨_, hn⟩))).2 h (hW _ V.isOpen φ hφ))
  obtain rfl | rfl := hk
  · exact (hne (IsCyclotomic.eq_zero hc ho V.isOpen (u := ⟨_, hn⟩) (hy.pow n) hψ ⟨U, hU⟩)).elim
  have hk : Continuous (kerMap hπ) := (hj.comp continuous_subtype_val).subtype_mk _
  let i := (kerMap hπ).subgroupComap V.toSubgroup
  obtain ⟨U', hU', h⟩ := HasWeight.comp hj hπ (ψ := ψ) ⟨U, hU⟩ (V.isOpen.preimage hk) i fun _ => rfl
  refine ⟨_, ψ ∘ i, U', V.isOpen.preimage hk, hU', fun h => hne ?_,
    comp_mem_characters (R := ℂ_[p]) hψ ((hk.comp continuous_subtype_val).subtype_mk _),
    by simpa only [zpow_one] using h⟩
  refine (congrArg ψ (Subtype.ext ?_)).trans (congrFun h ⟨y ^ n, by rwa [Subgroup.mem_comap, map_pow]⟩)
  exact (map_pow (kerMap hπ) y n).symm

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Vertex
