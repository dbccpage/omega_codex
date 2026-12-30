import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Basic
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Classes
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingExists
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.SurfaceGroups.ProfiniteMaps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.ProTwo
open AbsoluteGrothendieck Filter Topology Multiplicative Weights.Filling
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll)

variable {p : ℕ} [hp : Fact p.Prime]

section groups
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] {g n : ℕ} {a b : Fin g → G} {c : Fin n → G}

theorem exists_lift (h : PreAll a b c) (χ : G →* Multiplicative (ZMod p)) (hχ : IsLocallyConstant χ)
    (hc : ∀ i, χ (c i) = 1) :
    ∃ f : G →* Multiplicative ℤ_[p], Continuous f ∧ (∀ i, f (c i) = 1) ∧ f.ker ≤ χ.ker := by
  have : T2Space (Multiplicative ℤ_[p]) := inferInstanceAs (T2Space ℤ_[p])
  let lift (x : G) := ofAdd ((χ x).toAdd.val : ℤ_[p])
  obtain ⟨f, hf, ha, hb, h1⟩ := ClosedProfiniteNodalTheorem.ProfiniteSurfaceGroups.exists_continuous_hom_of_rel_eq_one h (a := lift ∘ a) (b := lift ∘ b) (ξ := fun _ => 1)
    (by simp [CuspedSurfaceGroupWeights.rel])
  let r := (PadicInt.toZMod (p := p)).toAddMonoidHom.toMultiplicative
  have hr : IsLocallyConstant (PadicInt.toZMod (p := p)) :=
    (IsLocallyConstant.iff_exists_open _).2 fun x => ⟨Metric.ball x 1, Metric.isOpen_ball, by simp,
      fun z hz => by
        obtain ⟨w, hw⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 (mem_ball_iff_norm.1 hz)
        simpa [sub_eq_zero] using congrArg PadicInt.toZMod hw⟩
  have reduce (x) : r (lift x) = χ x :=
    (map_natCast PadicInt.toZMod _).trans (ZMod.natCast_zmod_val _)
  have : r.comp f = χ := (h.2 _ (χ ∘ a) (χ ∘ b) (fun _ => 1) (by simp [CuspedSurfaceGroupWeights.rel])).unique
    ⟨hr.comp_continuous hf, by simp [ha, hb, h1, reduce]⟩ ⟨hχ, by simp [hc]⟩
  exact ⟨f, hf, h1, fun x (hx : f x = 1) => by simp [← this, hx]⟩

theorem exists_character {y : G} (hy : IsProP p y) (h1 : y ≠ 1)
    (hc : ∀ i d, y ∉ procyclicClosure (d * c i * d⁻¹)) :
    ∃ (U : Subgroup G) (hU : y ∈ U) (χ : U →* Multiplicative (ZMod p)), IsOpen (U : Set G) ∧
      IsLocallyConstant χ ∧ cuspElements c U ⊆ χ.ker ∧ χ ⟨y, hU⟩ ≠ 1 := by
  have near (i) : ∀ᶠ x in 𝓝 y, ∀ d ∈ Set.univ, d⁻¹ * x * d ∉ procyclicClosure (c i) :=
    isCompact_univ.eventually_forall_of_forall_eventually fun d _ =>
      ((isClosed_procyclicClosure _).isOpen_compl.preimage (f := fun z : G × G => z.2⁻¹ * z.1 * z.2)
        (by fun_prop)).mem_nhds (mt mem_procyclicClosure_conj.2 (hc i d))
  obtain ⟨N, hN⟩ := exists_openNormal (((continuous_const_mul y).tendsto' 1 y (mul_one y)).eventually
    ((eventually_ne_nhds h1).and (eventually_all.2 near)))
  let q := QuotientGroup.mk' N.toSubgroup
  let Z := Subgroup.zpowers (q y)
  let z : Z := ⟨_, Subgroup.mem_zpowers _⟩
  have generates (x : Z) : x ∈ Subgroup.zpowers z := x.2.imp fun _ h => Subtype.ext h
  obtain ⟨m, hm⟩ := hy.exists_pow_mem N.isOpen
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).1
    (orderOf_dvd_of_pow_eq_one (x := z) (Subtype.ext ((QuotientGroup.eq_one_iff _).2 hm)))
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact (hN y⁻¹ (inv_mem ((QuotientGroup.eq_one_iff _).1
      (congrArg Subtype.val (orderOf_eq_one_iff.1 hk))))).1 (mul_inv_cancel y)
  obtain ⟨χ, hχ⟩ : ∃ χ : Z →* Multiplicative (ZMod p), χ z = ofAdd 1 :=
    ⟨_, monoidHomOfForallMemZpowers_apply_gen generates (by simpa [hk] using dvd_pow_self p hk0)⟩
  refine ⟨Z.comap q, z.2, χ.comp (q.subgroupComap Z), isLocallyConstant_mk N Z.carrier,
    (IsLocallyConstant.desc (q.subgroupComap Z) _ ((isLocallyConstant_mk N).comp_continuous
      continuous_subtype_val) Subtype.val_injective).comp χ, ?_, hχ.trans_ne (by simp)⟩
  rintro u ⟨i, d, hu⟩
  obtain ⟨j, hj : z ^ j = _⟩ := mem_powers_iff_mem_zpowers.2 (generates (q.subgroupComap Z u))
  suffices p ∣ j by simpa [← hj, hχ, ← ofAdd_nsmul, ZMod.natCast_eq_zero_iff]
  by_contra hj'
  obtain ⟨r, hr⟩ := exists_pow_eq_self_of_coprime (x := z) (n := j)
    (hk ▸ (hp.out.coprime_iff_not_dvd.2 hj').symm.pow_right k)
  refine (hN (y⁻¹ * u.1 ^ r) (QuotientGroup.eq.1 (congrArg Subtype.val (hj ▸ hr)).symm)).2 i d trivial ?_
  rw [mul_inv_cancel_left]
  exact mem_procyclicClosure_conj.1 (pow_mem hu r)

theorem exists_hom (h : PreAll a b c) (hg : 2 < 2 * g + n) {y : G} (hy : IsProP p y) (h1 : y ≠ 1)
    (hc : ∀ i d, y ∉ procyclicClosure (d * c i * d⁻¹)) :
    ∃ (U : Subgroup G) (hU : y ∈ U) (f : U →* Multiplicative ℤ_[p]), IsOpen (U : Set G) ∧
      Continuous f ∧ cuspElements c U ⊆ f.ker ∧ f ⟨y, hU⟩ ≠ 1 := by
  obtain ⟨U, hyU, χ, hU, hχ, hcusp, hne⟩ := exists_character hy h1 hc
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  obtain ⟨g', m, a', b', z, h', hz⟩ : ∃ (g' m : ℕ) (a' b' : Fin g' → U) (z : Fin m → U),
      PreAll a' b' z ∧ ∀ M : Subgroup U, M.Normal → IsClosed (M : Set U) →
        (cuspElements c U ⊆ M ↔ ∀ j, z j ∈ M) := by
    obtain rfl | hn := n.eq_zero_or_pos
    · obtain ⟨a', b', h', -⟩ := ProfiniteSurfaceLocalTheorem.OpenSubgroupType.openSubgroupIsSurfaceGroup_of_hasType CurveGroupType.openSubgroupHasType_holds G g a b U (by omega)
        (Subsingleton.elim c (ClosedSurfaceTowers.nil G) ▸ h) hU
      exact ⟨_, 0, a', b', _, h', by simp [cuspElements]⟩
    obtain ⟨m, base, t, hl⟩ := ProfiniteSurfaceGroupLocal.ProPQuotientSignature.exists_lst_of_isOpen (x := c) hU
    obtain ⟨g', a', b', z, hz, h', -⟩ := CurveGroupType.openSubgroupHasType_holds G g n a b c U m base t hn h hU hl
    exact ⟨g', m, a', b', z, h', fun M _ => cuspElements_subset_iff hU hl hz M⟩
  obtain ⟨f, hf, h0, hker⟩ :=
    exists_lift h' χ hχ ((hz χ.ker inferInstance (hχ.isClosed_fiber 1)).1 hcusp)
  exact ⟨U, hyU, f, hU, hf,
    (hz f.ker inferInstance ((isClosed_singleton (x := (0 : ℤ_[p]))).preimage hf)).2 h0,
    fun h => hne (hker h)⟩

end groups

theorem exists_pow_class {K : Type} [Field K] [NumberField K] {X : Extension K} (hX : X.IsHyperbolic)
    {y : X.Δ} (hy : IsProP p y) (h1 : y ≠ 1) (hc : (y : X.E) ∉ X.cuspidal) :
    ∃ R : OpenSubgroup X.E, ∀ Y : X.Level, Y.R ≤ R →
      ∃ (k : ℕ) (x : Y.proj.ker) (f : Y.H1 p), x.1.1 = (y : X.E) ^ k ∧ f.1 x ≠ 0 := by
  obtain ⟨g, n, hg, a, b, c, h, hI⟩ := hX.type
  simp only [IsSurfacePresentation, funext_iff] at h
  obtain ⟨U, hyU, f, hU, hf, hcusp, hne⟩ := exists_hom (a := a) (b := b) (c := c) h hg hy h1
    fun i d h => hc ⟨_, hI.ge ⟨i, d, rfl⟩, coe_mem_procyclicClosure.2 h⟩
  obtain ⟨Y₀, hY₀⟩ := X.exists_level_geom ⟨U, hU⟩
  refine ⟨Y₀.R, fun Y hY => ?_⟩
  obtain ⟨m, hm⟩ := (isProP_coe.2 hy).exists_pow_mem Y.R.isOpen
  let i (x : Y.proj.ker) : U := ⟨⟨x.1.1, (Y.mem_ker_proj _).1 x.2⟩, (hY₀ _).1 (hY x.1.2)⟩
  refine ⟨p ^ m, ⟨⟨_, hm⟩, (Y.mem_ker_proj _).2 (pow_mem y.2 _)⟩,
    ⟨fun x => ((f (i x)).toAdd : ℤ_[p]), continuous_subtype_val.comp (hf.comp (f := i) (by fun_prop)),
      fun x x' => congrArg Subtype.val (f.map_mul (i x) (i x')), ?_⟩, rfl, ?_⟩
  · rintro x ⟨I, hxI, hx⟩
    obtain ⟨j, d, rfl⟩ := hI.le hxI
    exact congrArg Subtype.val (@hcusp (i x) ⟨j, d, coe_mem_procyclicClosure.1 hx⟩ : f (i x) = 1)
  · change (((f (⟨y, hyU⟩ ^ p ^ m)).toAdd : ℤ_[p]) : ℚ_[p]) ≠ 0
    rw [map_pow]
    simpa [hp.out.ne_zero] using hne

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.ProTwo
