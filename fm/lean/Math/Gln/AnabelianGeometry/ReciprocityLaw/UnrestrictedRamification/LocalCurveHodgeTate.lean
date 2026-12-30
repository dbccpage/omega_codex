import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.LocalCurveModel
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.MultiplierStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part39

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
open Filter Topology Function Multiplicative Weights
open AbsoluteGrothendieck.L0 (chi)

namespace LocalCurve
variable {p : ℕ} [Fact p.Prime]

theorem comp_mem_span {A B : Type} {S : Set (B → ℂ_[p])} {T : Set (A → ℂ_[p])} {f : B → ℂ_[p]}
    (hf : f ∈ Submodule.span ℂ_[p] S) (g : A → B) (h : ∀ ψ ∈ S, ψ ∘ g ∈ T) :
    f ∘ g ∈ Submodule.span ℂ_[p] T :=
  Submodule.span_mono (Set.image_subset_iff.2 h)
    (Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ_[p] ℂ_[p] g) hf)

section compact
variable {G Q A : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group Q]
  [TopologicalSpace Q] [T2Space Q] [Group A] [TopologicalSpace A]

theorem exists_continuous_factor {h : G →* Q} (hc : Continuous h) (hs : Surjective h) {f : G →* A}
    (hf : Continuous f) (ker : h.ker ≤ f.ker) : ∃ g : Q →* A, Continuous g ∧ ∀ x, g (h x) = f x :=
  have e (x) : h.liftOfSurjective hs ⟨f, ker⟩ (h x) = f x := h.liftOfRightInverse_comp_apply _ _ _ x
  ⟨_, (hc.isClosedMap.isQuotientMap hc hs).continuous_iff.2 (hf.congr fun x => (e x).symm), e⟩

theorem exists_index_eq_pow [IsTopologicalGroup G] {f : G →* Multiplicative ℂ_[p]}
    (hf : Continuous f) {x : G} (hx : f x ≠ 1) :
    ∃ U : Subgroup G, U.Normal ∧ IsOpen (U : Set G) ∧ (∃ e, U.index = p ^ e) ∧ f.ker ≤ U ∧ x ∉ U := by
  let B := IsUltrametricDist.ball_openAddSubgroup ℂ_[p] (norm_pos_iff (a := (f x).toAdd) |>.2 hx)
  let U := B.toAddSubgroup.toSubgroup.comap f
  have ho : IsOpen (U : Set G) := B.isOpen.preimage hf
  have := U.quotient_finite_of_isOpen ho
  refine ⟨U, inferInstance, ho, IsPGroup.iff_card (G := G ⧸ U) |>.1 <|
    QuotientGroup.mk_surjective.forall.2 fun y => ?_, Subgroup.ker_le_comap _ _,
    fun h => (mem_ball_zero_iff (a := (f x).toAdd) |>.1 h).false⟩
  have hp : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have lim := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).mul_const (f y).toAdd
  rw [zero_mul] at lim
  obtain ⟨n, hn⟩ := (lim.eventually_mem B.mem_nhds_zero).exists
  exact ⟨n, (QuotientGroup.eq_one_iff (y ^ p ^ n)).2 (show (f _).toAdd ∈ B by simpa using hn)⟩

end compact

set_option maxHeartbeats 800000 in
theorem exists_proP_hodgeTate_decomposition (odd : p ≠ 2) {k : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] k] (C : FieldCurve k) (θ : PadicAlgCl p →ₐ[k] C.Ω)
    (hC : ¬ commutator (ProPGrothendieck.Ge C.F) ≤ ProPGrothendieck.MaxProPUnramifiedKernel C.F C.cusps p) :
    ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : T2Space Q) (h : ProPGrothendieck.Ge C.F →* Q),
      Continuous h ∧ Surjective h ∧ h.ker = ProPGrothendieck.NuS C.F C.cusps {p} ∧
      ∀ f : Q →* Multiplicative ℂ_[p], Continuous f → toAdd ∘ f ∈ Submodule.span ℂ_[p]
        {ψ | Continuous ψ ∧ (∀ x y, ψ (x * y) = ψ x + ψ y) ∧ ∃ m ≤ 1,
          ∀ᶠ s : C.Ω ≃ₐ[C.F] C.Ω in 𝓝 1, ∀ σ : GaloisGroup ℚ_[p], (∀ y, θ (σ y) = s (θ y)) →
            ∀ x y : ProPGrothendieck.Ge C.F, y.1 = s * x.1 * s⁻¹ → ψ (h y) = chi p σ ^ m * σ • ψ (h x)} := by
  have : IsAlgClosure k (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
  obtain ⟨Q, E, _, _, _, _, _, _, j, π, h, i, 𝓘, cj, inj, cπ, surj, exact, curve, ci, -, hj, hπ⟩ :=
    ProPGrothendieck.MotivicMarkedExtensions.exists_curve_group_presentation θ ⟨C.fg, C.trdeg, C.constants, C.algebraic, C.finite⟩ hC
  obtain ⟨κ, hκ⟩ : ∃ κ : E →* MulAut Q, ∀ e q, j (κ e q) = e * j q * e⁻¹ :=
    have : j.range.Normal := exact ▸ inferInstance
    ⟨(MulAut.congr (MonoidHom.ofInjective inj).symm).toMonoidHom.comp MulAut.conjNormal,
      fun _ _ => MonoidHom.apply_ofInjective_symm inj _⟩
  obtain ⟨r, cr, hr⟩ : ∃ r : E →* GaloisGroup ℚ_[p], Continuous r ∧ ∀ e y, r e y = π e y :=
    let ⟨r, cr, hr⟩ := ProPGrothendieck.CuspidalExtension.exists_continuous_galois_restriction₂ (L := ℚ_[p]) (L' := k) (.id (PadicAlgCl p))
      fun c => ⟨algebraMap _ k c, rfl⟩
    ⟨r.comp π, cr.comp cπ, fun _ => hr _⟩
  have ker (e) : r e = 1 ↔ e ∈ j.range := by
    simp only [← exact, MonoidHom.mem_ker, AlgEquiv.ext_iff, hr, AlgEquiv.one_apply]
  have restrict {s : C.Ω ≃ₐ[C.F] C.Ω} {σ : GaloisGroup ℚ_[p]} (hσ : ∀ y, θ (σ y) = s (θ y)) :
      r (i s) = σ :=
    AlgEquiv.ext fun y => (hr _ y).trans (θ.injective ((hπ s y).trans (hσ y).symm))
  have conj {s} {x y : ProPGrothendieck.Ge C.F} (e : y.1 = s * x.1 * s⁻¹) : h y = κ (i s) (h x) :=
    inj (by rw [hκ, hj, hj, e, map_mul, map_mul, map_inv])
  have inner (q x) : κ (j q) x = q * x * q⁻¹ := inj (by rw [hκ, map_mul, map_mul, map_inv])
  have range : k.fixingSubgroup ≤ r.range := fun σ hσ =>
    (surj (k.fixingSubgroupEquiv ⟨σ, hσ⟩)).imp fun e he =>
      AlgEquiv.ext fun y => (hr e y).trans (DFunLike.congr_fun he y)
  obtain ⟨weights, -⟩ := ProPGrothendieck.MarkedSurfaceGroups.arithmeticGroup_holds p Q E j κ r odd cj inj cr
    (Subgroup.isOpen_mono range k.fixingSubgroup_isOpen) (MonoidHom.ext fun q => (ker _).2 ⟨q, rfl⟩) hκ
    (fun e he => ((ker e).1 he).imp fun q (hq : j q = e) => hq ▸ MulEquiv.ext (inner q)) 𝓘
    ⟨k, ‹_›, C.Ω, _, _, inferInstance, C.F, C.cusps, θ, h, curve, by
      rintro s σ _ hσ ⟨e, -, he, rfl⟩
      rw [he] at hσ
      obtain ⟨q, hq⟩ := (ker (i s * e⁻¹)).1 (by rw [map_mul, restrict hσ, map_inv, mul_inv_cancel])
      exact ⟨q, fun x y hy => by
        rw [conj hy, ← inner, ← MulAut.mul_apply, ← map_mul, hq, inv_mul_cancel_right]⟩⟩
  refine ⟨Q, _, _, inferInstance, h, curve.2.1, curve.2.2.1, curve.2.2.2.1, fun f hf => ?_⟩
  refine comp_mem_span (weights ⊤ (f.comp (Subgroup.subtype _)) (hf.comp continuous_subtype_val))
    (fun q => ⟨q, trivial⟩) fun ψ ⟨hc, ha, m, hm, near⟩ =>
      ⟨hc.comp (continuous_id.subtype_mk _), fun x y => ha ⟨x, trivial⟩ ⟨y, trivial⟩, m, hm, ?_⟩
  refine ((ci.tendsto' 1 1 i.map_one).eventually near).mono fun s hs σ hσ x y hy => ?_
  obtain rfl := restrict hσ
  exact hs trivial ⟨h x, trivial⟩ ⟨h y, trivial⟩ (conj hy)

variable {K : Type} [Field K] [NumberField K] {X : Extension K} {v : Place K}
  {ι : AlgebraicClosure K →+* PadicAlgCl p}

set_option maxHeartbeats 800000 in
theorem mem_span_weights (odd : p ≠ 2) (hX : X.IsHyperbolic) (hv : v ∈ X.curvePlaces)
    (hι : Induces ι v) {f : X.Δ →* Multiplicative ℂ_[p]} (hf : Continuous f) :
    toAdd ∘ f ∈ Submodule.span ℂ_[p] {ψ | Continuous ψ ∧ (∀ x y, ψ (x * y) = ψ x + ψ y) ∧ ∃ m ≤ 1,
      ∀ᶠ z : localGroup X ι in 𝓝 1, ∀ x y : X.Δ, y.1 = z.1.1 * x * z.1.1⁻¹ →
        ψ y = chi p z.1.2 ^ m * z.1.2 • ψ x} := by
  obtain ⟨k, _, _, M, j, φ, cφ, sφ, fst, snd⟩ := exists_surjective hX hv hι
  obtain ⟨g, hg, curve⟩ := M.exists_geometric hX
  obtain ⟨-, cg, sg, kg, ⟨a, b, hab⟩, -⟩ := curve p Fact.out
  have proP := ProPGrothendieck.proSigmaKernel_singleton_eq_maxProPUnramifiedKernel M.C.F M.C.cusps (Fact.out : p.Prime)
  obtain ⟨Q, _, _, _, h, ch, sh, kh, weights⟩ := exists_proP_hodgeTate_decomposition odd M.C j fun le =>
    hab (proP.ge (Subgroup.commutator_le.1 le a trivial b trivial))
  have : CompactSpace (ProPGrothendieck.Ge M.C.F) := isCompact_iff_compactSpace.1 M.C.isClosed_geometric.isCompact
  obtain ⟨q, cq, hq⟩ := exists_continuous_factor cg sg ch <| by
    rw [kg, kh]
    exact sInf_le_sInf fun U hU => ⟨hU.1, hU.2.1, fun _ _ _ => trivial, hU.2.2.2⟩
  obtain ⟨f', cf', hf'⟩ := exists_continuous_factor ch sh (f := f.comp g) (hf.comp cg) fun x hx => by
    by_contra ne
    obtain ⟨U, normal, ho, index, le, hU⟩ := exists_index_eq_pow (f := f.comp g) (hf.comp cg) ne
    refine hU (Subgroup.mem_sInf.1 (proP.le (kh.le hx)) U ⟨normal, ho, index, fun V hV hv s hs => ?_⟩)
    exact le ((congrArg f (kg.ge (Subgroup.mem_sInf.2 fun _ h => h.2.2.2 V hV hv s hs))).trans f.map_one)
  rw [show toAdd ∘ f = (toAdd ∘ f') ∘ q from
    funext (sg.forall.2 fun x => by simp only [comp_apply, hq, hf', MonoidHom.comp_apply])]
  apply comp_mem_span (weights f' cf') q
  rintro ψ ⟨hc, ha, m, hm, near⟩
  refine ⟨hc.comp cq, fun x y => (congrArg ψ (q.map_mul x y)).trans (ha _ _), m, hm, ?_⟩
  rw [← φ.map_one, ← (MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (cφ.isClosedMap.isQuotientMap cφ sφ)).map_nhds_eq, eventually_map]
  filter_upwards [near] with s hs x y hy
  obtain ⟨x, rfl⟩ := sg x
  obtain ⟨x', hx'⟩ : ∃ x' : ProPGrothendieck.Ge M.C.F, x'.1 = s * x * s⁻¹ :=
    ⟨⟨_, M.C.normal_geometric.conj_mem _ x.2 s⟩, rfl⟩
  obtain rfl : y = g x' := Subtype.ext (by rw [hy, fst, hg, hg, hx', map_mul, map_mul, map_inv])
  rw [comp_apply, comp_apply, hq, hq]
  exact hs _ (snd s) x x' hx'

end LocalCurve

open LocalCurve in
theorem hodgeTateOfCurve : HodgeTateOfCurve := by
  intro K _ _ X hX p _ ι v odd hι hv V hV f hf
  let e := localKerEquiv X ι
  obtain ⟨Y, hY⟩ := X.exists_level_geom
    ⟨V.comap e.symm.toMulEquiv.toMonoidHom, hV.preimage e.symm.continuous⟩
  have mem (u : (localProj X ι).ker) : u.1.1.1 ∈ Y.R ↔ u ∈ V :=
    (hY (e u)).trans (iff_of_eq (congrArg (· ∈ V) (e.symm_apply_apply u)))
  let b : V →* Y.toExtension.Δ :=
    .mk' (fun u => ⟨⟨u.1.1.1.1, (mem u).2 u.2⟩, (Y.mem_ker_proj _).2 (e u).2⟩) fun _ _ => rfl
  have cb : Continuous b :=
    ((e.continuous.comp continuous_subtype_val).subtype_val.subtype_mk _).subtype_mk _
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  obtain ⟨g, cg, hg⟩ := exists_continuous_factor cb
    (fun x => ⟨⟨e.symm ⟨x.1.1, (Y.mem_ker_proj _).1 x.2⟩, (mem _).1 x.1.2⟩, rfl⟩)
    (f := .mk' (fun u => ofAdd (f u)) hf.2) hf.1 fun u hu => by
      obtain rfl : u = 1 :=
        Subtype.ext (Subtype.ext (localInclusion_injective X ι (congrArg (Y.inclusion ·.1) hu)))
      exact one_mem _
  obtain ⟨hyperbolic, w, hw, induces⟩ := exists_curvePlace hX hv Y (ι.comp Y.τ.toAlgHom.toRingHom)
    fun x hx => (congrArg (‖ι ·‖) (Y.τ.commutes x)).trans_lt (hι x hx)
  rw [show f = (toAdd ∘ g) ∘ b from funext fun u => (hg u).symm]
  refine comp_mem_span (mem_span_weights odd hyperbolic hw induces cg) b fun ψ ⟨hc, ha, m, hm, near⟩ => ?_
  obtain ⟨R, hR⟩ := (eventually_localGroup _ _).1 near
  refine ⟨⟨hc.comp cb, fun x y => ha (b x) (b y)⟩, m,
    (R.toSubgroup.map Y.inclusion).comap (localInclusion X ι), by omega,
    (Y.R.isOpen.isOpenMap_subtype_val _ R.isOpen).preimage (continuous_localInclusion X ι), ?_⟩
  rintro ⟨⟨_, σ⟩, hσ⟩ ⟨r, hr, rfl⟩ u y hy
  have hy : y.1.1.1 = r.1 * u.1.1.1.1 * r.1⁻¹ := congrArg (·.1.1) hy
  refine ⟨(mem y).1 (hy ▸ mul_mem (mul_mem r.2 ((mem u).2 u.2)) (inv_mem r.2)), ?_⟩
  rw [zpow_natCast]
  exact hR ⟨(r, σ), fun x => (congrArg ι (Y.proj_apply r x)).trans (hσ _)⟩ hr (b u) (b _)
    (Subtype.ext hy)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
