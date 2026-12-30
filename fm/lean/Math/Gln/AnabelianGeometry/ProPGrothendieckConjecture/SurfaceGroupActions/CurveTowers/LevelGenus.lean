import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CompleteCurveCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.AbsoluteGaloisSurjection

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CurveSurfaceGroup ProPGrothendieck.SurfaceActionWeightCriterion
section
variable {p : ℕ} [Fact p.Prime] {k M Ω : Type} [Field k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω] [Algebra k Ω] [IsScalarTower k M Ω]
theorem exists_place_stable_of_ine [IsGalois M Ω] {L : Type} [Field L] [Algebra k L] (ι : L →ₐ[k] Ω) (h : ∀ m, ∃ z, ι z = algebraMap M Ω m) {V : Place k M} {O δ} (w : Ine V O δ)
    {τ : L → L} (t : ∀ z, ι (τ z) = δ (ι z)) : ∃ P : Place k L, ∀ z, z ∈ P.1 ↔ τ z ∈ P.1 := by
  obtain ⟨O', u⟩ := (exists_ine_iff_exists_stable_place δ).1 ⟨V, O, w⟩
  refine ⟨⟨O'.1.comap (ι : L →+* Ω), fun c => ?_, fun e => O'.2.2 (valuationSubring_eq_top_of_isAlgebraic (A := M) _ fun m => ?_)⟩, fun z => ?_⟩
  · show ι _ ∈ O'.1
    rw [ι.commutes]; exact O'.2.1 c
  · obtain ⟨z, o⟩ := h m
    exact o ▸ (e ▸ trivial : z ∈ O'.1.comap (ι : L →+* Ω))
  · show ι _ ∈ O'.1 ↔ ι _ ∈ O'.1
    rw [t]; exact u _
variable [CharZero k] [IsAlgClosed k] [IsAlgClosure M Ω]
theorem mem_unramified_proP_kernel_of_fixes_cover (hι : Nonempty (k →+* PadicAlgCl p)) (Y : ClosedProPSurfaceGroup p) (T : BranchedGaloisCover k Y.Q) (hF : T.IsFreeOnPlacesWithGenus Y.g) (ι : T.KK →ₐ[k] Ω) (h : ∀ m, ∃ z ∈ fx k T.af ⊤, ι z = algebraMap M Ω m)
    (h1 : ∀ γ : Ω ≃ₐ[M] Ω, ∃ τ : RingAut T.KK, ∀ z, ι (τ z) = γ (ι z)) (h2 : ∀ d, ∃ γ : Ω ≃ₐ[M] Ω, ∀ z, ι (T.af d z) = γ (ι z))
    (γ : Ω ≃ₐ[M] Ω) (o : ∀ z, γ (ι z) = ι z) : FixesMaxProPUnramifiedExtension p (∅ : Finset (Place k M)) γ := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsGalois M Ω := {}
  have := IsAlgClosure.isAlgClosed M (K := Ω)
  let _ : Algebra (fx k T.af ⊤) Ω := (ι.comp (fx k T.af ⊤).val).toRingHom.toAlgebra
  have : IsScalarTower k (fx k T.af ⊤) Ω := .of_algebraMap_eq fun c => ((ι.comp (fx k T.af ⊤).val).commutes c).symm
  have : Algebra.IsAlgebraic (fx k T.af ⊤) Ω := ⟨fun z => by
    have := (isAlgebraic_intermediateField_of_algebraMap_mem (A := M) ((fx k T.af ⊤).map ι) h).isIntegral.isIntegral z
    exact (this.map_of_comp_eq ((fx k T.af ⊤).equivMap ι).symm.toRingEquiv.toRingHom (RingHom.id Ω) (RingHom.ext fun y =>
      congrArg Subtype.val (((fx k T.af ⊤).equivMap ι).apply_symm_apply y))).isAlgebraic⟩
  obtain ⟨_, -⟩ := isGalois_and_compactSpace_of_isAlgClosed (fx k T.af ⊤) Ω
  let r : (Ω ≃ₐ[fx k T.af ⊤] Ω) →* Ω ≃ₐ[M] Ω := .mk' (fun g => .ofRingEquiv (f := g.toRingEquiv) fun m => by
    obtain ⟨z, a, b⟩ := h m
    exact b ▸ g.commutes ⟨z, a⟩) fun _ _ => rfl
  have ex : ∀ g : Ω ≃ₐ[fx k T.af ⊤] Ω, ∃ d, ∀ z, ι (T.af d z) = g (ι z) := fun g => by
    obtain ⟨τ, t⟩ := h1 (r g)
    obtain ⟨d, -, rfl⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 ⊤ isClosed_univ τ fun z a => ι.injective ((t z).trans (g.commutes ⟨z, (tower_mem_fixedField_iff T ⊤ z).2 a⟩))
    exact ⟨d, t⟩
  choose f hf using ex
  have un : ∀ g d, (∀ z, ι (T.af d z) = g (ι z)) → f g = d := fun g d a => T.inj (RingEquiv.ext fun z => ι.injective ((hf g z).trans (a z).symm))
  let π : (Ω ≃ₐ[fx k T.af ⊤] Ω) →* Y.Q := .mk' f fun a b => un _ _ fun z => by rw [map_mul, RingAut.mul_apply, hf, hf]; rfl
  have c : Continuous π := continuous_of_isLocallyConstant_action T.inj T.lin.2 f fun z => IsLocallyConstant.desc _ ι (by
    convert isLocallyConstant_orbit_map₂ (galois_toRingAut_linear_over_constants (k := k) (M := fx k T.af ⊤) (Ω := Ω)).2 (ι z) using 2
    exact hf _ z) ι.injective
  have s : Function.Surjective π := fun d => let ⟨g, a⟩ := h2 d
    ⟨.ofRingEquiv (f := g.toRingEquiv) fun y => (a y).symm.trans (congrArg ι ((tower_mem_fixedField_top_iff T y).1 y.2 d)), un _ d a⟩
  refine unramified_proP_kernel_restrict_subfield r (fun _ _ => rfl) (γ := .ofRingEquiv (f := γ.toRingEquiv) fun y => o y)
    ((genus_eq_iff_ker_le_unramifiedKernel hι hF.1 (presentation_of_isProPSurfaceGroup Y.sf) π c s fun g a => by_contra fun n => ?_).1 rfl _ (un _ 1 fun z => by rw [map_one]; exact (o z).symm))
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := π g)) (Ne.symm n)
  refine hN (a (N.toSubgroup.comap π) inferInstance (N.isOpen.preimage c) ?_ fun V O δ _ w => ?_) rfl
  · rw [Subgroup.index_comap_of_surjective _ s]
    exact Y.pro N.toOpenSubgroup
  · obtain ⟨P, u⟩ := exists_place_stable_of_ine ι (fun m => ⟨m.1, rfl⟩) w (hf δ)
    exact (hF.2 P _ u ▸ one_mem _ : f δ ∈ N.toSubgroup)
end
theorem curveTower_RK : GenusReadInGroup := by
  rintro p _ k Q _ _ _ _ _ _ _ _ _ - hι J l T af U ⟨hF, hc, ho⟩ hU
  have lin : ProfiniteSurfaceGroupLocal.Lin k af := ⟨hc, fun z => Subgroup.isOpen_mono (H₂ := (MulAction.stabilizer (RingAut T.KK) z).comap af)
    (H₁ := ((MulAction.stabilizer (RingAut T.KK) z).comap (T.af.comp l.q)).map l.O.toSubgroup.subtype)
    (by rintro _ ⟨u, a, rfl⟩; exact (DFunLike.congr_fun (ho u) z).trans a) (l.O.isOpen.isOpenMap_subtype_val _ ((T.lin.2 z).preimage l.con))⟩
  have mem := mem_fixedField_iff_of_linear_action k Q T.KK af lin
  have le : fx k af U ≤ fx k T.af ⊤ := fun z a => (tower_mem_fixedField_top_iff T z).2 fun d => by
    obtain ⟨u, rfl⟩ := l.sur d
    rw [← ho]; exact (mem U z).1 a u (hU u.2)
  obtain ⟨n, -, hn, -⟩ := (genusBasicProperties_holds k _ (fx k af U) _ hF.1).2 (IntermediateField.inclusion le) fun e => by
    obtain ⟨x, -, t, -⟩ := (finiteOrbitsTranscendenceOne_holds k _ T.KK T.af T.lin).2.2 _ hF.1
    have b : fx k af ⊤ = ⊥ := bot_unique fun z a => by
      obtain ⟨c, o⟩ := e.le ⟨⟨z, (mem U z).2 fun d _ => (mem ⊤ z).1 a d trivial⟩, rfl⟩
      exact ⟨c, congrArg Subtype.val o⟩
    have i := isIntegral_fixedField_of_linear_action k Q T.KK af lin x
    rw [b] at i
    exact t (isIntegral_trans x i).isAlgebraic
  refine ⟨n, hn, ?_⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen (Subgroup.isOpen_mono hU l.O.isOpen)).isCompact
  let bf := af.comp U.subtype
  have cl : IsClosed (bf.ker : Set U) := by
    have : (bf.ker : Set U) = ⋂ z, ((MulAction.stabilizer (RingAut T.KK) z).comap bf : Set U) :=
      Set.ext fun u => by rw [Set.mem_iInter]; exact RingEquiv.ext_iff
    exact this ▸ isClosed_iInter fun z => Subgroup.isClosed_of_isOpen _ ((lin.2 z).preimage continuous_subtype_val)
  have := totallyDisconnectedSpace_quotient_of_isClosed₄ _ cl
  have c : Continuous (QuotientGroup.mk' bf.ker) := QuotientGroup.continuous_mk
  have s := QuotientGroup.mk'_surjective bf.ker
  have kr : ∀ u, QuotientGroup.mk' bf.ker u = 1 ↔ af u = 1 := QuotientGroup.eq_one_iff
  obtain ⟨e, he⟩ : ∃ e : Fin (2 * n) → U ⧸ bf.ker, ∀ v, ∃! m : U ⧸ bf.ker →* Multiplicative ℤ_[p], Continuous m ∧ m ∘ e = v := by
    have ⟨_, _, _, _⟩ := hn
    obtain ⟨ι, ρ, r1, r2, r3, h1, h2, h3, -⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.absoluteGalois_surjective_onto_group k (fx k af U) U _ T.KK bf (fx k af U).val _ ⟨fun u => hc u, fun z => (lin.2 z).preimage continuous_subtype_val⟩
      (fun z => ⟨fun a => ⟨⟨z, (mem U z).2 fun d b => a ⟨d, b⟩⟩, rfl⟩, fun ⟨m, a⟩ d => a ▸ (mem U m).1 m.2 d d.2⟩) c s fun u => (kr u).2
    let i : T.KK →ₐ[k] AlgebraicClosure (fx k af U) := ⟨ι, fun c => r3 (algebraMap k _ c)⟩
    refine existsUnique_continuous_padicInt_character hι hn ρ r1 r2 (fun γ a => mem_unramified_proP_kernel_of_fixes_cover (M := fx k af U) hι l.Y T hF i (fun m => ⟨m.1, le m.2, r3 m⟩) (fun γ => let ⟨u, b⟩ := h1 γ; ⟨_, b⟩)
      (fun d => ?_) γ fun z => ?_) fun V O δ w => ?_
    · obtain ⟨u, rfl⟩ := l.sur d
      rw [← ho]; exact h2 ⟨u, hU u.2⟩
    · obtain ⟨u, b⟩ := h1 γ
      exact (b z).symm.trans (congrArg ι (DFunLike.congr_fun ((kr u).1 ((h3 γ u b).symm.trans a)) z))
    · obtain ⟨u, b⟩ := h1 δ
      obtain ⟨P, o⟩ := exists_place_stable_of_ine i (fun m => ⟨m.1, r3 m⟩) w b
      have := l.O.toSubgroup.quotient_finite_of_isOpen l.O.isOpen
      refine ⟨l.O.toSubgroup.index, Subgroup.index_ne_zero_of_finite, ?_⟩
      have pw : ∀ N : ℕ, ProfiniteSurfaceGroupLocal.MapsPlaceTo af (u.1 ^ N) P P := fun N => by
        induction N with
        | zero => intro z; simp
        | succ N ih => rw [pow_succ']; exact quo_mul ih o
      have t := ho ⟨_, l.O.toSubgroup.pow_index_mem u.1⟩
      rw [h3 δ u b, ← map_pow, kr]
      exact t.trans (by rw [hF.2 P (l.q ⟨_, l.O.toSubgroup.pow_index_mem u.1⟩) fun z => by rw [← t]; exact pw _ z, map_one])
  choose x hx using fun j => s (e j)
  refine ⟨x, fun v => ?_⟩
  obtain ⟨m, ⟨m1, m2⟩, un⟩ := he v
  refine ⟨m.comp _, ⟨m1.comp c, fun u a => (congrArg m ((kr u).2 a)).trans m.map_one, m2 ▸ funext fun j => congrArg m (hx j)⟩, fun t ⟨t1, t2, t3⟩ => ?_⟩
  obtain ⟨r, r1, r2⟩ := as_lift _ t c s t1 fun u a => t2 u ((kr u).1 a)
  rw [← un r ⟨r1, t3 ▸ funext fun j => (congrArg r (hx j).symm).trans (r2 _)⟩]
  exact MonoidHom.ext fun u => (r2 u).symm
end ProPGrothendieck.TowerLevels₃
