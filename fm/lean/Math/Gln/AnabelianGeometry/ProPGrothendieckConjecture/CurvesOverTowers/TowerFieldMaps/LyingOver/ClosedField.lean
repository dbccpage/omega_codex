import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.TowerFieldMaps.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.InertiaGroups.Decomposition.SmallElements

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.Birational₂ ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves IntermediateField Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p n : ℕ} [hp : Fact p.Prime]
structure tbM (n : ℕ) (X : HyperbolicCurve) {Z : ClosedCurveField p} (A : CurveWithCusps Z) (ω : X.Ω ≃+* Z.Ω) (ι : X.G →* Z.Au) : Prop where
  i : ∀ g x, ι g (ω x) = ω (g x)
  c : ∀ x, ω x ∈ Z.ConstantField₃ ↔ IsAlgebraic X.L x
  hy : A.IsHyperbolic₂
  j : A.J = (Ge X.F).map ι
  k : A.K = X.T.fixingSubgroup.map ι
  nm : ∀ g, A.NormalisesGroupAndCusps (ι g)
  sn : Birational₂.IsSubnormalUpToFiniteIndex n (Z.res.comp ι).range
  nr : HyperbolicCurves.HoldsNearIdentity₃ Z fun s => Z.res s ∈ (Z.res.comp ι).range → s ∈ ι.range
  af : X.IsAffineCurve → A.C.Nonempty
def tbR {G G' P P' : Type} [Group G] [Group G'] [Group P] [Group P'] (r : G →* P) (r' : G' →* P') (α : P ≃* P') : Subgroup (G × G') := ((α.toMonoidHom.comp r).comp (.fst _ _)).eqLocus (r'.comp (.snd _ _))
variable {X Y : HyperbolicCurve} {Z Z' : ClosedCurveField p} {A : CurveWithCusps Z} {A' : CurveWithCusps Z'} {ω ω' ι ι'} (M : tbM n X A ω ι) (M' : tbM n Y A' ω' ι') {r : X.G →* X.P} {r' : Y.G →* Y.P}
def isSurjectiveRestrictionHom (X : HyperbolicCurve) (r : X.G →* X.P) : Prop := Continuous r ∧ Function.Surjective r ∧ ∀ g (z : X.T), (r g z).1 = g z
theorem exists_isSurjectiveRestrictionHom (X : HyperbolicCurve) : ∃ r, isSurjectiveRestrictionHom X r :=
  have := (f_p0 X).1
  have := isGalois_of_isAlgClosed_of_charZero X.F
  ⟨AlgEquiv.restrictNormalHom X.T, InfiniteGalois.restrictNormalHom_continuous _, AlgEquiv.restrictNormalHom_surjective _, fun g z => g.restrictNormal_commutes X.T z⟩
theorem Fx_restriction_iff_mem_Ge (q : isSurjectiveRestrictionHom X r) (g) : X.FixesConstants₄ (r g) ↔ g ∈ Ge X.F := ⟨fun h => (mem_Ge_iff_fixes_algebraic _ _).2 fun x m => (q.2.2 g ⟨x, (f_p0 X).2 x (mem_algebraicClosure_iff.2 m)⟩).symm.trans (congrArg Subtype.val (h _ m)),
  fun h z m => Subtype.ext ((q.2.2 g z).trans ((mem_Ge_iff_fixes_algebraic _ _).1 h _ m))⟩
theorem restrictionHom_eq_one_iff_mem_fixingSubgroup (q : isSurjectiveRestrictionHom X r) (g) : r g = 1 ↔ g ∈ X.T.fixingSubgroup := ⟨fun h x => (q.2.2 g x).symm.trans (by rw [h]; rfl), fun h => AlgEquiv.ext fun z => Subtype.ext ((q.2.2 g z).trans (h z))⟩
include M
theorem lyingOver_hom_injective : Function.Injective ι := fun a b e => AlgEquiv.ext fun x => ω.injective (by rw [← M.i, e, M.i])
theorem near_of_eventually_nhds_one {P : X.G → Prop} (h : ∀ᶠ g in 𝓝 1, P g) : HyperbolicCurves.HoldsNearIdentity₃ Z fun s => ∀ g, ι g = s → P g := (hs_fin h).elim fun T b => ⟨ω '' T, T.finite_toSet.image _, by
  rintro _ m g rfl; exact b g fun x o => ω.injective ((M.i g x).symm.trans (mem_Fx_iff_forall_apply_eq.1 m _ ⟨x, o, rfl⟩))⟩
theorem lyingOver_hom_eventually_apply_eq (g : X.G) (y) : ∀ᶠ s in 𝓝 g, ι s y = ι g y := by
  obtain ⟨x, rfl⟩ := ω.surjective y
  exact (RestrictedRamification.eventually_algEquiv_apply_eq₃ g x).mono fun s e => by rw [M.i, M.i, e]
theorem continuous_res_comp_lyingOver_hom : Continuous (Z.res.comp ι) := RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ _ fun g a => (lyingOver_hom_eventually_apply_eq M g (Z.c a)).mono fun s e => Z.c.injective ((c_res_eq_apply_c (ι s) a).trans (e.trans (c_res_eq_apply_c (ι g) a).symm))
theorem exists_ringEquiv_constants_compatible : ∃ e : Qb p ≃+* X.kb, ∀ a, ω (e a) = Z.c a :=
  ⟨.ofBijective ((ω.symm.toRingHom.comp Z.c).codRestrict X.kb fun a => mem_algebraicClosure_iff.2 ((M.c _).1 ⟨a, (ω.apply_symm_apply _).symm⟩))
    ⟨RingHom.injective _, fun x => ((M.c x).2 (mem_algebraicClosure_iff.1 x.2)).imp fun _ e => Subtype.ext (ω.symm_apply_eq.2 e)⟩, fun _ => ω.apply_symm_apply _⟩
include M'
theorem lyingOver_hf (q : isSurjectiveRestrictionHom X r) (q' : isSurjectiveRestrictionHom Y r') (α : X.P ≃ₜ* Y.P) (k : ∀ g, Y.FixesConstants₄ (α g) ↔ X.FixesConstants₄ g) {R} (h : ∀ s s', (s, s') ∈ R ↔ ∃ g g', α (r g) = r' g' ∧ ι g = s ∧ ι' g' = s') : A.IsHalfIsomorphismGraph A' n R := by
  have su : ∀ g, ∃ s', (ι g, s') ∈ R := fun g => (q'.2.1 (α (r g))).elim fun g' e => ⟨_, (h _ _).2 ⟨g, g', e.symm, rfl, rfl⟩⟩
  have := isGalois_of_isAlgClosed_of_charZero Y.F
  refine ⟨M.hy, fun ⟨s, s'⟩ m => ?_, fun s => ?_, fun s m => (M.j.le m).elim fun g e => e.2 ▸ su g, ?_, nearOne_mono M.nr fun s a ⟨g, m, e⟩ => ?_, fun y a => ?_⟩
  · obtain ⟨g, g', e, rfl, rfl⟩ := (h _ _).1 m
    refine ⟨M.nm g, fun o => ?_⟩
    have : g ∈ Ge X.F := (mem_Ge_iff_fixes_algebraic _ _).2 fun x a => ω.injective ((M.i g x).symm.trans (mem_Fx_iff_forall_apply_eq.1 (res_eq_one_iff_fixes_Cs.1 o) _ ((M.c x).2 a)))
    exact ⟨M.j.ge ⟨g, this, rfl⟩, M'.j.ge ⟨g', (Fx_restriction_iff_mem_Ge q' g').1 (e ▸ (k _).2 ((Fx_restriction_iff_mem_Ge q g).2 this)), rfl⟩⟩
  · rw [h, M.k]
    exact ⟨fun ⟨g, g', e, a, b⟩ => ⟨g, (restrictionHom_eq_one_iff_mem_fixingSubgroup q g).1 (α.injective (by rw [e, lyingOver_hom_injective M' (b.trans ι'.map_one.symm), map_one, map_one])), a⟩,
      fun ⟨g, a, b⟩ => ⟨g, 1, by rw [(restrictionHom_eq_one_iff_mem_fixingSubgroup q g).2 a, map_one, map_one], b, map_one _⟩⟩
  · convert M.sn using 1
    exact Subgroup.ext fun σ => ⟨fun ⟨s, m, e⟩ => ((h s.1 s.2).1 m).imp fun g ⟨_, _, a, _⟩ => (congrArg Z.res a).trans e, fun ⟨g, e⟩ => (su g).elim fun _ m => ⟨_, m, e⟩⟩
  · obtain ⟨u, -, -, b, -⟩ := (h g.1 g.2).1 m
    obtain ⟨u, rfl⟩ := a ⟨u, (congrArg Z.res b).trans e⟩
    exact su u
  obtain ⟨y, rfl⟩ := ω'.surjective y
  have m : y ∈ Y.T := InfiniteGalois.fixedField_fixingSubgroup Y.T ▸ (mem_fixedField_iff _ _).2 fun g o => ω'.injective ((M'.i g y).symm.trans (a _ (M'.k.ge ⟨g, o, rfl⟩)))
  refine nearOne_mono (near_of_eventually_nhds_one M (((α.continuous.comp q.1).tendsto' 1 1 (by simp)).eventually (RestrictedRamification.eventually_algEquiv_apply_eq₃ (1 : Y.P) ⟨y, m⟩))) fun s b s' o => ?_
  obtain ⟨g, g', e, c, rfl⟩ := (h _ _).1 o
  exact (M'.i g' y).trans (congrArg ω' ((q'.2.2 g' ⟨y, m⟩).symm.trans (congrArg Subtype.val ((DFunLike.congr_fun e _).symm.trans (b g c)))))
theorem exists_lyingOver_of_hasTameConstantExtension (ta : TA) (p2 : p ≠ 2) (α : X.P ≃ₜ* Y.P) (af : X.IsAffineCurve) (nt : HasTameConstantExtension p X.F) (k : ∀ g, Y.FixesConstants₄ (α g) ↔ X.FixesConstants₄ g) : ∃ τ, LiesOverNearOne α τ := by
  obtain ⟨r, q⟩ := exists_isSurjectiveRestrictionHom X
  obtain ⟨r', q'⟩ := exists_isSurjectiveRestrictionHom Y
  have := isGalois_of_isAlgClosed_of_charZero X.F
  have := isGalois_of_isAlgClosed_of_charZero Y.F
  have : T2Space X.P := krullTopology_t2
  have : T2Space Y.P := krullTopology_t2
  have : CompactSpace X.P := q.2.1.compactSpace q.1
  have : T2Space (padicAbsGaloisGroup p) := krullTopology_t2
  obtain ⟨R, h⟩ : ∃ R : Subgroup (Z.Au × Z'.Au), ∀ s s', (s, s') ∈ R ↔ ∃ g g', α (r g) = r' g' ∧ ι g = s ∧ ι' g' = s' :=
    ⟨(tbR r r' α.toMulEquiv).map (ι.prodMap ι'), fun s s' => ⟨fun ⟨g, a, b⟩ => ⟨g.1, g.2, a, Prod.mk.inj b⟩, fun ⟨g, g', a, b⟩ => ⟨(g, g'), a, Prod.ext b.1 b.2⟩⟩⟩
  obtain ⟨τ, S, f, t⟩ := ta p Z p2 A Z' A' n R ⟨lyingOver_hf M M' q q' α k h, lyingOver_hf M' M q' q α.symm (fun g => by simpa using (k (α.symm g)).symm) fun s' s =>
    (Subgroup.mem_map_iff_mem (x := (s, s')) MulEquiv.prodComm.injective).trans ((h s s').trans ⟨fun ⟨g, g', a, b, c⟩ => ⟨g', g, α.symm_apply_eq.2 a.symm, c, b⟩, fun ⟨g', g, a, b, c⟩ => ⟨g, g', (α.symm_apply_eq.1 a).symm, c, b⟩⟩), by
      convert ((isClosed_eq ((α.continuous.comp q.1).comp continuous_fst) (q'.1.comp continuous_snd)).isCompact.image ((continuous_res_comp_lyingOver_hom M).prodMap (continuous_res_comp_lyingOver_hom M'))).isClosed using 1
      refine Set.ext fun σ => ⟨fun ⟨⟨s, s'⟩, m, e⟩ => ?_, fun ⟨g, a, e⟩ => ⟨_, (h _ _).2 ⟨g.1, g.2, a, rfl, rfl⟩, e⟩⟩
      obtain ⟨g, g', a, rfl, rfl⟩ := (h _ _).1 m
      exact ⟨(g, g'), a, e⟩, by
      by_contra! o
      obtain ⟨m, a, b⟩ := nt
      refine b (.of_splits_map (algebraMap X.F X.Ω) (IsAlgClosed.splits _) fun z v => (InfiniteGalois.mem_range_algebraMap_iff_fixed z).2 fun g => ω.injective ?_)
      have v : z ^ m = p := by simpa [sub_eq_zero] using (Polynomial.mem_roots'.1 v).2
      obtain ⟨y, e⟩ := (M.c z).2 (.of_pow (n := m) (Nat.pos_of_ne_zero fun e => a (e ▸ dvd_zero p)) (v ▸ isAlgebraic_natCast _))
      obtain ⟨g', e'⟩ := q'.2.1 (α (r g))
      rw [← M.i, ← e, ← c_res_eq_apply_c, o _ ((h _ _).2 ⟨g, g', e'.symm, rfl, rfl⟩) m y a (Z.c.injective (by rw [map_pow, e, ← map_pow, v, map_natCast, map_natCast]))]⟩ (M.af af)
  obtain ⟨e, he⟩ := exists_ringEquiv_constants_compatible M
  obtain ⟨e', he'⟩ := exists_ringEquiv_constants_compatible M'
  obtain ⟨U, hU⟩ := exists_openSubgroup_of_eventually_nhds_one₂ ((eventually_all_finite f).2 fun y _ => lyingOver_hom_eventually_apply_eq M 1 y)
  refine ⟨e.symm.trans (τ.toRingEquiv.trans e'), mem_of_superset ((hs_map r q.1 (by rw [r.range_eq_top.2 q.2.1]; exact isOpen_univ) _ U.isOpen).mem_nhds (one_mem _)) ?_⟩
  rintro _ ⟨g, m, rfl⟩ a b x y u v w
  obtain ⟨g', o⟩ := q'.2.1 (α (r g))
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  obtain rfl : Z.res (ι g) a = b := Z.c.injective (by rw [c_res_eq_apply_c, ← he, ← he, M.i, ← u, ← q.2.2, w])
  refine ω'.injective ?_
  simp only [RingEquiv.trans_apply, e.symm_apply_apply] at v ⊢
  rw [← o, q'.2.2, v, ← M'.i, he', he', ← c_res_eq_apply_c, t _ (mem_Fx_iff_forall_apply_eq.2 (by simpa using hU g m)) _ ((h _ _).2 ⟨g, g', o.symm, rfl, rfl⟩)]
  simp
end ProPGrothendieck.CurvesOverTowers
