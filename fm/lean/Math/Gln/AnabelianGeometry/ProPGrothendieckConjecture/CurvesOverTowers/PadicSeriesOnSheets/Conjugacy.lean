import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.MainStatements.BoundedCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.TowerFieldMaps.LyingOver.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.OpenKernel.Characters

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.Birational₂ ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves IntermediateField Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p n : ℕ} [hp : Fact p.Prime]
theorem small_comap_conj {B : Subgroup (padicAbsGaloisGroup p)} (h : HasFewCyclicDegreePExtensions B) (σ : padicAbsGaloisGroup p) : HasFewCyclicDegreePExtensions (B.comap (MulAut.conj σ).toMonoidHom) := h.imp fun D a H => by
  have c : Continuous (MulAut.conj σ⁻¹).toMonoidHom := IsTopologicalGroup.continuous_conj σ⁻¹
  let f := (MulAut.conj σ⁻¹).toMonoidHom.subgroupComap H.toSubgroup
  have s : Function.Surjective f := MonoidHom.subgroupComap_surjective_of_surjective _ _ (MulAut.conj σ⁻¹).surjective
  exact le_trans (Set.encard_le_encard_of_injOn (t := {φ : H.comap _ c →* Multiplicative (ZMod p) | Continuous φ ∧ ∀ u : H.comap _ c, u.1 ∈ B → φ u = 1}) (f := fun φ => φ.comp f) (fun φ m => And.intro (m.1.comp ((c.comp continuous_subtype_val).subtype_mk _)) fun u o => m.2 _ (show σ * (σ⁻¹ * u.1 * σ⁻¹⁻¹) * σ⁻¹ ∈ B by simpa [mul_assoc] using o))
    fun _ _ _ _ e => (MonoidHom.cancel_right s).1 e) (a (H.comap _ c))
variable {X Y : HyperbolicCurve} {Z Z' : ClosedCurveField p} {A : CurveWithCusps Z} {A' : CurveWithCusps Z'} {ω ω' ι ι'} (M : tbM n X A ω ι) (M' : tbM n Y A' ω' ι')
include M
theorem small_range_res_and_not_isAlgClosed (sm : SmallGroupProperties) (p2 : p ≠ 2) (s : HasBoundedOrderPCharacters p X.L) : HasFewCyclicDegreePExtensions (Z.res.comp ι).range ∧ ¬ IsAlgClosed X.L := by
  obtain ⟨E, D, ⟨e⟩, s⟩ := s
  obtain ⟨m1, m2, -⟩ := sm p p2
  obtain ⟨k, hk⟩ := exists_ringEquiv_constants_compatible M
  have : IsAlgClosure E (Qb p) := ⟨inferInstance, inferInstance⟩
  obtain ⟨τ, t⟩ : ∃ τ : Qb p ≃+* Qb p, ∀ y a, Z.c a = ω (algebraMap X.L _ y) → τ a = e y := ⟨k.trans (IsAlgClosure.equivOfEquiv X.kb (Qb p) e), fun y a r =>
    (congrArg _ (Subtype.ext (ω.injective ((hk a).trans r)) : k a = algebraMap X.L X.kb y)).trans (IsAlgClosure.equivOfEquiv_algebraMap _ _ e y)⟩
  have cL : ∀ y, ∃ a, Z.c a = ω (algebraMap X.L _ y) := fun y => (M.c _).2 (isAlgebraic_algebraMap y)
  have fx : ∀ g (x : E), τ (Z.res (ι g) (τ.symm x)) = x := fun g x => by
    obtain ⟨y, rfl⟩ := e.surjective x
    obtain ⟨a, r⟩ := cL y
    rw [← t y a r, τ.symm_apply_apply, show Z.res (ι g) a = a from Z.c.injective ((c_res_eq_apply_c _ a).trans (by rw [r, M.i]; exact congrArg ω (g.commutes (algebraMap X.L X.F y))))]
  obtain ⟨f, hf⟩ : ∃ f : X.G →* padicAbsGaloisGroup p, ∀ g a, f g (τ a) = τ (Z.res (ι g) a) := ⟨.mk' (fun g => .ofRingEquiv (f := (τ.symm.trans (Z.res (ι g)).toRingEquiv).trans τ) fun y => fx g (algebraMap _ E y))
    fun a b => AlgEquiv.ext fun x => show τ (Z.res (ι (a * b)) _) = τ (Z.res (ι a) (τ.symm (τ _))) by rw [τ.symm_apply_apply, map_mul, map_mul]; rfl,
    fun g a => congrArg (fun y => τ (Z.res (ι g) y)) (τ.symm_apply_apply a)⟩
  have sf : HasFewCyclicDegreePExtensions f.range := m1 _ _ ⟨D, s⟩ fun o => by
    obtain ⟨D, a, b⟩ := openImage_empty_top X.toFd
    have := isAlgebraic_adjoin (K := X.L) (S := ((∅ : Finset X.Ω) : Set X.Ω)) (by simp)
    choose l hl using fun z : D => (M.c z).2 (isIntegral_trans _ (a z z.2).isIntegral).isAlgebraic
    let U := ⨅ z : D, MulAction.stabilizer (padicAbsGaloisGroup p) (τ (l z))
    have := U.quotient_finite_of_isOpen (by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun z => stabilizer_isOpen_of_isIntegral _)
    refine U.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero ((Subgroup.inf_relIndex_right U _).symm.trans (Subgroup.relIndex_eq_zero_of_le_left ?_ o)))
    rintro σ ⟨u, v⟩
    obtain ⟨θ, c⟩ := exists_ringEquiv_extend_of_isAlgClosed (K := Z.Ω) ((τ.trans σ.toRingEquiv).trans τ.symm)
    replace c : ∀ z, θ (Z.c z) = Z.c (τ.symm (σ (τ z))) := c
    obtain ⟨s, -, j⟩ := b (.ofRingEquiv (f := (ω.trans θ).trans ω.symm) fun y => ω.symm_apply_eq.2 ((cL y).elim fun z r => show θ (ω _) = _ by
      rw [← r, c, t y z r, show σ (e y) = e y from v (e y), ← t y z r, τ.symm_apply_apply])) (by simp) fun x m => ω.symm_apply_eq.2 (show θ (ω x) = ω x by
        rw [← show _ = ω x from hl ⟨x, m⟩, c, show σ (τ _) = _ from Subgroup.mem_iInf.1 u ⟨x, m⟩, τ.symm_apply_apply])
    refine ⟨s, AlgEquiv.ext (τ.surjective.forall.2 fun z => (hf s z).trans (τ.eq_symm_apply.1 (Z.c.injective ((c_res_eq_apply_c _ z).trans ?_))))⟩
    obtain ⟨x, r⟩ := ω.surjective (Z.c z)
    exact (congrArg (ι s) r.symm).trans ((M.i s x).trans ((congrArg ω (j x (((M.c x).1 ⟨z, r.symm⟩).tower_top _))).trans ((ω.apply_symm_apply _).trans ((congrArg θ r).trans (c z)))))
  have : T2Space (padicAbsGaloisGroup p) := krullTopology_t2
  have nb : (Z.res.comp ι).range ≠ ⊥ := fun o => by
    have : f.range = ⊥ := eq_bot_iff.2 (by
      rintro _ ⟨g, rfl⟩
      exact AlgEquiv.ext (τ.surjective.forall.2 fun z => by rw [hf, show Z.res (ι g) = 1 from o.le ⟨g, rfl⟩]; rfl))
    obtain ⟨σ, a, -, b⟩ := m2 ⊥ (this ▸ sf) isClosed_singleton
    exact b a
  have : IsAlgClosed (⊤ : Subfield (Qb p)) := .of_ringEquiv _ _ Subfield.topEquiv.symm
  obtain ⟨σ, h⟩ := et_of t3_holds auxiliary_statement_holds₅ p (Qb p) _ _ M.sn nb (Qb p) ⊤ (τ.toRingHom.comp (Subfield.subtype _)) (by rintro _ ⟨g, rfl⟩; exact ⟨f g, fun x => ⟨⟨_, trivial⟩, rfl, (hf g x).symm⟩⟩)
  have q : ∀ g, f g * σ = σ * Z.res (ι g) := fun g => AlgEquiv.ext fun x => (congrArg (f g) (h ⟨x, trivial⟩)).trans ((hf g x).trans (h ⟨_, trivial⟩).symm)
  refine ⟨?_, fun c => nb (eq_bot_iff.2 ?_)⟩
  · convert small_comap_conj sf σ using 1
    exact Subgroup.ext fun u => exists_congr fun g => show Z.res (ι g) = u ↔ f g = σ * u * σ⁻¹ by rw [eq_mul_inv_iff_mul_eq, q, mul_right_inj]
  rintro _ ⟨g, rfl⟩
  obtain ⟨r, z⟩ := exists_isSurjectiveRestrictionHom X
  exact res_eq_one_iff_fixes_Cs.2 ((go_geo A).1 (M.j.ge ⟨g, (Fx_restriction_iff_mem_Ge z g).1 (by_contra fun o => not_isAlgClosed_of_not_fixes o c), rfl⟩))
include M'
theorem wp_core (ta : SmallGraphConjugate) (p2 : p ≠ 2) (α : X.P ≃ₜ* Y.P) (s1 : HasFewCyclicDegreePExtensions (Z.res.comp ι).range) (s2 : HasFewCyclicDegreePExtensions (Z'.res.comp ι').range) (k : ∀ g, Y.FixesConstants₄ (α g) ↔ X.FixesConstants₄ g) : ∃ τ, LiesOverNearOne α τ := by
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
      convert s1 using 1
      exact Subgroup.ext fun σ => ⟨fun ⟨s, m, e⟩ => ((h s.1 s.2).1 m).imp fun g ⟨_, _, a, _⟩ => (congrArg Z.res a).trans e, fun ⟨g, e⟩ => (q'.2.1 (α (r g))).elim fun g' o => ⟨_, (h _ _).2 ⟨g, g', o.symm, rfl, rfl⟩, e⟩⟩, by
      convert s2 using 1
      exact Subgroup.ext fun σ => ⟨fun ⟨s, m, e⟩ => ((h s.1 s.2).1 m).elim fun _ ⟨g, _, _, a⟩ => ⟨g, (congrArg Z'.res a).trans e⟩, fun ⟨g', e⟩ => (q.2.1 (α.symm (r' g'))).elim fun g o =>
        ⟨_, (h _ _).2 ⟨g, g', by rw [o, α.apply_symm_apply], rfl, rfl⟩, e⟩⟩⟩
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
omit M M' in
theorem wp_of (sm : SmallGroupProperties) (tp : SmallGraphConjugate) : SmallTowerIsomorphismTheorem := by
  intro p n _ X Y α p2 x y sx sy k
  obtain ⟨_, _, _, _, M⟩ := exists_curveWithCusps_of_tower X x
  obtain ⟨_, _, _, _, M'⟩ := exists_curveWithCusps_of_tower Y y
  obtain ⟨s1, cx⟩ := small_range_res_and_not_isAlgClosed M sm p2 sx
  obtain ⟨s2, cy⟩ := small_range_res_and_not_isAlgClosed M' sm p2 sy
  replace k := k.elim id fun k g => ⟨fun a => by simpa using f_kl α.symm y x k.1 cx _ a, f_kl α x y k.2 cy g⟩
  obtain ⟨τ, h⟩ := wp_core M M' tp p2 α s1 s2 k
  obtain ⟨θ, a, a'⟩ := exists_ringHom_tower_eventually_equivariant p2 y cy h
  obtain ⟨θ', b, b'⟩ := exists_ringHom_tower_eventually_equivariant p2 x cx (lyingOver_symm h)
  have e : ∀ᶠ g in 𝓝 (1 : X.P), ∀ x, θ' (g x) = α g (θ' x) := ((f_t α).eventually b').mono fun g o x => by simpa using o x
  have e' : ∀ᶠ g in 𝓝 (1 : Y.P), ∀ x, θ (g x) = α.symm g (θ x) := ((f_t α.symm).eventually a').mono fun g o x => by simpa using o x
  obtain ⟨Θ, e⟩ : ∃ Θ : X.T ≃+* Y.T, ∀ᶠ g in 𝓝 (1 : X.P), ∀ x, Θ (g x) = α g (Θ x) := ⟨.ofRingHom θ' θ
    (f_id p2 y cy _ (fun z m => Subtype.ext (b ⟨z, m⟩ _ (a _ z (by simp)))) ((b'.and e').mono fun g o z => (congrArg θ' (o.2 z)).trans (o.1 _)))
    (f_id p2 x cx _ (fun z m => Subtype.ext (a ⟨z, m⟩ _ (b _ z (by simp)))) ((a'.and e).mono fun g o z => (congrArg θ (o.2 z)).trans (o.1 _))), e⟩
  have : IsAlgClosure X.T X.Ω := ⟨inferInstance, .tower_top (K := X.F) _⟩
  have u : ∀ Φ : X.T ≃+* Y.T, (∀ᶠ g in 𝓝 (1 : X.P), ∀ x, Φ (g x) = α g (Φ x)) → ∀ z, Φ z = Θ z := fun Φ o z => Θ.symm_apply_eq.1
    (f_z3 p2 x cx (Φ.trans Θ.symm) _ (IsAlgClosure.equivOfEquiv_algebraMap X.Ω X.Ω (Φ.trans Θ.symm)) ((o.and e).mono fun g c z => Θ.symm_apply_eq.2 ((c.1 z).trans (by simp [c.2]))) z)
  refine ⟨Θ, fun g z => (α g).symm_apply_eq.1 (u (g.toRingEquiv.trans (Θ.trans (α g).symm.toRingEquiv)) ?_ z), fun Φ o => RingEquiv.ext (u Φ (.of_forall o))⟩
  refine (((IsTopologicalGroup.continuous_conj g).tendsto' 1 1 (by simp)).eventually e).mono fun s o z => (α g).symm_apply_eq.2 ?_
  simpa using o (g z)
end ProPGrothendieck.CurvesOverTowers
