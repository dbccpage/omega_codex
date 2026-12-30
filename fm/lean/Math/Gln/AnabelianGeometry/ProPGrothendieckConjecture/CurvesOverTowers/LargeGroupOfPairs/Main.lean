import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.MainStatements.GeometricIsomorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.DifferenceSizes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.Conjugacy

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.Birational₂ ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves IntermediateField Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p n m : ℕ} [hp : Fact p.Prime] {X Y : HyperbolicCurve} {Z Z' : ClosedCurveField p} {A : CurveWithCusps Z} {A' : CurveWithCusps Z'} {ω ω' ι ι'} (M : tbM n X A ω ι) (M' : tbM n Y A' ω' ι')
include M
theorem res_eq_one_iff_mem_geometric (g) : Z.res (ι g) = 1 ↔ g ∈ Ge X.F := ⟨fun o => (mem_Ge_iff_fixes_algebraic _ _).2 fun x a => ω.injective ((M.i g x).symm.trans (mem_Fx_iff_forall_apply_eq.1 (res_eq_one_iff_fixes_Cs.1 o) _ ((M.c x).2 a))),
  fun o => res_eq_one_iff_fixes_Cs.2 ((go_geo A).1 (M.j.ge ⟨g, o, rfl⟩))⟩
theorem range_res_comp_ne_bot (t : Birational₂.IsGaloisOrFiniteTower ℚ_[p] m X.L) (c : ¬ IsAlgClosed X.L) : (Z.res.comp ι).range ≠ ⊥ := fun o =>
  (assembly_third_statement p m X.toFd ⊤ ⊤ ⟨c, .inr t⟩ isClosed_univ (top_has_open_image _)).1 fun g _ => (res_eq_one_iff_mem_geometric M g).1 (o.le ⟨g, rfl⟩)
include M'
theorem fixes_of_fixes_image_of_not_isAlgClosed (α : X.P ≃ₜ* Y.P) (y : Birational₂.IsGaloisOrFiniteTower ℚ_[p] m Y.L) (cy : ¬ IsAlgClosed Y.L) (k : ∀ g : X.P, X.FixesConstants₄ g → Y.FixesConstants₄ (α g)) (g : X.P) (f : Y.FixesConstants₄ (α g)) : X.FixesConstants₄ g := by
  classical
  obtain ⟨r, q⟩ := exists_isSurjectiveRestrictionHom X
  obtain ⟨r', q'⟩ := exists_isSurjectiveRestrictionHom Y
  have := isGalois_of_isAlgClosed_of_charZero X.F
  have := isGalois_of_isAlgClosed_of_charZero Y.F
  have : T2Space Y.P := krullTopology_t2
  have : T2Space (padicAbsGaloisGroup p) := krullTopology_t2
  have := (Ge_normal₃ Y.F).map r' q'.2.1
  obtain ⟨a, ac, as, e⟩ : ∃ a : X.G →* Y.P, Continuous a ∧ Function.Surjective a ∧ ∀ g, a g = α (r g) := ⟨α.toMulEquiv.toMonoidHom.comp r, α.continuous.comp q.1, α.surjective.comp q.2.1, fun _ => rfl⟩
  have c := continuous_res_comp_lyingOver_hom M
  have ge := res_eq_one_iff_mem_geometric M
  have sn := M.sn
  change ∀ g, Z.res.comp ι g = 1 ↔ _ at ge
  generalize Z.res.comp ι = ρ at c ge sn
  have mD : ∀ g, g ∈ ((Ge Y.F).map r').comap a ↔ Y.FixesConstants₄ (a g) := fun g => ⟨fun ⟨s, m, o⟩ => o ▸ (Fx_restriction_iff_mem_Ge q' s).2 m, fun o => (q'.2.1 (a g)).elim fun s u => ⟨s, (Fx_restriction_iff_mem_Ge q' s).1 (u ▸ o), u⟩⟩
  have cN : IsClosed (((Ge Y.F).map r').comap a : Set X.G) := ((isClosed_Ge Y.F).isCompact.image q'.1).isClosed.preimage ac
  have nN : (((Ge Y.F).map r').comap a).Normal := inferInstance
  have ak : ∀ g, a g = 1 → ρ g = 1 := fun g o => (ge g).2 ((Fx_restriction_iff_mem_Ge q g).1 (by rw [α.injective ((e g).symm.trans (o.trans (map_one α).symm))]; exact fun _ _ => rfl))
  obtain ⟨T, hT⟩ := f_fg Y y
  choose l hl using fun s : Ge Y.F => as (r' s.1)
  obtain ⟨g, rfl⟩ := q.2.1 g
  have cB := (cN.isCompact.image c).isClosed
  rcases finitelyGeneratedSubnormal_holds p ℚ_[p] (Qb p) (.inr ⟨.refl _⟩) (n + 1) (T.image (ρ ∘ l)) ((((Ge Y.F).map r').comap a).map ρ) (le_antisymm (by
      generalize hH : Subgroup.topologicalClosure (G := padicAbsGaloisGroup p) _ = H
      have cl : IsClosed (H : Set (padicAbsGaloisGroup p)) := hH ▸ Subgroup.isClosed_topologicalClosure _
      rintro _ ⟨x, ⟨s, m, o⟩, rfl⟩
      obtain ⟨u, v, w⟩ := hT (((H.comap ρ).map a).comap (r'.comp (Ge Y.F).subtype)) (((cl.preimage c).isCompact.image ac).isClosed.preimage (q'.1.comp continuous_subtype_val))
        (fun u b => ⟨1, one_mem _, (map_one a).trans ((restrictionHom_eq_one_iff_mem_fixingSubgroup q' _).2 ((f_ker Y).ge ⟨u, b, rfl⟩)).symm⟩)
        (fun u b => ⟨l u, hH.le (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Finset.mem_image_of_mem _ b))), hl u⟩) ⟨s, m⟩
      have := ak (u⁻¹ * x) (by rw [map_mul, map_inv, w.trans o, inv_mul_cancel])
      rw [map_mul, map_inv, inv_mul_eq_one] at this
      exact this ▸ v) (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun x m => (Finset.mem_image.1 m).elim fun s o => ⟨l s, ⟨s, s.2, (hl s).symm⟩, o.2⟩) cB))
    ⟨cB, ρ.range, Subgroup.map_le_range _ _, .inr ⟨by rintro ⟨_, _⟩ ⟨x, m, rfl⟩ ⟨_, u, rfl⟩; exact ⟨_, nN.conj_mem x m u, by rw [map_mul, map_mul, map_inv]; rfl⟩⟩, sn⟩ with o | ⟨o, -⟩
  · exact (Fx_restriction_iff_mem_Ge q g).2 ((ge g).1 (o.le ⟨g, (mD g).2 (e g ▸ f), rfl⟩))
  have i := (k2_of kf_holds (k0_of k0a_holds) subnormalKummerSpanBound_holds p ℚ_[p] (Qb p) (.inr ⟨.refl _⟩) _ _ M'.sn (range_res_comp_ne_bot M' y cy)).1
  have u := Subgroup.index_comap ((((Ge Y.F).map r').comap a).map ρ) ρ
  rw [Subgroup.comap_map_eq_self fun x b => (mD x).2 (e x ▸ k _ ((Fx_restriction_iff_mem_Ge q x).2 ((ge x).1 b))), Subgroup.index_comap_of_surjective _ as,
    Subgroup.index_map_eq _ q'.2.1 fun x b => (Fx_restriction_iff_mem_Ge q' x).1 (by rw [show r' x = 1 from b]; exact fun _ _ => rfl),
    show (Ge Y.F).index = 0 by rw [← show (Z'.res.comp ι').ker = Ge Y.F from Subgroup.ext (res_eq_one_iff_mem_geometric M'), Subgroup.index_ker, Nat.card_eq_zero_of_infinite]] at u
  exact (o (Subgroup.index_eq_zero_of_relIndex_eq_zero u.symm)).elim
theorem exists_over_of_closedGraphConjugate (ta : ClosedGraphConjugate) (p2 : p ≠ 2) (α : X.P ≃ₜ* Y.P) (nb : (Z.res.comp ι).range ≠ ⊥) (k : ∀ g, Y.FixesConstants₄ (α g) ↔ X.FixesConstants₄ g) : ∃ τ, LiesOverNearOne α τ := by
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
      exact ⟨(g, g'), a, e⟩, by_contra fun o => nb (eq_bot_iff.2 (by
      rintro _ ⟨g, rfl⟩
      obtain ⟨g', e⟩ := q'.2.1 (α (r g))
      exact by_contra fun c => o ⟨_, (h _ _).2 ⟨g, g', e.symm, rfl, rfl⟩, c⟩))⟩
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
theorem geometricIsomorphismTheorem_of_closedGraphConjugate (tq : ClosedGraphConjugate) : GeometricIsomorphismTheorem := by
  intro p n _ X Y α p2 x y cx cy k
  obtain ⟨_, _, _, _, M⟩ := exists_curveWithCusps_of_tower X x
  obtain ⟨_, _, _, _, M'⟩ := exists_curveWithCusps_of_tower Y y
  replace k := k.elim id fun k g => k.elim (fun k => ⟨fun a => by simpa using f_kl α.symm y x k cx _ a, fun a => fixes_of_fixes_image_of_not_isAlgClosed M' M α.symm x cx (f_kl α.symm y x k cx) _ (by simpa using a)⟩)
    fun k => ⟨fixes_of_fixes_image_of_not_isAlgClosed M M' α y cy (f_kl α x y k cy) g, f_kl α x y k cy g⟩
  obtain ⟨τ, h⟩ := exists_over_of_closedGraphConjugate M M' tq p2 α (range_res_comp_ne_bot M x cx) k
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
