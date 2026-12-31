import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.HyperbolicCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.Assembly.PadicCurves

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.Birational₂ AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.CurvesBelowTowersStatements ProPGrothendieck.HyperbolicCurves
theorem f_p0 (X : HyperbolicCurve) : IsGalois X.F X.T ∧ ∀ z ∈ X.kb, z ∈ X.T := by
  have : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap X.L X.Ω).injective
  have : IsAlgClosure X.F X.Ω := ⟨X.k, X.g⟩
  have : IsGalois X.F X.Ω := IsAlgClosure.isGalois X.F X.Ω
  have := ProSigmaFreeGroups.normal_map_unramifiedKernel X.F X.C Set.univ
  refine ⟨IsGalois.of_fixedField_normal_subgroup _, fun z a => (mem_fixedField_iff _ _).2 ?_⟩
  rintro _ ⟨s, -, rfl⟩
  exact s.2 ⟨z, mem_algebraicClosure_iff.1 a⟩
theorem f_fg {p n : ℕ} [Fact p.Prime] (X : HyperbolicCurve) (t : Birational₂.IsGaloisOrFiniteTower ℚ_[p] n X.L) : ∃ T : Finset (Ge X.F), ∀ H : Subgroup (Ge X.F), IsClosed (H : Set (Ge X.F)) → NuS X.F X.C Set.univ ≤ H → (T : Set (Ge X.F)) ⊆ H → ∀ g, g ∈ H := by
  classical
  obtain ⟨_, _, _, _, -⟩ := auxiliary_proposition_holds ℚ_[p] X.L (AlgebraicClosure X.L) n t
  have : Algebra.IsAlgebraic ℚ_[p] (AlgebraicClosure X.L) := .trans ℚ_[p] X.L _
  obtain ⟨ι⟩ := nonempty_ringHom_of_isAlgClosed ℚ_[p] (AlgebraicClosure X.L) (PadicAlgCl p)
  have : CharZero (algebraicClosure X.L X.Ω) := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure X.L X.Ω) := IsAlgClosure.isAlgClosed X.L
  obtain ⟨n, hn, fin⟩ := exists_genus_and_finite_places_above X.F X.one X.fg
  obtain ⟨S, hS⟩ : ∃ S : Finset (Place (algebraicClosure X.L X.Ω) (GeometricFunctionField X.F)), ∀ P, P ∈ S ↔ P.1.comap (geometricFunctionFieldInclusion X.F) ∈ X.C := ⟨_, fun _ => (fin X.C X.fin).mem_toFinset⟩
  rcases S.eq_empty_or_nonempty with rfl | h0
  · obtain ⟨T, hT⟩ := completeCurveGroupFinitelyGenerated_holds p X.toFd X.one ⟨ι⟩
    refine ⟨T, fun H c a b g => Subgroup.topologicalClosure_minimal _ (sup_le (le_trans ?_ a) ((Subgroup.closure_le _).2 b)) c (hT.ge trivial)⟩
    refine fun x k => Subgroup.mem_sInf.2 fun U u => Subgroup.mem_sInf.1 k U ⟨u.1, u.2.1, u.2.2.1, fun V v _ => u.2.2.2 V v fun m => ?_⟩
    simpa using (hS (placeBelowValuationSubring X.F v)).2 m
  have := h0.card_pos
  obtain ⟨z, hz⟩ := exists_isFreeBasisUnramifiedOutside (r := 2 * n + S.card - 1) hS X.one (ι.comp (nonempty_ringHom_of_isAlgClosed X.L _ _).some) hn h0 (by omega)
  have := compactSpace_Ge X.F
  have := nuS_normal₂ (C := X.C) Set.univ
  refine ⟨Finset.univ.image z, fun H c a b g => (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨H, c⟩).ge (Subgroup.mem_sInf.2 fun N ⟨o, le⟩ =>
    mem_open_of_generators_mem_of_ker_le (z := z) (fun T _ _ t t' u k l e => ?_) o (a.trans le) (fun i => le (b (by simp))) g)⟩
  have w : ∀ V, IsPlaceTrivialOnConstants X.L V → V.comap (algebraMap X.F X.Ω) ∉ X.C → ∀ s : Ge X.F, CurveFamilyReduction.Ine s.1 V → s ∈ t.ker := fun V v m s i => k (Subgroup.mem_sInf.2 fun U u => u.2.2.2 V v m s i)
  exact (hz T (t' ∘ z)).unique ⟨⟨u, w⟩, e⟩ ⟨⟨Subgroup.isOpen_mono l u, fun V v m s i => l (w V v m s i)⟩, rfl⟩
theorem f_r (X : HyperbolicCurve) : T2Space X.P ∧ ∃ r : X.G →* X.P, Continuous r ∧ Function.Surjective r ∧ (∀ g, X.FixesConstants₄ (r g) ↔ g ∈ Ge X.F) ∧ ∀ s ∈ NuS X.F X.C Set.univ, r s.1 = 1 := by
  obtain ⟨_, a⟩ := f_p0 X
  have := isGalois_of_isAlgClosed_of_charZero X.F
  have e : ∀ (g : X.G) (z : X.T), ((AlgEquiv.restrictNormalHom X.T g z : X.T) : X.Ω) = g z := fun g z => g.restrictNormal_commutes X.T z
  refine ⟨inferInstance, AlgEquiv.restrictNormalHom X.T, InfiniteGalois.restrictNormalHom_continuous _, AlgEquiv.restrictNormalHom_surjective _, fun g => ⟨fun h => (_root_.mem_fixingSubgroup_iff _).2 fun x m => ?_, fun h z m => Subtype.ext ?_⟩,
    fun s m => AlgEquiv.ext fun z => Subtype.ext ((e _ z).trans (z.2 ⟨_, s, m, rfl⟩))⟩
  · exact (e g ⟨x, a x (mem_algebraicClosure_iff.2 m)⟩).symm.trans (congrArg Subtype.val (h ⟨x, a x (mem_algebraicClosure_iff.2 m)⟩ m))
  · exact (e g z).trans ((_root_.mem_fixingSubgroup_iff _).1 h _ m)
theorem f_kl {p n : ℕ} [Fact p.Prime] {X Y : HyperbolicCurve} (α : X.P ≃ₜ* Y.P) (tX : Birational₂.IsGaloisOrFiniteTower ℚ_[p] n X.L) (t : Birational₂.IsGaloisOrFiniteTower ℚ_[p] n Y.L) (t0 : ¬ Birational₂.IsGaloisOrFiniteTower ℚ_[p] 0 Y.L) (nc : ¬ IsAlgClosed Y.L) (g : X.P) (f : X.FixesConstants₄ g) : Y.FixesConstants₄ (α g) := by
  classical
  obtain ⟨_, r, r1, r2, r3, r4⟩ := f_r X
  obtain ⟨_, q, q1, q2, q3, -⟩ := f_r Y
  obtain ⟨T, hT⟩ := f_fg X tX
  have := isGalois_of_isAlgClosed_of_charZero X.F
  have := isGalois_of_isAlgClosed_of_charZero Y.F
  have := (Ge_normal₃ X.F).map r r2
  choose y hy using fun s : Ge X.F => q2 (α (r s.1))
  have my : ∀ s, y s ∈ ((Ge X.F).map r).comap (α.symm.toMulEquiv.toMonoidHom.comp q) := fun s => ⟨s.1, s.2, show r s.1 = α.symm (q (y s)) by rw [hy, α.symm_apply_apply]⟩
  obtain ⟨g, rfl⟩ := r2 g
  by_contra o
  refine t0 (((assembly_third_statement p n Y.toFd ⊤ (((Ge X.F).map r).comap (α.symm.toMulEquiv.toMonoidHom.comp q)) ⟨nc, .inr t⟩ isClosed_univ (top_has_open_image _)).2 le_top
    (((isClosed_Ge X.F).isCompact.image r1).isClosed.preimage (α.symm.continuous.comp q1)) inferInstance fun l => o (hy ⟨g, (r3 g).1 f⟩ ▸ (q3 _).2 (l (my _)))).2 (T.image y) (fun x m => ?_) ?_).2
  · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 m
    exact my s
  generalize hH : Subgroup.topologicalClosure (G := Y.G) _ = H
  have cl : IsClosed (H : Set Y.G) := hH ▸ Subgroup.isClosed_topologicalClosure _
  obtain ⟨l1, l2⟩ := sup_le_iff.1 ((Subgroup.le_topologicalClosure _).trans hH.le)
  replace l2 := (Subgroup.closure_le _).1 l2
  rintro x ⟨s, m, e⟩
  obtain ⟨h, mh, eh⟩ := hT ((H.map q).comap (α.toMulEquiv.toMonoidHom.comp (r.comp (Ge X.F).subtype))) ((cl.isCompact.image q1).isClosed.preimage (α.continuous.comp (r1.comp continuous_subtype_val)))
    (fun u a => ⟨1, H.one_mem, show q 1 = α (r u.1) by rw [r4 u a, map_one, map_one]⟩) (fun u a => ⟨y u, l2 (Finset.mem_image_of_mem _ a), hy u⟩) ⟨s, m⟩
  have : q (h⁻¹ * x) = 1 := by rw [map_mul, map_inv, show q h = α (r s) from eh, show r s = α.symm (q x) from e, α.apply_symm_apply, inv_mul_cancel]
  exact (H.mul_mem_cancel_left (H.inv_mem mh)).1 (l1 ((q3 _).1 (by rw [this]; exact fun _ _ => rfl)))
theorem f_z3 {p n : ℕ} [hp : Fact p.Prime] {X : HyperbolicCurve} (p2 : p ≠ 2) (tw : Birational₂.IsGaloisOrFiniteTower ℚ_[p] n X.L) (nc : ¬ IsAlgClosed X.L) (c : X.T → X.T) (θ : X.Ω ≃+* X.Ω) (hθ : ∀ z : X.T, θ z = c z)
    (h : ∀ᶠ g in nhds (1 : X.P), ∀ z, c (g z) = g (c z)) (z) : c z = z := by
  obtain ⟨_, kT⟩ := f_p0 X
  have := hs_gal X.F
  have : IsAlgClosed X.kb := IsAlgClosure.isAlgClosed X.L
  obtain ⟨S, hS⟩ := hs_fin (((InfiniteGalois.restrictNormalHom_continuous X.T).tendsto' 1 1 (map_one _)).eventually h)
  have H : ∀ g : X.G, (∀ x ∈ S, g x = x) → ∀ z ∈ X.T, g (θ z) = θ (g z) := fun g o z m => by
    have e : ∀ z : X.T, ((AlgEquiv.restrictNormalHom X.T g z : X.T) : X.Ω) = g z := g.restrictNormal_commutes X.T
    rw [hθ ⟨z, m⟩, ← e, ← show _ = _ from hS g o _, ← hθ, e]
  have kk : ∀ b : X.kb, θ b ∈ X.kb := fun b => by
    obtain ⟨y, e⟩ := q4_rng X.fg X.kb.val (θ.toRingHom.comp X.kb.val.toRingHom) S (fun s o w b => (H s o _ (kT _ b.2)).trans (congrArg θ (w b))) b
    exact (show (y : X.Ω) = θ b from e) ▸ y.2
  obtain ⟨M, f, le, sM, _, -⟩ := n4_up X.fg S
  obtain ⟨_, _, B, sn, nb, hB⟩ := z3_im (l := p) (.mk X.L X.Ω M f (by rw [hs_tr, ← hs_tr X.F]; exact X.tr)) ℚ_[p] (.inr ⟨.refl _⟩) tw nc
  let τ : X.kb →+* X.kb := (θ.toRingHom.comp X.kb.val.toRingHom).codRestrict X.kb kk
  have cm : ∀ g ∈ B, ∀ x, τ (g x) = g (τ x) := fun g m x => by
    obtain ⟨s, e⟩ := hB g m
    exact Subtype.ext (((congrArg θ (e x)).trans (H (hsC (M1 := X.F) 1 le s) (fun y o => s.commutes ⟨y, sM y o⟩) _ (kT _ x.2)).symm).trans (e (τ x)).symm)
  have : IsAlgClosed (⊤ : Subfield X.kb) := .of_ringEquiv _ _ Subfield.topEquiv.symm
  obtain ⟨σ, hσ⟩ := et_of t3_holds auxiliary_statement_holds₅ p X.kb _ B sn nb X.kb ⊤ (τ.comp (Subfield.subtype _)) fun g m => ⟨g, fun x => ⟨⟨g x, trivial⟩, rfl, cm g m x⟩⟩
  replace hσ : ∀ x, σ x = τ x := fun x => hσ ⟨x, trivial⟩
  obtain rfl := Birational₂.subnormalCentralizerTrivial_holds p ℚ_[p] X.kb (.inr ⟨.refl _⟩) _ B σ sn nb fun g m => AlgEquiv.ext fun x => (hσ _).trans ((cm g m x).trans (congrArg g (hσ x).symm))
  exact Subtype.ext ((hθ z).symm.trans (z1_core p2 (algebraicClosure_tower_embeds_padicAlgCl galois_tower_basic_holds (pt_gt p ℚ_[p] (.id _) n _ tw)) X.fg X.one X.fin (X.hyp p hp.out) (Set.mem_univ p) S.finite_toSet θ
    (fun x a => (congrArg Subtype.val (hσ ⟨x, mem_algebraicClosure_iff.2 a⟩)).symm) (fun u o y j => H u o y (by rintro ⟨_, v, o, rfl⟩; exact j v o)) z fun u i => z.2 ⟨u, u, i, rfl⟩))
end ProPGrothendieck.CurvesOverTowers
