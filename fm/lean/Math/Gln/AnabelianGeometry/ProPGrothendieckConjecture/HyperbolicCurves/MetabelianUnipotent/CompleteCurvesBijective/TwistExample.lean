import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Statements.CompleteCurvesBijective
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.UnipotentGroupLaw
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.GaloisModel.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion ProPGrothendieck.SurfaceGroupOuterActions
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem adjoin_sup_algebraicClosure_toSubfield (A : IntermediateField ℚ_[p] X.Ω) (al : ∀ x : X.Ω, IsAlgebraic (Qb p) x ↔ IsAlgebraic A x) (S : Set X.Ω) :
    (adjoin A S ⊔ algebraicClosure A X.Ω).toSubfield = (adjoin (Qb p) S).toSubfield := by
  have c : ∀ x, IsAlgebraic A x → x ∈ adjoin (Qb p) S := fun x o => by
    obtain ⟨a, rfl⟩ := isAlgebraic_Qb_iff_mem_Cs.1 ((al x).2 o); exact (adjoin (Qb p) S).algebraMap_mem a
  refine le_antisymm (fun x m => ?_) fun x m => ?_
  · exact (sup_le (adjoin_le_iff.2 (subset_adjoin (Qb p) S)) (fun y o => c y (mem_algebraicClosure_iff.1 o)) :
      _ ≤ (adjoin (Qb p) S).toSubfield.toIntermediateField fun a => c _ (isAlgebraic_algebraMap a)) m
  · exact (adjoin_le_iff.2 fun y o => (le_sup_left : adjoin A S ≤ _) (subset_adjoin _ _ o) :
      adjoin (Qb p) S ≤ (adjoin A S ⊔ algebraicClosure A X.Ω).toSubfield.toIntermediateField fun a =>
        (le_sup_right : algebraicClosure A X.Ω ≤ _) (mem_algebraicClosure_iff.2 ((al _).1 (isAlgebraic_algebraMap a)))) m
theorem exists_model_over_finite_extension₃ {L : IntermediateField (Qb p) X.Ω} {Q : Type} [Group Q] [TopologicalSpace Q] {h : Ge L →* Q} (G : IsProPCurveGroup p ∅ h) (nh : ∀ t : L, Module.finrank (Qb p)⟮t⟯ L ≠ 2) :
    ∃ (A : IntermediateField ℚ_[p] X.Ω) (M : IntermediateField A X.Ω) (k : Ge M →* Q), ProPGrothendieck.IsSubPadic p A ∧ ProPGrothendieck.Cv M ∅ ∧ Continuous k ∧ Function.Surjective k ∧ k.ker = MaxProPUnramifiedKernel M ∅ p ∧
      (∀ t ∈ M ⊔ algebraicClosure A X.Ω, (adjoin A {t} ⊔ algebraicClosure A X.Ω).relfinrank (M ⊔ algebraicClosure A X.Ω) ≠ 2) ∧
      (∀ x : X.Ω, IsAlgebraic (Qb p) x ↔ IsAlgebraic A x) ∧ adjoin (Qb p) (M : Set X.Ω) = L ∧ ∀ u : Ge L, ∃ v : Ge M, (∀ x, v.1 x = u.1 x) ∧ k v = h u := by
  have cv := G.1
  have := cv.2.2.2.1
  obtain ⟨A, M, D, fin, cw, eL, -⟩ := exists_model_over_finite_extension ℚ_[p] cv.1 cv.2.1 cv.2.2.2.2
  have := cw.2.2.2.1
  have := charZero_ambientField (X := X)
  have al : ∀ x : X.Ω, IsAlgebraic (Qb p) x ↔ IsAlgebraic A x := fun x => ⟨fun o => (o.restrictScalars ℚ_[p]).tower_top A, fun o => (o.restrictScalars ℚ_[p]).tower_top _⟩
  have pl : ∀ V : ValuationSubring X.Ω, IsPlaceTrivialOnConstants (Qb p) V ↔ IsPlaceTrivialOnConstants A V := fun V => by simp only [IsPlaceTrivialOnConstants, al]
  let i : M →+* L := (algebraMap M X.Ω).codRestrict L fun x => eL.le (subset_adjoin _ _ x.2)
  have fx : ∀ s : X.Ω ≃ₐ[M] X.Ω, (∀ a, s (algebraMap (Qb p) X.Ω a) = algebraMap _ X.Ω a) → ∀ x ∈ L, s x = x := fun s o x m =>
    (eL.ge.trans (adjoin_le_iff.2 fun y n => s.commutes ⟨y, n⟩ : _ ≤ (RingHom.eqLocusField s.toRingEquiv.toRingHom (.id X.Ω)).toIntermediateField o)) m
  obtain ⟨ρ, r1, r2, r0, -, r4⟩ := klR (L := M) (C := D) al i fun _ => rfl
  have r5 : Function.Surjective ρ := fun s => r4 s (fx s.1 fun a => (mem_Ge_iff_fixes_algebraic M _).1 s.2 _ ((al _).1 (isAlgebraic_algebraMap a)))
  have := compactSpace_Ge M
  have := compactSpace_Ge L
  have nu : ∀ t, ρ t ∈ MaxProPUnramifiedKernel M ∅ p ↔ t ∈ MaxProPUnramifiedKernel L ∅ p := fun t => by
    have r3 : ρ ⁻¹' klJ M ∅ = klJ L ∅ := Set.ext fun t => exists_congr fun V => by
      simp only [← pl, r0]
      exact and_congr_right fun v => and_congr_left' Iff.rfl
    rw [klP, klP]
    exact ⟨klB ρ r1 r2 (by rw [ρ.range_eq_top.2 r5]; exact isOpen_univ) (fun x _ => r5 x) (fun _ u g => klS g.1 rfl u) r3.le le_rfl, klA ρ r1 r3.ge⟩
  let e := MulEquiv.ofBijective ρ ⟨r2, r5⟩
  have ke : ∀ u, h.comp e.symm.toMonoidHom (ρ u) = h u := fun u => congrArg h (e.symm_apply_apply u)
  refine ⟨A, M, h.comp e.symm.toMonoidHom, vs_holds₂ p ℚ_[p] A (fg_top_iff.2 inferInstance) subPadic_self, ⟨cw.1, cw.2.1, cw.2.2.1, cw.2.2.2.1, Set.finite_empty⟩,
    G.2.1.comp (r1.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv)), G.2.2.1.comp e.symm.surjective,
    Subgroup.ext (r5.forall.2 fun t => by rw [nu, MonoidHom.mem_ker, ke, ← G.2.2.2, MonoidHom.mem_ker]), fun t m o => ?_, al, eL, fun u => ⟨ρ u, r0 u, ke u⟩⟩
  have b : (M ⊔ algebraicClosure A X.Ω).toSubfield = L.toSubfield := by rw [← eL, ← adjoin_sup_algebraicClosure_toSubfield A al, adjoin_self]
  have m' : t ∈ L := b.le m
  refine nh ⟨t, m'⟩ ?_
  rw [← relfinrank_top_right, ← relfinrank_map_map _ _ L.val, adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val, ← o, relfinrank, relfinrank, b, adjoin_sup_algebraicClosure_toSubfield A al]
  rfl
theorem weight_zero_preserved_of_agrees_on_additive {M : IntermediateField (Qb p) X.Ω} {Q : Type} [Group Q] [TopologicalSpace Q] {h : Ge M →* Q} (θ : X.Ω ≃ₐ[Qb p] X.Ω) (ψ : Q →* Q) (cψ : Continuous ψ) (a : ∀ z ∈ M, θ z ∈ M)
    [Algebra.IsAlgebraic M X.Ω] (b : ∀ (u u' : Ge M), (∀ x, u.1 (θ x) = θ (u'.1 x)) → ∀ l : Q → ℂ_[p], Continuous l → (∀ x y, l (x * y) = l x + l y) → l (ψ (h u)) = l (h u')) :
    HodgeTateWeightZeroPart p h ⊤ ≤ (HodgeTateWeightZeroPart p h ⊤).comap (LinearMap.funLeft ℂ_[p] ℂ_[p] fun x => ⟨ψ x.1, trivial⟩) := by
  classical
  obtain ⟨Γ, c, e⟩ := exists_continuous_galoisGroup_hom_of_mapsTo (θ.restrictScalars ℚ_[p]) a
  refine Submodule.span_le.2 fun l ⟨c1, c2, S, H⟩ => Submodule.subset_span ⟨c1.comp ((cψ.comp continuous_subtype_val).subtype_mk _), fun x y => (congrArg l (Subtype.ext (map_mul ψ _ _))).trans (c2 _ _),
    S.image θ, fun s hs σ cσ hσ u v x y o hx hy => ?_⟩
  obtain ⟨t, ht, -⟩ := exists_aut_conj_res_eq θ s
  have f : ∀ (u : Ge M) (x : (⊤ : Subgroup Q)), h u = x → l ⟨ψ x.1, trivial⟩ = l ⟨h (Γ u), trivial⟩ := fun u x hx =>
    hx ▸ b u (Γ u) (e u) (fun q => l ⟨q, trivial⟩) (c1.comp (continuous_id.subtype_mk _)) fun x y => c2 ⟨x, trivial⟩ ⟨y, trivial⟩
  refine (f v y hy).trans (Eq.trans ?_ (congrArg σ (f u x hx).symm))
  refine H t (fun z m => θ.injective ((ht z).trans (hs _ (Finset.mem_image_of_mem _ m)))) σ cσ (fun c d k => hσ c d ?_) (Γ u) (Γ v) _ _ (fun z => θ.injective ?_) rfl rfl
  · rw [← θ.commutes, ← ht, k, θ.commutes]
  · exact (e v _).symm.trans ((congrArg v.1 (ht z)).trans ((o _).trans ((congrArg s (e u z)).trans (ht _).symm)))
theorem identity_unipotent_invariant {K Ω Q : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} [Group Q] [TopologicalSpace Q] {h : Ge L →* Q} (su : Function.Surjective h)
    (s s' : Ω ≃ₐ[L] Ω) (κ κ' : MulAut Q) (a : ∀ x, IsAlgebraic K x → s x = s' x) (b : ∀ u v : Ge L, v.1 = s * u.1 * s⁻¹ → h v = κ (h u))
    (c : ∀ u v : Ge L, v.1 = s' * u.1 * s'⁻¹ → h v = κ' (h u)) :
    ∃ γ, ∀ x, ∃ w d, (∀ f f' : MetabelianPolynomialFunctions (PadicAlgCl p) Q, f'.1 = f.1 ∘ κ' → w f = muE x f') ∧ IsUnipotentPointProduct (muE (κ x)) γ d ∧ IsUnipotentPointProduct γ w d := by
  have n := Ge_normal₃ L
  have g : s * s'⁻¹ ∈ Ge L := by
    have : s'⁻¹ * s ∈ Ge L := (mem_Ge_iff_fixes_algebraic L _).2 fun x o => by rw [AlgEquiv.mul_apply, a x o]; exact s'.symm_apply_apply x
    simpa [mul_assoc] using n.conj_mem _ this s'
  refine ⟨muE (h ⟨_, g⟩), su.forall.2 fun u => ⟨muE (κ' (h u)), _, fun l l' o => ?_, mu_mu rfl, mu_mu ?_⟩⟩
  · show l.1 _ = l'.1 _
    rw [o]; rfl
  · rw [← b u ⟨_, n.conj_mem _ u.2 s⟩ rfl, ← c u ⟨_, n.conj_mem _ u.2 s'⟩ rfl, ← map_mul, ← map_mul]
    exact congrArg h (Subtype.ext (by simp [mul_assoc]))
theorem twistExample_key {M : IntermediateField (Qb p) X.Ω} {Y : ClosedProPSurfaceGroup p} {h : Ge M →* Y.Q} (G : IsProPCurveGroup p ∅ h) (H : ∀ α : Y.Q →* Y.Q, Continuous α → Function.Bijective α →
    ∃ η : X.Ω ≃ₐ[Qb p] X.Ω, (∀ z ∈ M, η z ∈ M) ∧ ∀ (u u' : Ge M), (∀ x, u.1 (η x) = η (u'.1 x)) → ∀ l : MetabelianPolynomialFunctions (PadicAlgCl p) Y.Q, Ad' l → l.1 (α (h u)) = l.1 (h u')) : False := by
  obtain ⟨L, li, la, lx⟩ := mu_co Y
  have := G.1.2.2.2.1
  have := Y.sf.1
  obtain ⟨Z, B, π, fB, ex, cf, -, h1, h2, h3⟩ := placeModelReduction_holds₂ p Y X M h G
  have W := wk_zero_eq_comap_fz fB h1 h2 h3 G.2.2.1 ⊤
  obtain ⟨v, vi, hv⟩ := f2_wt ex cf
  obtain ⟨z, U, hU⟩ := hv ⟨0, by omega⟩
  have n := vi.ne_zero ⟨0, by omega⟩
  generalize v _ = v at z hU n
  have m : v ∈ Z.WeightHomSpan₂ ⊤ ⊤ 0 := Submodule.subset_span ⟨z, U, fun e _ a u _ => ⟨trivial, by rw [pow_zero, one_mul, hU e a]⟩⟩
  have va : ∀ x y, v (x * y) = v x + v y := fun x y => by simpa using (z.2.2.2 x trivial y trivial).2
  have ve : ∀ v : Y.Q → ℂ_[p], Continuous v → (∀ x y, v (x * y) = v x + v y) → ∀ q, v q = ∑ j, v (Sum.elim Y.a Y.b j) * algebraMap (PadicAlgCl p) ℂ_[p] ((L j).1 q) :=
    fun v vc va => A.additive_ext_generators (proP_su_group Y) Y.sf vc (continuous_finsetSum _ fun j _ => continuous_const.mul ((UniformSpace.Completion.continuous_coe _).comp (continuous_metabelianPolynomialFunctions _))) va
    (fun x y => by simp only [la _ x y, map_add, mul_add, Finset.sum_add_distrib]) fun i => by simp [lx, apply_ite, -Fintype.sum_sum_type]
  refine n (funext fun q => (ve v (continuousOn_univ.1 z.2.1) va q).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left ?_ _))
  obtain ⟨α, c, bi, e⟩ := mu_tw Y i.swap
  obtain ⟨η, a, d⟩ := H α c bi
  have s0 := weight_zero_preserved_of_agrees_on_additive η α c a (fun u u' o l l1 l2 => by
    rw [ve l l1 l2, ve l l1 l2 (h u')]
    exact Finset.sum_congr rfl fun j _ => by rw [d u u' o _ (la j)]) (W.le m)
  have s : v ∘ α ∈ Z.WeightHomSpan₂ ⊤ ⊤ 0 := W.ge (Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (funext fun y => rfl) (Submodule.mem_comap.1 s0)))
  have w := weightCriterion_cw_holds p Y Z ⊤ (lo_top_of_ex ex) cf
  have := MarkedSurfaceGroups.h1_iso (lo_top_of_ex ex) ⟨⊤, fun e a _ => w.2.2 e a⟩ (symplectic_generators_sumElim Y) _ (sub_mem s m) _ m
  have v1 : v 1 = 0 := by simpa using va 1 1
  have r : (v ∘ α - v) ∘ Sum.elim Y.a Y.b = Pi.single i.swap (v (Sum.elim Y.a Y.b i)) := funext fun j => by
    rw [Function.comp_apply, Pi.sub_apply, Function.comp_apply, e, va, add_sub_cancel_left, Pi.single_apply, apply_ite v, v1, Sum.swap_swap]
  rw [r] at this
  rcases i with i | i <;> simpa [sy, Pi.single_apply] using this
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem completeBijectiveExamples_holds : CompleteBijectiveExamples := by
  intro p hq hp
  have : Fact p.Prime := ⟨hq⟩
  obtain ⟨X, w, hw⟩ : ∃ (X : ClosedCurveField p) (w : X.Ω), Transcendental (Qb p) w := by
    obtain ⟨Ω, _, _, _, -, M, -, -, -, cv, -⟩ := curveWithInvolutionExists_holds (Qb p) 0
    obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
    let _ : Algebra ℚ_[p] Ω := ((algebraMap (Qb p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
    have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun _ => rfl
    have := cv.2.2.2.1
    have d : Algebra.trdeg (Qb p) Ω = 1 := by rw [← trdeg_add_eq (Qb p) M (A := Ω), cv.2.1, trdeg_eq_zero (R := M), add_zero]
    exact ⟨{ Ω := Ω, dim := d, ζ := ζ, ep := hζ }, (trdeg_ne_zero_iff.1 (d ▸ one_ne_zero)).transcendental⟩
  obtain ⟨M, _, g6, gn, nh⟩ := exists_genus_ge_six_not_hyperelliptic hw
  obtain ⟨Y, h, rfl, G⟩ := f2_grp hp (by omega) gn
  obtain ⟨L, li, la, lx⟩ := mu_co Y
  have tw : ∃ l : Fin 12 → MetabelianPolynomialFunctions (PadicAlgCl p) Y.Q, LinearIndependent (PadicAlgCl p) l ∧ ∀ i, Ad' (l i) := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 12) (β := Ix Y.g) (by simp; omega)
    exact ⟨L ∘ e, li.comp e e.injective, fun _ => la _⟩
  have := G.1.2.2.2.1
  have := charZero_ambientField (X := X)
  obtain ⟨E, N, k, sp, cv, k1, k2, k3, nk, al, eL, kh⟩ := exists_model_over_finite_extension₃ G nh
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
  refine ⟨fun H => H p E X.Ω Y.Q Y.Q N N k k muE hp sp cv cv k1 k2 k3 k1 k2 k3 nk tw (fun _ _ => mu_mu rfl) continuous_metabelianPolynomialFunctions (fun l _ o => Subtype.ext (funext o))
    (fun m c a => ⟨⟨m, mu_ad c a⟩, a, fun _ => rfl⟩) rfl (identity_unipotent_invariant k2), fun H => twistExample_key G fun α c bi => ?_⟩
  let β := MulEquiv.ofBijective α bi
  obtain ⟨f, ⟨θ, a, b, d⟩, -⟩ := H p E X.Ω Y.Q Y.Q N N k k (fun x => muE (α x)) hp sp cv cv k1 k2 k3 k1 k2 k3 nk tw (fun _ _ => mu_mu (map_mul α _ _).symm) (fun l => (continuous_metabelianPolynomialFunctions l).comp c)
    (fun l _ o => Subtype.ext (funext (bi.2.forall.2 o))) (fun m c' a =>
      have a' : ∀ x y, m (β.symm (x * y)) = m (β.symm x) + m (β.symm y) := fun x y => by rw [map_mul, a]
      ⟨⟨_, mu_ad (c'.comp (c.continuous_symm_of_equiv_compact_to_t2 (f := β.toEquiv))) a'⟩, a', fun x => congrArg m (β.symm_apply_apply x)⟩) rfl
  let η : X.Ω ≃ₐ[Qb p] X.Ω := .ofRingEquiv (f := θ.toRingEquiv) fun x => a _ ((al _).1 (isAlgebraic_algebraMap x))
  refine ⟨η, fun y o => (eL.ge.trans (adjoin_le_iff.2 fun y o => eL.le (subset_adjoin _ _ (show θ y ∈ N from (b ⟨y, o⟩).symm ▸ (f ⟨y, o⟩).2)) :
      _ ≤ M.comap η.toAlgHom)) o, fun u u' o l l1 => ?_⟩
  obtain ⟨t, t1, t2⟩ := kh u
  obtain ⟨t', t3, t4⟩ := kh u'
  rw [← t2, ← t4]
  exact d t t' (fun x => by rw [t1, t3]; exact o x) l l1
end ProPGrothendieck.HyperbolicCurves
