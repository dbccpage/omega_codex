import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.LinearMapsModInner
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.NormalizedGraphs.BaseChange.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.CommutingModuloNormal
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.ActionOnPlaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.FixedTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.OpenSubgroupRigidity.Tower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DecompositionGroups.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.CurvesBelowTowersStatements
section
variable {p : ℕ} [Fact p.Prime] {K Ω Q : Type} [Field K] [IsAlgClosed K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
  {M : IntermediateField K Ω} {C : Set (ValuationSubring M)} {h : ProPGrothendieck.Ge M →* Q}
theorem x3_bar (bc : GroupInvariantUnderConstantChange) (hp : p ≠ 2) (ι : K →+* Qb p) (G : GaloisHomCondition p C h) (na : ∃ a b : Q, a * b ≠ b * a) : ∃ O : OpenSubgroup Q, Finite (Q ⧸ O.toSubgroup) ∧ SubgroupLayerCondition O.toSubgroup ∧
    ∀ (n : MulAut Q) (θ θ' : Ω ≃ₐ[K] Ω), (∀ u, u⁻¹ * n u ∈ O) → CarriesHomTo θ (n ∘ h) h → CarriesHomTo θ' (⇑n⁻¹ ∘ h) h → ∀ z ∈ M, θ z = z := by
  have : CharZero K := ι.charZero
  have := G.1.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  have d : Algebra.trdeg K Ω = 1 := (hs_tr M).symm.trans G.1.2.1
  obtain ⟨x, hx⟩ := (trdeg_ne_zero_iff.1 (by rw [d]; exact one_ne_zero) : Algebra.Transcendental K Ω).transcendental
  have ax := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one d x hx
  obtain ⟨X, w, hw⟩ : ∃ (X : ClosedCurveField p) (w : X.Ω), Transcendental (Qb p) w := by
    obtain ⟨ζ, hζ⟩ := (MarkedLine.rootsOfUnity_holds p (Qb p)).1
    have : Algebra.IsAlgebraic (Polynomial (Qb p)) (RatFunc (Qb p)) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
    refine ⟨{ Ω := AlgebraicClosure (RatFunc (Qb p)), dim := ?_, ζ := ζ, ep := hζ }, _, (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) _).injective).2 RatFunc.transcendental_X⟩
    rw [← trdeg_add_eq (Qb p) (RatFunc (Qb p)), ← trdeg_add_eq (Qb p) (Polynomial (Qb p)) (A := RatFunc (Qb p)), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero]
    simp
  obtain ⟨J, hJ, rfl⟩ := FinitelyGeneratedFields.exists_ringHom_extension_transcendental_eq x hx (X.c.comp ι) w fun c e => hw (e ▸ isAlgebraic_algebraMap _)
  replace hJ : ∀ c, J (algebraMap K Ω c) = algebraMap _ _ (ι c) := hJ
  obtain ⟨C', r, G', rs, hr, -⟩ := exists_baseChange_curve_surjective_hom hJ d hw bc hp G
  have up : ∀ (θ : Ω ≃ₐ[K] Ω) (f : Q → Q), CarriesHomTo θ (f ∘ h) h → ∃ η : X.Ω ≃ₐ[Qb p] X.Ω, CarriesHomTo η (f ∘ h.comp r) (h.comp r) := fun θ f c => by
    obtain ⟨s, s1, s2⟩ := exists_ringEquiv_extending_apply_eq X.dim (.refl _) hw (transcendental_map_baseChange hJ d hw fun o => hx ((isAlgebraic_algHom_iff θ.toAlgHom θ.injective).1 o))
    obtain ⟨t, ht⟩ := exists_algEquiv_of_embeddings_agree ax ((s : X.Ω →+* X.Ω).comp J) (J.comp θ) (fun c => by
      change J (θ _) = s (J _)
      rw [θ.commutes, hJ, s1]; rfl) s2.symm
    have := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one X.dim _ hw
    have : Algebra.IsAlgebraic (adjoin (Qb p) (J '' K⟮x⟯)) X.Ω := hs_alg (adjoin_simple_le_iff.2 (subset_adjoin _ (J '' K⟮x⟯) ⟨x, mem_adjoin_simple_self _ _, rfl⟩))
    obtain ⟨u, hu⟩ := AbsoluteGenusZero.exists_algEquiv_extending ι J hJ K⟮x⟯ _ rfl x ax hw t
    obtain ⟨η, e⟩ : ∃ η : X.Ω ≃ₐ[Qb p] X.Ω, ∀ z, η (J z) = J (θ z) :=
      ⟨.ofRingEquiv (f := u.toRingEquiv.trans s) fun c => (congrArg s (u.commutes (algebraMap (Qb p) _ c))).trans (s1 c), fun z => (congrArg s (hu z).symm).trans (ht z)⟩
    have st : ∀ z ∈ M, θ z ∈ M := fun z m => by
      obtain ⟨y, q⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) (θ z)).2 fun u => by
        obtain ⟨v, v1, -⟩ := c ⟨u, AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed M u⟩
        exact (v1 z).trans (congrArg θ (v.1.commutes ⟨z, m⟩))
      exact q ▸ y.2
    refine ⟨η, fun a => ?_⟩
    have l : adjoin (Qb p) (J '' M) ≤ (adjoin (Qb p) (J '' M)).comap η.toAlgHom := adjoin_le_iff.2 (by
      rintro _ ⟨y, o, rfl⟩
      exact show η (J y) ∈ adjoin (Qb p) (J '' M) from e y ▸ subset_adjoin _ _ ⟨_, st y o, rfl⟩)
    obtain ⟨b, hb⟩ := exists_conj_of_mapsTo_intermediateField (M := adjoin (Qb p) (J '' M)) η.toRingEquiv l a
    replace hb : ∀ z, a.1 (η z) = η (b.1 z) := hb
    obtain ⟨v, v1, v2⟩ := c (r a)
    obtain rfl : r b = v := Subtype.ext (AlgEquiv.ext fun z => θ.injective (J.injective (by rw [← v1, hr, ← e, ← e, hb, hr])))
    exact ⟨b, hb, v2⟩
  have := G'.1.2.2.2.1
  obtain ⟨_, _, hP⟩ := compact_totallyDisconnected_proP_of_qt _ (qt_of_gh G')
  obtain ⟨_, _, -, l⟩ := decompositionGroups_statement_holds p X hp _ C' Q _ G' na
  obtain ⟨V, L, Y, k', q, -, lv, -⟩ := l ⊤
  obtain ⟨O', hO⟩ := mem_range_conj_of_near_one G' ⟨V, L, Y, k', q, lv⟩
  obtain ⟨_, _, _, _, _, pre, -⟩ := exists_pre_ne_zero_of_cusp G'
  obtain ⟨O, le, ch⟩ := exists_ch_openSubgroup_le hP pre O'
  refine ⟨O, O.toSubgroup.quotient_finite_of_isOpen O.isOpen, ch, fun n θ θ' a b c z m => ?_⟩
  obtain ⟨η, b'⟩ := up _ _ b
  obtain ⟨η', c'⟩ := up _ _ c
  obtain ⟨y, rfl⟩ := hO n η η' (fun u => le (a u)) b' c'
  obtain ⟨y, rfl⟩ := G.2.2.1 y
  exact (fixed_tower_holds p K Ω Q M C h hp ⟨ι⟩ G na M _ θ ((y⁻¹).1.restrictScalars K) G.1.1 b (fun u => ⟨y * u * y⁻¹, fun _ => (y.1.symm_apply_apply _).symm, by simp⟩) z
    fun u _ => u.1.commutes ⟨z, m⟩).trans ((y⁻¹).1.commutes ⟨z, m⟩)
end
theorem x3_of (gs : SubPadicGaloisFieldClass) (_sm : TrivialCentraliserInfiniteImageUp) (bc : GroupInvariantUnderConstantChange) (_av2 : AutomorphismSubgroupStatement) : X3 := by
  classical
  intro p _ P K Ω _ _ _ _ _ L _ C p2 _ hK f d c ⟨x, y, na⟩
  obtain ⟨ι⟩ := (gs p K K hK).1
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨D, ρ, cv, r1, r2, r0, r3⟩ := exists_curve_over_closed_constants (p := p) f d c
  obtain ⟨-, k2, k3, -⟩ := kl_main p {p} K Ω L L le_rfl C _ f f d c rfl
  obtain ⟨E, _, _, _, _, j, j1, j2, j3⟩ := mvQ k2 k3
  have n1 := Ge_normal₃ L
  have := n1.map j j2
  have jn : ∀ u : ProPGrothendieck.Ge L, j u.1 = 1 ↔ u ∈ NuS L C {p} := fun u => (SetLike.ext_iff.1 j3 _).trans (Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge L).subtype_injective)
  have je : ∀ u v : ProPGrothendieck.Ge L, v * u⁻¹ ∈ NuS L C {p} → j v.1 = j u.1 := fun u v o => by simpa [mul_inv_eq_one] using (jn _).2 o
  let h := (j.subgroupMap (ProPGrothendieck.Ge L)).comp ρ
  obtain ⟨O, _, ch, H⟩ := x3_bar (h := h) bc p2 (ι.comp (IsAlgClosed.lift : _ →ₐ[K] AlgebraicClosure K).toRingHom)
    ⟨cv, ((j1.comp continuous_subtype_val).comp r1).subtype_mk _, (j.subgroupMap_surjective _).comp r2, Subgroup.ext fun u => Subtype.ext_iff.trans ((jn _).trans (r3 u).symm)⟩
    ⟨j.subgroupMap _ x, j.subgroupMap _ y, fun e => na ((jn _).1 (by simp [show j x.1 * j y.1 = j y.1 * j x.1 from congrArg Subtype.val e]))⟩
  let B : (Ω → Ω) → E → Prop := fun θ e => ∀ u : ProPGrothendieck.Ge L, ∃ v : ProPGrothendieck.Ge L, (∀ z, u.1 (θ z) = θ (v.1 z)) ∧ j v.1 = e * j u.1 * e⁻¹
  have ca : ∀ θ θ' e e', B θ e → B θ' e' → CarriesHomTo (θ ∘ θ') (MulAut.conjNormal (e' * e) ∘ h) h := fun θ θ' e e' a b u => by
    obtain ⟨v, v1, v2⟩ := a (ρ u)
    obtain ⟨w, w1, w2⟩ := b v
    obtain ⟨w, rfl⟩ := r2 w
    refine ⟨w, fun z => by simp only [Function.comp, ← r0, v1, w1], Subtype.ext (w2.trans ?_)⟩
    change _ = e' * e * j (ρ u).1 * (e' * e)⁻¹
    rw [v2]; group
  let cl : E → _ ⧸ O.toSubgroup → _ ⧸ O.toSubgroup := fun e b => (MulAut.conjNormal e b.out : (ProPGrothendieck.Ge L).map j)
  let A : (Ω ≃ₐ[K] Ω) → E → Prop := fun θ e => (∀ x, IsAlgebraic K x → θ x = x) ∧ B θ e ∧ B θ.symm e⁻¹
  have key : ∀ θ e θ' e', A θ e → A θ' e' → cl e = cl e' → ∀ x ∈ L, θ' x = θ x := fun θ e θ' e' a b q x m => by
    have mk : ∀ θ e θ' e', A θ e → A θ' e' → ∃ η : Ω ≃ₐ[algebraicClosure K Ω] Ω, η = θ.symm ∘ θ' := fun θ e θ' e' a b =>
      ⟨.ofRingEquiv (f := (θ'.trans θ.symm).toRingEquiv) fun z => θ.symm_apply_eq.2 ((b.1 _ (mem_algebraicClosure_iff.1 z.2)).trans (a.1 _ (mem_algebraicClosure_iff.1 z.2)).symm), rfl⟩
    obtain ⟨η, e1⟩ := mk _ _ _ _ a b
    obtain ⟨η', e2⟩ := mk _ _ _ _ b a
    refine θ.symm_apply_eq.1 ((congrFun e1 x).symm.trans (H (MulAut.conjNormal (e' * e⁻¹)) η η' (fun u => ?_) (e1 ▸ ca _ _ _ _ a.2.2 b.2.1) ?_ x (subset_adjoin _ _ m)))
    · obtain ⟨u, rfl⟩ := (MulAut.conjNormal e).surjective u
      obtain ⟨o, ho⟩ := QuotientGroup.mk_out_eq_mul O.toSubgroup u
      have c : ∀ e : E, MulAut.conjNormal e o.1 ∈ O.toSubgroup := fun e => (ch _ (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _) _).2 o.2
      have h1 := QuotientGroup.eq.1 (congrFun q u)
      rw [ho] at h1
      have := mul_mem (mul_mem (c e) h1) (inv_mem (c e'))
      rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right]
      simpa only [map_mul, mul_inv_rev, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using! this
    · rw [← map_inv, mul_inv_rev, inv_inv, e2]
      exact ca _ _ _ _ b.2.2 a.2.1
  have : ∀ z, ∃ τ : Ω ≃ₐ[K] Ω, ∀ θ e, A θ e → cl e = z → ∀ x ∈ L, θ x = τ x := fun z => by
    by_cases o : ∃ τ e, A τ e ∧ cl e = z
    · obtain ⟨τ, e, a, rfl⟩ := o
      exact ⟨τ, fun θ e' b q => key _ _ _ _ a b q.symm⟩
    · exact ⟨1, fun θ e a q => (o ⟨θ, e, a, q⟩).elim⟩
  choose τ hτ using this
  refine ⟨(Set.finite_range τ).toFinset, fun s θ s1 _ a sa => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t : Ω ≃ₐ[L] Ω, ∀ x, (θ.toRingEquiv * s) x = θ (t x) := ⟨.ofRingEquiv (f := s) fun z => s1 z z.2, fun _ => rfl⟩
  simp only [ActsTriviallyOnProGroup, ht] at sa
  refine ⟨τ (cl (j t)), by simp, hτ _ θ _ ⟨a, fun u => ?_, fun u => ?_⟩ rfl⟩
  · obtain ⟨_, w, e, -, b⟩ := sa u
    exact ⟨⟨_, n1.conj_mem _ w.2 t⟩, fun z => (congrArg (fun y => u.1 (θ y)) (t.apply_symm_apply z)).symm.trans (e (t.symm z)).2, by simp [je _ _ b]⟩
  · obtain ⟨v, _, e, b, -⟩ := sa ⟨_, n1.conj_mem' _ u.2 t⟩
    exact ⟨v, fun z => θ.eq_symm_apply.2 (by
      have := (e (t.symm (θ.symm z))).1
      change _ = θ (t (t.symm (u.1 (t (t.symm _))))) at this
      simpa only [AlgEquiv.apply_symm_apply] using this.symm), by simp [je _ _ b]⟩
end ProPGrothendieck.HyperbolicCurves
