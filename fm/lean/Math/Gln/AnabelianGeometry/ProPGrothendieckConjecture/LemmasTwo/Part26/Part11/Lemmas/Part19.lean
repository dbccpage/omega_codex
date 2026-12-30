import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.OpenSubgroupFixedField.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MarkedGroupProP

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.AbsoluteGenusZero Module AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.SurfaceActionLimitTower Filter Topology
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem exists_curve_layer_classes_forall_prime {p l : ℕ} [Fact p.Prime] {k F P N : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsAlgClosed F] [Group P] [TopologicalSpace P] [MeasureValuedCocycles.Pf P] [Group N] [TopologicalSpace N]
    {M Y : IntermediateField k F} {C} {h : Ge M →* P} {𝓘} {i : N →* P} (mc : IsHyperbolicCurveProGroup l Set.univ 𝓘 M C h) (ie : Topology.IsOpenEmbedding i) (le : M ≤ Y) (hy : ∀ s, h s ∈ i.range ↔ ∀ z ∈ Y, s.1 z = z) :
    Cv Y ∅ ∧ ∃ f : Ge Y →* N, Function.Surjective f ∧ (∀ (s : Ge Y) (s' : Ge M), (∀ z, s.1 z = s'.1 z) → i (f s) = h s') ∧ Set.BijOn (· ∘ f) (AbsoluteGenusZero.PadicComplexHoms p {x | i x ∈ ⋃₀ 𝓘}) (AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel Y ∅ p : Set (Ge Y))) := by
  have a1 := have := mc.1.2.2.2.1; ker_le_of_inertia_mem h mc.2.2.2.1
  obtain ⟨cv, hc, hs, -, -, hI⟩ := mc
  have oj : IsOpen ((i.range.comap h : Subgroup _) : Set (Ge M)) := ie.isOpen_range.preimage hc
  have cy : Cv Y ∅ := cv_of_isOpen_fixing cv le (by convert oj using 1; exact Set.ext fun s => (hy s).symm)
  have := cv.2.2.2.1
  have := cy.2.2.2.1
  have := compactSpace_geometricGroup₂ (M := Y)
  obtain ⟨j, jc, je, jr⟩ := exists_continuous_inclusion_geometricGroup le
  have ji : Function.Injective j := fun s t e => Subtype.ext (AlgEquiv.ext fun x => by rw [← je, e, je])
  have rg : j.range = i.range.comap h := le_antisymm (by rintro _ ⟨s, rfl⟩; exact (hy _).2 fun z m => (je s z).trans (s.1.commutes ⟨z, m⟩)) fun s m => jr s ((hy s).1 m)
  have jo : Topology.IsOpenEmbedding j := ⟨(jc.isClosedEmbedding ji).isEmbedding, by convert oj using 1; exact congrArg SetLike.coe rg⟩
  let f : Ge Y →* N := (MonoidHom.ofInjective ie.injective).symm.toMonoidHom.comp ((h.comp j).codRestrict _ fun s => rg.le ⟨s, rfl⟩)
  have fe : ∀ s, i (f s) = h (j s) := fun s => MonoidHom.apply_ofInjective_symm ie.injective _
  have lift : ∀ x s, h s = i x → ∃ t, j t = s ∧ f t = x := fun x s e => by
    obtain ⟨t, rfl⟩ := rg.ge (show h s ∈ i.range from ⟨x, e.symm⟩)
    exact ⟨t, rfl, ie.injective ((fe t).trans e)⟩
  have fs : Function.Surjective f := fun x => let ⟨s, e⟩ := hs (i x); let ⟨t, _, w⟩ := lift x s e; ⟨t, w⟩
  have fc : Continuous f := ie.isInducing.continuous_iff.2 (by convert hc.comp jc using 1; exact funext fe)
  have := ie.isEmbedding.t2Space
  refine ⟨cy, f, fs, fun s s' e => (fe s).trans (congrArg h (Subtype.ext (AlgEquiv.ext fun x => (je s x).trans (e x)))), ?_, fs.injective_comp_right.injOn, ?_⟩
  · rintro l ⟨c, a, z⟩
    have a' : ∀ x y, (l ∘ f) (x * y) = (l ∘ f) x + (l ∘ f) y := fun x y => by simp [a]
    refine ⟨c.comp fc, a', fun x m => eq_zero_of_forall_norm_lt fun ε e => ?_⟩
    obtain ⟨U, u1, u2, u3, u⟩ := exists_open_normal_subgroup_norm_lt (c.comp fc) a' e
    refine (u x).1 (Subgroup.mem_sInf.1 m U ⟨u1, u2, u3, fun V v _ s w => (u s).2 ?_⟩)
    rw [Function.comp, z _ ⟨_, hI.ge ⟨V, v, rfl⟩, j s, fun x m => by rw [je]; exact w x m, (fe s).symm⟩, norm_zero]
    exact e
  · rintro l ⟨c, a, z⟩
    have z' : ∀ V, IsPlaceTrivialOnConstants k V → ∀ t, (∀ x ∈ V, V.valuation ((j t).1 x - x) < 1) → l t = 0 := fun V v t w =>
      z t (Subgroup.mem_sInf.2 fun U u => u.2.2.2 V v (Set.notMem_empty _) t fun x m => je t x ▸ w x m)
    have kr : ∀ t, f t = 1 → l t = 0 := fun t e => eq_zero_of_forall_norm_lt fun ε e' => by
      obtain ⟨U, -, u2, -, u⟩ := exists_open_normal_subgroup_norm_lt c a e'
      have := a1 (U.map j) (jo.isOpenMap _ u2) ?_ (show h (j t) = 1 by rw [← fe, e, map_one])
      · exact (u t).1 ((Subgroup.mem_map_iff_mem ji).1 this)
      · intro V v o s w
        obtain ⟨t, rfl, -⟩ := lift 1 s ((o.le ⟨s, w, rfl⟩).trans (map_one i).symm)
        exact ⟨t, (u t).2 (by rwa [z' V v t w, norm_zero]), rfl⟩
    have eq : ∀ s t, f s = f t → l s = l t := fun s t e => by
      rw [show s = s * t⁻¹ * t by simp, a, kr _ (by simp [e]), zero_add]
    have q : (l ∘ Function.surjInv fs) ∘ f = l := funext fun t => eq _ _ (Function.surjInv_eq fs _)
    refine ⟨l ∘ Function.surjInv fs, ⟨(fc.isClosedMap.isQuotientMap fc fs).continuous_iff.2 (q.symm ▸ c), fun x y => ?_, ?_⟩, q⟩
    · exact (eq _ _ (by simp [Function.surjInv_eq])).trans (a _ _)
    · rintro x ⟨_, m, r⟩
      obtain ⟨V, v, rfl⟩ := hI.le m
      obtain ⟨s, w, e⟩ := r
      obtain ⟨t, rfl, rfl⟩ := lift x s e
      exact (congrFun q t).trans (z' V v t w)
theorem necessityAuxiliaryStatement_holds : NecessityAuxiliaryStatement := by
  rintro p _ g K Ω P E _ _ _ _ _ _ _ _ _ _ _ j π - - - xt - - l ⟨F, _, _, _, M, C, θ, h, i, mc, ic, is, ij, iπ⟩ O Γ Δ _ H ϖ η hΓ hΔ hH hϖ hη h0
  replace ij : ∀ s, j (h s) = i s.1 := ij
  replace iπ : ∀ s y, θ (π (i s) y) = s (θ y) := iπ
  let _ : Algebra Ω F := θ.toRingHom.toAlgebra
  have : IsScalarTower K Ω F := IsScalarTower.of_algebraMap_eq fun a => (θ.commutes a).symm
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨t, ht⟩ := mc.1.1
  obtain ⟨C', r, mc', hr⟩ := AbsoluteGenusZero.change_of_constants_adjoin (k' := Ω) mc ht
  have := mc.1.2.2.2.1
  have := mc'.1.2.2.2.1
  have := isGalois_of_isAlgebraic₂ (M := M)
  let ι : O →* P := O.toSubgroup.subtype
  have ie : Topology.IsOpenEmbedding ι := O.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨Y, le, hy, hz⟩ := exists_fixedField_of_isOpen₂ (ι.range.comap (h.comp r)) (ie.isOpen_range.preimage mc'.2.1)
  obtain ⟨cv, f, fs, hf, bij⟩ := exists_curve_layer_classes_forall_prime (p := p) mc' ie le hy
  have := cv.2.2.2.1
  obtain ⟨g, -, hg, -⟩ := exists_continuous_inclusion_geometricGroup le
  let T : H ≃ₗ[ℂ_[p]] CurveHomProduct p fun _ : Fin 1 => Y := .ofBijective (.pi fun _ => (LinearMap.funLeft _ _ f).restrict fun l m => Submodule.subset_span (bij.mapsTo (hH.le m)))
    ⟨fun l m e => Subtype.ext (fs.injective_comp_right (congrArg (fun v => (v 0).1) e)), fun v => (bij.surjOn (mem_hc_of_mem_span (v 0))).elim fun l m => ⟨⟨l, hH.ge m.1⟩, funext fun k => Subsingleton.elim 0 k ▸ Subtype.ext m.2⟩⟩
  let ρ := fun e : Γ => T.conj (η e)
  have hρ : ∀ (e : Γ) l u v, j (ι (f v)) = e * j (ι (f u)) * e.1⁻¹ → (ρ e l 0).1 v = (l 0).1 u := fun e => T.surjective.forall.2 fun l u v w => by
    rw [LinearEquiv.conj_apply_apply, T.symm_apply_apply]; exact hη e l _ _ w
  have fj : ∀ u, j (ι (f u)) = i (r (g u)).1 := fun u => (congrArg j (hf u (g u) fun z => (hg u z).symm)).trans (ij _)
  have sy : ∀ (e : Γ) s, i s = e → ∀ l (u v : Ge Y), (∀ z, v.1 (s z) = s (u.1 z)) → (ρ e l 0).1 v = (l 0).1 u := fun e s k l u v w => hρ e l u v (by
    rw [fj, fj, ← k, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg i (eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z => by simpa only [AlgEquiv.mul_apply, hr, hg] using w z)))
  have fx : ∀ s x, i s = j (ι x) → ∀ z ∈ Y, s z = z := fun s x k => by
    have c : ∀ c, s (algebraMap Ω F c) = algebraMap Ω F c := fun c => by
      refine (iπ s c).symm.trans ?_
      rw [k, show π (j _) = 1 from xt.2.2.2.2.ge ⟨_, rfl⟩]; rfl
    let s' : Ge (adjoin Ω (t : Set F)) := ⟨.ofRingEquiv (f := s.toRingEquiv) fun z =>
      ringEquiv_fixes_adjoin_of_fixes_generators s.toRingEquiv t c (fun z m => s.commutes ⟨z, ht ▸ subset_adjoin _ _ m⟩) z.1 z.2, algEquiv_mem_geometricGroup _⟩
    have : (r s').1 = s := AlgEquiv.ext (hr s')
    exact (hy s').1 ⟨x, xt.2.1 (by rw [← k, ← this]; exact (ij _).symm)⟩
  have ag : ∀ s s' (e e' : Γ), i s = e → i s' = e' → (e' : Γ ⧸ Δ) = e → ∀ z ∈ Y, s z = s' z := fun s s' e e' k k' o z m => ((hΔ _).1 (QuotientGroup.eq.1 o)).elim fun x w =>
    s'.symm_apply_eq.1 (fx (s'⁻¹ * s) x (by rw [map_mul, map_inv, k, k']; exact w.symm) z m)
  have st : ∀ s, i s ∈ Γ → ∀ z ∈ Y, s z ∈ Y := fun s k z m => hz _ fun u ⟨x, w⟩ => by
    obtain ⟨y, a⟩ := (hΓ _).1 (inv_mem k) x
    have := fx (s⁻¹ * (r u).1 * s) y (by
      rw [map_mul, map_mul, map_inv, ← ij, ← show ι x = h (r u) from w]
      exact (a.trans (by rw [inv_inv]; rfl)).symm) z m
    rw [← hr]
    exact s.symm_apply_eq.1 this
  choose a ha using is
  have : Nontrivial H := Submodule.nontrivial_iff_ne_bot.2 h0
  have := T.symm.surjective.nontrivial
  refine ⟨F, _, _, inferInstance, 1, fun _ => Y, 1, 1, fun _ => T, ⟨1, fun e _ => (a e.out).toRingEquiv, fun e => ρ e.out, fun _ => ⟨cv, fun z m => ⟨?_, fun e e' => ag _ (a e'.out * a e.out) _ (e'.out * e.out) (ha _) (by simp [ha]) (by simp) z m⟩⟩,
    fun e => ⟨fun k => ⟨fun c => ?_, fun z => ⟨fun m => ?_, st _ (by rw [ha]; exact e.out.2) z⟩, ?_⟩, .one_left _, by rintro _ ⟨_, rfl⟩; exact LinearMap.ext fun l => by simp [ρ]⟩, Submodule.subset_span ?_, one_mul _, fun o => (exists_ne 0).elim fun v w => w (LinearMap.congr_fun o v), by simp [Module.End.one_eq_id]⟩,
    fun v w e => funext fun k => Subsingleton.elim 0 k ▸ T.injective (by simpa using e)⟩
  · have o : IsOpen {e | a e z = z} := (ic.isClosedMap.isQuotientMap ic fun e => ⟨_, ha e⟩).isOpen_preimage.1 (by
      convert stabilizer_isOpen_of_isIntegral (K := M) z using 1
      exact Set.ext fun s => iff_of_eq (congrArg (· = z) (s.symm_apply_eq.1 (fx (s⁻¹ * a (i s)) 1 (by simp [ha]) z m))))
    refine (QuotientGroup.isQuotientMap_mk Δ).isOpen_preimage.1 ?_
    convert o.preimage (continuous_subtype_val (p := (· ∈ Γ))) using 1
    exact Set.ext fun e => (and_iff_right rfl).trans (iff_of_eq (congrArg (· = z) (ag _ _ _ e (ha _) (ha _) (QuotientGroup.out_eq' _).symm z m)))
  · have := iπ (a e.out) c
    rw [ha] at this
    rw [← e.out_eq', hϖ, e.out_eq']
    exact this.symm
  · have := st (a e.out)⁻¹ (by rw [map_inv, ha]; exact inv_mem e.out.2) _ m
    exact (a e.out).symm_apply_apply z ▸ this
  · obtain rfl := Subsingleton.elim k 0
    exact sy _ _ (ha _)
  refine ⟨0, 0, 1, ⟨⊤, Subgroup.normal_top⟩, fun u => u, fun u z => rfl, fun l => ⟨fun k o => (o (Subsingleton.elim _ _)).elim, fun u => ?_⟩⟩
  have : Subsingleton (Ge Y ⧸ (⊤ : Subgroup (Ge Y))) := QuotientGroup.subsingleton_quotient_top
  refine Eq.trans ?_ (finsum_eq_single _ 1 fun x o => (o (this.elim _ _)).elim).symm
  exact (hc_apply_conj (mem_hc_of_mem_span (l 0)) _ _).symm
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
