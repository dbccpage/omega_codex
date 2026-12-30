import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Complements.Basic

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.E
open ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K ProPGrothendieck.CuspidalExtension ProPGrothendieck.AbsoluteGenusZero Module AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.SurfaceActionLimitTower Filter Topology
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem monodromyConditionNecessary_holds : MonodromyTensorLemmas.MonodromyConditionNecessary := by
  rintro p _ g K Ω P E _ _ _ _ _ _ _ _ _ _ _ j π - - - xt - - l ⟨F, _, _, _, M, C, θ, h, i, mc, ic, is, ij, iπ⟩ O Γ Δ _ H ϖ η hΓ hΔ hH hϖ hη
  rw [← T1.K.M.m_hc] at hH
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
  refine ⟨F, _, _, inferInstance, 1, fun _ => Y, fun e => ρ e.out, Set.univ, ⟨1, fun e _ => (a e.out).toRingEquiv, fun _ => ⟨cv, fun z m => ⟨?_, fun e e' => ag _ (a e'.out * a e.out) _ (e'.out * e.out) (ha _) (by simp [ha]) (by simp) z m⟩⟩,
    fun e k => ⟨fun c => ?_, fun z => ⟨fun m => ?_, st _ (by rw [ha]; exact e.out.2) z⟩, ?_⟩⟩, fun e _ => (LinearMap.trace_conj' _ T).symm.trans (by simp [ρ]), rfl⟩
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
end ProPGrothendieck.MonodromyTensorLemmas.E
