import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part03.StatementPart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.OpenSubgroupFixedField.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MarkedGroupProP

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.AbsoluteGenusZero Module AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.SurfaceActionLimitTower Filter Topology
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem surfaceGroupThreePointCase_holds₂ : CurveAtEachPlace.Z.FirstCurveCriterionStatement := by
  rintro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X - - ⟨F, _, _, _, M, C, θ, h, i, mc, ic, is, ij, iπ⟩ O Γ Δ _ H ϖ η hΓ hΔ hH hϖ hη h0
  replace ij : ∀ s, X.j (h s) = i s.1 := ij
  replace iπ : ∀ s y, θ (X.π (i s) y) = s (θ y) := iπ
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
  obtain ⟨cv, f, fs, hf, bij⟩ := markedGroupProP_holds p Ω F P O _ Y C' _ _ ι mc' ie le hy
  have := cv.2.2.2.1
  obtain ⟨g, -, hg, -⟩ := exists_continuous_inclusion_geometricGroup le
  let T : H ≃ₗ[ℂ_[p]] CurveHomProduct p fun _ : Fin 1 => Y := .ofBijective (.pi fun _ => (LinearMap.funLeft _ _ f).restrict fun l m => Submodule.subset_span (bij.mapsTo (hH.le m)))
    ⟨fun l m e => Subtype.ext (fs.injective_comp_right (congrArg (fun v => (v 0).1) e)), fun v => (bij.surjOn (mem_hc_of_mem_span (v 0))).elim fun l m => ⟨⟨l, hH.ge m.1⟩, funext fun k => Subsingleton.elim 0 k ▸ Subtype.ext m.2⟩⟩
  let ρ := fun e : Γ => T.conj (η e)
  have hρ : ∀ (e : Γ) l u v, X.j (ι (f v)) = e * X.j (ι (f u)) * e.1⁻¹ → (ρ e l 0).1 v = (l 0).1 u := fun e => T.surjective.forall.2 fun l u v w => by
    rw [LinearEquiv.conj_apply_apply, T.symm_apply_apply]; exact hη e l _ _ w
  have fj : ∀ u, X.j (ι (f u)) = i (r (g u)).1 := fun u => (congrArg X.j (hf u (g u) fun z => (hg u z).symm)).trans (ij _)
  have sy : ∀ (e : Γ) s, i s = e → ∀ l (u v : Ge Y), (∀ z, v.1 (s z) = s (u.1 z)) → (ρ e l 0).1 v = (l 0).1 u := fun e s k l u v w => hρ e l u v (by
    rw [fj, fj, ← k, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg i (eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z => by simpa only [AlgEquiv.mul_apply, hr, hg] using w z)))
  have fx : ∀ s x, i s = X.j (ι x) → ∀ z ∈ Y, s z = z := fun s x k => by
    have c : ∀ c, s (algebraMap Ω F c) = algebraMap Ω F c := fun c => by
      refine (iπ s c).symm.trans ?_
      rw [k, (X.ex _).2 ⟨_, rfl⟩]; rfl
    let s' : Ge (adjoin Ω (t : Set F)) := ⟨.ofRingEquiv (f := s.toRingEquiv) fun z =>
      ringEquiv_fixes_adjoin_of_fixes_generators s.toRingEquiv t c (fun z m => s.commutes ⟨z, ht ▸ subset_adjoin _ _ m⟩) z.1 z.2, algEquiv_mem_geometricGroup _⟩
    have : (r s').1 = s := AlgEquiv.ext (hr s')
    exact (hy s').1 ⟨x, X.inj (by rw [← k, ← this]; exact (ij _).symm)⟩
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
end ProPGrothendieck.MotivicMarkedExtensions
