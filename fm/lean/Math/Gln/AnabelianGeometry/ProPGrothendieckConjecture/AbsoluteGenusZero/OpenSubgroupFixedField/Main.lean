import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.OpenSubgroupFixedField.InertiaConjugation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ChangeOfConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SmallAdditiveMap

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.CuspidalExtension
theorem exists_fixedField_of_isOpen₂ {k F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsAlgClosed F] {M : IntermediateField k F} [Algebra.IsAlgebraic M F]
    (U : Subgroup (Ge M)) (o : IsOpen (U : Set (Ge M))) : ∃ Y : IntermediateField k F, M ≤ Y ∧ (∀ s, s ∈ U ↔ ∀ z ∈ Y, s.1 z = z) ∧ ∀ z, (∀ s ∈ U, s.1 z = z) → z ∈ Y := by
  have := isGalois_of_isAlgebraic₂ (M := M)
  let c : (F ≃ₐ[M] F) →* Ge M := (MonoidHom.id _).codRestrict _ algEquiv_mem_geometricGroup
  let W : ClosedSubgroup (F ≃ₐ[M] F) := ⟨U.comap c, (U.isClosed_of_isOpen o).preimage (continuous_id.subtype_mk algEquiv_mem_geometricGroup)⟩
  refine ⟨(fixedField W.1).restrictScalars k, fun z m => (fixedField W.1).algebraMap_mem ⟨z, m⟩, fun s => ?_, fun z h => (mem_fixedField_iff _ _).2 fun s m => h (c s) m⟩
  exact ((SetLike.ext_iff.1 (InfiniteGalois.fixingSubgroup_fixedField W) s.1).symm.trans (mem_fixingSubgroup_iff _ _))
theorem motivicLayers_of_markedGroupProP (dk : DK) : GeometricExtensionMotivicLayers := by
  rintro p _ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X - ⟨F, _, _, _, M, C, θ, h, i, mc, ic, is, ij, iπ⟩ O ψ Γ H η lc hΓ hH hη h0 -
  replace ij : ∀ s, X.j (h s) = i s.1 := ij
  replace iπ : ∀ s y, θ (X.π (i s) y) = s (θ y) := iπ
  let _ : Algebra Ω F := θ.toRingHom.toAlgebra
  have : IsScalarTower K Ω F := IsScalarTower.of_algebraMap_eq fun a => (θ.commutes a).symm
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨t, ht⟩ := mc.1.1
  obtain ⟨C', r, mc', hr⟩ := change_of_constants_adjoin (k' := Ω) mc ht
  have := mc.1.2.2.2.1
  have := mc'.1.2.2.2.1
  have := isGalois_of_isAlgebraic₂ (M := M)
  have ko : IsOpen (ψ.ker : Set O) := lc.isOpen_fiber 1
  have : CompactSpace O := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have : IsTopologicalGroup O := inferInstanceAs (IsTopologicalGroup O.toSubgroup)
  have := ψ.ker.quotient_finite_of_isOpen ko
  let ι : ψ.ker →* P := O.toSubgroup.subtype.comp ψ.ker.subtype
  have ie : Topology.IsOpenEmbedding ι := O.isOpen.isOpenEmbedding_subtypeVal.comp ko.isOpenEmbedding_subtypeVal
  obtain ⟨Y, le, hy, hz⟩ := exists_fixedField_of_isOpen₂ (ι.range.comap (h.comp r)) (ie.isOpen_range.preimage mc'.2.1)
  obtain ⟨cv, f, fs, hf, bij⟩ := dk p Ω F P ψ.ker _ Y C' _ _ ι mc' ie le hy
  have := cv.2.2.2.1
  obtain ⟨g, -, hg, gr⟩ := exists_continuous_inclusion_geometricGroup le
  obtain ⟨ρ, ε, T, hρ, hT, sp, e1, e2, e3⟩ := exists_idempotent_character_part (X.j.toMonoidHom.comp O.toSubgroup.subtype) ((X.j.continuous.isClosedEmbedding X.inj).isEmbedding.comp .subtypeVal)
    ψ f fs bij Γ H η (fun e x y => conj_mem_sUnion_inertia X e _ _) hΓ hH hη h0
  replace hρ : ∀ (e : Γ) l u v, X.j (ι (f v)) = e * X.j (ι (f u)) * e.1⁻¹ → (ρ e l 0).1 v = (l 0).1 u := hρ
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
  have ag : ∀ s s', i s = i s' → ∀ z ∈ Y, s z = s' z := fun s s' k z m =>
    s'.symm_apply_eq.1 (fx (s'⁻¹ * s) 1 (by simp [k]) z m)
  have st : ∀ s, i s ∈ Γ → ∀ z ∈ Y, s z ∈ Y := fun s k z m => hz _ fun u ⟨x, w⟩ => by
    obtain ⟨y, a, b⟩ := (hΓ _).1 (inv_mem k) x
    have := fx (s⁻¹ * (r u).1 * s) ⟨y, b.trans x.2⟩ (by
      rw [map_mul, map_mul, map_inv, ← ij, ← show ι x = h (r u) from w]
      exact (a.trans (by rw [inv_inv]; rfl)).symm) z m
    rw [← hr]
    exact s.symm_apply_eq.1 this
  choose a ha using is
  refine ⟨F, _, _, inferInstance, 1, fun _ => Y, ε, {T}, 1, fun e _ => (a e).toRingEquiv, ρ, fun _ => ⟨cv, fun z m => ⟨?_, fun e e' => ?_⟩⟩,
    fun e => ⟨fun k => ⟨fun c => ?_, fun z => ⟨fun m => ?_, st _ (by rw [ha]; exact e.2) z⟩, ?_⟩, (hT e).1, fun _ k => k ▸ (hT e).2⟩, Submodule.span_mono ?_ sp, e1, e2, by simpa using e3⟩
  · have o : IsOpen {e | a e z = z} := (ic.isClosedMap.isQuotientMap ic fun e => ⟨_, ha e⟩).isOpen_preimage.1 (by
      convert stabilizer_isOpen_of_isIntegral (K := M) z using 1
      exact Set.ext fun s => iff_of_eq (congrArg (· = z) (ag _ s (ha _) z m)))
    convert o.preimage (continuous_subtype_val (p := (· ∈ Γ))) using 1
    exact Set.ext fun e => and_iff_right rfl
  · exact ag _ (a e' * a e) (by simp [ha]) z m
  · have := iπ (a e) c
    rw [ha] at this
    exact this.symm
  · have := st (a e)⁻¹ (by rw [map_inv, ha]; exact inv_mem e.2) _ m
    exact (a e).symm_apply_apply z ▸ this
  · obtain rfl := Subsingleton.elim k 0
    exact sy e _ (ha e)
  · rintro _ ⟨e, ⟨d, k⟩, rfl⟩
    obtain ⟨s, w⟩ := mc'.2.2.1 d
    have k' : i (r s).1 = e := (ij _).symm.trans ((congrArg X.j w).trans k)
    have ex : ∀ u : Ge Y, ∃ v, g v = s⁻¹ * g u * s := fun u => gr _ fun z m => s.1.symm_apply_eq.2 (by
      have := st _ (k' ▸ e.2) z m
      rw [hr] at this
      exact (hg u _).trans (u.1.commutes ⟨_, this⟩))
    choose c hc using ex
    have hc' : ∀ u z, u.1 (s.1 z) = s.1 ((c u).1 z) := fun u z => by
      rw [← hg (c u), hc, ← hg]
      exact (s.1.apply_symm_apply _).symm
    refine ⟨0, 0, s.1.symm.restrictScalars Ω, ⟨⊤, Subgroup.normal_top⟩, fun u => c u, fun u z => ?_, fun l => ⟨fun k o => (o (Subsingleton.elim _ _)).elim, fun u => ?_⟩⟩
    · exact s.1.eq_symm_apply.2 ((hc' _ _).symm.trans (congrArg _ (s.1.apply_symm_apply z)))
    · have : Subsingleton (Ge Y ⧸ (⊤ : Subgroup (Ge Y))) := QuotientGroup.subsingleton_quotient_top
      refine Eq.trans ?_ (finsum_eq_single _ 1 fun x o => (o (this.elim _ _)).elim).symm
      exact (hc_apply_conj (mem_hc_of_mem_span (ρ e l 0)) _ _).symm.trans (sy e _ k' l _ _ fun z => by rw [hr, hr]; exact hc' _ z)
end ProPGrothendieck.AbsoluteGenusZero
