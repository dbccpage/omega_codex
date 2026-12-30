import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.OpenSubgroupFixedField.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MarkedGroupProP

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open IntermediateField ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.AbsoluteGenusZero
variable {p : ℕ} [Fact p.Prime] {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [MeasureValuedCocycles.Pf P]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {j : P →* E} {π : E →* (Ω ≃ₐ[K] Ω)}
theorem cyclic_layer_parts_cut_out_of_curves [CharZero K] [CompactSpace E] (jc : Continuous j) (ji : Function.Injective j) (πk : π.ker = j.range) {I : Set (Set P)} (hI : ∀ e, ∀ y ∈ ⋃₀ I, ∃ z ∈ ⋃₀ I, j z = e * j y * e⁻¹) (c : IsHyperbolicCurveArithmeticGroup p {p} I j π)
    (O : OpenSubgroup P) (ψ : O →* ℂ_[p]) (Γ : Subgroup E) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Γ →* Module.End ℂ_[p] H) (lc : IsLocallyConstant ψ)
    (hΓ : ∀ e, e ∈ Γ ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹ ∧ ψ y = ψ x) (hH : ∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p {x : ψ.ker | x.1.1 ∈ ⋃₀ I} ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x)
    (hη : ∀ (e : Γ) (l : H) (x y : ψ.ker), j y.1 = e.1 * j x.1 * e.1⁻¹ → (η e l).1 y = l.1 x) (h0 : H ≠ ⊥) :
    AbsoluteGenusZero.IsCutOutOfCurves (fun e : Γ => π e) η (Subfield.closure (Set.range ψ)) := by
  obtain ⟨F, _, _, _, M, C, θ, h, i, mc, ic, is, ij, iπ⟩ := c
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
  obtain ⟨cv, f, fs, hf, bij⟩ := markedGroupProP_holds p Ω F P ψ.ker _ Y C' _ _ ι mc' ie le hy
  have := cv.2.2.2.1
  obtain ⟨g, -, hg, gr⟩ := exists_continuous_inclusion_geometricGroup le
  obtain ⟨ρ, ε, T, hρ, hT, sp, e1, e2, e3⟩ := exists_idempotent_character_part (j.comp O.toSubgroup.subtype) ((jc.isClosedEmbedding ji).isEmbedding.comp .subtypeVal)
    ψ f fs bij Γ H η (fun e _ _ k m => let ⟨_, a, b⟩ := hI e _ m; (congrArg (· ∈ ⋃₀ I) (ji (b.trans k.symm))).mp a) hΓ hH hη h0
  replace hρ : ∀ (e : Γ) l u v, j (ι (f v)) = e * j (ι (f u)) * e.1⁻¹ → (ρ e l 0).1 v = (l 0).1 u := hρ
  have fj : ∀ u, j (ι (f u)) = i (r (g u)).1 := fun u => (congrArg j (hf u (g u) fun z => (hg u z).symm)).trans (ij _)
  have sy : ∀ (e : Γ) s, i s = e → ∀ l (u v : Ge Y), (∀ z, v.1 (s z) = s (u.1 z)) → (ρ e l 0).1 v = (l 0).1 u := fun e s k l u v w => hρ e l u v (by
    rw [fj, fj, ← k, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg i (eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z => by simpa only [AlgEquiv.mul_apply, hr, hg] using w z)))
  have fx : ∀ s x, i s = j (ι x) → ∀ z ∈ Y, s z = z := fun s x k => by
    have c : ∀ c, s (algebraMap Ω F c) = algebraMap Ω F c := fun c => by
      refine (iπ s c).symm.trans ?_
      rw [k, show π (j (ι x)) = 1 from πk.ge ⟨_, rfl⟩]; rfl
    let s' : Ge (adjoin Ω (t : Set F)) := ⟨.ofRingEquiv (f := s.toRingEquiv) fun z =>
      ringEquiv_fixes_adjoin_of_fixes_generators s.toRingEquiv t c (fun z m => s.commutes ⟨z, ht ▸ subset_adjoin _ _ m⟩) z.1 z.2, algEquiv_mem_geometricGroup _⟩
    have : (r s').1 = s := AlgEquiv.ext (hr s')
    exact (hy s').1 ⟨x, ji (by rw [← k, ← this]; exact (ij _).symm)⟩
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
    have k' : i (r s).1 = e := (ij _).symm.trans ((congrArg j w).trans k)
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
theorem proTwoSectionsEllipticCurve_holds₂ : CharacterAuxStatement := by
  intro p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 _ _ _ K κ E _ _ _ _ _ _ _ _ _ ι j π jc ji _ _ πk hI _ _ c O ψ Γ H η lc hΓ hH hη h0 _
  have : MeasureValuedCocycles.Pf Q := {}
  exact cyclic_layer_parts_cut_out_of_curves jc ji πk hI c O ψ Γ H η lc hΓ hH hη h0
theorem proTwoSectionsEllipticCurve_proof : CharacterAuxStatement := proTwoSectionsEllipticCurve_holds₂
end ProPGrothendieck.CurveTowers.A
