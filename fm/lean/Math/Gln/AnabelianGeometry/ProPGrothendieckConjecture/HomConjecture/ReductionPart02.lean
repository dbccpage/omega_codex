import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Homomorphisms.GeometricKernelField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part05

noncomputable section
namespace ProPGrothendieck
open IntermediateField

theorem isAlgebraic_subfield_of_transcendental_mem {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} {C} (cv : Cv L C) (y : Ω)
    (hy : Transcendental K y) (S : Subfield Ω) (hk : ∀ c, algebraMap K Ω c ∈ S) (hS : y ∈ S) : Algebra.IsAlgebraic S Ω := by
  have := cv.2.2.2.1
  have h1 := trdeg_add_eq K L (A := Ω)
  rw [cv.2.1, trdeg_eq_zero_iff.2 this, add_zero] at h1
  have h2 : AlgebraicIndependent K (fun _ : Unit => y) := algebraicIndependent_unique_type_iff.2 hy
  have h3 := (h2.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [← h1]; simp)).isAlgebraic_field
  rw [Set.range_const] at h3
  exact ⟨fun z => isAlgebraic_subring_map_of_adjoin (RingHom.id Ω) S.toSubring y hk hS h3 z⟩

theorem homReductionSecond_main : TrivialCaseMapsIntoConstants := by
  intro p _ K K1 Ω Ω' E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L L' C' A e φ j vt vh cv h1 f ⟨θ, a1, a2, a3⟩ z
  by_contra hz
  have : CharZero K1 := charZero_of_injective_algebraMap (algebraMap K K1).injective
  have : CharZero (algebraicClosure K Ω') := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K Ω') := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K1 Ω) := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K1 Ω) := IsAlgClosure.isAlgClosed K1
  have hy : Transcendental K1 (θ z) := fun h => hz (by
    rw [a2] at h; exact (isAlgebraic_algHom_iff L.val L.val.toRingHom.injective).1 h)
  have hz' : Transcendental K (z : Ω') := fun h => hy ((h.algHom θ).tower_top K1)
  let ι : algebraicClosure K Ω' →+* algebraicClosure K1 Ω := e.toRingHom.codRestrict _ fun x =>
    mem_algebraicClosure_iff.2 (((Algebra.IsAlgebraic.isAlgebraic (R := K) x).algHom e).tower_top K1)
  let U := adjoin (algebraicClosure K1 Ω) (Set.range θ)
  let J : Ω' →+* U := θ.toRingHom.codRestrict U fun x => subset_adjoin _ _ ⟨x, rfl⟩
  have cx : Cx ι J := by
    refine constantExtensionLinearDisjoint_holds₂ _ _ ι Ω' U J z (fun c => Subtype.ext (a1 c)) ?_ ?_ fun h => hy ?_
    · apply map_injective U.val
      rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val, ← Set.range_comp]; rfl
    · exact isAlgebraic_subfield_of_transcendental_mem vt.cv z hz' (algebraicClosure K Ω')⟮(z : Ω')⟯.toSubfield
        (fun c => (algebraicClosure K Ω')⟮(z : Ω')⟯.algebraMap_mem (algebraMap K _ c)) (mem_adjoin_simple_self _ _)
    · exact (h.algHom U.val).restrictScalars K1
  have key : ∀ t : Ge L', ∃ σ : Ω ≃+* Ω, (∀ x, σ (θ x) = θ (t.1 x)) ∧ ∀ c : algebraicClosure K1 Ω, σ c = c := fun t => by
    obtain ⟨τ, ⟨b1, b2⟩, -⟩ := constantExtension_map _ _ ι Ω' U J cx ι Ω' U J cx rfl (t.1 : Ω' →+* Ω') (RingEquiv.refl _) (RingEquiv.refl _)
      (fun c => (hm_mem t.1).1 t.2 c (mem_algebraicClosure_iff.1 c.2)) fun _ => rfl
    obtain ⟨σ, hσ⟩ := exists_ringEquiv_comp_eq_of_isAlgebraic_fieldRange U.val.toRingHom (U.val.toRingHom.comp τ)
      (isAlgebraic_subfield_of_transcendental_mem cv _ hy _ (fun c => ⟨algebraMap (algebraicClosure K1 Ω) U (algebraMap K1 _ c), rfl⟩) ⟨J z, rfl⟩)
      (isAlgebraic_subfield_of_transcendental_mem cv _ hy _ (fun c => ⟨algebraMap (algebraicClosure K1 Ω) U (algebraMap K1 _ c), congrArg Subtype.val (b2 _)⟩)
        ⟨J z, (congrArg Subtype.val (b1 z)).trans (congrArg θ (t.1.commutes z))⟩)
    exact ⟨σ, fun x => (hσ (J x)).trans (congrArg Subtype.val (b1 x)),
      fun c => (hσ (algebraMap _ U c)).trans (congrArg Subtype.val (b2 c))⟩
  choose σ s1 s2 using key
  let S : Subfield Ω := ⨅ t, RingHom.eqLocusField (σ t : Ω →+* Ω) (RingHom.id Ω)
  have := isAlgebraic_subfield_of_transcendental_mem cv _ hy S (fun c => Subfield.mem_iInf.2 fun t => s2 t (algebraMap K1 _ c))
    (Subfield.mem_iInf.2 fun t => (s1 t z).trans (congrArg θ (t.1.commutes z)))
  obtain ⟨B, hB⟩ := cv.1
  have rt : ∀ t x, σ t x ∈ (minpoly S x).rootSet Ω := fun t x => by
    let g : Ω →ₐ[S] Ω := ⟨σ t, fun c => Subfield.mem_iInf.1 c.2 t⟩
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), ?_⟩
    change Polynomial.aeval (g x) _ = 0
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have lf : ∀ d : (Ge L').map j, ∃ t : Ge L', j t = d := fun d => let ⟨t, a, b⟩ := d.2; ⟨⟨t, a⟩, b⟩
  choose r hr using lf
  have := vt.inf
  obtain ⟨d, d', ne, h⟩ := Finite.exists_ne_map_eq_of_infinite
    fun d : (Ge L').map j => fun x : B => (⟨σ (r d) x, rt _ _⟩ : (minpoly S (x : Ω)).rootSet Ω)
  have hL : ∀ x ∈ L, σ (r d) x = σ (r d') x := fun x hx => by
    rw [← hB] at hx
    induction hx using adjoin_induction with
    | mem x hx => exact congrArg Subtype.val (congrFun h ⟨x, hx⟩)
    | algebraMap c => exact (s2 _ (algebraMap K1 _ c)).trans (s2 _ (algebraMap K1 _ c)).symm
    | add x y _ _ a b => rw [map_add, map_add, a, b]
    | mul x y _ _ a b => rw [map_mul, map_mul, a, b]
    | inv x _ a => rw [map_inv₀, map_inv₀, a]
  let s : Ω ≃ₐ[L] Ω := AlgEquiv.ofRingEquiv (f := (σ (r d)).trans (σ (r d')).symm) fun x =>
    (RingEquiv.symm_apply_eq _).2 (hL x x.2)
  have hs : s ∈ Ge L := (hm_mem s).2 fun x hx => (RingEquiv.symm_apply_eq _).2
    ((s2 _ ⟨x, mem_algebraicClosure_iff.2 hx⟩).trans (s2 _ ⟨x, mem_algebraicClosure_iff.2 hx⟩).symm)
  have h4 := a3 s ((r d').1⁻¹ * (r d).1) fun x => (RingEquiv.eq_symm_apply _).2 (by
    rw [s1, ← AlgEquiv.mul_apply, mul_inv_cancel_left]; exact (s1 _ x).symm)
  rw [h1 s hs, map_mul, map_inv, inv_mul_eq_one, hr, hr] at h4
  exact ne (Subtype.ext h4.symm)
end ProPGrothendieck
