import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConjugationExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtension.CosetSums

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
theorem exists_galois_smul_eq_of_isometry {p : ℕ} [Fact p.Prime] (σ : ℂ_[p] ≃+* ℂ_[p]) (h : ∀ z, ‖σ z‖ = ‖z‖) : ∃ g : padicAbsGaloisGroup p, ∀ c, g • c = σ c := by
  have c : Continuous σ := (AddMonoidHomClass.isometry_of_norm σ h).continuous
  have q : ∀ x : ℚ_[p], σ (algebraMap _ _ x) = algebraMap _ _ x := fun x =>
    (Padic.denseRange_ratCast p).induction_on x (isClosed_eq (c.comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _)) fun r => by simp
  let s : ℂ_[p] ≃ₐ[ℚ_[p]] ℂ_[p] := { σ with commutes' := q }
  refine ⟨s.restrictNormal (PadicAlgCl p), fun x => ?_⟩
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (galoisExtendCompletion_continuous _) c
  | ih a => exact (padicAbsGalois_smul_coe _ a).trans (s.restrictNormal_commutes _ a)
section
variable {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra K F] [Algebra k F] [IsScalarTower k K F]
theorem exists_transcendental_isAlgebraic_adjoin [Algebra.IsAlgebraic k K] (h : Algebra.trdeg K F = 1) : ∃ t : F, Transcendental K t ∧ Algebra.IsAlgebraic k⟮t⟯ F := by
  obtain ⟨s, b⟩ := exists_isTranscendenceBasis k F
  have e := b.cardinalMk_eq_trdeg
  rw [← trdeg_add_eq k K (A := F), h, trdeg_eq_zero, zero_add] at e
  obtain ⟨t, rfl⟩ := Cardinal.mk_set_eq_one_iff.1 e
  refine ⟨t, fun a => b.1.transcendental ⟨t, rfl⟩ (a.restrictScalars k), ?_⟩
  have a := b.isAlgebraic_field
  rwa [Subtype.range_coe] at a
theorem exists_ringAut_fixing_lifting_constants [IsAlgClosed F] {t : F} (h : Transcendental K t) [a : Algebra.IsAlgebraic k⟮t⟯ F] (g : RingAut K) :
    ∃ A : RingAut F, A t = t ∧ ∀ c, A (algebraMap K F c) = algebraMap K F (g c) := by
  have : Algebra.IsAlgebraic K⟮t⟯ F := ⟨fun z => (a.1 z).tower_top_of_subalgebra_le (A := k⟮t⟯.toSubalgebra) (B := (K⟮t⟯.restrictScalars k).toSubalgebra)
    (adjoin_simple_le_iff.2 (mem_adjoin_simple_self K t))⟩
  have : IsAlgClosure K⟮t⟯ F := ⟨inferInstance, inferInstance⟩
  let e := (RatFunc.algEquivOfTranscendental t h).toRingEquiv
  let r : RatFunc K ≃+* RatFunc K := IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv g)
  let A : RingAut F := IsAlgClosure.equivOfEquiv F F (e.symm.trans (r.trans e))
  have q : ∀ P : K[X], algebraMap _ F (e (algebraMap _ _ P)) = aeval t P := fun P => by
    rw [show e _ = _ from RatFunc.algEquivOfTranscendental_algebraMap t h P, ← aeval_algebraMap_apply]; rfl
  have a : ∀ P : K[X], A (aeval t P) = aeval t (P.map g.toRingHom) := fun P => by
    rw [← q, ← q, IsAlgClosure.equivOfEquiv_algebraMap, RingEquiv.trans_apply, e.symm_apply_apply, RingEquiv.trans_apply, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    rfl
  exact ⟨A, by simpa using a X, fun c => by simpa using a (C c)⟩
theorem exists_cover_with_automorphism_lifts [IsAlgClosed K] [IsAlgClosed F] [Algebra.IsAlgebraic k K] {C : IntermediateField K F} (h : Cv C ∅) : ∃ (X : IntermediateField K F) (t : X), C ≤ X ∧ Cv X ∅ ∧ Transcendental K t ∧
    ∀ g : RingAut K, (∀ c : k, g (algebraMap k K c) = algebraMap k K c) → ∃ (a : ConstantPreservingAutomorphisms K F) (s : RingAut X), a.1.2 = g ∧ s t = t ∧ ∀ z : X, a.1.1 z = s z := by
  have := h.2.2.2.1
  obtain ⟨t, ht, al⟩ := exists_transcendental_isAlgebraic_adjoin (k := k) ((trdeg_eq_of_isAlgebraic_intermediate C).symm.trans h.2.1)
  obtain ⟨S, e⟩ := h.1
  let J : Finset F := (insert t S).biUnion fun z => ((minpoly k⟮t⟯ z).aroots F).toFinset
  have m : ∀ y, y ∈ J ↔ ∃ z ∈ insert t S, aeval y (minpoly k⟮t⟯ z) = 0 := fun y => by
    simp only [J, Finset.mem_biUnion, Multiset.mem_toFinset, mem_aroots]
    exact exists_congr fun z => and_congr_right fun _ => and_iff_right (minpoly.ne_zero (Algebra.IsIntegral.isIntegral z))
  have s : ∀ z ∈ insert t S, z ∈ adjoin K (J : Set F) := fun z o => subset_adjoin K _ ((m z).2 ⟨z, o, minpoly.aeval _ _⟩)
  have l : C ≤ adjoin K (J : Set F) := e ▸ adjoin_le_iff.2 fun z o => s z (Finset.mem_insert_of_mem o)
  have st : ∀ a : ConstantPreservingAutomorphisms K F, a.1.1 t = t → (∀ c : k, a.1.2 (algebraMap k K c) = algebraMap k K c) → ∀ z ∈ adjoin K (J : Set F), a.1.1 z ∈ adjoin K (J : Set F) := fun a u v z o => by
    let γ : F ≃ₐ[k⟮t⟯] F := { a.1.1 with
      commutes' := fun z => ringAut_eq_of_mem_adjoin (k' := k) a.1.1 1 {t} (fun _ o => o ▸ u) (fun c => by rw [IsScalarTower.algebraMap_apply k K F, a.2, v]; rfl) z z.2 }
    let N := ((adjoin K (J : Set F)).toSubfield.comap a.1.1.toRingHom).toIntermediateField (K := K) fun c =>
      show a.1.1 _ ∈ adjoin K (J : Set F) from a.2 c ▸ IntermediateField.algebraMap_mem _ _
    refine (adjoin_le_iff (T := N)).2 (fun y w => ?_) o
    obtain ⟨x, i, j⟩ := (m y).1 w
    exact subset_adjoin K _ ((m (γ y)).2 ⟨x, i, by rw [aeval_algHom_apply, j, map_zero]⟩)
  refine ⟨adjoin K J, ⟨t, s t (Finset.mem_insert_self _ _)⟩, l, sup_eq_right.2 l ▸ cv_sup_adjoin_finset h J, fun o => ht (o.algebraMap (A := F)), fun g v => ?_⟩
  obtain ⟨A, u, w⟩ := exists_ringAut_fixing_lifting_constants (k := k) ht g
  let a : ConstantPreservingAutomorphisms K F := ⟨(A, g), w⟩
  have i := st a u v
  have j := st a⁻¹ (A.symm_apply_eq.2 u.symm) fun c => g.symm_apply_eq.2 (v c).symm
  exact ⟨a, ⟨⟨fun z => ⟨A z, i _ z.2⟩, fun z => ⟨A.symm z, j _ z.2⟩, fun z => Subtype.ext (A.symm_apply_apply z), fun z => Subtype.ext (A.apply_symm_apply z)⟩,
    fun x y => Subtype.ext (map_mul A x.1 y.1), fun x y => Subtype.ext (map_add A x.1 y.1)⟩, rfl, Subtype.ext u, fun _ => rfl⟩
end
end ProPGrothendieck.AbsoluteGenusZero.N
