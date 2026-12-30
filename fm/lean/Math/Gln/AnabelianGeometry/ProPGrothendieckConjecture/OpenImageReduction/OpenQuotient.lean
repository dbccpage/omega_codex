import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.NumberFieldCase
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.ReductionToCurves

noncomputable section
namespace ProPGrothendieck.OpenImageReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
theorem exists_hom_extending_ker_NuS {K Ω Q E : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Group Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {L M : IntermediateField K Ω} {C D P} {j : Q →* E} {φ : (Ω ≃ₐ[L] Ω) →* E} {h : Ge L →* Q} {i0 : Ge M →* Q} (c : Cv L C) (j2 : Function.Injective j)
    (f1 : Continuous φ) (e2 : j.range.comap φ = Ge L) (hs : Function.Surjective h) (e : ∀ s, j (h s) = φ s.1) (le : M ≤ L) (d : Algebra.trdeg K M = 1)
    (a : i0.ker = NuS M D P) (b : ∀ (s : Ge L) (t : Ge M), (∀ x, t.1 x = s.1 x) → i0 t = h s) : ∃ i : (Ω ≃ₐ[M] Ω) →* E, Continuous i ∧
      (∀ s, i (galoisInclusionHom₂ le s) = φ s) ∧ i.ker = (NuS M D P).map (Ge M).subtype ∧ ∀ t, ∃ s, i t * (φ s)⁻¹ ∈ j.range ∧ ∀ y, IsAlgebraic K y → s y = t y := by
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have l := exists_mul_inv_inclusion_mem_geometricGroup le (restrictionToConstantsOpenSurjective_holds K Ω L _ c).2.2.2.1
  obtain ⟨i, u1, u2⟩ := exists_monoidHom_glue_of_normal (Ge M) (Ge_normal₃ M) (galoisInclusionHom₂ le) (j.comp i0) φ l (fun s x o => (congrArg j (b ⟨s, (o ▸ x.2 : galoisInclusionHom₂ le s ∈ Ge M)⟩ x (DFunLike.congr_fun o))).trans (e _)) fun s x y o => by
    obtain ⟨z, w⟩ := hs (i0 x)
    have v := (Ge_normal₃ L).1 _ z.2 s
    obtain ⟨n, m, r⟩ := (ProSigmaFreeGroups.normal_map_unramifiedKernel M D P).1 _ ⟨_, a.le (i0.eq_iff.1 (w.symm.trans (b z ⟨galoisInclusionHom₂ le z, z.2⟩ fun _ => rfl).symm)), rfl⟩ (galoisInclusionHom₂ le s)
    have : y = ⟨galoisInclusionHom₂ le (s * z * s⁻¹), v⟩ * n := Subtype.ext (by rw [o, Subgroup.coe_mul, show n.1 = _ from r]; simp [mul_assoc])
    rw [this, MonoidHom.comp_apply, map_mul, b ⟨_, v⟩ ⟨galoisInclusionHom₂ le (s * z * s⁻¹), v⟩ fun _ => rfl]
    simp [show i0 n = 1 from a.ge m, ← w, e]
  have u3 : j.range.comap i = Ge M := le_antisymm (fun u m => by
    obtain ⟨s, o⟩ := l u
    have v : i (u * (galoisInclusionHom₂ le s)⁻¹) ∈ j.range := ⟨_, (u1 ⟨_, o⟩).symm⟩
    rw [map_mul, mul_mem_cancel_left (Subgroup.mem_comap.1 m), map_inv, inv_mem_iff, u2] at v
    exact (mul_mem_cancel_right (inv_mem (show galoisInclusionHom₂ le s ∈ Ge M from e2.le v))).1 o) fun u m => ⟨i0 ⟨u, m⟩, (u1 ⟨u, m⟩).symm⟩
  obtain ⟨c1, c2, c3, c4, -⟩ := Cv_of_le_of_trdeg_eq_one c le d
  have := c.2.2.2.1
  refine ⟨i, continuous_of_continuousAt_one i fun W w => ?_, u2,
    a ▸ le_antisymm (fun u m => ⟨⟨u, u3.le ⟨1, (map_one j).trans m.symm⟩⟩, (map_eq_one_iff j j2).1 ((u1 _).symm.trans m), rfl⟩) (by rintro _ ⟨x, m, rfl⟩; exact (u1 x).trans ((map_eq_one_iff j j2).2 m)), fun t => ?_⟩
  · obtain ⟨T, t⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 (f1.continuousAt (x := 1) (by rwa [map_one] at w ⊢))
    rw [Filter.mem_map]
    obtain ⟨H, o, z⟩ := klO (L := M) c.1
    filter_upwards [o.mem_nhds H.one_mem, (mem_nhds_one_galois_iff_exists_finset {s : Ω ≃ₐ[M] Ω | ∀ x ∈ T, s x = x}).2 ⟨T, fun _ => id⟩] with s s1 s2
    exact (congrArg (· ∈ W) (u2 (.ofRingEquiv (f := s.toRingEquiv) fun y => z s s1 y y.2))).mpr (t _ s2)
  obtain ⟨s, o⟩ := l t
  refine ⟨s, by rw [← u2, ← map_inv, ← map_mul]; exact u3.ge o, fun y m => ?_⟩
  show galoisInclusionHom₂ le s y = t y
  simpa using ((mem_Ge_iff_fixes_algebraic M _).1 o (galoisInclusionHom₂ le s y) (m.algHom (s.restrictScalars K).toAlgHom)).symm
section
variable {K K1 Ω : Type} [Field K] [Field K1] [Field Ω] [Algebra K K1] [Algebra K1 Ω] [Algebra K Ω] [IsScalarTower K K1 Ω] [Algebra.IsAlgebraic K K1]
def constantsFixingKernel (M : IntermediateField K1 Ω) (C : Set (ValuationSubring M)) (P : Set ℕ) (S : Set Ω) : Subgroup (Ω ≃ₐ[M] Ω) :=
  (sInf {U : Subgroup (fixingSubgroup (Ω ≃ₐ[M] Ω) S) | U.Normal ∧ IsOpen (U : Set (fixingSubgroup (Ω ≃ₐ[M] Ω) S)) ∧
    (∀ q, q.Prime → q ∣ U.index → q ∈ P) ∧ ∀ V : ValuationSubring Ω, (V ≠ ⊤ ∧ ∀ x, x ∈ S → x ∈ V) → V.comap (algebraMap M Ω) ∉ C →
      ∀ s : fixingSubgroup (Ω ≃ₐ[M] Ω) S, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → s ∈ U}).map (Subgroup.subtype _)
theorem map_NuS_restrictScalars (M : IntermediateField K1 Ω) (C : Set (ValuationSubring M)) (P : Set ℕ) :
    (NuS (M.restrictScalars K) C P).map (Ge (M.restrictScalars K)).subtype = (NuS M C P).map (Ge M).subtype :=
  congrArg (constantsFixingKernel M C P) (setOf_isAlgebraic_eq_of_constantExtension (K := K))
theorem trdeg_restrictScalars_eq (M : IntermediateField K1 Ω) : Algebra.trdeg K1 M = Algebra.trdeg K (M.restrictScalars K) := by
  have := trdeg_add_eq K K1 (A := M)
  rwa [trdeg_eq_zero, zero_add] at this
theorem ic_of_ker_eq_NuS [IsAlgClosed Ω] {k E : Type} [Field k] [Algebra K k] [Group E] [TopologicalSpace E] {π : E →* (k ≃ₐ[K] k)} {b : Prop} {P} {M : IntermediateField K1 Ω}
    {D : Set (ValuationSubring M)} {i : (Ω ≃ₐ[M] Ω) →* E} {e : algebraicClosure K Ω ≃ₐ[K] k} (_ : FiniteDimensional K K1) (c1 : M.FG) (d : Algebra.trdeg K1 M = 1)
    (c4 : Algebra.IsAlgebraic M Ω) (fD : D.Finite) (hb : b → D = ∅) (i1 : Continuous i) (i2 : Function.Surjective i) (i3 : i.ker = (NuS M D P).map (Ge M).subtype)
    (i4 : ∀ (t : Ω ≃ₐ[M] Ω) (x y : algebraicClosure K Ω), (y : Ω) = t x → e y = π (i t) (e x)) : IsCurveGroupExtension P π b :=
  have : Algebra.EssFiniteType K1 M := essFiniteType_iff.2 c1
  have : Algebra.EssFiniteType K M := .comp K K1 M
  ⟨Ω, _, _, inferInstance, M.restrictScalars K, c4, D, i, e, essFiniteType_iff.1 this, (trdeg_restrictScalars_eq M).symm.trans d, fD, hb, i1, i2, ((map_NuS_restrictScalars (K := K) M D P).trans i3.symm).symm, i4⟩
variable (K K1 Ω) in
def algebraicClosureRingEquiv : algebraicClosure K1 Ω ≃+* algebraicClosure K Ω := ⟨⟨hnD K K1, hnU K K1, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩
end
theorem curveSurjectionAsGeometricQuotient_holds : CurveSurjectionAsGeometricQuotient := by
  classical
  rintro p _ P K k Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j π ⟨⟨-, -, hP⟩, j1, j2, jk⟩ ⟨Ω, _, _, _, L0, a0, A, e, φ, g1, g2, f1, g4, g5, g6⟩
  have ef : Algebra.EssFiniteType K L0 := essFiniteType_iff.2 ⟨A, g1.symm⟩
  obtain ⟨K1, _, _, fd, _, _, m, cl⟩ : ∃ (K1 : Type) (_ : Field K1) (_ : Algebra K K1) (_ : FiniteDimensional K K1) (_ : Algebra K1 Ω) (_ : IsScalarTower K K1 Ω),
      (∀ c, algebraMap K1 Ω c ∈ L0) ∧ ∀ x ∈ L0, IsAlgebraic K x → ∃ c, algebraMap K1 Ω c = x :=
    ⟨algebraicClosure K L0, _, _, finite_of_isAlgebraic_of_essFiniteType K _ L0, inferInstance, .of_algebraMap_eq fun _ => rfl, fun c => c.1.2,
      fun x hx h => ⟨⟨⟨x, hx⟩, mem_algebraicClosure_iff.2 (isAlgebraic_iff.2 h)⟩, rfl⟩⟩
  obtain ⟨L, rfl⟩ : ∃ M : IntermediateField K1 Ω, M.restrictScalars K = L0 := ⟨L0.toSubfield.toIntermediateField m, rfl⟩
  have : CharZero K1 := charZero_of_injective_algebraMap (algebraMap K K1).injective
  have : Algebra.EssFiniteType K L := ef
  have cv : Cv L ∅ := ⟨essFiniteType_iff.1 (.of_comp K K1 L), (trdeg_restrictScalars_eq (K := K) L).trans (by simpa using g2), eq_bot_iff.2 fun x hx =>
    let ⟨c, hc⟩ := cl x x.2 ((isAlgebraic_iff_of_constantExtension K K1 _).1 (isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 hx))); ⟨c, Subtype.ext hc⟩, a0, Set.finite_empty⟩
  have g7 : ∀ s c, (e.symm (π (φ s) c) : Ω) = s (e.symm c) := fun s c => by
    rw [← e.apply_symm_apply c, ← g5 s _ (restrictToConstants _ s (e.symm c)) rfl, e.symm_apply_apply, e.symm_apply_apply]; rfl
  have ge : j.range.comap φ = Ge (L.restrictScalars K) := SetLike.ext fun s => by
    rw [Subgroup.mem_comap, ← jk, MonoidHom.mem_ker, hs_mem]
    exact ⟨fun h z hz => by simpa [h] using (g7 s (e ⟨z, mem_algebraicClosure_iff.2 hz⟩)).symm,
      fun h => AlgEquiv.ext fun c => e.symm.injective (Subtype.ext ((g7 s c).trans (h _ (mem_algebraicClosure_iff.1 (e.symm c).2))))⟩
  obtain ⟨φ, f1, f, e2, g5, g6⟩ : ∃ φ : (Ω ≃ₐ[L] Ω) →* E, Continuous φ ∧ Function.Surjective φ ∧ j.range.comap φ = Ge L ∧
      (∀ (s : Ω ≃ₐ[L] Ω) (x y : algebraicClosure K Ω), (y : Ω) = s x → e y = π (φ s) (e x)) ∧ ∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) →
      (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1 := ⟨φ, f1, MonoidHom.range_eq_top.1 g4, ge.trans (hn_ge L), g5, g6⟩
  obtain ⟨C, hC, hV⟩ := exists_finite_places_integral_outside L cv A fun z m => g1.ge (subset_adjoin K _ m)
  obtain ⟨h, r⟩ := exists_geometricGroup_hom_of_comap_range_eq j2 e2
  have hc : Continuous h := (j1.isClosedEmbedding j2).isEmbedding.continuous_iff.2 ((f1.comp continuous_subtype_val).congr fun s => (r s).symm)
  have hs : Function.Surjective h := fun y => let ⟨s, o⟩ := f (j y); ⟨⟨s, e2.le ⟨y, o.symm⟩⟩, j2 ((r _).trans o)⟩
  have hk : ∀ s, h s = 1 ↔ φ s.1 = 1 := fun s => by rw [← r, map_eq_one_iff j j2]
  refine ⟨K1, Ω, _, _, fd, _, _, inferInstance, L, C, (algebraicClosureRingEquiv K K1 Ω).trans e.toRingEquiv, φ, h, ⟨cv.1, cv.2.1, cv.2.2.1, a0, hC⟩, f1, f, hc, hs,
    fun s m => by_contra fun n => ?_, ?_, r, fun c => ?_, fun s x y o => g5 s (hnD K K1 x) (hnD K K1 y) o, fun b M D i0 le d fD hb a w => ?_⟩
  · obtain ⟨N, o⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := h s)) (Ne.symm n)
    exact o (Subgroup.mem_sInf.1 m (N.toSubgroup.comap h) ⟨inferInstance, N.isOpen.preimage hc, by rw [Subgroup.index_comap_of_surjective _ hs]; exact hP N, fun V v u t w =>
      Subgroup.ker_le_comap h _ ((hk t).2 (g6 V (fun c => v.2 _ ((isAlgebraic_iff_of_constantExtension K K1 _).2 (isAlgebraic_algebraMap c))) (hV V v u) t.1 w))⟩) rfl
  · rw [show h.ker.map (Ge L).subtype = φ.ker from le_antisymm (by rintro _ ⟨s, m, rfl⟩; exact (hk s).1 m) fun s m =>
      ⟨⟨s, e2.le ⟨1, (map_one j).trans m.symm⟩⟩, (hk _).2 m, rfl⟩]
    infer_instance
  · exact (congrArg e (Subtype.ext (IsScalarTower.algebraMap_apply K K1 Ω c).symm)).trans (e.commutes c)
  obtain ⟨i, i1, i2, i3, i4⟩ := exists_hom_extending_ker_NuS cv j2 f1 e2 hs r le d a w
  obtain ⟨c1, -, -, c4, -⟩ := Cv_of_le_of_trdeg_eq_one cv le d
  refine ic_of_ker_eq_NuS fd c1 d c4 fD hb i1 (f.forall.2 fun s => ⟨_, i2 s⟩) i3 (e := e) fun t x y o => ?_
  obtain ⟨s, u, v⟩ := i4 t
  have q : π (i t) = π (φ s) := by rw [← mul_inv_eq_one, ← map_inv, ← map_mul]; exact jk.ge u
  exact q ▸ g5 s x y (o.trans (v _ ((isAlgebraic_iff_of_constantExtension K K1 _).2 (mem_algebraicClosure_iff.1 x.2))).symm)
end ProPGrothendieck.OpenImageReduction
