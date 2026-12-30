import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.BelyiMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeQuotientExamples.ExtensionExample
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LargestQuotientMain

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
theorem normal_map_unramifiedKernel (M : IntermediateField K Ω) (D P) : ((NuS M D P).map (Ge M).subtype).Normal := ⟨by
  rintro _ ⟨x, m, rfl⟩ s
  have := Ge_normal₃ M
  rw [klE] at m ⊢
  exact ⟨_, klA (MulAut.conjNormal s).toMonoidHom (((continuous_subtype_val.const_mul s).mul_const s⁻¹).subtype_mk _) (fun t => klS s rfl) m, rfl⟩⟩
theorem finite_placesOverZeroOneInfinity [CharZero K] [IsAlgClosed Ω] {L : IntermediateField K Ω} {C} (cv : Cv L C) {x : L} (n : Transcendental K x) : (PlacesOverZeroOneInfinity L x).Finite := by
  replace n : Transcendental K x.1 := fun a => n (isAlgebraic_iff.2 a)
  have := cv.2.2.2.1
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem ((klT (L := L)).symm.trans cv.2.1) _ (mem_adjoin_simple_self K _) n).2
  have s : ∀ {P : ValuationSubring K⟮x.1⟯ → Prop}, (∃! V, P V) → {V | P V}.Finite := fun h => Set.Subsingleton.finite fun _ u _ => h.unique u
  have g := fun c => s (existsUnique_place_at_natCast n rfl (u := AdjoinSimple.gen K x.1) rfl c)
  refine (klF (adjoin_simple_le_iff.2 x.2) cv.1 (((g 0).union (g 1)).union (s (existsUnique_place_at_natCast (mt IsAlgebraic.inv_iff.1 n) (le_antisymm (adjoin_simple_le_iff.2 (by
    simpa using inv_mem (mem_adjoin_simple_self K x.1⁻¹))) (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K x.1)))) (u := (AdjoinSimple.gen K x.1)⁻¹) rfl 0)))).subset fun W ⟨a, b⟩ => by_contra fun o => b ?_
  have c : ∀ c, algebraMap K K⟮x.1⟯ c ∈ W.comap (inclusion (adjoin_simple_le_iff.2 x.2) : _ →+* L) := a
  simp only [Set.mem_setOf_eq, Set.mem_union, c, implies_true, true_and, not_or, not_not, Nat.cast_zero, sub_zero, inv_inv, Nat.cast_one] at o
  have v : ∀ y : L, Transcendental K y.1 → y ∈ W → y⁻¹ ∈ W → W.valuation y = 1 := fun y t u w => ((W.valuation_le_one_iff y).2 u).eq_of_not_lt fun l =>
    ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 l).elim (fun e => t (by rw [e]; exact isAlgebraic_zero)) (· w)
  exact ⟨v x n o.2 o.1.1, v (x - 1) (fun a => n (by simpa using a.add isAlgebraic_one)) (sub_mem o.2 (one_mem _)) o.1.2⟩
theorem number_field_extension_criterion_of_cusps {S} (G : ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω Q : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) C
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (h : Ge L →* Q), p ≠ 2 → p ∈ P → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → Cv L C → S P Q → Continuous h →
    Function.Surjective h → NuS L C P ≤ h.ker → (h.ker.map (Ge L).subtype).Normal → ∃ M : IntermediateField K Ω, M ≤ L ∧ Algebra.trdeg K M = 1 ∧ ∃ (D : Set (ValuationSubring M)) (i : Ge M →* Q),
      D.Finite ∧ i.ker = NuS M D P ∧ ∀ (s : Ge L) (t : Ge M), (∀ x, t.1 x = s.1 x) → i t = h s) : NumberFieldExtensionCriterion S := by
  classical
  intro p _ P K Ω Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ j π p2 pP hS hP j1 j2 k
  refine ⟨fun ⟨M, D, i, c, i1, i2, i3, i4⟩ => let ⟨x, x1, x2⟩ := by_main K Ω M D c; ⟨M, x, i, ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, Set.finite_empty⟩, x1, i1, i2, i3, fun s m => i4.ge ⟨s,
    Subgroup.mem_sInf.2 fun U ⟨a, b, _, d⟩ => Subgroup.mem_sInf.1 m U ⟨a, b, fun _ _ _ => trivial, fun V v n => d V v (mt (x2 V v) n)⟩, rfl⟩⟩, fun ⟨L, x, φ, c, x1, f1, f, f3, f4⟩ => ?_⟩
  have cv : Cv L (PlacesOverZeroOneInfinity L x) := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, finite_placesOverZeroOneInfinity c x1.1⟩
  have e2 : j.range.comap φ = Ge L := SetLike.ext fun s => k ▸ ⟨fun o => (mem_Ge_iff_fixes_algebraic L s).2 fun y a => (f3 s ⟨y, mem_algebraicClosure_iff.2 a⟩).symm.trans (by rw [show π (φ s) = 1 from o]; rfl),
    fun o => AlgEquiv.ext fun y => Subtype.ext ((f3 s y).trans ((mem_Ge_iff_fixes_algebraic L s).1 o y (mem_algebraicClosure_iff.1 y.2)))⟩
  have : T2Space Q := .of_injective_continuous j2 j1
  obtain ⟨h, e⟩ := exists_geometricGroup_hom_of_comap_range_eq j2 e2
  have hc : Continuous h := (j1.isClosedEmbedding j2).isEmbedding.continuous_iff.2 ((f1.comp continuous_subtype_val).congr fun s => (e s).symm)
  have hs : Function.Surjective h := fun y => let ⟨s, o⟩ := f (j y); ⟨⟨s, e2.le ⟨y, o.symm⟩⟩, j2 ((e _).trans o)⟩
  have hk : ∀ s, h s = 1 ↔ φ s.1 = 1 := fun s => by rw [← e, map_eq_one_iff j j2]
  obtain ⟨B, g⟩ := intermediateField_fg_of_finiteDimensional (⊤ : IntermediateField ℚ K)
  obtain ⟨M, le, d, D, i0, fD, a, b⟩ := G p P K Ω Q L _ h p2 pP ⟨B, top_unique fun y _ => (adjoin_le_iff (T := (Subfield.closure (B : Set K)).toIntermediateField fun r =>
    SubfieldClass.ratCast_mem _ r)).2 Subfield.subset_closure (g.ge (mem_top (x := y)))⟩ cv hS hc hs (fun s m => by_contra fun n => by
      obtain ⟨N, o⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := h s)) (Ne.symm n)
      exact o (Subgroup.mem_sInf.1 m (N.toSubgroup.comap h) ⟨inferInstance, N.isOpen.preimage hc, by rw [Subgroup.index_comap_of_surjective _ hs]; exact hP N, fun V v u t w =>
        Subgroup.ker_le_comap h _ ((hk t).2 (f4 t (Subgroup.mem_sInf.2 fun U o => o.2.2.2 V v u t w)))⟩) rfl)
    (by rw [show h.ker.map (Ge L).subtype = φ.ker from le_antisymm (by rintro _ ⟨s, m, rfl⟩; exact (hk s).1 m) fun s m => ⟨⟨s, e2.le ⟨1, (map_one j).trans m.symm⟩⟩, (hk _).2 m, rfl⟩]; infer_instance)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have l := exists_mul_inv_inclusion_mem_geometricGroup le (restrictionToConstantsOpenSurjective_holds K Ω L _ cv).2.2.2.1
  obtain ⟨i, u1, u2⟩ := exists_monoidHom_glue_of_normal (Ge M) (Ge_normal₃ M) (galoisInclusionHom₂ le) (j.comp i0) φ l (fun s x o => (congrArg j (b ⟨s, (o ▸ x.2 : galoisInclusionHom₂ le s ∈ Ge M)⟩ x (DFunLike.congr_fun o))).trans (e _)) fun s x y o => by
    obtain ⟨z, w⟩ := hs (i0 x)
    have v := (Ge_normal₃ L).1 _ z.2 s
    obtain ⟨n, m, r⟩ := (normal_map_unramifiedKernel M D P).1 _ ⟨_, a.le (i0.eq_iff.1 (w.symm.trans (b z ⟨galoisInclusionHom₂ le z, z.2⟩ fun _ => rfl).symm)), rfl⟩ (galoisInclusionHom₂ le s)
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
  refine ⟨M, D, i, ⟨c1, c2, c3, c4, fD⟩, continuous_of_continuousAt_one i fun W w => ?_, f.forall.2 fun s => ⟨_, u2 s⟩, fun t y => ?_,
    a ▸ le_antisymm (fun u m => ⟨⟨u, u3.le ⟨1, (map_one j).trans m.symm⟩⟩, (map_eq_one_iff j j2).1 ((u1 _).symm.trans m), rfl⟩) (by rintro _ ⟨x, m, rfl⟩; exact (u1 x).trans ((map_eq_one_iff j j2).2 m))⟩
  · obtain ⟨T, t⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 (f1.continuousAt (x := 1) (by rwa [map_one] at w ⊢))
    rw [Filter.mem_map]
    obtain ⟨H, o, z⟩ := klO (L := M) c.1
    filter_upwards [o.mem_nhds H.one_mem, (mem_nhds_one_galois_iff_exists_finset {s : Ω ≃ₐ[M] Ω | ∀ x ∈ T, s x = x}).2 ⟨T, fun _ => id⟩] with s s1 s2
    exact (congrArg (· ∈ W) (u2 (.ofRingEquiv (f := s.toRingEquiv) fun y => z s s1 y y.2))).mpr (t _ s2)
  obtain ⟨s, o⟩ := l t
  have : π (i t) = π (φ s) := by rw [← u2, ← mul_inv_eq_one, ← map_inv, ← map_mul, ← map_inv, ← map_mul]; exact k.ge (u3.ge o)
  rw [this, f3]
  show galoisInclusionHom₂ le s y = t y
  simpa using ((mem_Ge_iff_fixes_algebraic M _).1 o (galoisInclusionHom₂ le s y) ((mem_algebraicClosure_iff.1 y.2).algHom (s.restrictScalars K).toAlgHom)).symm
theorem nf_of (h : FreeQuotientUniqueCurveFinGen) : FreeGroupThreePointCase := number_field_extension_criterion_of_cusps fun p _ P K Ω Q _ _ _ _ _ L C _ _ _ _ g a b c d ⟨r, x, e⟩ u v w y => (h p P K Ω Q L C r x g a b c d e u v w y).exists
end ProPGrothendieck.ProSigmaFreeGroups
