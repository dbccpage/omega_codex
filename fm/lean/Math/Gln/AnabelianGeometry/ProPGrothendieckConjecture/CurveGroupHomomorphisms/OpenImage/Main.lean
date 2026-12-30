import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.OpenImage.FullTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.OpenImage.Descent

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField CurvesBelowTowersStatements
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
section
variable {p : ℕ} [Fact p.Prime] {K Ω Q E : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω}
  [Group Q] [TopologicalSpace Q] [CompactSpace Q] [Group E] [TopologicalSpace E] [T2Space E] {j : Q →* E} {φ : (Ω ≃ₐ[L] Ω) →* E}

omit [Fact p.Prime] [TopologicalSpace Q] [CompactSpace Q] [TopologicalSpace E] [T2Space E] in
theorem exists_geometricGroup_hom_of_comap_range_eq (j2 : Function.Injective j) (e : j.range.comap φ = Ge L) : ∃ h : Ge L →* Q, ∀ s, j (h s) = φ s.1 :=
  ⟨(MonoidHom.ofInjective j2).symm.toMonoidHom.comp ((φ.comp (Ge L).subtype).codRestrict _ fun s => e.ge s.2),
    fun _ => congrArg Subtype.val ((MonoidHom.ofInjective j2).apply_symm_apply _)⟩

omit [Fact p.Prime] in
theorem exists_geometric_part_qt {C} (j1 : Continuous j) (j2 : Function.Injective j) (f1 : Continuous φ) (e : j.range.comap φ = Ge L)
    (hN : (Ge L).Normal) (hn : ∀ s ∈ MaxProPUnramifiedKernel L C p, φ s.1 = 1) :
    ∃ h : Ge L →* φ.range.comap j, (∀ s, j (h s) = φ s.1) ∧ IsStableUnramifiedProPQuotient L C p h := by
  obtain ⟨h, hh⟩ := exists_geometricGroup_hom_of_comap_range_eq j2 e
  have hm : ∀ s, h s ∈ φ.range.comap j := fun s => ⟨s.1, (hh s).symm⟩
  have hk : ∀ s, φ s.1 = 1 → s ∈ (h.codRestrict _ hm).ker := fun s hs =>
    Subtype.ext (j2 ((hh s).trans (hs.trans (map_one j).symm)))
  refine ⟨h.codRestrict _ hm, hh, Continuous.subtype_mk ?_ _, ?_, fun s hs => hk s (hn s hs), ⟨?_⟩⟩
  · refine (j1.isClosedEmbedding j2).isEmbedding.continuous_iff.2 ?_
    exact (f1.comp continuous_subtype_val).congr fun s => (hh s).symm
  · rintro ⟨v, s, hs⟩
    exact ⟨⟨s, e.le ⟨v, hs.symm⟩⟩, Subtype.ext (j2 ((hh _).trans hs))⟩
  · rintro _ ⟨t, ht, rfl⟩ s
    refine ⟨⟨_, hN.conj_mem _ t.2 s⟩, hk _ ?_, rfl⟩
    have : h t = 1 := congrArg Subtype.val ht
    rw [map_mul, map_mul, ← hh, this]; simp
end

theorem extension_isCurveGroup_of_geometric_solution (F : InF) (Z : PadicConstantsStatements) (H : ConstantDescentStatements) (hb : CurvesBelowTowersStatements.CurveTowerComparison) (hp : CurvesBelowTowersStatements.CompleteQuotientIsProP) (hr : CurvesBelowTowersStatements.QuotientHasTower) (hl : RestrictionToConstantsOpenSurjective) (ho : GaloisActsOnTower) (gk : GenusOverAlgebraicClosure)
    (xt : OpenSubgroupActionExtends) (xu : EquivariantOfEquivariantOnOpen) {p : ℕ} [Fact p.Prime] {K Ω Q E : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] {L : IntermediateField K Ω} {C}
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {g : ℕ} {a b : Fin g → Q} {j : Q →* E} {φ : (Ω ≃ₐ[L] Ω) →* E}
    (h2 : p ≠ 2) (hc : Cv L C) (hS : IsProPSurfaceGroup p a b) (hP : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) (j1 : Continuous j)
    (j2 : Function.Injective j) (j3 : j.range.Normal) (f1 : Continuous φ) (e1 : j.range ⊔ φ.range = ⊤) (e2 : j.range.comap φ = Ge L)
    (f2 : IsOpen (φ.range : Set E)) (f3 : ∀ s ∈ MaxProPUnramifiedKernel L C p, φ s.1 = 1) (hK : IsSubPadic p K)
    (sol : ∀ h : Ge L →* φ.range.comap j, (∀ s, j (h s) = φ s.1) → IsStableUnramifiedProPQuotient L C p h → ∀ T e, Rep L h T e →
      ∃ (n : ℕ) (a' b' : Fin n → (⊤ : Subgroup (φ.range.comap j))) (K1 : IntermediateField _ T.KK), IsOddProPSurfaceGroup p a' b' ∧ T.Sol n K1) :
    ∃! M : IntermediateField K Ω, M ≤ L ∧ Algebra.trdeg K M = 1 ∧ ∃ i : (Ω ≃ₐ[M] Ω) →* E, Function.Surjective i ∧
      j.range.comap i = Ge M ∧ i.ker = (MaxProPUnramifiedKernel M ∅ p).map (Ge M).subtype ∧
      ∀ (s : Ω ≃ₐ[L] Ω) (t : Ω ≃ₐ[M] Ω), (∀ x, t x = s x) → i t = φ s := by
  have : T2Space Q := .of_injective_continuous j2 j1
  have hP' : ProP p Q := fun N hN _ => hP ⟨N, hN⟩
  have hG : IsOddProPSurfaceGroup p (tp a) (tp b) := ⟨h2, hP', isProPSurfaceGroup_surfaceSystem_top hS⟩
  have hι := (H.emb p (algebraicClosure K Ω) K hK).1
  obtain ⟨-, -, hN, l4, -⟩ := hl K Ω L C hc
  obtain ⟨h, hh, hq⟩ := exists_geometric_part_qt j1 j2 f1 e2 hN f3
  have hD : IsOpen (φ.range.comap j : Set Q) := f2.preimage j1
  obtain ⟨T, e, hR⟩ := (hr p K Ω L C hc _ h hq).1
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨κ, k1, -, k3⟩ := exists_continuous_conj_mulAut_normal j φ j1 j2 j3 f1
    obtain ⟨n, a', b', K1, s1, s2⟩ := sol h hh hq T e hR
    obtain ⟨T0, ε, t1, t2, t3⟩ := exists_galois_stable_full_tower F Z hl ho xt xu hc hG hK hι hD hq κ (MulEquiv.ext fun x => j2 (by simp [k1]))
      (fun s x y hy => j2 (by rw [k1, hh, hh, hy, map_mul, map_mul, map_inv])) k3 hR s1 s2
    obtain ⟨M, hM, hC, i0, i1, i2, i3, i4⟩ := exists_complete_curve_of_stable_full_tower hb hl gk hc h2 hS hP' hι ((φ.range.comap j).subtype.comp h) κ T0 ε t1 t2 t3
    have ge : ∀ s, galoisInclusionHom₂ hM s ∈ Ge M ↔ s ∈ Ge L := fun s => (mem_geometricGroup_iff_fixes_isAlgebraic _).trans (mem_geometricGroup_iff_fixes_isAlgebraic _).symm
    obtain ⟨i, u1, u2⟩ := exists_monoidHom_glue_of_normal (Ge M) (hl K Ω M ∅ hC).2.2.1 (galoisInclusionHom₂ hM) (j.comp i0) φ (exists_mul_inv_inclusion_mem_geometricGroup hM l4)
      (fun s x hx => (congrArg j (i3 ⟨s, (ge s).1 (hx ▸ x.2)⟩ x hx)).trans (hh _))
      (fun s x y hy => (congrArg j (i4 s x y hy)).trans (k1 s _))
    have u3 : j.range.comap i = Ge M := by
      refine le_antisymm (fun u hu => ?_) fun u hu => ⟨i0 ⟨u, hu⟩, (u1 ⟨u, hu⟩).symm⟩
      obtain ⟨s, hs⟩ := exists_mul_inv_inclusion_mem_geometricGroup hM l4 u
      have h1 : i (u * (galoisInclusionHom₂ hM s)⁻¹) ∈ j.range := ⟨_, (u1 ⟨_, hs⟩).symm⟩
      rw [map_mul, mul_mem_cancel_left (Subgroup.mem_comap.1 hu), map_inv, inv_mem_iff, u2] at h1
      exact (mul_mem_cancel_right (inv_mem ((ge s).2 (e2.le h1)))).1 hs
    refine ⟨M, hM, hC.2.1, i, MonoidHom.range_eq_top.1 (eq_top_iff.2 (e1.ge.trans (sup_le ?_ ?_))), u3, ?_, fun s t ht => ?_⟩
    · rintro _ ⟨d, rfl⟩
      obtain ⟨x, rfl⟩ := i1 d
      exact ⟨x, u1 x⟩
    · rintro _ ⟨s, rfl⟩
      exact ⟨_, u2 s⟩
    · rw [← i2]
      refine le_antisymm (fun u hu => ?_) ?_
      · have h1 : u ∈ Ge M := u3.le ⟨1, (map_one j).trans hu.symm⟩
        exact ⟨⟨u, h1⟩, j2 ((u1 ⟨u, h1⟩).symm.trans (hu.trans (map_one j).symm)), rfl⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact (u1 x).trans ((congrArg j hx).trans (map_one j))
    · rw [← u2, show t = galoisInclusionHom₂ hM s from AlgEquiv.ext ht]
  · have cur : ∀ M : IntermediateField K Ω, M ≤ L → Algebra.trdeg K M = 1 → ∀ i : (Ω ≃ₐ[M] Ω) →* E, Function.Surjective i →
        j.range.comap i = Ge M → i.ker = (MaxProPUnramifiedKernel M ∅ p).map (Ge M).subtype →
        (∀ (s : Ω ≃ₐ[L] Ω) (t : Ω ≃ₐ[M] Ω), (∀ x, t x = s x) → i t = φ s) →
        ∃ (T : BranchedGaloisCover (algebraicClosure K Ω) Q) (ε : T.KK →ₐ[algebraicClosure K Ω] Ω), T.IsFreeOnPlacesWithGenus g ∧
          (∀ s z, ε (T.af (h s) z) = s.1 (ε z)) ∧ (fx _ T.af ⊤).map ε = GeometricFunctionField M := fun M hM m1 i i1 i2 i3 i4 => by
      obtain ⟨i0, hi⟩ := exists_geometricGroup_hom_of_comap_range_eq j2 i2
      refine exists_full_tower_of_complete_curve hp hr gk hc h2 hS hι ((φ.range.comap j).subtype.comp h) (continuous_subtype_val.comp hq.1) hM
        (Cv_of_le_of_trdeg_eq_one hc hM m1) i0 (fun d => ?_) ?_ fun s t ht => j2 ((hi t).trans ((i4 _ _ ht).trans (hh s).symm))
      · obtain ⟨u, hu⟩ := i1 (j d)
        exact ⟨⟨u, i2.le ⟨d, hu.symm⟩⟩, j2 ((hi _).trans hu)⟩
      · ext x
        rw [← Subgroup.mem_map_iff_mem (Ge M).subtype_injective (K := MaxProPUnramifiedKernel M ∅ p), ← i3, MonoidHom.mem_ker, MonoidHom.mem_ker,
          Subgroup.subtype_apply, ← hi, map_eq_one_iff j j2]
    rintro M M' ⟨m1, m2, i, m3, m4, m5, m6⟩ ⟨n1, n2, i', n3, n4, n5, n6⟩
    obtain ⟨T0, ε, t1, t2, t3⟩ := cur M m1 m2 i m3 m4 m5 m6
    obtain ⟨T0', ε', s1, s2, s3⟩ := cur M' n1 n2 i' n3 n4 n5 n6
    have c1 := map_fixedField_le_of_towers F Z xu hG hι hD hq.2.1 hR T0 T0' ε ε' t1 s1 t2 s2
    have c2 := map_fixedField_le_of_towers F Z xu hG hι hD hq.2.1 hR T0' T0 ε' ε s1 t1 s2 t2
    rw [t3, s3] at c1 c2
    have := (Cv_of_le_of_trdeg_eq_one hc m1 m2).2.2.2.1
    have := (Cv_of_le_of_trdeg_eq_one hc n1 n2).2.2.2.1
    exact le_antisymm (fun x hx => mem_of_mem_of_mem_constantExtension n1 l4 x (m1 hx) (c1 (subset_adjoin _ _ hx)))
      fun x hx => mem_of_mem_of_mem_constantExtension m1 l4 x (n1 hx) (c2 (subset_adjoin _ _ hx))

theorem subPadicExtensionIsCurveGroup_of_equivariantOnOpen (F : InF) (Z : PadicConstantsStatements) (H : ConstantDescentStatements) (hb : CurvesBelowTowersStatements.CurveTowerComparison) (hp : CurvesBelowTowersStatements.CompleteQuotientIsProP) (hr : CurvesBelowTowersStatements.QuotientHasTower) (hl : RestrictionToConstantsOpenSurjective) (ho : GaloisActsOnTower) (_b0 : SurfaceQuotientIsProfinite) (_b1 : SurfaceQuotientTowerComparison)
    (gk : GenusOverAlgebraicClosure) (ht : aTS) (_hu : allEquivariantEmbeddingUnique) (xt : OpenSubgroupActionExtends) (xu : EquivariantOfEquivariantOnOpen) : SubPadicExtensionIsCurveGroup := by
  classical
  intro p _ K Ω Q E _ _ _ _ _ L C _ _ _ _ _ _ _ _ _ g a b j φ h2 hc hS hP j1 j2 j3 f1 e1 e2 f2 f3 ⟨hK, hχ⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  refine extension_isCurveGroup_of_geometric_solution F Z H hb hp hr hl ho gk xt xu h2 hc hS hP j1 j2 j3 f1 e1 e2 f2 f3 hK fun h hh hq T e hR => ?_
  have : T2Space Q := .of_injective_continuous j2 j1
  have := hc.2.2.2.1
  have hD : IsOpen (φ.range.comap j : Set Q) := f2.preimage j1
  have : CompactSpace (φ.range.comap j) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ hD).isCompact
  obtain ⟨n, a', b', s1, s2⟩ := exists_surfaceSystem_openSubgroup_actsOnSecondHomologyBy (a := tp a) (b := tp b) ⟨h2, fun N hN _ => hP ⟨N, hN⟩, isProPSurfaceGroup_surfaceSystem_top hS⟩ _ hD
  obtain ⟨κ, k1, k2, -⟩ := exists_continuous_conj_mulAut_normal j φ j1 j2 j3 f1
  obtain ⟨-, -, hN, -, l5⟩ := hl K Ω L C hc
  obtain ⟨K1, hK1⟩ := ht p _ _ a' b' K s1 hK T fun B B' => by
    obtain ⟨U, hU⟩ := exists_openSubgroup_subset_of_mem_nhds_one (W := {s : Ω ≃ₐ[L] Ω | ∀ x ∈ (B ∪ B').image e, s x = x}) ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨_, fun _ h => h⟩)
    obtain ⟨c, hc'⟩ := l5 U
    refine ⟨c, fun σ hσ => ?_⟩
    obtain ⟨s, a1, a2⟩ := hc' σ hσ
    obtain ⟨σ', τ, κ', o1, o2, o3, o4⟩ := ho K Ω L C hc _ h T e hq.2.1 hq.2.2.2 hR s
    obtain rfl : σ' = σ := AlgEquiv.ext fun x => Subtype.ext ((o3 x).symm.trans (a2 x))
    have fx : ∀ z ∈ B ∪ B', τ z = z := fun z hz => e.injective ((o2 z).trans (hU s a1 _ (Finset.mem_image_of_mem _ hz)))
    refine ⟨τ, τ, κ', ⟨o1.1, o1.2.1, fun z hz => fx z (Finset.mem_union_left _ hz)⟩,
      ⟨o1.1, o1.2.1, fun z hz => fx z (Finset.mem_union_right _ hz)⟩, s2 (κ s) κ' _ (k2 s) (fun v => ?_) ?_⟩
    · obtain ⟨x, rfl⟩ := hq.2.1 v
      apply j2
      rw [← o4 x ⟨_, hN.conj_mem _ x.2 s⟩ rfl, k1, hh, hh, map_mul, map_mul, map_inv]
    · rw [← chi_eq p (algebraMap (algebraicClosure K Ω) Ω) σ'.toRingEquiv s.toRingEquiv fun c => (o3 c).symm]
      exact actsOnSecondHomologyBy_of_form_eq_mul _ _ (hχ s _ (k1 s))
  exact ⟨n, a', b', K1, s1, hK1⟩
end ProPGrothendieck
