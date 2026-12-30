import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Section02.Part12

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField Multiplicative ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.A ProPGrothendieck.CurveTowers.A.P
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped commutatorElement
theorem cuspidalOrbitLemma_of_metabelianQuotients (C : ℕ → ℕ → Prop) (sf : SurfaceWordWithFirstCusp) (fl : CuspidalLayerLemma) (mb : CuspidalLeadingTermExists C) (br : CuspidalConnectingLemma) : CuspidalOrbitLemma C := by
  classical
  intro p _ Ω Q _ _ _ _ _ _ _ _ M C' r x h 𝓘 p2 fe mc nn₀ g gM cg oc Z hZ
  have : Pf Q := {}
  obtain ⟨G, x0, y0, ne⟩ := q2_gh mc
  obtain ⟨g₀, n₀, S₀, V₀, T, ε, m₀, t, gn⟩ := exists_surface_tower_genus p2 G
  have ne' : x0 * y0 * x0⁻¹ * y0⁻¹ ≠ 1 := fun o => ne (commutatorElement_eq_one_iff_mul_comm.1 o)
  have b₀ := MarkedSurfaceGroups.three_le_two_mul_genus_add_of_noncomm S₀ ne'
  have n0 : n₀ ≠ 0 := by rintro rfl; exact not_free_closed_surface_of_commutator_ne_one fe S₀ ne'
  have cu₀ := CuspidalExtension.unitriangular_CU_holds p g₀ _ Q S₀ (by omega)
  let Y : Su p := { Q := Q, g := g₀, nn := fun _ => 2, odd := p2, pro := S₀.pro, sf := ⟨fun _ => le_rfl, cu₀.1,
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).toFinset, by rw [Set.Finite.coe_toFinset]; exact S₀.dense⟩ }
  let μ := (IntermediateField.equivMap _ ε).trans (IntermediateField.equivOfEq (map_fixedField_top_eq (Y := Y) G t))
  obtain rfl : g = g₀ := ((genusBasicProperties_holds (Qb p) _ M _ gn).1 (.refl _) μ.toRingEquiv μ.commutes _).1 gM
  obtain ⟨v, D, x₁, na, vc, xm, dx, gd, or, sz, ξ, Vc, rg, nv, ze⟩ := oc
  obtain ⟨V₁, pv, n1, e1⟩ : ∃ V₁, IsPlaceTrivialOnConstants (Qb p) V₁ ∧ AbsoluteGenusZero.InertiaImage h V₁ ≠ {1} ∧ (IsPlaceTrivialOnConstants (Qb p) Vc → V₁ = Vc) := by
    by_cases o : IsPlaceTrivialOnConstants (Qb p) Vc
    · exact ⟨Vc, o, nv, fun _ => rfl⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero n0
      exact ⟨V₀ 0, (m₀.1 0).1, fun a => one_ne_zero (α := ℤ_[p]) ((cu₀.2.2 0).1 (a₁ := ofAdd 1) (a₂ := 1) ((((m₀.1 0).2.1.symm.trans a).le ⟨_, rfl⟩).trans (map_one _).symm)), fun a => (o a).elim⟩
  obtain ⟨g2, r', S, hS0, hS⟩ := sf p Ω Q M C' r x h 𝓘 p2 fe mc nn₀ g (AbsoluteGenusZero.InertiaImage h V₁) ⟨mc.2.2.2.2.2.ge ⟨V₁, pv, rfl⟩, n1⟩ gM
  obtain ⟨V, v0, m⟩ := exists_places_for_surfaceWord G m₀ (by omega) S (by omega) (fun H => Iff.trans (by rw [mc.2.2.2.2.2]; rfl) (Set.ext_iff.1 hS H)) pv hS0
  obtain ⟨v, D, y, na, vc, ym, dy, mk⟩ := exists_hasFormWithZerosAtFirstCusp (Y := Y) G t m rfl g2 gn ⟨v, D, x₁, na, vc, xm, dx, gd, or, sz, ξ, rg, fun W s w u z => by
    have a := ze W s w u z
    rw [v0, e1 a.1]
    exact a⟩
  have f := fl p Y T g r' S _ g2 mk.2.2.2.2.2.1
  obtain ⟨Z', z1, z2⟩ := fieldMapsAct_holds p Ω Q M C' r x h 𝓘 p2 fe mc
  obtain ⟨N, md, nz⟩ := exists_Md_containing (Y := Y) G t (Z ∪ Z') (fun z o => (Finset.mem_union.1 o).elim (hZ z) (z1 z)) fun γ g a b => (z2 γ g (fun z o => a z (Finset.mem_union_right _ o)) b).imp fun _ o => o.2.1
  obtain ⟨ζ, hζ⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.exists_compatible_primitiveRoots p (Qb p)
  obtain ⟨N', le, md', mb⟩ := mb p Y T v D y f na vc ym dy ζ g r' S _ hζ mk cg N md
  obtain ⟨e, e0, br⟩ := br p Y T N' md' f
  have := G.1.2.2.2.1
  have cj := mem_inertia_iff_conj_cusp m
  have i3 : ∀ W, IsPlaceTrivialOnConstants (Qb p) W → AbsoluteGenusZero.InertiaImage h W = {1} ∨ ∃ i o, ∀ y, y ∈ AbsoluteGenusZero.InertiaImage h W ↔ ∃ t, o * S.c i t * o⁻¹ = y := fun W w => (m.2 W w).imp_right fun ⟨i, s, o⟩ => ⟨i, h s, cj W i s o⟩
  refine (mb e e0).mono ?_
  rintro a ⟨l, P, dp, b⟩
  have hP := br g r' S l P b
  obtain ⟨f1, qc, qs, qk, hd⟩ := P.fe
  have : Pf P.P := {}
  obtain ⟨L, j, κ, hL, je, ke, lf, ⟨C'', 𝓙, mc'⟩, nn, iv⟩ := mem_inertia_comp_iff_exists_lift (Y := Y) G m f1 qc qs qk dp (fun w o => by
    obtain ⟨k, i, o, t, rfl⟩ := o
    by_cases w1 : (o * S.c i t * o⁻¹) ^ p ^ a = 1
    · exact .inl w1
    · exact .inr ⟨k, i, o, t ^ p ^ a, by rw [map_pow, conj_pow], exists_cusp_pow_mem_closed_subgroup S l.cl.2.1 k w1⟩) P.ge
  have mw : P.q.ker.map P.O.toSubgroup.subtype ≤ (Subgroup.closure ((· ^ p ^ a) '' ⋃₀ 𝓘)).topologicalClosure := qk.trans_le (dp.trans (Subgroup.topologicalClosure_mono (Subgroup.closure_mono
    fun w ⟨_, i, o, t, e⟩ => ⟨_, ⟨_, ((Set.ext_iff.1 hS _).2 ⟨i, o, rfl⟩).1, ⟨_, ⟨t, rfl⟩, rfl⟩⟩, e⟩)))
  suffices key : ∀ (O : Subgroup P.P) ψ, CuspNontrivialWithAllTails T P N' O ψ → brA (P.q.comp κ) Z O ψ from ⟨{ O := P.O, P := P.P, r := P.n, x := P.z, q := P.q, L := L, k := P.q.comp κ, fe := ⟨f1, ⟨C'', 𝓙, mc'⟩, nn⟩, lk := ⟨hL, fun u v _ e => congrArg P.q (Subtype.ext
    ((congrArg h (Subtype.ext (AlgEquiv.ext fun x => (e x).trans (je v x).symm))).trans (ke v).symm))⟩ }, mw, fun W w => (hP W w).imp fun O o => ⟨o.1, Bl_of_continuous_mulEquiv (.refl _) continuous_id continuous_id (key _) o.2⟩⟩
  rintro O ψ ⟨cp, d, w, b, s, y, dw, d1, d2, y1, tc⟩
  have rp : ∀ v w, ε (T.af (κ v).1 w) = v.1 (ε w) := fun v w => by rw [ke, t.1, je]
  have fd : ∀ z, (∀ v, κ v = 1 → v.1 z = z) → ∃ w, ε w = z := fun z o => (t.2 z).1 fun s a => by
    obtain ⟨v, rfl⟩ := lf s ((show h s = 1 from a) ▸ P.O.one_mem)
    exact (je v z).trans (o v (Subtype.ext ((ke v).trans a)))
  have ks : Function.Surjective κ := fun y => by
    obtain ⟨u, e⟩ := G.2.2.1 y.1
    obtain ⟨v, rfl⟩ := lf u (e ▸ y.2)
    exact ⟨v, Subtype.ext ((ke v).trans e)⟩
  obtain ⟨v, rfl⟩ := ks d
  obtain ⟨w, o⟩ := w
  obtain rfl : w = _ := dw
  have on : ∀ W, (∀ d : P.O.toSubgroup, d.1 ∈ AbsoluteGenusZero.InertiaImage h W → P.q d = 1) → AbsoluteGenusZero.InertiaImage (P.q.comp κ) W = {1} := fun W a =>
    Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, fun x _ => by simp, map_one _⟩, fun y l => let ⟨d, l, e⟩ := (iv W y).1 l; e ▸ a d l⟩
  refine ⟨fun W w => ?_, v, o, b, s, y, (fx (Qb p) T.af (P.up (ψ.ker.map O.subtype))).map ε, d1, d2, y1, fun z => (mem_map_fx_iff_fixed (Y' := Y) ks rp fd (Subgroup.map_subtype_le _) z).trans
    (forall_congr' fun u => imp_congr_left (Subgroup.mem_map_iff_mem Subtype.val_injective)), CurveTowers.M.hasConjugateTails_map ε (fun τ a => ?_) (fun _ => .rfl) (fun z => (rp v z).symm) tc⟩
  · obtain a | ⟨i, u, a⟩ := i3 W w
    · exact .inl (on W fun d l => by rw [show d = 1 from Subtype.ext (a.le l), map_one])
    · exact (cp i u).imp (fun k => on W fun d l => let ⟨t, e⟩ := (a _).1 l; k d t e.symm) fun ⟨d, w, t, e1, e2, e3⟩ => ⟨w, (iv W _).2 ⟨d, (a _).2 ⟨t, e1.symm⟩, e2.symm⟩, e3⟩
  have := mc'.1.2.2.2.1
  exact (exists_extension_to_closure_actsByRelation (Y' := Y) (N := N) rp (fun z o => fd z fun v _ => v.1.commutes ⟨z, o⟩) (fun c => md.1.elim fun B e => e.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))) (fun z o => nz z (Finset.mem_union_left _ o)) τ
    ⟨fun z o => (_root_.mem_fixingSubgroup_iff _).1 a.2 z (.inl (.inl (le o))), fun q => (a.1 _ ⟨q, rfl⟩).symm⟩).imp fun γ o => ⟨⟨o.1.1, o.1.2.1, fun u => (o.1.2.2 u).imp fun _ w => ⟨w.1, congrArg P.q w.2⟩⟩, o.2⟩
end ProPGrothendieck.CurveTowers.W
