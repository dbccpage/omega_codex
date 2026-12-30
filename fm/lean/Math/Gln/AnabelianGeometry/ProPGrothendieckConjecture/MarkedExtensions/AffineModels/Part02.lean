import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.CompleteCurveTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.Nonemptiness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.FamilyConstruction

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.M
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension IntermediateField Polynomial
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint ClosedProPSurfaceGroup)
open ProPGrothendieck.SenTheoryCharts (Qb)
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ}
theorem dn_iff (X : HyperbolicMarkedExtension p g n) (H : Subgroup X.B) : X.IsZariskiDenseInSymplectic (H.comap X.M.π.toMonoidHom) ↔ IsZariskiDenseSetOfMaps (p := p) X.M.S.a X.M.S.b {κ | ∃ s ∈ H, IsActionOfLift X.M s κ} :=
  exists_congr fun _ => and_congr_right fun _ => forall_congr' fun _ => imp_congr_left ⟨by rintro h c ⟨_, m, e, rfl, u⟩; exact h e m c u, fun h e m c u => h c ⟨_, m, e, rfl, u⟩⟩
theorem zd_mono {F : Type} [Group F] [TopologicalSpace F] {a b : Fin g → F} {Γ Γ' : Set (F → F)} (h : IsZariskiDenseSetOfMaps (p := p) a b Γ) (l : Γ ⊆ Γ') : IsZariskiDenseSetOfMaps (p := p) a b Γ' :=
  h.imp fun _ h => ⟨h.1, fun f u => h.2 f fun c m => u c (l m)⟩
end
theorem gr_of (ga : GaussPoints₂) (gu : PowerBasisAtGaussPoints) (pk : PencilAndTower) (te : GroupOfModel) (ce : InertiaLiftsToCentralizer) (fr : DensityAtFiniteLevel) : FamilyOverSmallFields := by
  intro p _ g hp hg
  classical
  obtain ⟨X, t, Y, T, x, y, B, ht, rfl, fu, hB, hx, xy, lf, zd⟩ := pk p g hp hg
  obtain ⟨c, hc⟩ := ce p Y _ T fu x y B hB hx xy
  have : Pf Y.Q := {}
  have k := fun (L : Type) [Field L] [Algebra L X.Ω] [Algebra.IsAlgebraic L X.Ω] (a : L) (h : algebraMap L _ a = t) => te p Y _ T fu L B (SurfaceActionWeightCriterion.fullTowerExistence_holds p X).1 (hB ▸ xy) fun s =>
    lf s.toRingEquiv (h ▸ s.commutes a)
  have al := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem X.dim (Qb p)⟮t⟯ (mem_adjoin_simple_self _ t) ht).2
  have := isGalois_of_isAlgClosed_of_charZero (Qb p)⟮t⟯
  have : Pf (X.Ω ≃ₐ[(Qb p)⟮t⟯] X.Ω) := {}
  obtain ⟨E, _, _, _, M, a1, a2, a3⟩ := k (Qb p)⟮t⟯ (AdjoinSimple.gen _ t) rfl
  let Z : HyperbolicMarkedExtension p Y.g 0 := ⟨_, _, E, _, M, by omega, cyclotomicCharacter.continuous p _ _⟩
  obtain ⟨U, hU⟩ := fr p _ Z hp (MonoidHom.ext fun s => (CurvesBelowTowersStatements.chi_eq p X.c 1 s.toRingEquiv fun c => ((s.restrictScalars (Qb p)).commutes c).symm).trans (map_one _))
    ((dn_iff Z ⊤).2 (show IsZariskiDenseSetOfMaps M.S.a M.S.b _ from a1 ▸ a2 ▸ zd_mono zd fun c ⟨s, u⟩ => ⟨s, trivial, (a3 s c).2 u⟩))
  obtain ⟨N, _, hN⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (U.isOpen.mem_nhds U.one_mem)
  obtain ⟨z, hz⟩ := Field.exists_primitive_element (Qb p)⟮t⟯ N
  choose d hd using fun w : X.Ω => gu (Qb p) X.Ω t ht w (al.1 w)
  refine ⟨X, t, c, (insert z.1 c).biUnion d, ht, fun L _ O R tl le m gs => ?_⟩
  replace m : ∀ w ∈ insert z.1 c, (d w : Set (Qb p)) ⊆ O := fun w h => (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem d h)).trans m
  obtain ⟨E', _, _, _, M', b1, b2, b3⟩ := k L ⟨t, tl⟩ rfl
  refine ⟨fun w h => (hd w O R (m w (Finset.mem_insert_of_mem h)) gs).1, _, E', _, _, ‹_›, _, _, ‹_›, M', fun V v s i => ?_, ?_⟩
  · obtain ⟨τ, κ, u⟩ := lf s.toRingEquiv (s.commutes ⟨t, tl⟩)
    exact (hc V v L s τ κ i u).elim fun τ' u => (b3 s _).2 ⟨τ', 1, u, rfl⟩
  rw [b1, b2, ← a1, ← a2]
  refine zd_mono ((dn_iff Z ⟨⟨⟨{s | SurfaceActionWeightCriterion.PreservesValuationSubring₃ s R}, fun a b w => (a _).trans (b w)⟩, fun _ => Iff.rfl⟩, fun {s} a w => (a _).symm.trans (congrArg (· ∈ R) (AlgEquiv.apply_symm_apply s w)).to_iff⟩).1 (hU _ ?_ fun b => ?_)) fun κ ⟨s, u, v⟩ =>
    ⟨AlgEquiv.ofRingEquiv (f := s.toRingEquiv) fun a => s.commutes ⟨a, le a.2⟩, (b3 _ _).2 ((a3 _ _).1 v), u, (s.restrictScalars (Qb p)).commutes⟩
  · refine isClosed_iff_nhds.2 fun s h w => ?_
    obtain ⟨_, ⟨v, a, rfl⟩, b⟩ := h _ (((stabilizer_isOpen_of_isIntegral (K := (Qb p)⟮t⟯) w).leftCoset s).mem_nhds (mem_own_leftCoset _ s))
    exact (congrArg s a : s (v w) = s w) ▸ b w
  · have gs' : LiesOverGaussPoint O t (R.comap (b : X.Ω →+* X.Ω)) := ⟨fun a => (congrArg (· ∈ R) ((b.restrictScalars (Qb p)).commutes a)).to_iff.trans (gs.1 a), fun a u =>
      (SurfaceActionWeightCriterion.valuation_comap_isEquiv _ _).eq_one_iff_eq_one.2 ((congrArg _ (b.commutes (AdjoinSimple.gen _ t - algebraMap _ _ a))).trans (gs.2 a u))⟩
    have h1 := hd z O _ (m _ (Finset.mem_insert_self _ _)) gs
    have h2 := hd z O _ (m _ (Finset.mem_insert_self _ _)) gs'
    obtain ⟨v, hv⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := (Qb p)⟮t⟯⟮z.1⟯) R (R.comap (b : X.Ω →+* X.Ω)) (ValuationSubring.ext _ _ fun w => have := (adjoin_simple_adjoin_simple _ t z.1).le w.2
      ⟨gm_eq ga ht gs h1.2 gs' h2.1 _ this, gm_eq ga ht gs' h2.2 gs h1.1 _ this⟩)
    refine ⟨b * v.restrictScalars (Qb p)⟮t⟯, fun w => hv w, ?_⟩
    rw [mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem (hN ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun w u => v.commutes ⟨w, ((lift_top _ N).symm.trans (hz ▸ lift_adjoin_simple _ N z)).le u⟩))
theorem affineModels_statement_of (ga : GaussPoints₂) (ca : PlaceWithPrimeResidueField) (gr : FamilyOverSmallFields) (rg : DecompositionGroupResidueField) (qu : PullbackAndPushout) : MM := by
  intro p hq g hp hg
  classical
  obtain ⟨X, t, c, c', ht, h⟩ := gr p g hp hg
  obtain ⟨l, k, O, hl, _, m, l1, l2⟩ := ca p (insert (p : Qb p)⁻¹ c')
  rw [Finset.coe_insert, Set.insert_subset_iff] at m
  obtain ⟨⟨R, gs⟩, g1⟩ := ga _ _ t ht O
  replace g1 := (g1 R gs).1
  have tk : Transcendental k t := fun a => ht (a.tower_top _)
  have al : Algebra.IsAlgebraic k⟮t⟯ X.Ω := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem (((trdeg_eq_of_isAlgebraic_tower k (Qb p) X.Ω).2 ‹_›).symm.trans X.dim) _ (mem_adjoin_simple_self _ t) tk).2
  let L := k⟮t⟯.toSubfield
  have : Algebra.IsAlgebraic L X.Ω := al
  obtain ⟨cR, F, E, _, _, _, _, _, _, M, gd, zd⟩ := h L O R (mem_adjoin_simple_self _ t) (adjoin_simple_le_iff (K := (Qb p)⟮t⟯.restrictScalars k).2 (mem_adjoin_simple_self _ t)) m.2 gs
  have : IsAlgClosure L X.Ω := ⟨inferInstance, this⟩
  have : Pf (X.Ω ≃ₐ[L] X.Ω) := {}
  obtain ⟨K, Ω, D, _, _, _, _, _, _, _, π, i, r, -, p2, p3, p4, p5, p6, p7, p8, p9⟩ := rg L X.Ω R
  have := Fact.mk hl
  have vc : ∀ a, O.valuation a < 1 → R.valuation (algebraMap _ _ a) < 1 := fun a u => by
    simpa using (g1 (C a)).2.2 fun n => by rw [coeff_C]; split_ifs; exacts [u, by simp]
  have ai := (algebraMap K Ω).injective
  have : CharP K l := (CharP.charP_iff_prime_eq_zero hl).2 (ai (by simpa using (p2 l).2 (by simpa using vc _ l1)))
  let _ := ZMod.algebra K l
  have lp : l ≠ p := by
    rintro rfl
    exact (mul_lt_one_of_lt_of_le l1 ((O.valuation_le_one_iff _).2 m.1)).ne (by rw [← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hl.ne_zero), map_one])
  have : Pf (Ω ≃ₐ[K] Ω) := { toCompactSpace := p5.compactSpace r.continuous }
  obtain ⟨E', _, _, _, M', e1, e2⟩ := qu p g 0 ⟨_, F, E, _, M, by omega, cyclotomicCharacter.continuous p _ _⟩ D _ i r _ p5
    (p7 p fun e => lp ((Nat.prime_dvd_prime_iff_eq hl hq.out).1 ((CharP.cast_eq_zero_iff K l p).1 e))) fun d e => gd R cR _ fun y u =>
      (p2 (⟨_, (((p4 _).1 ⟨d, rfl⟩) y).2 u⟩ - ⟨y, u⟩)).1 (by rw [map_sub, p6 d ⟨y, u⟩ _ rfl, e]; simp)
  let τ : R := ⟨t, (R.valuation_le_one_iff _).1 (by simpa using (gs.2 0 (zero_mem _)).le)⟩
  obtain ⟨s, hs⟩ := (p3 (π τ)).2 ⟨τ, ⟨⟨t, mem_adjoin_simple_self _ t⟩, rfl⟩, rfl⟩
  have ev : ∀ f : ℤ[X], algebraMap K Ω (aeval s (f.map (algebraMap ℤ (ZMod l)))) = π (aeval τ f) ∧ (aeval τ f).1 = aeval t (f.map (algebraMap ℤ (Qb p))) := fun f => by
    rw [aeval_map_algebraMap, aeval_map_algebraMap, ← aeval_algebraMap_apply, hs]
    exact ⟨aeval_algHom_apply π.toIntAlgHom _ _, (aeval_algHom_apply R.subtype.toIntAlgHom _ _).symm⟩
  refine ⟨l, ‹_›, K, Ω, F, E', _, inferInstance, _, _, ‹_›, _, _, ‹_›, _, _, ‹_›, ‹_›, M', s, c.attach.image fun y : c => π ⟨y.1, cR y.2⟩, lp, ?_, eq_top_iff.2 fun a _ => ?_, fun A u => p5.forall.2 fun d v => ?_, ?_⟩
  · rintro ⟨f, f0, e⟩
    obtain ⟨f, rfl⟩ := map_surjective _ (ZMod.ringHom_surjective (algebraMap ℤ (ZMod l))) f
    refine f0 (ext fun n => (algebraMap _ K).injective (ai ?_))
    have := vc _ ((g1 _).2.1 ((ev f).2 ▸ (p2 _).1 ((ev f).1.symm.trans (by rw [e, map_zero]))) n)
    erw [coeff_map, eq_intCast, map_intCast] at this
    simpa using (p2 (f.coeff n)).2 this
  · have po : ∀ (f : k[X]) (y : R), y = aeval t f → π y ∈ (ZMod l)⟮s⟯.toSubfield.map (algebraMap K Ω) := fun f y e => by
      have := (g1 (f.map (algebraMap _ _))).1.1 (aeval_map_algebraMap (Qb p) t f ▸ e ▸ y.2)
      choose n hn using fun j => l2 (algebraMap k _ (f.coeff j)) (f.coeff j).2 (by simpa using this j)
      refine ⟨_, algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ _), (ev (f.sum fun j _ => monomial j (n j))).1.trans (sub_eq_zero.1 ((map_sub π _ _).symm.trans ((p2 _).2 ?_))).symm⟩
      rw [AddSubgroupClass.coe_sub, (ev _).2, e, ← aeval_map_algebraMap (Qb p) t f, ← map_sub]
      refine (g1 _).2.2 fun j => ?_
      by_cases u : f.coeff j = 0
      · simp [Polynomial.sum, coeff_monomial, u]
      · simpa [Polynomial.sum, coeff_monomial, u] using hn j
    obtain ⟨y, ⟨⟨w, b⟩, e⟩, e'⟩ := (p3 _).1 ⟨a, rfl⟩
    obtain ⟨f, q, rfl⟩ := (mem_adjoin_simple_iff k _).1 b
    replace e : aeval t f / aeval t q = y := e
    suffices π y ∈ (ZMod l)⟮s⟯.toSubfield.map (algebraMap K Ω) from this.elim fun x u => ai (u.2.trans e') ▸ u.1
    by_cases q0 : q = 0
    · exact po 0 y (by simp [← e, q0])
    obtain ⟨j, j1, j2⟩ := q.support.exists_max_image (fun j => O.valuation (algebraMap k _ (q.coeff j))) (support_nonempty.2 q0)
    have j0 := mem_support_iff.1 j1
    have := g1 ((C (q.coeff j)⁻¹ * q).map (algebraMap _ _))
    rw [aeval_map_algebraMap] at this
    let w : R := ⟨_, this.1.2 fun n => (O.valuation_le_one_iff _).1 (by
      by_cases u : q.coeff n = 0
      · simp [u]
      · simpa using inv_mul_le_one_of_le₀ (j2 n (mem_support_iff.2 u)) zero_le)⟩
    have w0 : π w ≠ 0 := fun u => by simpa [j0] using this.2.1 ((p2 w).1 u) j
    rw [← mul_div_cancel_right₀ (π y) w0, ← map_mul]
    refine div_mem (po (C (q.coeff j)⁻¹ * f) _ ?_) (po _ w rfl)
    have : aeval t q ≠ 0 := fun u => q0 (transcendental_iff.1 tk q u)
    change y.1 * aeval t _ = _
    rw [← e, map_mul, map_mul]; field_simp
  · obtain ⟨V, v1, v2⟩ := p9 A
    exact (e2 d _).2 (gd V (fun y m => (v1 ⟨y, cR m⟩).2 (u (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨y, m⟩)))) _ (v2 d v))
  · rw [e1]
    refine zd_mono zd fun κ ⟨σ, a, b, e⟩ => ?_
    obtain ⟨d, rfl⟩ := (p4 σ).2 b
    refine ⟨_, (e2 d κ).2 a, fun z u => ?_⟩
    obtain ⟨y, u', rfl⟩ := p8 z u
    obtain ⟨n, n0, u⟩ := isOfFinOrder_iff_pow_eq_one.1 u'
    obtain ⟨w, v⟩ := exists_eq_algebraMap_mul_of_pow_eq_pow (k := Qb p) n0 (x := y.1) (y := 1) (by simpa using congrArg Subtype.val u) one_ne_zero
    exact (p6 d y y (by rw [v, mul_one]; exact (e w).symm)).symm
end ProPGrothendieck.MarkedExtensions₂.M
