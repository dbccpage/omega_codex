import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.GenericPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.GeometricAutomorphism.Places
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.GeometricAutomorphism.FiniteModel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part07

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
theorem og_of_fg {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] (f : L.FG) : Og L := by
  classical
  have : Algebra.EssFiniteType K L := essFiniteType_iff.2 f
  have := finite_of_isAlgebraic_of_essFiniteType K (algebraicClosure K L) L
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := K) (M := algebraicClosure K L)
  let i := L.val.comp (algebraicClosure K L).val
  refine ⟨T.image i, fun x m => ?_, fun σ e => ?_⟩
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 m
    exact IntermediateField.isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 y.2)
  have := isGalois_curveField_algClosure L
  have r : ∀ x : algebraicClosure K Ω, (σ.restrictNormal (algebraicClosure K Ω) x : Ω) = σ x := σ.restrictNormal_commutes _
  obtain ⟨s, -, hs⟩ : σ.restrictNormal (algebraicClosure K Ω) ∈ (⊤ : Subgroup _).map (restrictToConstants L) := by
    refine (InfiniteGalois.fixingSubgroup_fixedField ⟨_, isClosed_map_restrictToConstants L ⊤ isClosed_univ⟩).le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_)
    rw [IntermediateField.mem_fixedField_iff] at hx
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (x : Ω)).2 fun s =>
      congrArg Subtype.val (hx _ (Subgroup.mem_map_of_mem _ (Subgroup.mem_top s)))
    have hy' : y ∈ algebraicClosure K L := (map_mem_algebraicClosure_iff L.val).1 (by rw [show L.val y = x from hy]; exact x.2)
    refine Subtype.ext ((r x).trans ?_)
    rw [← hy]
    exact LinearMap.eqOn_span' (s := (T : Set (algebraicClosure K L))) (f := σ.toLinearMap.comp i.toLinearMap) (g := i.toLinearMap)
      (fun y m => e _ (Finset.mem_image_of_mem _ m)) (show (⟨y, hy'⟩ : algebraicClosure K L) ∈ _ from hT.ge trivial)
  exact ⟨s, fun x m => (congrArg (fun g => (g ⟨x, mem_algebraicClosure_iff.2 m⟩).1) hs).trans (r _)⟩
theorem existsCentralizerField_of_hypotheses (_gs : ProPGrothendieck.HyperbolicCurves.SubPadicGaloisFieldClass) (_sm : ProPGrothendieck.HyperbolicCurves.TrivialCentraliserInfiniteImageUp) (_cf : ProPGrothendieck.HyperbolicCurves.TrivialActionPreservesCusps) : ProPGrothendieck.HyperbolicCurves.ExistsCentralizerField := by
  rintro p _ P K Ω _ _ _ _ _ L _ C p2 pP ⟨k, _, _, _, sp⟩ f d c - ni _
  obtain ⟨t, t1, t2, -⟩ := exists_transcendental_over_algebraicClosure L d
  let _ : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K Ω := .of_algebraMap_eq fun _ => rfl
  have : CharZero k := (algebraMap k K).charZero
  have tr : Algebra.trdeg k Ω = 1 := by rw [← trdeg_add_eq k K, trdeg_eq_zero, zero_add, ← hs_tr L, d]
  have := isAlgebraic_of_trdeg_eq_one_of_trdeg_ne_zero tr k⟮t⟯ (trdeg_ne_zero_iff.2 ⟨⟨AdjoinSimple.gen k t, fun o => t2 (((isAlgebraic_iff.1 o).tower_top K).tower_top _)⟩⟩)
  obtain ⟨M, D, m1, m2, m3, m4, m5, -, m7⟩ := fg_mod (k := k) f d c t1
  have := hs_alg m2
  have tm := (hs_tr M).trans tr
  have := compactSpace_Ge L
  have := compactSpace_Ge M
  have := isGalois_of_isAlgClosed_of_charZero M
  have nm := Ge_normal₃ M
  have fx : ∀ g : Ω ≃ₐ[M] Ω, (∀ x ∈ Set.range (algebraMap K Ω), g x = x) → ∀ x ∈ L, g x = x := fun g o x m =>
    (adjoin_le_iff.2 fun z w => g.commutes ⟨z, w⟩ : adjoin K (M : Set Ω) ≤ (RingHom.eqLocusField (g : Ω →+* Ω) (.id Ω)).toIntermediateField fun c : K => o _ ⟨c, rfl⟩) (m4 m)
  have ak : ∀ x ∈ Set.range (algebraMap K Ω), IsAlgebraic k x := fun _ ⟨c, e⟩ => e ▸ (isAlgebraic_iff_of_constantExtension k K _).1 (isAlgebraic_algebraMap c)
  obtain ⟨ρ, r1, r2, r0, r3, r4⟩ := klR (L := M) (C := D) (M := L) (isAlgebraic_iff_of_constantExtension k K) ((algebraMap M Ω).codRestrict L fun x => m3 x x.2) fun _ => rfl
  replace r3 : ρ ⁻¹' klJ M D = klJ L C := r3.trans (Set.ext fun u => exists_congr fun V => and_congr_right fun v => and_congr_left' (not_congr (m7 V v)))
  have r5 : Function.Surjective ρ := fun u => r4 u (fx u fun x m => (hs_mem _).1 u.2 x (ak x m))
  have nu : ∀ u, ρ u ∈ NuS M D P ↔ u ∈ NuS L C P := fun u => by
    rw [klE, klE]
    exact ⟨klB ρ r1 r2 (by rw [ρ.range_eq_top.2 r5]; exact isOpen_univ) (fun x _ => r5 x) (fun _ u g => klS g.1 rfl u) r3.le le_rfl, klA ρ r1 r3.ge⟩
  obtain ⟨-, k2, k3, -⟩ := kl_main p P k Ω M M le_rfl D _ m1 m1 tm m5 rfl
  obtain ⟨E, _, _, _, _, j, j1, j2, j3⟩ := mvQ k2 k3
  have jn : ∀ u, j (ρ u).1 = 1 ↔ u ∈ NuS L C P := fun u => (SetLike.ext_iff.1 j3 _).trans ((Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge M).subtype_injective).trans (nu u))
  have := nm.map j j2
  let Z : Subgroup (Ω ≃ₐ[M] Ω) := (Subgroup.centralizer ((ProPGrothendieck.Ge M).map j : Set E)).comap j ⊓ ⨅ c : K, MulAction.stabilizer _ (algebraMap K Ω c)
  have zk : ∀ g ∈ Z, ∀ c, g (algebraMap K Ω c) = algebraMap K Ω c := fun g m => Subgroup.mem_iInf.1 m.2
  have zf : (fixedField Z).fixingSubgroup = Z := InfiniteGalois.fixingSubgroup_fixedField ⟨Z, ((Set.isClosed_centralizer _).preimage j1).inter (by
    erw [Subgroup.coe_iInf]; exact isClosed_iInter fun c => Subgroup.isClosed_of_isOpen _ (isOpen_stabilizer_algEquiv M _))⟩
  have zg : IsGalois M (fixedField Z) := (InfiniteGalois.normal_iff_isGalois _).1 (zf.symm ▸ ⟨fun g m a => ⟨Subgroup.Normal.conj_mem inferInstance g m.1 a, Subgroup.mem_iInf.2 fun c => by
    change a (g (a.symm _)) = _
    rw [show a.symm _ = _ from ((a.symm.restrictScalars k).restrictNormal_commutes K c).symm, zk g m, AlgEquiv.restrictNormal_commutes]
    exact a.apply_symm_apply _⟩⟩)
  let F : IntermediateField K Ω := (fixedField Z).toSubfield.toIntermediateField fun c => (mem_fixedField_iff _ _).2 fun g m => zk g m c
  refine ⟨F, fun x m => (mem_fixedField_iff _ _).2 fun g o => fx g (fun _ ⟨c, e⟩ => e ▸ zk g o c) x m,
    (show IsGaloisOverSubPadic p (fixedField Z) from ⟨M, _, _, zg, OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p k M sp (fg_top_iff.2 (essFiniteType_iff.2 m1))⟩), ?_, fun s u => ?_⟩
  · simp only [HasInfiniteOuterImage₂, not_forall, not_exists, not_and, not_not] at ni
    obtain ⟨U, hU⟩ := ni
    obtain ⟨B, hB⟩ := hs_fin (U.isOpen.mem_nhds U.one_mem)
    have l : L ≤ L ⊔ adjoin K B := le_sup_left
    have := hs_alg l
    obtain ⟨S, s1, s2⟩ := og_of_fg _ (fg_sup f (fg_adjoin_finset B))
    refine ⟨S, s1, fun σ e => ?_⟩
    obtain ⟨s, hs⟩ := s2 σ e
    obtain ⟨g', e'⟩ : ∃ g' : Ω ≃ₐ[L] Ω, ∀ x, g' x = s x := ⟨hsC 1 l s, fun _ => rfl⟩
    obtain ⟨u, u1, u2⟩ := hU g' (hB g' fun x o => (e' x).trans (s.commutes ⟨x, (le_sup_right : _ ≤ L ⊔ adjoin K B) (subset_adjoin _ _ o)⟩))
    obtain ⟨g, e⟩ : ∃ g : Ω ≃ₐ[M] Ω, ∀ x, g x = u (g' x) := ⟨.ofRingEquiv (f := (u * g').toRingEquiv) fun z => (u * g').commutes ⟨z, m3 z z.2⟩, fun _ => rfl⟩
    have z : g ∈ Z := ⟨by
      rintro _ ⟨v, o, rfl⟩
      obtain ⟨w, q⟩ := r5 ⟨v, o⟩
      obtain rfl : (ρ w).1 = v := congrArg Subtype.val q
      obtain ⟨n, n1, n2⟩ := u2 w w.2
      have n3 : n.1 * w.1 * (u * g') = u * g' * w.1 := by rw [show n.1 = _ from n2]; group
      have : (ρ n).1 * (ρ w).1 * g = g * (ρ w).1 := AlgEquiv.ext fun x => by simpa only [AlgEquiv.mul_apply, r0, e] using DFunLike.congr_fun n3 x
      simpa only [map_mul, (jn n).2 n1, one_mul] using congrArg j this, Subgroup.mem_iInf.2 fun c => (e _).trans (((u * g').restrictScalars K).commutes c)⟩
    refine ⟨.ofRingEquiv (f := g.toRingEquiv) fun y => (mem_fixedField_iff _ _).1 y.2 g z, fun x o => (e x).trans ?_⟩
    rw [e', hs x o, (hs_mem u).1 u1 (σ x) (o.algHom σ.toAlgHom)]
  · obtain ⟨g, e⟩ : ∃ g : Ω ≃ₐ[M] Ω, ∀ x, s x = g x := ⟨.ofRingEquiv (f := s.toRingEquiv) fun z => s.commutes ⟨z, (fixedField Z).algebraMap_mem z⟩, fun _ => rfl⟩
    have z : g ∈ Z := zf.le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x m => (e x).symm.trans (s.commutes ⟨x, m⟩))
    have cm : j (ρ u).1 * j g = j g * j (ρ u).1 := z.1 _ ⟨_, (ρ u).2, rfl⟩
    obtain ⟨v, q⟩ := r5 ⟨_, nm.conj_mem _ (ρ u).2 g⟩
    obtain ⟨w, q'⟩ := r5 ⟨_, nm.conj_mem' _ (ρ u).2 g⟩
    refine ⟨v, w, fun x => ⟨?_, ?_⟩, (jn _).1 (by simp [q, ← cm]), (jn _).1 (by simp [q', mul_assoc, ← mul_assoc (j (ρ u).1), cm])⟩
    · change v.1 (s x) = s (u.1 x)
      rw [← r0, ← r0, q, e, e]; simp
    · change u.1 (s x) = s (w.1 x)
      rw [← r0, ← r0, q', e, e]; simp
end ProPGrothendieck.HyperbolicCurves
