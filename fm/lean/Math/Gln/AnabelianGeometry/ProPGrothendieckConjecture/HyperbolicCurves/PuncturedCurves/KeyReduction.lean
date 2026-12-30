import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.GenericPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.TripodAutomorphisms.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.MarkedLine
attribute [local instance] Ge_normal₃
section
variable (npa : NPa) {p : ℕ} [Fact p.Prime] {P : Set ℕ} {K Ω Q : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω]
  {C : Set (ValuationSubring L)} [Group Q] [TopologicalSpace Q] [T2Space Q] {h : Ge L →* Q} (hp : p ≠ 2) (pP : p ∈ P) (g : IsGaloisOverSubPadic p K) (fg : L.FG) (tr : Algebra.trdeg K L = 1) (fc : C.Finite)
  (hc : Continuous h) (hs : Function.Surjective h) (hk : h.ker = NuS L C P) (na : ∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) (op : NuS L C {p} ≠ NuS L ∅ {p}) (iu : HasInfiniteOuterImage₂ P L C)
  {κ : (Ω ≃ₐ[L] Ω) →* MulAut Q} (hκ : ∀ s u, κ s (h u) = h (MulAut.conjNormal s u)) (ce : Function.Injective (MulAut.conj : Q →* _))
include npa hp pP g fg tr fc hc hs hk na op iu hκ ce
theorem xz_key {z : MulAut Q} (zc : Continuous z) (H : n6H κ z) : ∃! f : L →ₐ[K] L, ∃ θ : Ω ≃ₐ[K] Ω, (∀ x, IsAlgebraic K x → θ x = x) ∧ (∀ y : L, θ y = f y) ∧
    ∀ s r : Ω ≃ₐ[L] Ω, (∀ x, θ (r x) = s (θ x)) → conjugationGraphRel (Ge L) κ z s r := by
  have := isGalois_of_isAlgClosed_of_charZero L
  have : T2Space (Ω ≃ₐ[L] Ω) := krullTopology_t2
  have : (h.ker.map (Ge L).subtype).Normal := hk ▸ ProSigmaFreeGroups.normal_map_unramifiedKernel L C _
  have : IsClosed (h.ker.map (Ge L).subtype : Set (Ω ≃ₐ[L] Ω)) := (isClosed_Ge L).isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage hc)
  obtain ⟨φ, f1, f2, f3⟩ := exists_hom_graph_eq_conjugationGraphRel hs hκ ce (isClosed_Ge L) hc zc H
  obtain ⟨A, a1, a2⟩ := ModelsAndCentres.dn_mod fg fc
  refine (existsUnique_congr fun f => ⟨fun ⟨θ, a, b, d⟩ => ⟨.ofBijective θ (ModelsAndCentres.dn_bij ((hs_tr L).symm.trans tr) θ), fun x o => a ⟨x, mem_algebraicClosure_iff.2 o⟩, b,
    fun s r o => (f3 s r).1 (d s r o).symm⟩, fun ⟨θ, a, b, d⟩ => ⟨θ, fun x => a _ (mem_algebraicClosure_iff.1 x.2), b, fun s r o => ((f3 s r).2 (d s r o)).symm⟩⟩).1
    (npa p P K Ω Ω _ L L C A .refl φ (QuotientGroup.mk' _) hp pP g a1 fg tr fc QuotientGroup.continuous_mk QuotientGroup.mk_surjective
      ((QuotientGroup.ker_mk' _).trans (by rw [hk])) na f1 (by rw [MonoidHom.range_eq_top.2 f2]; exact isOpen_univ) (fun V v1 v2 s i => ?_) (fun s r o x y q => ?_) op iu)
  · obtain ⟨u, o, rfl⟩ := a2 P V v1 v2 s i
    exact (f3 u 1).2 ((conjugationGraphRel_iff_apply_eq hs hκ ce (v := 1)).2 (by rw [show h u = 1 from hk.ge o, map_one, map_one]))
  · have := (mem_Ge_iff_fixes_algebraic _ _).1 ((f3 s r).1 o).1 _ (isAlgebraic_algEquiv_apply L s (mem_algebraicClosure_iff.1 x.2))
    exact q.trans ((congrArg r (s.symm_apply_apply _).symm).trans this)
theorem exists_equiv_inducing_group_map {z : MulAut Q} (zc : Continuous z) (H : n6H κ z) : ∃ θ : Ω ≃ₐ[K] Ω, (∀ x, IsAlgebraic K x → θ x = x) ∧ (∀ y ∈ L, θ y ∈ L) ∧ (∀ y ∈ L, θ.symm y ∈ L) ∧
    ∀ u v : Ge L, (∀ x, u.1 (θ x) = θ (v.1 x)) → z (h u) = h v := by
  have key := fun z => xz_key npa hp pP g fg tr fc hc hs hk na op iu hκ ce (z := z)
  have := compactSpace_Ge L
  have : CompactSpace Q := hs.compactSpace hc
  obtain ⟨f, ⟨θ, a, b, d⟩, -⟩ := key z zc H
  obtain ⟨f', ⟨θ', a', b', d'⟩, -⟩ := key _ (Continuous.homeoOfEquivCompactToT2 (f := z.toEquiv) zc).symm.continuous (n6_inv H)
  have m : ∀ y ∈ L, θ y ∈ L := fun y o => b ⟨y, o⟩ ▸ (f _).2
  have i : f.comp f' = .id K L := (key 1 continuous_id fun s => by simp).unique ⟨θ'.trans θ, fun x o => (congrArg θ (a' x o)).trans (a x o), fun y => (congrArg θ (b' y)).trans (b _), fun s r o => by
      obtain ⟨w, w1, -⟩ := exists_conj_algEquiv_of_mapsTo θ m s
      simpa using conjugationGraphRel_trans (d s w w1) (d' w r fun x => θ.injective ((o x).trans (w1 _).symm))⟩
    ⟨1, fun _ _ => rfl, fun _ => rfl, fun s r o => by
      obtain rfl : r = s := AlgEquiv.ext o
      exact ⟨by simp, by simp⟩⟩
  refine ⟨θ, a, m, fun y o => ?_, fun u v o => (conjugationGraphRel_iff_apply_eq hs hκ ce).1 (d _ _ fun x => (o x).symm)⟩
  have : θ (f' ⟨y, o⟩) = (⟨y, o⟩ : L) := (b _).trans (congrArg Subtype.val (DFunLike.congr_fun i ⟨y, o⟩))
  rw [θ.symm_apply_eq.2 this.symm]
  exact (f' _).2
end
theorem xz_main (sm : TrivialCentraliserInfiniteImageUp) (npa : NPa) : CommutantOfInfiniteImageLinear := by
  intro p _ P K Ω _ _ _ _ _ L _ C hp pP g fg tr fc na op iu τ H1 H2
  classical
  have n := ProSigmaFreeGroups.normal_map_unramifiedKernel L C P
  have : (NuS L C P).Normal := Subgroup.comap_map_eq_self_of_injective (Ge L).subtype_injective (NuS L C P) ▸ n.comap _
  have : IsClosed (NuS L C P : Set (Ge L)) := by
    rw [NuS, Subgroup.coe_sInf]
    exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1
  choose v w e nv using H1
  have x1 : ∀ {a b : Ge L}, (∀ x, a.1 (τ x) = b.1 (τ x)) → a = b := fun o => Subtype.ext (AlgEquiv.ext (τ.surjective.forall.2 o))
  let c : MulAut (Ge L) := ⟨⟨v, w, fun u => Subtype.ext (AlgEquiv.ext fun x => τ.injective ((e _ x).2.symm.trans (e u x).1)), fun u => x1 fun x => (e _ x).1.trans (e u x).2.symm⟩,
    fun a b => x1 fun x => by
      show (v _).1 _ = (v a).1 ((v b).1 _)
      rw [(e _ _).1, (e _ _).1, (e _ _).1]; rfl⟩
  have cc : Continuous c := Continuous.subtype_mk (continuous_of_continuousAt_one ((Ge L).subtype.comp c.toMonoidHom) fun W hW => by
    rw [map_one] at hW
    obtain ⟨S, hS⟩ := (mem_nhds_one_galois_iff_exists_finset W).1 hW
    have hN : {σ : Ω ≃ₐ[L] Ω | ∀ x ∈ S.image τ.symm, σ x = x} ∈ nhds (1 : Ω ≃ₐ[L] Ω) := (mem_nhds_one_galois_iff_exists_finset _).2 ⟨_, fun σ h => h⟩
    rw [Filter.mem_map]
    refine Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hN) fun s hs => hS _ fun x o => ?_
    have := (e s (τ.symm x)).1
    rwa [hs _ (Finset.mem_image_of_mem _ o), τ.apply_symm_apply] at this) _
  let h := QuotientGroup.mk' (NuS L C P)
  have hs : Function.Surjective h := QuotientGroup.mk_surjective
  have hk : h.ker = NuS L C P := QuotientGroup.ker_mk' _
  let z : MulAut (Ge L ⧸ NuS L C P) := QuotientGroup.congr _ _ c (Subgroup.ext fun u => ⟨fun ⟨a, b, d⟩ => d ▸ (nv a).2 b, fun o => ⟨c.symm u, (nv _).1 ((c.apply_symm_apply u).symm ▸ o :), c.apply_symm_apply u⟩⟩)
  have hz : ∀ u, z (h u) = h (c u) := fun _ => rfl
  have zc : Continuous z := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (QuotientGroup.continuous_mk.comp cc)
  have q : ∀ {a b : Ge L}, a * b⁻¹ ∈ NuS L C P ↔ h a = h b := by
    intro a b
    refine (SetLike.ext_iff.1 hk _).symm.trans ?_
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
  have ce : Function.Injective (MulAut.conj : (Ge L ⧸ NuS L C P) →* _) := (injective_iff_map_eq_one _).2 (hs.forall.2 fun s o => by
    obtain ⟨v, a, b⟩ := ((sm p P K Ω L C hp pP g fg tr fc na L le_rfl C fg (fun _ => id) fc).2.2 s fun u m _ =>
      ⟨s * ⟨u, m⟩ * s⁻¹ * (⟨u, m⟩ : Ge L)⁻¹, q.2 (DFunLike.congr_fun o (h ⟨u, m⟩)), rfl⟩).2 s.2
    exact hk.ge (Subtype.ext b ▸ a))
  obtain ⟨κ, hκ⟩ := exists_mulAut_action_conjNormal hs (hk.symm ▸ n)
  obtain ⟨θ, a, m, m', Z⟩ := exists_equiv_inducing_group_map npa hp pP g fg tr fc QuotientGroup.continuous_mk hs hk na op iu hκ ce zc fun s => by
    obtain ⟨t, t1, t2⟩ := H2 s
    refine ⟨(h ⟨t, t1⟩)⁻¹, ?_⟩
    rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq, map_inv, mul_assoc, inv_mul_eq_iff_eq_mul]
    refine MulEquiv.ext (hs.forall.2 fun y => ?_)
    obtain ⟨u, _, b, d, -⟩ := t2 (MulAut.conjNormal s (c y))
    rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.mul_apply, hz, hκ, hκ, hz, ← q.1 d, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul]
    refine congrArg h (eq_mul_inv_of_mul_eq (x1 (s.surjective.forall.2 fun x => ?_)))
    have : u.1 (t (τ (s (τ.symm (s.symm (s (τ x))))))) = t (τ (s (τ.symm (s.symm (s ((v y).1 (s.symm (s (τ x))))))))) := (b (s (τ x))).1
    simp only [s.symm_apply_apply, τ.symm_apply_apply, (e _ _).1] at this
    refine this.trans (congrArg t (Eq.trans ?_ (e _ _).1.symm))
    exact congrArg (fun r => τ (s (y.1 r))) (s.symm_apply_apply x).symm
  refine ⟨θ, a, fun u => ?_⟩
  obtain ⟨r, r1, r2⟩ := exists_conj_algEquiv_of_mapsTo θ m u
  obtain ⟨l, l1, l2⟩ := exists_conj_algEquiv_of_mapsTo θ.symm m' (c u)
  have l3 : ∀ x, l (θ x) = θ ((c u).1 x) := fun x => θ.symm_apply_eq.1 ((l1 _).trans (by rw [θ.symm_apply_apply]))
  refine ⟨⟨l, l2 (c u).2⟩, c.symm ⟨r, r2 u.2⟩, fun x => ⟨(l3 _).trans (congrArg θ (e u x).1), (r1 _).symm.trans (congrArg θ (e ⟨r, r2 u.2⟩ x).2)⟩,
    q.2 (z.injective (Z _ _ l3)), q.2 (z.injective ?_)⟩
  rw [hz, c.apply_symm_apply, Z u ⟨r, r2 u.2⟩ fun x => (r1 x).symm]
theorem xz_of (gs : ProPGrothendieck.HyperbolicCurves.SubPadicGaloisFieldClass) (sm : ProPGrothendieck.HyperbolicCurves.TrivialCentraliserInfiniteImageUp) (cf : ProPGrothendieck.HyperbolicCurves.TrivialActionPreservesCusps) (npa : ProPGrothendieck.HyperbolicCurves.NPa) : ProPGrothendieck.HyperbolicCurves.CommutantOfInfiniteImageLinear := (fun (_ : SubPadicGaloisFieldClass) (_ : TrivialActionPreservesCusps) => xz_main sm npa) gs cf
end ProPGrothendieck.HyperbolicCurves
