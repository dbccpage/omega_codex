import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.LevelCompletedGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.DoubleCover
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.LargestUnramifiedQuotient

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)
theorem mem_primeSetResidualKernel_of_surjective {Γ V : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [T2Space V]
    {P : Set ℕ} {J : Set Γ} {I : Set V} (r : Γ →* V) (c : Continuous r) (s : Function.Surjective r) (a : r.ker ≤ primeSetResidualKernel P J) (b : I ⊆ r '' J) {t} (m : r t ∈ primeSetResidualKernel P I) : t ∈ primeSetResidualKernel P J := by
  refine Subgroup.mem_sInf.2 fun N h => ?_
  obtain ⟨n, u, e⟩ := Subgroup.mem_sInf.1 m (N.map r) ⟨h.1.map r s, (MonoidHom.isOpenQuotientMap_of_isQuotientMap (c.isClosedMap.isQuotientMap c s)).isOpenMap _ h.2.1,
    fun q u v => h.2.2.1 q u (v.trans (N.index_map_dvd s)), b.trans (Set.image_mono h.2.2.2)⟩
  have := N.mul_mem u (Subgroup.mem_sInf.1 (a (x := n⁻¹ * t) (by rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel])) N h)
  rwa [mul_inv_cancel_left] at this
theorem subset_primeSetResidualKernel {Γ : Type} [Group Γ] [TopologicalSpace Γ] (P : Set ℕ) (J : Set Γ) : J ⊆ primeSetResidualKernel P J := fun _ h => Subgroup.mem_sInf.2 fun _ u => u.2.2.2 h
theorem mem_sUnion_sb_iff {k L Q : Type} [Field k] [Field L] [Algebra k L] [Group Q] (af : Q →* RingAut L) (d : Q) : d ∈ ⋃₀ PlaceStabilizers k af ↔ ∃ O : Place k L, MapsPlaceTo af d O O :=
  ⟨fun ⟨_, ⟨O, e⟩, h⟩ => ⟨O, by rwa [e] at h⟩, fun ⟨O, h⟩ => ⟨_, ⟨O, rfl⟩, h⟩⟩
theorem genus_le_of_algHom₂ {k M M' : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] [Field M'] [Algebra k M'] (j : M' →ₐ[k] M) {n m : ℕ} (h : IsFunctionFieldOfGenus k M n) (h' : IsFunctionFieldOfGenus k M' m) : m ≤ n := by
  obtain ⟨m', a, b, -⟩ := (genusBasicProperties_holds k M M' n h).2 j fun e => by
    obtain ⟨_, _, _, -⟩ := h'
    obtain ⟨c, hc⟩ := mem_bot.1 (e ▸ ⟨_, rfl⟩ : j (algebraMap (RatFunc k) M' RatFunc.X) ∈ (⊥ : IntermediateField k M))
    rw [← j.commutes, IsScalarTower.algebraMap_apply k (RatFunc k)] at hc
    exact RatFunc.transcendental_X (K := k) (RingHom.injective _ (j.injective hc) ▸ isAlgebraic_algebraMap c)
  exact genus_unique₂ b h' ▸ a
theorem exists_index_eq_pow_of_proP {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (h : ProP p Q) (U : OpenSubgroup Q) : ∃ e, U.toSubgroup.index = p ^ e := by
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨n, e⟩ := h _ (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.toSubgroup.normalCore_isClosed U.isClosed)) inferInstance
  exact ((Nat.dvd_prime_pow Fact.out).1 (e ▸ Subgroup.index_dvd_of_le U.toSubgroup.normalCore_le)).imp fun _ => And.right
variable {p : ℕ} [Fact p.Prime] {k M Ω G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] [Field Ω] [Algebra k Ω] [Algebra M Ω] [IsScalarTower k M Ω] [IsAlgClosure M Ω]
omit [IsAlgClosed k] in
theorem inG_empty_iff_mem_klN (γ : Ω ≃ₐ[M] Ω) : CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p (∅ : Finset (Place k M)) γ ↔ γ ∈ primeSetResidualKernel {p} {δ : Ω ≃ₐ[M] Ω | ∃ O : Place k Ω, ∀ z, z ∈ O.1 ↔ δ z ∈ O.1} := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsGalois M Ω := {}
  refine ⟨fun h => Subgroup.mem_sInf.2 fun N ⟨a, b, c, d⟩ => h N a b ?_ fun V O δ _ u => d ((exists_ine_iff_exists_stable_place δ).1 ⟨V, O, u⟩), fun h N a b ⟨e, c⟩ d => Subgroup.mem_sInf.1 h N ⟨a, b,
    fun q u v => (Nat.prime_dvd_prime_iff_eq u Fact.out).1 (u.dvd_of_dvd_pow (c ▸ v)), fun δ u => let ⟨V, O, w⟩ := (exists_ine_iff_exists_stable_place δ).2 u; d V O δ (Finset.notMem_empty _) w⟩⟩
  have := N.quotient_finite_of_isOpen b
  exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Subgroup.index_ne_zero_of_finite (c _)⟩
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {π : (Ω ≃ₐ[M] Ω) →* G} (hc : Continuous π) (hs : Function.Surjective π)
  {T : BranchedGaloisCover k G} {e : T.KK →ₐ[k] Ω} (h : isFieldOfKernel π T e)
include hc hs h
omit [CompactSpace G] in
theorem level_quotient_surface_group_presentation {P : Set ℕ} (hP : p ∈ P) {J : Set (Ω ≃ₐ[M] Ω)} (hk : π.ker = primeSetResidualKernel P J) (j1 : ∀ δ ∈ J, ∀ g, g * δ * g⁻¹ ∈ J) (j2 : ∀ δ ∈ J, ∃ O : Place k Ω, ∀ z, z ∈ O.1 ↔ δ z ∈ O.1)
    {V : Subgroup G} (hV : IsOpen (V : Set G)) {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (q : V →* Q) (qc : Continuous q) (qs : Function.Surjective q)
    (qk : q.ker = primeSetResidualKernel {p} (Subtype.val ⁻¹' ⋃₀ PlaceStabilizers k T.af)) {N : Type} [Field N] [Algebra k N] (f : N →ₐ[k] Ω) (hf : ∀ x, (∃ y, f y = x) ↔ ∀ s ∈ V.comap π, s x = x)
    (hι : Nonempty (k →+* Qb p)) {m : ℕ} (hm : IsFunctionFieldOfGenus k N m) : ProP p Q ∧ ∃ (α β : Fin m → Q) (x : Fin 0 → Q), CurveSurfaceGroup.Pre p α β x := by
  let _ : Algebra N Ω := f.toRingHom.toAlgebra
  have : IsScalarTower k N Ω := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap k _).injective
  have : IsGalois M Ω := {}
  obtain ⟨hA, ρ, hρ, hr⟩ := exists_galois_monoidHom_range_eq_closedSubgroup (M' := N) (V.comap π) ((V.isClosed_of_isOpen hV).preimage hc) hf
  have hC : IsAlgClosure N Ω := ⟨IsAlgClosure.isAlgClosed M, hA⟩
  have : IsGalois N Ω := {}
  suffices H : ∃ π' : (Ω ≃ₐ[N] Ω) →* Q, CurveSurfaceGroup.Grp p (∅ : Finset (Place k N)) π' by
    obtain ⟨π', H⟩ := H
    obtain ⟨_, _, _, rfl⟩ := hm
    exact ⟨((CurveSurfaceGroup.curveGroupExists_holds p k N Ω ∅).2.2 Q π' H).1, pk p k N Ω Q π' ∅ hι H⟩
  have ρc : Continuous ρ := continuous_galois_monoidHom_of_apply_eq ρ hρ
  have hm : ∀ γ, (π.comp ρ) γ ∈ V := fun γ => hr.le ⟨γ, rfl⟩
  have rc : Continuous ((π.comp ρ).codRestrict V hm) := (hc.comp ρc).subtype_mk _
  have rs : Function.Surjective ((π.comp ρ).codRestrict V hm) := fun v => by
    obtain ⟨s, e⟩ := hs v.1
    obtain ⟨γ, rfl⟩ := hr.ge (show π s ∈ V from e ▸ v.2)
    exact ⟨γ, Subtype.ext e⟩
  refine ⟨q.comp ((π.comp ρ).codRestrict V hm), qc.comp rc, qs.comp rs, fun γ => (SetLike.ext_iff.1 qk _).trans (.trans ⟨mem_primeSetResidualKernel_of_surjective _ rc rs (fun t m => ?_) fun v m => ?_,
    klA _ rc ?_⟩ (inG_empty_iff_mem_klN γ).symm)⟩
  · refine klB ρ ρc (fun a b e => AlgEquiv.ext fun z => by rw [← hρ, e, hρ]) (hr ▸ hV.preimage hc) (hk ▸ hr ▸ V.ker_le_comap π) j1
      (fun δ u => (j2 _ u).imp fun O w z => (w z).trans (by rw [hρ])) (Set.singleton_subset_iff.2 hP) (hk.le (congrArg Subtype.val m))
  · obtain ⟨δ, ⟨O, u⟩, w⟩ := (exists_place_stabilizer_lift hc hs h _).1 ((mem_sUnion_sb_iff _ _).1 m)
    obtain ⟨γ, rfl⟩ := hr.ge (show π δ ∈ V from w ▸ v.2)
    exact ⟨γ, ⟨O, fun z => (u z).trans (by rw [← hρ]; rfl)⟩, Subtype.ext w⟩
  · exact fun δ ⟨O, u⟩ => (mem_sUnion_sb_iff _ _).2 ((exists_place_stabilizer_lift hc hs h _).2 ⟨ρ δ, ⟨O, fun z => (u z).trans (by rw [← hρ]; rfl)⟩, rfl⟩)
theorem two_le_genus_of_deep_level [TotallyDisconnectedSpace G] (hp : p ≠ 2) (hι : Nonempty (k →+* Qb p)) {n : ℕ} (hn : IsFunctionFieldOfGenus k M n) (S : Finset (Place k M)) (a : ∀ γ, π γ = 1 → CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S γ)
    (b : ∃ x y : Ω ≃ₐ[M] Ω, ¬ CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S (x * y * x⁻¹ * y⁻¹)) : ∃ N : OpenNormalSubgroup G, ∀ O ≤ N.toSubgroup, ∀ m, IsFunctionFieldOfGenus k (fx k T.af O) m → 2 ≤ m := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsGalois M Ω := {}
  obtain ⟨E, _, _, _, _, _, _, ϖ, hϖ⟩ : ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F)
      (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (π : (Ω ≃ₐ[M] Ω) →* F), CurveSurfaceGroup.Grp p S π := by
    obtain ⟨_, _, _, -⟩ := hn
    exact (CurveSurfaceGroup.curveGroupExists_holds p k M Ω S).2.1
  obtain ⟨r, rc, re⟩ := CurveSurfaceGroup.as_lift π ϖ hc hs hϖ.1 fun γ u => (hϖ.2.2 γ).2 (a γ u)
  have qc : Continuous (r.comp (⊤ : Subgroup G).subtype) := rc.comp continuous_subtype_val
  have qs : Function.Surjective (r.comp (⊤ : Subgroup G).subtype) := fun y => let ⟨γ, u⟩ := hϖ.2.1 y; ⟨⟨π γ, trivial⟩, (re γ).trans u⟩
  obtain ⟨T1, i, he, hr⟩ := allQuotientTowerExists_holds k E G T ⊤ _ isOpen_univ qc qs
  have h2 : ∀ s z, (e.comp i) (T1.af (ϖ s) z) = s (e.comp i z) := fun s z => by
    rw [← re]
    exact (congrArg e (he ⟨π s, trivial⟩ z)).trans (h.2 s _)
  obtain ⟨V, m, o, l, g⟩ := nonabelianTowerGenusGrowth_of inF pk p k M Ω E S ϖ n hn hp hι hϖ (let ⟨x, y, u⟩ := b; ⟨ϖ x, ϖ y, fun w => u ((hϖ.2.2 _).1 (by simp [w]))⟩) T1 (e.comp i) ⟨fun x => ⟨by
    rintro ⟨z, rfl⟩ s u
    rw [← h2, show ϖ s = 1 from u, map_one]; rfl, fun u => by
    obtain ⟨y, rfl⟩ := (h.1 x).2 fun s w => u s (by rw [MonoidHom.mem_ker, ← re, show π s = 1 from w, map_one])
    obtain ⟨z, rfl⟩ := (hr y).2 fun ⟨v, _⟩ w => by
      obtain ⟨s, rfl⟩ := hs v
      exact e.injective ((h.2 s y).trans (u s ((re s).symm.trans w)))
    exact ⟨z, rfl⟩⟩, h2⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.preimage rc) (V.comap r).one_mem
  exact ⟨N, fun O u m' g' => l.trans (genus_le_of_algHom₂ ((i.comp (fx k T1.af V).val).codRestrict (fx k T.af O).toSubalgebra fun z => (tower_mem_fixedField_iff T O _).2 fun d w =>
    (he ⟨d, trivial⟩ z).symm.trans (congrArg i ((tower_mem_fixedField_iff T1 V _).1 z.2 _ (hN (u w))))) g' g)⟩
end ProPGrothendieck.TowerLevels₃
