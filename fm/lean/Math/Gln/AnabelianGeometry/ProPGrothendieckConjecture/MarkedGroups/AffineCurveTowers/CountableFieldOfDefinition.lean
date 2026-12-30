import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.AffineCurveTowers.DeckTransformationLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.ImageOfPlace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.RamifiedTowerDefs

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionLimitTower.A Polynomial
theorem dp_lev {p g n : ℕ} {R : Type} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [CompactSpace R] {a b : Fin g → R} {x : Fin n → R} (pp : ProP p R) (M : CuspedSurfaceGroupWeights.MarkSys p a b x) :
    ∃ S : Set (Subgroup R), S.Countable ∧ (∀ N ∈ S, IsOpen (N : Set R)) ∧ ∀ H : Subgroup R, IsOpen (H : Set R) → ∃ N ∈ S, N ≤ H := by
  refine ⟨⋃ m, ⋃ H : Subgroup (Equiv.Perm (Fin m)), MonoidHom.ker '' {t : R →* H | IsPGroup p H ∧ IsLocallyConstant t}, Set.countable_iUnion fun m => Set.countable_iUnion fun H => .image ?_ _, ?_, fun H o => ?_⟩
  · refine Set.MapsTo.countable_of_injOn (f := fun t => (t ∘ a, t ∘ b, t ∘ x)) (Set.mapsTo_univ _ _) (fun t ht s hs e => ?_) Set.countable_univ
    simp only [Prod.mk.injEq, funext_iff] at e
    exact (M.2.2.2 H ht.1 (s ∘ a) (s ∘ b) (s ∘ x) (by simpa [CuspedSurfaceGroupWeights.rel, map_list_prod, List.map_ofFn, Function.comp_def] using congrArg s M.2.2.1)).unique
      ⟨ht.2, e⟩ ⟨hs.2, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · simp only [Set.mem_iUnion]
    rintro _ ⟨m, H, t, ht, rfl⟩
    exact ht.2.isOpen_fiber 1
  · have := Subgroup.quotient_finite_of_isOpen _ o
    have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have oc := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed (H.isClosed_of_isOpen o))
    let f := (Finite.equivFin (R ⧸ H)).permCongrHom.toMonoidHom.comp (MulAction.toPermHom R (R ⧸ H))
    have e : f.ker = H.normalCore := by rw [Subgroup.normalCore_eq_ker, MonoidHom.ker_comp_of_injective _ _ (MulEquiv.injective _)]
    obtain ⟨m, hm⟩ := pp _ oc inferInstance
    refine ⟨_, Set.mem_iUnion₂.2 ⟨_, f.range, f.rangeRestrict, ⟨.of_card (by rw [← Subgroup.index_ker, e, hm]), (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_⟩, rfl⟩, ?_⟩
    · refine Filter.mem_of_superset ((oc.preimage (continuous_const_mul y⁻¹)).mem_nhds (by simp)) fun z hz => Subtype.ext ?_
      have : f (y⁻¹ * z) = 1 := e.ge hz
      rwa [map_mul, map_inv, inv_mul_eq_one, eq_comm] at this
    · rw [MonoidHom.ker_rangeRestrict, e]
      exact H.normalCore_le
theorem dp_tr {k A L : Type} [Field k] [Field A] [Field L] [Algebra k A] [Algebra k L] (i : A →ₐ[k] L) (x z : A) : IsAlgebraic k⟮i x⟯ (i z) ↔ IsAlgebraic k⟮x⟯ z :=
  isAlgebraic_ringHom_iff_of_comp_eq ((k⟮x⟯.equivMap i).trans (equivOfEq (by rw [adjoin_map, Set.image_singleton]))).toRingEquiv i i.toRingHom.injective rfl
theorem dp_tw {E F L : Type} [Field E] [Field F] [Field L] [Algebra E L] [Algebra F L] [a : Algebra.IsAlgebraic F L] (h : ∀ c, IsAlgebraic E (algebraMap F L c)) : Algebra.IsAlgebraic E L :=
  ⟨fun z => (isIntegral_trans (A := algebraicClosure E L) z ((a.1 z).ringHom_of_comp_eq ((algebraMap F L).codRestrict (algebraicClosure E L) fun c => mem_algebraicClosure_iff.2 (h c))
    (RingHom.id L) (RingHom.injective _) rfl).isIntegral).isAlgebraic⟩
theorem dp_eq {k L : Type} [Field k] [Field L] [Algebra k L] {S : Set L} (h : adjoin k S = ⊤) {f g : RingAut L} (a : ∀ c, f (algebraMap k L c) = g (algebraMap k L c)) (b : ∀ z ∈ S, f z = g z) : f = g :=
  RingEquiv.ext fun _ => (adjoin_le_iff (T := ((f : L →+* L).eqLocusField g).toIntermediateField a)).2 b (h.ge trivial)
variable {Ω R : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [CompactSpace R] [T2Space R] (T : BranchedGaloisCover Ω R)
theorem dp_cnt {p g n : ℕ} {a b : Fin g → R} {z : Fin n → R} (pp : ProP p R) (M : CuspedSurfaceGroupWeights.MarkSys p a b z) (x : T.KK) [al : Algebra.IsAlgebraic Ω⟮x⟯ T.KK] :
    ∃ C : Set Ω, C.Countable ∧ ∀ k : Subfield Ω, C ⊆ k → adjoin Ω {z : T.KK | IsAlgebraic k⟮x⟯ z} = ⊤ := by
  obtain ⟨S, c, o, h⟩ := dp_lev pp M
  choose! B hB using fun N (hN : N ∈ S) => show (fx Ω T.af N).FG by
    obtain ⟨_, _, _, _, -⟩ := ((towerGaloisCorrespondence_holds Ω R T).2.1 N (o N hN)).1
    have : Algebra.EssFiniteType Ω (RatFunc Ω) := fg_top_iff.1 ⟨{RatFunc.X}, by rw [Finset.coe_singleton]; exact RatFunc.adjoin_X⟩
    exact essFiniteType_iff.1 (.comp Ω (RatFunc Ω) _)
  choose C c1 c2 using fun z => dp_alg (al.1 z)
  refine ⟨⋃ N ∈ S, ⋃ z ∈ B N, C z, c.biUnion fun N _ => (B N).countable_toSet.biUnion fun z _ => c1 z, fun k hk => eq_top_iff.2 fun z _ => ?_⟩
  obtain ⟨N, hN, le⟩ := h ((MulAction.stabilizer (RingAut T.KK) z).comap T.af) (T.lin.2 z)
  simp only [Set.iUnion_subset_iff] at hk
  exact adjoin.mono _ _ _ (fun w hw => c2 w k (hk N hN w hw)) ((hB N hN).ge (subset_adjoin _ _ le))
section
variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k Ω] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] {x : L} {A : IntermediateField k L} (hA : ∀ z, z ∈ A ↔ IsAlgebraic k⟮x⟯ z)
include hA
omit [IsAlgClosed k] in
theorem dp_x : x ∈ A := (hA x).2 (isAlgebraic_algebraMap (AdjoinSimple.gen k x))
omit [CharZero Ω] [IsAlgClosed Ω] in
theorem valuesOnSubfieldAreConstants_of_notMem {V : ValuationSubring L} (v : ∀ c, algebraMap Ω L c ∈ V) {f} (a : f ∈ A) (b : f ∉ V) : valuesOnSubfieldAreConstants k Ω A V := by
  have : Algebra.IsAlgebraic k⟮(⟨x, dp_x hA⟩ : A)⟯ A := ⟨fun z => (dp_tr A.val _ z).1 ((hA z).1 z.2)⟩
  refine ⟨v, fun z m => (place_exists_residue (V := V.comap (algebraMap A L)) (⟨x, dp_x hA⟩ : A) (place_of_ne_top_of_isAlgClosed (fun e => b (e.ge (ValuationSubring.mem_top (⟨f, a⟩ : A)))) fun c => ?_) m).imp fun r h => ?_⟩
  · exact (IsScalarTower.algebraMap_apply k Ω L c ▸ v _ : algebraMap k L c ∈ V)
  · exact (CuspidalExtension.valuation_map_lt_one_iff₆ (algebraMap A L) (fun _ => .rfl) _).2 h
omit [CharZero Ω] in
theorem dp_ev [Algebra.IsAlgebraic Ω⟮x⟯ L] {V : ValuationSubring L} (v : IsPlaceTrivialOnConstants Ω V) {α} (tr : Transcendental k α) (h : V.valuation (x - algebraMap Ω L α) < 1) :
    ∃ e : A →ₐ[k] Ω, ∀ f : A, V.valuation (f - algebraMap Ω L (e f)) < 1 := by
  choose e he using fun f : A => place_exists_residue x v (x := f.1) (by_contra fun n => by
    obtain ⟨r, hr⟩ := (valuesOnSubfieldAreConstants_of_notMem hA (place_algebraMap_mem v) f.2 n).2 ⟨x, dp_x hA⟩ (mem_place_of_valuation_sub_lt_one₃ v h)
    rw [IsScalarTower.algebraMap_apply k Ω L] at hr
    exact tr (place_residue_unique v hr h ▸ isAlgebraic_algebraMap r))
  exact ⟨⟨⟨⟨⟨e, place_residue_unique v (he 1) (by simp)⟩, fun a b => place_residue_unique v (he _) (place_valuation_mul_sub_lt_one v (he a) (he b))⟩, place_residue_unique v (he 0) (by simp), fun a b => place_residue_unique v (he _) (place_valuation_add_sub_lt_one (he a) (he b))⟩,
    fun c => place_residue_unique v (he _) (by simp [← IsScalarTower.algebraMap_apply])⟩, he⟩
omit [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosed k] in
theorem dp_st (g : RingAut L) (a : ∀ c, g (algebraMap Ω L c) = algebraMap Ω L c) (b : g x = x) (z) : g z ∈ A ↔ z ∈ A := by
  have := dp_tr (⟨g, fun c => by rw [IsScalarTower.algebraMap_apply k Ω L]; exact a _⟩ : L →ₐ[k] L) x z
  rw [hA, hA, ← this]
  exact iff_of_eq (congrArg (fun w => IsAlgebraic k⟮w⟯ (g z)) b.symm)
end
end ProPGrothendieck.MarkedSurfaceGroups
