import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Assembly.ClosedFieldFrame

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem finite_comap_image_places_over_point (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) {S : Set X.Ω} (hS : S.Finite) {t : X.Ω} (ht : Transcendental (Qb p) t) (z : Qb p) :
    ((fun W : X.ValuationRings => W.comap (algebraMap (adjoin (Qb p) S) X.Ω)) '' X.PP t {z}).Finite := by
  obtain ⟨⟨V, hV⟩, k⟩ := ((ev p X hp).2 t ht).2.1 z
  have := finiteIndex_Fx_subgroupOf ev hp ht (J := X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (Fx_le_Fx_of_subset (by simp)) hS
  refine (Set.finite_range fun q : X.PointwiseFixingSubgroup (insert t X.ConstantField₃) ⧸ (X.PointwiseFixingSubgroup S).subgroupOf _ => ((q.out : X.Au)⁻¹ • V).comap (algebraMap (adjoin (Qb p) S) X.Ω)).subset ?_
  rintro _ ⟨W, hW, rfl⟩
  obtain ⟨s, hs, rfl⟩ := k W hW V hV
  refine ⟨(⟨s, hs⟩ : X.PointwiseFixingSubgroup _), ?_⟩
  generalize hq : Quotient.out (s := QuotientGroup.leftRel _) ((⟨s, hs⟩ : X.PointwiseFixingSubgroup _) : X.PointwiseFixingSubgroup (insert t X.ConstantField₃) ⧸ (X.PointwiseFixingSubgroup S).subgroupOf _) = q
  have m : q.1⁻¹ * s ∈ X.PointwiseFixingSubgroup S := (QuotientGroup.eq (s := (X.PointwiseFixingSubgroup S).subgroupOf _) (a := q) (b := ⟨s, hs⟩)).1 (hq ▸ QuotientGroup.out_eq' _)
  have n : q.1⁻¹ * s ∈ X.PointwiseFixingSubgroup (adjoin (Qb p) S) := by
    rw [Fx_adjoin_Qb_eq_Fx_union_Cs, Fx_union_eq_inf]
    exact ⟨m, Fx_le_Fx_of_subset (Set.subset_insert t _) (mul_mem (inv_mem q.2) hs)⟩
  ext x
  simp only [hq, ValuationSubring.mem_comap, smul_smul]
  rw [← apply_mem_smul_valuationSubring_iff (s := q.1⁻¹ * s) (V := W)]
  exact (mem_Fx_iff_forall_apply_eq.1 n x x.2).symm ▸ Iff.rfl
theorem places_compl_inter_nonempty (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) {t u : X.Ω} (ht : Transcendental (Qb p) t) (hu : Transcendental (Qb p) u) {B C : Set (Qb p)} (hB : B.Finite) (hC : C.Finite) :
    (X.PP t Bᶜ ∩ X.PP u Cᶜ).Nonempty := by
  obtain ⟨-, a, b⟩ := (ev p X hp).2 t ht
  have := (eventually_all_finite (hC.insert 0)).2 fun c _ => b (u - X.c c) fun e => hu (isAlgebraic_Qb_iff_mem_Cs.2 ⟨c, (sub_eq_zero.1 e).symm⟩)
  obtain ⟨z, n, k⟩ := (hB.eventually_cofinite_notMem.and this).exists
  obtain ⟨V, v⟩ := (a z).1
  have m : u ∈ V := ((valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (by simpa using k 0 (.inl rfl) V v)).1
  exact ⟨V, PP_mono (by simpa using n) v, v.1, m, fun c => (valuation_sub_placeValue_lt_one v.1 m).ne (k _ (.inr c) V v)⟩
variable {F : Type} [Field F] [Algebra ℚ_[p] F] [Algebra F X.Ω] [IsScalarTower ℚ_[p] F X.Ω] [Algebra.IsAlgebraic F X.Ω]
omit [Algebra ℚ_[p] F] [IsScalarTower ℚ_[p] F X.Ω] in
theorem exists_algebraMap_not_mem_of_ne_top {V : X.ValuationRings} (v : V ≠ ⊤) : ∃ f : F, algebraMap F X.Ω f ∉ V := by
  by_contra! h
  refine v (eq_top_iff.2 fun x _ => ?_)
  obtain ⟨q, m, e⟩ : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := V) (x := x) ⟨q.map ((algebraMap F X.Ω).codRestrict V h), m.map _, by rw [eval₂_map]; exact e⟩
  exact y.2
theorem transcendental_inv_of_not_mem {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {f : X.Ω} (h : f ∉ V) : Transcendental (Qb p) f⁻¹ := fun a => h ((Pl_Qb_iff_Pl_padic.2 v).2 f (IsAlgebraic.inv_iff.1 a))
theorem exists_transcendental_unramified_outside_finite (ev : PlaceValuesAndConjugacy) (pt : UnramifiedCoordinateExists) (hp : p ≠ 2) {S : Set X.Ω} (hS : isFiniteGeneratingSet X F S) {D : Set (ValuationSubring F)} (hD : D.Finite) {d : ℕ} (ρ : (X.Ω ≃ₐ[F] X.Ω) →* GL (Fin d) ℤ_[p])
    (ur : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → V.comap (algebraMap F X.Ω) ∉ D → ∀ s : X.Ω ≃ₐ[F] X.Ω, (∀ y ∈ V, V.valuation (s y - y) < 1) → ρ s = 1)
    {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (n : V.comap (algebraMap F X.Ω) ∉ D) :
    ∃ (t : X.Ω) (B : Set (Qb p)), Transcendental (Qb p) t ∧ B.Finite ∧ V ∈ X.PP t Bᶜ ∧ X.IsUnramifiedAtPlaces S (repExtendByOne ρ) t (X.PP t Bᶜ) := by
  have fl : ∀ f, algebraMap F X.Ω f ∈ adjoin (Qb p) S := fun f => (mem_adjoin_Qb_iff_mem_adjoin_union_Cs S _).2 (adjoin.mono _ _ _ Set.subset_union_left ((hS.2 _).2 ⟨f, rfl⟩))
  refine (pt p X hp (adjoin (Qb p) S) (⋃ e ∈ D, (fun W : X.ValuationRings => W.comap (algebraMap _ X.Ω)) '' {W | IsPlaceTrivialOnConstants ℚ_[p] W ∧ W.comap (algebraMap F X.Ω) = e}) V
    (fg_adjoin_of_finite hS.1) ?_ (hD.biUnion fun e _ => ?_) v ?_).elim fun t ⟨_, B, ht, hB, m, k⟩ => ?_
  rotate_right
  · refine ⟨t, B, ht, hB, m, fun W w s hs e => ?_⟩
    have a : s ∈ X.PointwiseFixingSubgroup S := Fx_le_Fx_of_subset (subset_adjoin _ _) ((k W w).2 s hs e)
    refine ⟨a, ?_⟩
    obtain ⟨g, rfl⟩ := (mem_fixing_iff_exists_restrictScalars_eq hS).1 a
    rw [repExtendByOne_eq, ur W w.1 (fun h => (k W w).1 (Set.mem_biUnion h ⟨W, ⟨w.1, rfl⟩, rfl⟩)) g fun y hy => ?_, Units.val_one]
    have b := ev_smul_apply_of_fixes_c w.1 (mem_Fx_insert_Cs_iff.1 hs).2 hy
    have c := (smul_valuationSubring_eq_iff₂.1 e y).2 hy
    rw [e] at b
    exact (ev_eq_zero_iff_valuation_lt_one w.1 (sub_mem c hy)).1 (by rw [place_ev_sub w.1 c hy, b, sub_self])
  · intro e
    obtain ⟨f, h⟩ := exists_algebraMap_not_mem_of_ne_top (F := F) v.1
    obtain ⟨a, k⟩ := mem_bot.1 (e ▸ fl f)
    exact h (k ▸ c_mem_valuationSubring v a)
  · rcases Set.eq_empty_or_nonempty {W : X.ValuationRings | IsPlaceTrivialOnConstants ℚ_[p] W ∧ W.comap (algebraMap F X.Ω) = e} with h | ⟨U, u, rfl⟩
    · simp [h]
    obtain ⟨f, h⟩ := exists_algebraMap_not_mem_of_ne_top (F := F) u.1
    refine (finite_comap_image_places_over_point ev hp hS.1 (transcendental_inv_of_not_mem u h) 0).subset (Set.image_mono fun W w => ⟨w.1, inv_mem_and_ev_inv_eq_zero_of_notMem w.1 fun a => h ?_⟩)
    exact ValuationSubring.mem_comap.1 (w.2 ▸ ValuationSubring.mem_comap.2 a)
  · intro h
    obtain ⟨e, he, W, ⟨-, rfl⟩, k⟩ := Set.mem_iUnion₂.1 h
    refine n (cast (congrArg (· ∈ D) (ValuationSubring.ext _ _ fun f => ?_)) he)
    exact SetLike.ext_iff.1 k ⟨_, fl f⟩
theorem charpoly_invariants_and_weights_transfer (ev : PlaceValuesAndConjugacy) (pt : UnramifiedCoordinateExists) (wi : ShiftInvarianceOverLine) : AWs fun p _ _ _ _ _ _ _ _ ρ O => ∀ V ∈ O, (∃! Θ, Sen p ρ V Θ) ∧ ∀ W ∈ O, (∀ Θ Ξ, Sen p ρ V Θ → Sen p ρ W Ξ → Θ.charpoly = Ξ.charpoly ∧
    ∀ 𝒞 Φ, (∀ C ∈ 𝒞, ∀ s, Commute C ((ρ s).1.map (↑))) → IsShiftInvariant 𝒞 Θ.charpoly Φ → Φ.eval (fun i => Θ i.1 i.2) = Φ.eval fun i => Ξ i.1 i.2) ∧ ∀ w, IsHodgeTateWithWeights p ρ V w → IsHodgeTateWithWeights p ρ W w := by
  intro p _ F Ω _ _ _ _ _ _ _ _ _ D d ρ hp fg dm hD c ur V v
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have hd := trdeg_eq_one_of_isAlgebraic₂ p F Ω dm
  obtain ⟨S, hS⟩ := exists_isFiniteGeneratingSet_of_fg (X := frameOfTrdegOne p Ω hd) fg
  have rp := Rp_repExtendByOne_of_continuous (X := frameOfTrdegOne p Ω hd) ρ hS c
  simp only [sen_iff_sen_repExtendByOne (X := frameOfTrdegOne p Ω hd) ρ fg, Hot_iff_Ht_repExtendByOne (X := frameOfTrdegOne p Ω hd) ρ fg]
  obtain ⟨t, B, ht, hB, m, u⟩ := exists_transcendental_unramified_outside_finite ev pt hp hS hD ρ ur v.1 v.2
  have a := wi p _ hp d S _ t B rp ht hB u
  refine ⟨(a V m).1, fun W w => ?_⟩
  obtain ⟨t', B', ht', hB', m', u'⟩ := exists_transcendental_unramified_outside_finite ev pt hp hS hD ρ ur w.1 w.2
  obtain ⟨U, n, n'⟩ := places_compl_inter_nonempty ev hp ht ht' hB hB'
  obtain ⟨Λ, l, -⟩ := (a U n).1
  have a1 := (a V m).2 U n
  have a2 := (wi p _ hp d S _ t' B' rp ht' hB' u' U n').2 W m'
  refine ⟨fun Θ Ξ h k => ?_, fun w h => a2.2 w (a1.2 w h)⟩
  obtain ⟨e1, f1⟩ := a1.1 Θ Λ h l
  obtain ⟨e2, f2⟩ := a2.1 Λ Ξ l k
  refine ⟨e1.trans e2, fun 𝒞 Φ r i => ?_⟩
  have r' : ∀ C ∈ 𝒞, ∀ s ∈ (frameOfTrdegOne p Ω hd).PointwiseFixingSubgroup S, Commute C ((repExtendByOne (X := frameOfTrdegOne p Ω hd) ρ s).map (↑)) := fun C hC s hs => by
    obtain ⟨g, rfl⟩ := (mem_fixing_iff_exists_restrictScalars_eq hS).1 hs
    rw [repExtendByOne_eq]; exact r C hC g
  exact (f1 𝒞 Φ r' i).trans (f2 𝒞 Φ r' (e1 ▸ i))
theorem ws_and_wr_of_ev_pt_wi : PlaceValuesAndConjugacy → UnramifiedCoordinateExists → ShiftInvarianceOverLine → SenPolynomialConstant ∧ ShiftInvariantConstant := fun ev pt wi => by
  constructor <;> intro p _ F Ω _ _ _ _ _ _ _ _ _ D d ρ hp fg dm hD c ur V v <;> have a := charpoly_invariants_and_weights_transfer ev pt wi p F Ω D d ρ hp fg dm hD c ur V v
  · exact ⟨a.1, fun W w => ⟨fun Θ Ξ h k => ((a.2 W w).1 Θ Ξ h k).1, (a.2 W w).2⟩⟩
  · exact fun W w Θ Ξ 𝒞 Φ h k => ((a.2 W w).1 Θ Ξ h k).2 𝒞 Φ
end ProPGrothendieck.SenTheoryCharts
