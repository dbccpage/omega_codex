import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.WeightOneClasses.MovingZeros

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Submodule
open scoped Pointwise Matrix
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] {A : Cu X Q} {n m : ℕ} {l : Fin n → Q → ℂ_[p]} {G : Fin n → X.Ω}
abbrev u5_c {B : Set (Qb p)} {π : X.Au → P} (mp : IsUnramifiedContinuousMap X A.t B A.J π) : Cu X P := ⟨A.t, B, A.J, π, mp⟩
open Classical in
variable (A l) in
def u5_k (W : X.ValuationRings) : X.Au → Fin n → ℂ_[p] := if h : W ∈ X.PP A.t A.Bᶜ then pointCocycleClass A l ⟨W, h⟩ else 0
theorem u5_k1 (W : A.P) : u5_k A l W = pointCocycleClass A l W := dif_pos W.2
def u5_S (B : Set (Qb p)) (Δ : Subgroup X.Au) (G : Fin n → X.Ω) (a : Fin n → Qb p) (V : Fin m → A.P) : Prop := isCurveZeroState Δ G a V ∧ ∀ k, X.ev (V k) A.t ∈ B → ∀ i, X.ev (V k) (G i) = 0
theorem u5_sq (V : A.P) : ∀ᶠ ρ in 𝓝 0, ∀ B b, IsSheetOverDisc X A.t B (A.LayerAutomorphismSet ⊤) V ρ b → A.LayerPlaceCondition ⊤ V ρ b := by
  obtain ⟨ε, e0, e⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (A.mp.rc.2.1.isClosed.isOpen_compl.mem_nhds V.2.2.2)
  exact eventually_nhds_zero_iff_norm_le.2 ⟨ε, e0, fun ρ r B b s => ⟨s.1, s.2.1, s.2.2.1, fun z o => ⟨e (Metric.closedBall_subset_closedBall r o), (s.2.2.2.1 z o).2⟩, s.2.2.2.2⟩⟩
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
theorem zeros_move_on_curve_with_more_marked_values (hp : p ≠ 2) {B : Set (Qb p)} {π : X.Au → P} (mp : IsUnramifiedContinuousMap X A.t B A.J π) (hB : B ⊆ A.B) (sp : ∀ f ∈ span (Qb p) (Set.range G), A.Lw ⊤ f) (sp₀ : ∀ f ∈ span (Qb p) (Set.range G), (u5_c mp).Lw ⊤ f)
    (t0 : (u5_c mp).IsProPGroupOfCurve₂) (tg : A.IsProPGroupOfCurve₂) (wv : ∀ i, A.HasWeight₂ ⊤ 1 (l i)) (m : ℕ) :
    ∃ D₀ : Set X.Ω, D₀.Finite ∧ ∀ D ⊇ D₀, D.Finite → ∀ T, (∀ q, (l · q) ∈ closedSpanAddSubgroup T) →
      statesAdmitSmallMoves (Cu.Kf (fixingSubgroupOverInertia D)) (nearCoboundaries (fixingSubgroupOverInertia D) T) (u5_S (A := u5_c mp) A.B (fixingSubgroupOverInertia D) G) (fun V (k : Fin m) j => X.ev (V k) (G j)) (fun V k => u5_k A l (V k)) {_k | ∃ i, A.bz 1 (l i) ≠ 0} ∧
      ∀ W W' : (u5_c mp).P, (u5_c mp).IsOrbitStablePlace ⊤ (fixingSubgroupOverInertia D) W → (u5_c mp).AreConjugatePlaces₂ ⊤ W W' → u5_k A l W' ∈ twistedCocycles (fixingSubgroupOverInertia D) T ∧ u5_k A l W - u5_k A l W' ∈ ⨅ r, nearCoboundaries (fixingSubgroupOverInertia D) T r := by
  have lg := fun i => sp₀ _ (subset_span ⟨i, rfl⟩)
  have ls := fun h => sp _ ((mem_span_range_iff_exists_fun (Qb p) (v := G)).2 ⟨h, rfl⟩)
  obtain ⟨D₀, f₀, h₀⟩ := exists_subgroup_liesOverRationalPointOutside hp tg (S := Set.range G) (by rintro _ ⟨i, rfl⟩; exact (sp _ (subset_span ⟨i, rfl⟩)).1) (Set.finite_range _) Fin.elim0
  obtain ⟨D₁, f₁, h₁⟩ := nearOne_forall fun i => (wv i).2
  obtain ⟨D₂, f₂, h₂⟩ := exists_subgroup_liesOverRationalPointOutside hp t0 (S := ∅) (Set.empty_subset _) Set.finite_empty Fin.elim0
  refine ⟨_, (f₀.union f₁).union f₂, fun D o fD T hT => ?_⟩
  obtain ⟨Γ', -, gs', -, le', dc'⟩ := h₂ D (fun _ h => o (.inr h)) fD
  replace o := Set.subset_union_left.trans o
  obtain ⟨Γ, g1, gs, -, le, dc⟩ := h₀ D (fun _ h => o (.inl h)) fD
  obtain rfl : Γ = Γ' := le_antisymm (fun s m => let ⟨_, a, b⟩ := dc s m; (Γ'.mul_mem_cancel_left (gs'.2.1.ge ⟨a, trivial⟩).1).1 (le' b))
    fun s m => let ⟨_, a, b⟩ := dc' s m; (Γ.mul_mem_cancel_left (gs.2.1.ge ⟨a, trivial⟩).1).1 (le b)
  have z := fun i => (wv i).1
  have eq := fun s m κ k i => hom_galois_cyclotomic_equivariant_extend dc (z i) (fun s m κ k q => by simpa using h₁ s (pointwiseFixer_antitone (fun _ h => o (.inr h)) m.1) i κ k q trivial) s m κ k
  have fG : ∀ a : Fin n → Qb p, (∀ i, a i ∈ Cu.Kf (fixingSubgroupOverInertia D)) → ∀ s ∈ Γ, s (∑ i, a i • G i) = ∑ i, a i • G i := fun a k s m => (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => by
    rw [Algebra.smul_def, ← c_eq_algebraMap₂, map_mul, ← c_res_eq_apply_c, res_apply_eq_of_mem_fixedField dc (k i) m, mem_Fx_iff_forall_apply_eq.1 (g1 m) _ ⟨i, rfl⟩])
  have ev : ∀ (W : (u5_c mp).P) h, X.ev W (∑ i, h i • G i) = h ⬝ᵥ fun j => X.ev W (G j) := fun W h => (sum_smul_mem_and_eval_sum W.2.1 h fun i => (lg i).2.1 W).2
  have cg : ∀ W W' : (u5_c mp).P, (u5_c mp).IsOrbitStablePlace ⊤ (fixingSubgroupOverInertia D) W → (u5_c mp).AreConjugatePlaces₂ ⊤ W W' → u5_k A l W' ∈ twistedCocycles (fixingSubgroupOverInertia D) T ∧ u5_k A l W - u5_k A l W' ∈ ⨅ r, nearCoboundaries (fixingSubgroupOverInertia D) T r := fun W W' r ⟨g, c, e⟩ => by
    by_cases y : W.1 ∈ X.PP A.t A.Bᶜ
    · have y' : W'.1 ∈ X.PP A.t A.Bᶜ := e ▸ smul_mem_PP_of_mem_Fx_insert_Cs (re_le A.mp.rc A.mp.ft c.1) y
      obtain ⟨a, b⟩ := pointCocycleClass_sub_mem_nearCoboundaries_of_conj (W := ⟨W.1, y⟩) gs le z eq hT r (W' := ⟨W'.1, y'⟩) ⟨g, c, e⟩
      rw [u5_k, u5_k, dif_pos y, dif_pos y']
      exact ⟨pointCocycleClass_mem_twistedCocycles gs le z eq hT a, b⟩
    · rw [u5_k, u5_k, dif_neg y, dif_neg fun y' => y (inv_smul_eq_iff.2 e.symm ▸ smul_mem_PP_of_mem_Fx_insert_Cs (re_le A.mp.rc A.mp.ft (inv_mem c.1)) y'), sub_self]
      exact ⟨zero_mem _, zero_mem _⟩
  refine ⟨fun a V ⟨st, bp⟩ => ?_, cg⟩
  have rt := fun i => liesOverRationalPointOutside_of_subgroup dc' (st.2.2 i)
  have gz : ∀ k, X.ev (V k) (∑ i, a i • G i) = 0 := fun k => (st.1.2.2 _).2 ⟨k, 1, ⟨one_mem _, trivial⟩, one_smul _ _⟩
  have of : ∀ k, (V k).1 ∉ X.PP A.t A.Bᶜ → (fun j => X.ev (V k) (G j)) = 0 := fun k y => funext (bp k (by_contra fun c => y ⟨(V k).2.1, (V k).2.2.1, c⟩))
  refine ⟨fun x j => (kf_mem _ _).2 fun s m => by rw [← mv_ev gs' (le m) (rt _) (lg j).1 ((lg j).2.1 _), mem_Fx_iff_forall_apply_eq.1 (g1 (le m)) _ ⟨j, rfl⟩], fun h hK r => ?_⟩
  obtain ⟨ε, e0, hε⟩ := eventually_nhds_zero_iff_norm_le.1 (eventually_all.2 fun k => eventually_all.2 fun y : (V k).1 ∈ X.PP A.t A.Bᶜ => (u5_sq ⟨_, y⟩).and (pointCocycleClass_sub_mem_nearCoboundaries_of_near (V := ⟨_, y⟩) gs le z eq hT hp tg (rt k) r))
  obtain ⟨ρ, b, r1, sh, E⟩ := exists_rational_near_zeros_of_moved_form hp sp₀ gs' fG st rt hK e0
  have sh' := fun k y => (hε ρ r1 k y).1 B _ (sh k)
  replace E := E.mono (q := fun t => t ∈ Cu.Kf (fixingSubgroupOverInertia D) → ∃ W, isSmallStateMove (nearCoboundaries (fixingSubgroupOverInertia D) T) (u5_S (A := u5_c mp) A.B (fixingSubgroupOverInertia D) G) (fun V (k : Fin m) j => X.ev (V k) (G j)) (fun V k => u5_k A l (V k)) a h V r t W ∧
      ∀ k Y, (u5_c mp).IsNearbyPlace (V k) ρ (b k) Y → X.ev Y (∑ i, a i • G i) + t * X.ev Y (∑ i, h i • G i) = 0 → u5_k A l (W k) - u5_k A l Y ∈ ⨅ r, nearCoboundaries (fixingSubgroupOverInertia D) T r) fun t u tK => by
    obtain ⟨W, zw, w⟩ := u tK
    have c := fun k Y y (e : X.ev Y.1 (∑ i, a i • G i) + t * X.ev Y.1 (∑ i, h i • G i) = 0) => (w k).2.2 Y y (by rwa [ev, add_dotProduct, smul_dotProduct, ← ev, ← ev])
    have q := fun k Y y e => (cg _ _ (fun s m => (w k).2.1 s (le m)) (c k Y y e)).2
    have e0 : ∀ k, (h ⬝ᵥ fun j => X.ev (V k) (G j)) = 0 → X.ev (V k) (∑ i, a i • G i) + t * X.ev (V k) (∑ i, h i • G i) = 0 := fun k e => by rw [gz, ev, e, mul_zero, add_zero]
    have nb := fun k y => ((sh' k y).2.2.2.1 _ (w k).1.1.2.2).1
    refine ⟨W, ⟨⟨⟨zw, fun i => add_mem (st.2.1 i) (mul_mem tK (hK i)), fun k s m => (w k).2.1 s (le m)⟩, fun k y i => ?_⟩, fun k => ⟨?_, fun e => q _ _ (sh _).2.1 (e0 k e)⟩⟩, q⟩
    · have y' := of k fun o => nb k o y
      obtain ⟨g, d, e⟩ := c k _ (sh k).2.1 (e0 k (by rw [y', dotProduct_zero]))
      exact (eval_smul_eq_of_mem_fibreSums d (lg i).1 _).symm.trans (e ▸ congrFun y' i)
    by_cases y : (V k).1 ∈ X.PP A.t A.Bᶜ
    · have := (hε ρ r1 k y).2 _ ⟨W k, (W k).2.1, (W k).2.2.1, nb k y⟩ (sh' k y) (w k).1 (w k).2.1
      rwa [← u5_k1, ← u5_k1] at this
    · exact AddSubgroup.mem_iInf.1 (q _ _ (sh _).2.1 (e0 k (by rw [of k y, dotProduct_zero]))) r
  refine ⟨E.mono fun t u tK => (u tK).imp fun _ => And.left, fun k nz e e1 nH => ?_⟩
  have y : (V k).1 ∈ X.PP A.t A.Bᶜ := by_contra fun y => nH (by beta_reduce; rw [of k y, dotProduct_zero])
  refine ((exists_moved_zero_class_notMem_nearCoboundaries (T := T) (V := ⟨_, y⟩) gs z eq hp tg primitivesFromValuesAndPairing_holds dc (rt k) (sh' k y) (ls a) (ls h) (fG a st.2.1) (fG h hK) (gz _) (ev _ h ▸ nH) nz e1).and_eventually E).mono fun t ⟨⟨t1, U, u1, u2, u3⟩, u⟩ => ?_
  have tK := (kf_mem _ _).2 fun s m => t1 s (le m)
  obtain ⟨W, w1, w2⟩ := u tK
  rw [← u5_k1, ← u5_k1] at u3
  exact ⟨tK, W, w1, fun o => u3 (by simpa [smul_sub] using sub_mem o (zsmul_mem (w2 k ⟨U, PP_mono (Set.compl_subset_compl.2 hB) U.2⟩ u1 u2) e))⟩
end ProPGrothendieck.HyperbolicCurves
