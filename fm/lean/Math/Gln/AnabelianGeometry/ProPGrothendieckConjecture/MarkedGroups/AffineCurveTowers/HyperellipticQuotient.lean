import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.AffineCurveTowers.HyperellipticCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.AffineCurveTowers.ComparisonOfLifts
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleEquations.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LineFamily.SmallDisplacement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LineFamily.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.OpenImageExample
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.PlacesBaseChange

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open scoped Pointwise Classical
theorem fn_K {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) (S : Finset X.Ω) : ∃ (K : Type) (_ : NormedField K) (_ : NormedAlgebra ℚ_[p] K) (_ : FiniteDimensional ℚ_[p] K) (_ : Algebra K X.Ω)
    (_ : IsScalarTower ℚ_[p] K X.Ω), Algebra.trdeg K X.Ω = 1 ∧ algebraicClosure K (adjoin K (S : Set X.Ω)) = ⊥ := by
  have h1 : Algebra.trdeg ℚ_[p] X.Ω = 1 := by rw [← trdeg_add_eq ℚ_[p] (Qb p) (A := X.Ω), trdeg_eq_zero, zero_add, X.dim]
  obtain ⟨K, f, h⟩ := exists_finiteDimensional_algebraicClosure_adjoin_eq_bot h1 S
  rw [← trdeg_add_eq ℚ_[p] K (A := X.Ω), trdeg_eq_zero, zero_add] at h1
  exact ⟨K, spectralNorm.normedField ℚ_[p] K, spectralNorm.normedAlgebra ℚ_[p] K, f, K.toAlgebra, K.isScalarTower_mid, h1, h⟩
theorem procyclic_le_ker_of_map_eq_one {Q G : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group G] [TopologicalSpace G] [T1Space G] {f : Q →* G} (c : Continuous f) {x : Q} (h : f x = 1) : Cyc x ≤ f.ker :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 h) (isClosed_singleton.preimage c)
set_option maxHeartbeats 600000 in
theorem fn_of (qn : ProPGrothendieck.MarkedSurfaceGroups.MultiplyPuncturedCurveTower) (yn : ProPGrothendieck.MarkedSurfaceGroups.MarkRaisedToCyclotomicPower) (qh : ProPGrothendieck.MarkedSurfaceGroups.GoodReductionMoreBranchPoints) (ob : ProPGrothendieck.MarkedSurfaceGroups.OpenImageOnBaseCoverings) (dp : ProPGrothendieck.MarkedSurfaceGroups.PointPushAroundHandle) : ProPGrothendieck.MarkedSurfaceGroups.ExistsMemberOverCurve := by
  intro p g n hp p2 hg H
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨X, c, -⟩ := me_holds₃ p
  obtain ⟨t, ht⟩ : ∃ t : X.Ω, Transcendental (Qb p) t := ⟨_, c.tr⟩
  clear c
  obtain ⟨B, hB⟩ : ∃ B : Finset X.Ω, B = insert t (Finset.univ.image fun i : Fin (2 * g) => X.c ((i : ℕ) + 1)) := ⟨_, rfl⟩
  have tn : ∀ c, X.c c ≠ t := fun c h => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨c, h⟩)
  have nm : t ∉ Finset.univ.image fun i : Fin (2 * g) => X.c ((i : ℕ) + 1) := by simp [tn, -map_add]
  have cB : B.card = 2 * g + 1 := by rw [hB, Finset.card_insert_of_notMem nm, Finset.card_image_of_injective _ fun i j h => Fin.ext (by simpa using h)]; simp
  obtain ⟨L, _, _, x, y, hL⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra X.Ω L) (x y : L), isHyperellipticModel g B x y := openImage_hq_holds X.Ω g B cB (by simpa [hB, Nat.cast_add_one_ne_zero] using tn 0)
  have ⟨gn, _, ey0, tp, _, e1, _⟩ := hL
  have ey : y ^ 2 = aeval x (∏ b ∈ B, (Polynomial.X - C b)) := by simp [ey0]
  have od : Odd (∏ b ∈ B, (Polynomial.X - C b)).natDegree := by simp [natDegree_finsetProd_X_sub_C_eq_card, cB]
  obtain ⟨V, xV, -⟩ := exists_place_pole_stable ey od tp e1.1
  obtain ⟨R, _, _, _, _, _, _, T', μ, pR, kx', qn⟩ := qn p X.Ω L g V p2 (openImage_tx_holds p X).1 hg gn
  have at' : ∀ S, ForallAffineHyperellipticFamily S → ∀ (a b : Fin g → R) z P, MarkSys p a b ![z] → IsRamifiedOnlyAtMarks T' ![z] ![P] → (μ x).1 ∉ P.1 → S p X R T' g a b t B (μ x) (μ y) P := fun S h a b z P m pn o =>
    let ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := fn_tr μ hL
    h p X p2 R T' g a b z t B (μ x) (μ y) P ht hB pR m kx' pn h1 o h2 h3 h4 h5 h6 h7 h8
  have h0 : ∀ (n : ℕ) (W : Fin (n + 1) → _), W.Injective → W 0 = V → ∃ (a b : Fin g → R) (z : _) (P : _), MarkSys p a b ![z] ∧ IsRamifiedOnlyAtMarks T' ![z] ![P] ∧ (μ x).1 ∉ P.1 := fun n W a b => by
    obtain ⟨M, rfl, T, P, q, i, P', rfl, -, -, -, m, -, pn, -, -, -, o, o'⟩ := qn n W a b
    exact ⟨_, _, _, _, m, pn, fun h => xV (b ▸ (o' 0 x).1 ((o _).1 h))⟩
  obtain ⟨a0, b0, z0, P0, m0, pn0, o0⟩ := h0 0 (fun _ => V) (Function.injective_of_subsingleton (α := Fin 1) _) rfl
  obtain ⟨α, αi, αB, dp⟩ := at' _ dp a0 b0 z0 P0 m0 pn0 o0 n
  clear h0 m0 pn0 o0 a0 b0 z0 P0
  choose W r r0 W1 W2 using fun c => exists_place_over_point_of_eval_ne_zero ey e1.1 (a := algebraMap ℚ_[p] X.Ω (α c)) (by simpa [eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero] using αB c)
  obtain ⟨M, rfl, T, P, q, i, P', rfl, kx, pn, cq, ms, q1, pn', he, mp, hq, pP, pV⟩ := qn n (Fin.cons V W) (Fin.cons_injective_iff.2 ⟨fun ⟨c, e⟩ => xV (e ▸ fn_mem (W c).2.1 (W1 c)),
    fun c d e => αi ((algebraMap ℚ_[p] X.Ω).injective (fn_cst (W c).2.1 (W1 c) (e ▸ W1 d)))⟩) rfl
  clear qn
  obtain ⟨ν, hν⟩ : ∃ ν : L ≃ₐ[X.Ω] fx X.Ω T.af ⊤, ∀ z, (ν z).1 = i (μ z) := ⟨μ.trans ((equivMap _ i).trans (equivOfEq mp)), fun _ => rfl⟩
  obtain ⟨ι, hι, tι⟩ := exists_algHom_map_top_eq_fixedField T ν
  obtain ⟨ι', hι', tι'⟩ := exists_algHom_map_top_eq_fixedField T' μ
  have iι : ∀ z, i (μ z) = ι z := fun z => (hν z).symm.trans (hι z)
  have xy : X.Ω⟮ι x, ι y⟯ = fx X.Ω T.af ⊤ := by rw [← tι, ← tp, adjoin_map, Set.image_pair]
  have xy' : X.Ω⟮(μ x).1, (μ y).1⟯ = fx X.Ω T'.af ⊤ := by rw [hι', hι', ← tι', ← tp, adjoin_map, Set.image_pair]
  have fι : ∀ z d, T.af d (ι z) = ι z := fun z => (tower_mem_fixedField_top_iff T _).1 (tι.le ⟨z, trivial, rfl⟩)
  replace pV : ∀ c, (P c).1.comap (ι : L →+* T.KK) = (Fin.cons (α := fun _ => Place X.Ω L) V W c).1 := fun c => ValuationSubring.ext _ _ fun z => (iι z ▸ pV c z :)
  have x0 : ι x ∉ (P 0).1 := fun h => xV ((pV 0).le h)
  have vl : ∀ (c : Fin M.n) {z a}, (W c).1.valuation (z - algebraMap _ _ a) < 1 → (P c.succ).1.valuation (ι z - algebraMap X.Ω _ a) < 1 := fun c z a h => by
    have := (fn_val _ (ι : L →+* T.KK) _).1 ((pV c.succ).symm ▸ h :)
    rwa [map_sub, RingHom.coe_coe, ι.commutes] at this
  obtain ⟨K, _, _, _, _, _, d1, bot⟩ := fn_K X (insert t (Finset.univ.image r))
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have aK : ∀ z : X.Ω, IsAlgebraic K z ↔ z ∈ X.ConstantField₃ := fun z => Iff.trans ⟨(·.restrictScalars _), (·.tower_top K)⟩ isAlgebraic_padic_iff_mem_Cs
  generalize hF : adjoin K ((insert t (Finset.univ.image r) : Finset X.Ω) : Set X.Ω) = F at bot
  have tF : t ∈ F := hF ▸ subset_adjoin _ _ (by simp)
  have rF : ∀ c, r c ∈ F := fun c => hF ▸ subset_adjoin _ _ (by simp)
  have cF : ∀ a : ℚ_[p], algebraMap _ X.Ω a ∈ F := fun a => IsScalarTower.algebraMap_apply ℚ_[p] K X.Ω a ▸ F.algebraMap_mem _
  have tK : Transcendental K t := fun o => ht (isAlgebraic_Qb_iff_mem_Cs.2 ((aK t).1 o))
  obtain ⟨d2, alF⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d1 F tF tK
  have sF : ∀ s : X.Ω ≃ₐ[F] X.Ω, ∀ z ∈ F, s z = z := fun s z m => s.commutes ⟨z, m⟩
  have keep : ∀ (s : X.Ω ≃ₐ[F] X.Ω) (φ : L →+* T.KK), (∀ a, φ (algebraMap _ _ a) = algebraMap _ _ (s a)) → φ x = ι x → φ y = ι y → ∀ c z, φ z ∈ (P c).1 ↔ ι z ∈ (P c).1 := by
    suffices h : ∀ c z, ∃ S : Prop, ∀ (s : X.Ω ≃ₐ[F] X.Ω) (φ : L →+* T.KK), (∀ a, φ (algebraMap _ _ a) = algebraMap _ _ (s a)) → φ x = ι x → φ y = ι y → (φ z ∈ (P c).1 ↔ S) from
      fun s φ a b e c z => (h c z).elim fun S h => (h s φ a b e).trans (h 1 ι ι.commutes rfl rfl).symm
    intro c z
    induction c using Fin.cases with
    | zero => exact (unique_pole_of_odd_natDegree ey od tp z).imp fun S h s φ a b _ => h ((P 0).1.comap φ) (fun c => show φ _ ∈ _ from a c ▸ (P 0).2.1 _) (show φ x ∉ _ from b ▸ x0)
    | succ c =>
      refine (place_unique_over_unbranched_point ey tp (a := algebraMap ℚ_[p] X.Ω (α c)) (fun o => e1.1 (sub_eq_zero.1 o ▸ isAlgebraic_algebraMap _)) (r0 c) z).imp fun S h s φ a b e =>
        h ((P c.succ).1.comap φ) (fun c => show φ _ ∈ _ from a c ▸ (P _).2.1 _) ?_ ?_
      · rw [fn_val, map_sub, a, b, sF s _ (cF _)]; exact vl c (W1 c)
      · rw [fn_val, map_sub, a, e, sF s _ (rF _)]; exact vl c (W2 c)
  obtain ⟨E, _, _, _, _, _, j, κ, π, cj, ij, inn, cπ, ker, sπ, ov⟩ := exists_group_extension_of_model T F {ι x, ι y} (by simpa using xy) fun s => by
    obtain ⟨θ, t1, t2, t3⟩ := (fn_tr ν hL).2.2.2.2.2.2.2 s.toRingEquiv 1 (by simpa [hB] using sF s t tF)
    rw [Units.val_one, one_smul] at t3
    obtain ⟨τ, κ, o, h⟩ := kx _ θ t1 fun O d n m z => by
      obtain ⟨c, f, hf⟩ := pn.2 O d n m
      obtain ⟨z, rfl⟩ := ν.surjective z
      rw [← (tower_mem_fixedField_top_iff T _).1 (θ (ν z)).2 f, ← hf, hι, ← fι z f, ← hf]
      exact keep s ((algebraMap (fx X.Ω T.af ⊤) T.KK).comp (θ.toRingHom.comp ν.toRingEquiv.toRingHom)) (fun a => congrArg Subtype.val ((congrArg θ (ν.commutes a)).trans (t1 a)))
        ((congrArg Subtype.val t2).trans (hι x)) ((congrArg Subtype.val t3).trans (hι y)) c z
    exact ⟨τ, κ, o.1, o.2.1, by simp [← hι, h, t2, t3]⟩
  choose Φ ov using ov
  have o0 : ∀ e, T.LiesOverWithActionFixing (π e) (Φ e) (κ e) ∅ := fun e => ⟨(ov e).1, (ov e).2.1, by simp⟩
  have ox : ∀ e, Φ e (ι x) = ι x := fun e => (ov e).2.2 _ (by simp)
  have oy : ∀ e, Φ e (ι y) = ι y := fun e => (ov e).2.2 _ (by simp)
  have as : ∀ e c, ∃ w, MovesPlaceAs T (Φ e) w (P c) := fun e c => by
    obtain ⟨f, hf⟩ := ((ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits X.Ω _ _ _ _ ι T.lin fun z => ⟨fun h => (tι.ge ((tower_mem_fixedField_top_iff T z).2 h)).imp fun _ => And.right, fun ⟨m, h⟩ => h ▸ fι m⟩).2.2 (P c)
      ⟨(P c).1.comap (Φ e : T.KK →+* T.KK), fun a => show Φ e _ ∈ _ from (ov e).1 a ▸ (P c).2.1 _, fun h => (P c).2.2 (eq_top_iff.2 fun z _ => by
        obtain ⟨z, rfl⟩ := (Φ e).surjective z
        exact h.ge (ValuationSubring.mem_top z))⟩).1 (ValuationSubring.ext _ _ fun z => (keep (π e) ((Φ e : T.KK →+* T.KK).comp ι)
          (fun a => (congrArg (Φ e) (ι.commutes a)).trans ((ov e).1 a)) (ox e) (oy e) c z).symm)
    exact ⟨(κ e f)⁻¹, fun z => by rw [inv_inv, ← (ov e).2.1]; exact (hf z).symm⟩
  choose w as using as
  have mk : ∀ e c, κ e (M.x c) = w e c * M.u c (.ofAdd (cyclotomicCharacter X.Ω p (π e).toRingEquiv : ℤ_[p]ˣ)) * (w e c)⁻¹ := fun e c =>
    (M.lop c).2 ▸ yn _ M.Q T p (P c) (M.u c) (π e).toRingEquiv _ _ _ (M.lop c).1 ((M.lop c).2.symm ▸ pn.1 c) (o0 e) (as e c)
  have kk : ∀ e, ∀ v ∈ q.ker, κ e v ∈ q.ker := fun e => ker_le_ker_of_proP_of_marks_eq_one M.mk' ms cq q1 pR (f := q.comp (κ e : M.Q →* M.Q)) (cq.comp ((towerGaloisCorrespondence_holds _ M.Q T).2.2.1 _ _ _ _ (o0 e))) fun c n => by
    show q (κ e _) = 1
    rw [mk, map_mul, map_mul, procyclic_le_ker_of_map_eq_one cq (q1 c n) (loop_power_mem_cyclic c _), mul_one, ← map_mul, mul_inv_cancel, map_one]
  have cmp : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), (∀ c, s (r c) = r c) → ∀ τ' κ', T'.LiesOverWithActionFixing s τ' κ' {(μ x).1, (μ y).1} → ∃ e d, π e ∈ ProPGrothendieck.Ge F ∧ (∀ c, κ e (M.x c) = w e c * M.x c * (w e c)⁻¹) ∧
      (∀ z, Φ e (i z) = i (T'.af d (τ' z))) ∧ ∀ y, q (κ e y) = d * κ' (q y) * d⁻¹ := fun s hs sr τ' κ' o => by
    have s2 : ∀ z, IsAlgebraic K z → s z = z := fun z a => mem_Fx_iff_forall_apply_eq.1 hs z (.inr ((aK z).1 a))
    obtain ⟨e, h⟩ := sπ (.ofRingEquiv (f := s.toRingEquiv) fun z => ringEquiv_fixes_adjoin_of_fixes_generators (F := K) s.toRingEquiv _ (fun c => s2 _ (isAlgebraic_algebraMap c)) (by simpa [sr] using (mem_Fx_insert_Cs_iff.1 hs).1) z (hF.ge z.2))
    have h' : ∀ z, π e z = s z := fun z => h ▸ rfl
    obtain ⟨d, hd⟩ := fn_cmp he hq (ov e) o (fun v => ⟨fun a => by simpa using kk e⁻¹ _ a, kk e v⟩) fun z hz =>
      (show _ ≤ (((i : T'.KK →+* T.KK).comp (τ' : T'.KK →+* T'.KK)).eqLocusField ((Φ e : T.KK →+* T.KK).comp i)).toIntermediateField fun c => by simp [o.1, (ov e).1, h'] from
      adjoin_le_iff.2 (Set.pair_subset (show i (τ' _) = Φ e (i _) by rw [o.2.2 _ (by simp), iι, ox]) (show i (τ' _) = Φ e (i _) by rw [o.2.2 _ (by simp), iι, oy]))) (xy'.ge hz)
    refine ⟨e, d, (mem_Ge_iff_fixes_algebraic _ _).2 fun z a => (h' z).trans (s2 z a), fun c => ?_, hd⟩
    rw [mk, cyclotomicCharacter_eq_padicCyclotomicChar_res X s _ h', res_eq_one_iff_fixes_Cs.2 (Fx_le_Fx_of_subset (Set.subset_insert _ _) hs), map_one, Units.val_one, (M.lop c).2]
  have l0 : ∀ l : R →* Multiplicative ℤ_[p], l (q (M.x 0)) = 1 := fun l => by simpa [CuspedSurfaceGroupWeights.rel] using (CurveSurfaceGroup.as_rel_map l _ _ _).symm.trans (congrArg l ms.2.2.1)
  have hb : ∀ l : R →* Multiplicative ℤ_[p], Continuous l → l.comp q ∈ ClosedSurfaceCharacters p M.x := fun l c => ⟨c.comp cq, fun c => by
    obtain rfl | n := eq_or_ne c 0
    exacts [l0 l, by simp [q1 c n]]⟩
  have fac : ∀ l ∈ ClosedSurfaceCharacters p M.x, ∃ l' : R →* _, Continuous l' ∧ ∀ y, l' (q y) = l y := fun l h => CurveSurfaceGroup.as_lift q l cq (surjective_of_map_fixedField_eq he cq mp) h.1 (ker_le_ker_of_mem_closedSurfaceCharacters M.mk' ms cq q1 h)
  let N : Finset ℚ_[p] := (Finset.univ.image fun i : Fin (2 * M.g) => (i : ℕ) + 1) ∪ Finset.univ.image α
  let D : F → Set (ValuationSubring F) := fun z => {U | (∀ c, algebraMap K F c ∈ U) ∧ z ∉ U}
  have fg : F.FG := ⟨_, hF⟩
  have fD : (D ⟨t, tF⟩ ∪ ⋃ a ∈ (N : Set ℚ_[p]), D ⟨_, inv_mem (sub_mem tF (cF a))⟩).Finite := (NodalFibres.finite_poles_of_nonconstant d1 fg _ tK).union (N.finite_toSet.biUnion fun a _ =>
    NodalFibres.finite_poles_of_nonconstant d1 fg _ fun o => tK (by
      have := (IsAlgebraic.inv_iff.1 o).add ((isAlgebraic_algebraMap (A := X.Ω) a).tower_top K)
      rwa [sub_add_cancel] at this))
  refine H p K X.Ω M.Q E F _ M.g M.n M.a M.b M.x j π M.u p2 ⟨fg, d2, bot, alF, fD⟩ M.mk' (SurfaceGroupOuterActions.A.index_eq_prime_pow_of_proP M.pro) cj ij cπ sπ ker ?_
    (fun c => ⟨(M.lop c).1, (M.lop c).2, fun e => ⟨w e c, (inn e _).symm.trans (congrArg j (mk e c))⟩⟩) rfl rfl rfl (.inr ⟨hg, ?_, ?_⟩)
  · rintro U ⟨v, hD⟩ s hs
    obtain ⟨e, rfl⟩ := sπ s
    have kU : ∀ c, algebraMap K F c ∈ U.comap (algebraMap F X.Ω) := fun c => v.2 _ (isAlgebraic_algebraMap c)
    replace v : ProPGrothendieck.IsPlaceTrivialOnConstants ℚ_[p] U := ⟨v.1, fun z a => v.2 z (a.tower_top K)⟩
    have tU : t ∈ U := by_contra fun a => hD (.inl ⟨kU, a⟩)
    have cc : ∀ a : ℚ_[p], X.c (algebraMap _ _ a) = algebraMap _ _ a := fun a => (IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) X.Ω a).symm
    let s : X.Au := .ofRingEquiv (f := (π e).toRingEquiv) fun a => (π e).commutes ⟨_, cF a⟩
    let B' := insert t (N.image (algebraMap ℚ_[p] X.Ω))
    have bb : B ⊆ B' := hB ▸ Finset.insert_subset_insert _ (Finset.image_subset_iff.2 fun i _ => Finset.mem_image.2 ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), by simp⟩)
    have mB : ∀ b ∈ B', b ∈ U := by simp [B', tU, ← cc, c_mem_valuationSubring v]
    have eo := eo_map_algEquiv ν e1
    have eo' := (gaussPointInertiaCentralises_holds _ M.Q T (ν x)).1 B' ⟨eo.1, fun O a n => eo.2 O a (mt (bb ·) n)⟩ fun O d a n h m => by_contra fun o => by
      obtain ⟨c, f, hf⟩ := pn.2 O d o m
      replace h : (P c).1.valuation (ι x - algebraMap _ _ a) < 1 := by rwa [valuation_lt_one_iff_eq_zero_or_inv_notMem₂, hf, map_inv₀, map_sub, fι, T.lin.1, ← valuation_lt_one_iff_eq_zero_or_inv_notMem₂, ← hι]
      induction c using Fin.cases with
      | zero => exact x0 (fn_mem (P 0).2.1 h)
      | succ c => exact n (fn_cst (P _).2.1 h (vl c (W1 c)) ▸ by simp [B', N])
    obtain ⟨G, gs⟩ := ((gaussPointInertiaCentralises_holds _ M.Q T (ν x)).2 (Qb p) U _ (rs_ev_of_pl v)).1 eo'.1
    let f : U[X] := ∏ b ∈ B.attach, (Polynomial.X - C ⟨b, mB _ (bb b.2)⟩)
    obtain ⟨d, hd⟩ := exists_conj_eq_on_stabilizer_gauss_point gaussPointInertiaCentralises_holds ht T v f (by simpa [f, Polynomial.map_prod, ← B.prod_attach] using congrArg ι ey0) (by
      rintro ⟨h, hh⟩
      simp only [f, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C] at hh
      have := congrArg natDegree hh
      rw [← sq, natDegree_pow, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_attach] at this
      omega) xy (hι x ▸ gs) (s := s) (mem_Fx_insert_Cs_iff.2 ⟨(π e).commutes ⟨t, tF⟩, fun z => by
        have : U.valuation (s (X.c z) - X.c z) < 1 := hs _ (c_mem_valuationSubring v z)
        rwa [← c_res_eq_apply_c, ← map_sub, valuation_c_lt_one_iff v, sub_eq_zero, ← X.c.injective.eq_iff, c_res_eq_apply_c] at this⟩) (smul_valuationSubring_eq_iff₂.2 (map_mem_iff_of_valuation_sub_lt_one U _ hs)) (o0 e) (ox e) (oy e)
    replace hd := fun z => hd z (qh _ M.Q T (Qb p) U _ (ν x) B' (rs_ev_of_pl v) eo' mB (by
      rw [Finset.coe_insert, Set.injOn_insert (by simp [← cc, tn]), Finset.coe_image]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨b, -, rfl⟩ _ ⟨c, -, rfl⟩ h
        rw [← cc, ← cc, placeValue_const v, placeValue_const v] at h
        rw [← cc, h, cc]
      · rintro ⟨_, ⟨a, m, rfl⟩, h⟩
        rw [← cc, placeValue_const v] at h
        exact (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 ((mem_and_ev_eq_iff_valuation_sub_c_lt_one v).1 ⟨tU, h.symm⟩)).elim (fun o => tn _ (sub_eq_zero.1 o).symm) fun o => hD (.inr (Set.mem_biUnion m ⟨kU, by rwa [cc] at o⟩))) G z gs)
    exact ⟨j d⁻¹ * e, by rw [map_mul, ker.ge ⟨d⁻¹, rfl⟩, one_mul], fun z => by rw [mul_assoc, ← eq_mul_inv_iff_mul_eq.1 (inn e z), hd]; simp [mul_assoc]⟩
  · obtain ⟨m, hm⟩ := at' _ ob _ _ _ _ ms pn' (fun h => x0 (iι x ▸ (pP _).1 h)) (Finset.univ.image r)
    refine ⟨m, fun u v h1 h2 => ?_⟩
    obtain ⟨_, ⟨s, hs, τ', κ', o, rfl⟩, h⟩ := hm (q ∘ u) (q ∘ v) (fun l a m b => h1 _ (hb l a.1) _ (hb m b.1)) fun l a i => by simpa using h2 _ (hb l a.1) i
    obtain ⟨e, d, c1, -, -, c2⟩ := cmp s (Fx_le_Fx_of_subset Set.subset_union_left hs) (fun c => mem_Fx_iff_forall_apply_eq.1 hs _ (.inr (by simp))) τ' κ' o
    refine ⟨κ e, ⟨e, c1, inn e⟩, fun l a i => ?_⟩
    obtain ⟨l', b, k⟩ := fac l a
    simpa [← k, c2] using h l' ⟨b, by simp⟩ i
  let O : Fin (M.n + 1) → Place X.Ω T'.KK := fun c => ⟨(P c).1.comap (i : T'.KK →+* T.KK), fun a => show i _ ∈ _ from i.commutes a ▸ (P c).2.1 a, fun h => (Fin.cons (α := fun _ => Place X.Ω L) V W c).2.2
    (eq_top_iff.2 fun z _ => (pV c).le (show ι z ∈ (P c).1 by rw [← iι]; exact h.ge (ValuationSubring.mem_top (μ z).1)))⟩
  have vo : ∀ (c : Fin M.n) {z a}, (W c).1.valuation (z - algebraMap _ _ a) < 1 → (O c.succ).1.valuation ((μ z).1 - algebraMap X.Ω _ a) < 1 := fun c z a h => by
    rw [fn_val, map_sub, RingHom.coe_coe, iι, i.commutes]; exact vl c h
  have key : ∀ c ≠ 0, ∃ e, π e ∈ ProPGrothendieck.Ge F ∧ (∀ l ∈ ClosedSurfaceCharacters p M.x, ∀ y, l (κ e y) = l y) ∧ (∀ c, κ e (M.x c) = w e c * M.x c * (w e c)⁻¹) ∧ ∃ l ∈ ClosedSurfaceCharacters p M.x, ∀ c' ≠ c, l (w e c) ≠ l (w e c') := fun c n => by
    obtain ⟨s, hs, τ', κ', v, o, k1, k2, l, k3⟩ := dp O (fun h => x0 (by rw [← iι]; exact h)) (fun c => vo c (W1 c)) c n
    obtain ⟨e, d, c1, c0, c3, c2⟩ := cmp s hs (fun c => fn_cst (O c.succ).2.1 (x := (μ y).1) (by
      have := vo c (W2 c)
      rwa [valuation_lt_one_iff_eq_zero_or_inv_notMem₂, ← k2, ← map_eq_zero τ', ← map_eq_zero (T'.af (v c.succ)⁻¹), map_inv₀, map_inv₀, ← valuation_lt_one_iff_eq_zero_or_inv_notMem₂, map_sub, map_sub, o.1, o.2.2 _ (by simp), T'.lin.1, (tower_mem_fixedField_top_iff T' _).1 (μ y).2] at this) (vo c (W2 c))) τ' κ' o
    have k4 : ∀ c, l.1 (q (w e c)) = l.1 d * l.1 (v c) := fun c => by
      have m : ProfiniteSurfaceGroupLocal.MapsPlaceTo T'.af ((q (w e c))⁻¹ * d * v c) (O c) (O c) := fun z => by
        obtain ⟨z, rfl⟩ := (T'.af (v c)⁻¹ * τ').surjective z
        rw [RingAut.mul_apply, k2, ← branchedGaloisCover_action_mul, mul_inv_cancel_right, branchedGaloisCover_action_mul, ← map_inv]
        exact ((iff_of_eq (congrArg (· ∈ (P c).1) ((he _ _).trans (congrArg _ (c3 z).symm)))).trans (as e c _)).symm
      have : l.1 ((q (w e c))⁻¹ * d * v c) = 1 := by_contra fun a => by
        generalize (q (w e c))⁻¹ * d * v c = u at m a
        obtain ⟨b, f, hf⟩ := pn'.2 _ u (fun h => a (by rw [h, map_one])) m
        obtain rfl := Subsingleton.elim b 0
        have : l.1 (f⁻¹ * u * f) = 1 := procyclic_le_ker_of_map_eq_one l.2 (l0 l.1) ((pn'.1 0 _).1 (quo_mul hf (quo_mul m (quo_inv hf))))
        exact a (by rwa [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul] at this)
      rwa [mul_assoc, map_mul, map_inv, inv_mul_eq_one, map_mul] at this
    refine ⟨e, c1, fun l a y => ?_, c0, _, hb l.1 l.2, fun c' a b => (k3 c).1 ?_ rfl⟩
    · obtain ⟨l', b, k⟩ := fac l a
      simp [← k, c2, k1 ⟨l', b⟩]
    · simpa [k4, (k3 c').2 a] using b
  intro c c' n
  obtain rfl | o := eq_or_ne c 0
  · obtain ⟨e, a, b, d, l, f, h⟩ := key c' n.symm
    exact ⟨κ e, ⟨e, a, inn e⟩, _, _, b, d _, d _, l, f, (h _ n).symm⟩
  · obtain ⟨e, a, b, d, l, f, h⟩ := key c o
    exact ⟨κ e, ⟨e, a, inn e⟩, _, _, b, d _, d _, l, f, h _ n.symm⟩
end ProPGrothendieck.MarkedSurfaceGroups
