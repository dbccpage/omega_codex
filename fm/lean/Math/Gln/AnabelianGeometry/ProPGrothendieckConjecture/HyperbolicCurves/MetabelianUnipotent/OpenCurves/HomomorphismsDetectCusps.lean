import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.FormsWithCusps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.SurfaceGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodMaps.KummerRigidity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.LevelDegreeDividesIndex

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
theorem additive_eq_zero_of_generators_and_cusps [CompactSpace Q] {g n : ℕ} {a b : Fin g → Q} {x : Fin n → Q} (hP : ProP p Q) (h : CurveSurfaceGroup.Pre p a b x) {m : Q → Qb p} (c : Continuous m)
    (d : ∀ x y, m (x * y) = m x + m y) (z : m ∘ Sum.elim a b = 0) (z' : ∀ i, m (x i) = 0) : m = 0 := funext fun u => by_contra fun n => by
  let μ : Q →* Multiplicative (Qb p) := .mk' (fun x => Multiplicative.ofAdd (m x)) d
  let B := IsUltrametricDist.ball_openAddSubgroup (Qb p) (norm_pos_iff.2 n)
  let N := (AddSubgroup.toSubgroup B.toAddSubgroup).comap μ
  have hN : ∀ y, y ∈ N ↔ ‖m y‖ < ‖m u‖ := fun y => mem_ball_zero_iff
  have o : IsOpen (N : Set Q) := B.isOpen.preimage c
  have : Finite (Q ⧸ N) := Subgroup.quotient_finite_of_isOpen _ o
  obtain ⟨e, he⟩ := hP N o inferInstance
  have : DiscreteTopology (Q ⧸ N) := QuotientGroup.discreteTopology o
  have k : ∀ y, m y = 0 → QuotientGroup.mk' N y = 1 := fun y e => (QuotientGroup.eq_one_iff _).2 ((hN _).2 (by rw [e, norm_zero]; exact norm_pos_iff.2 n))
  have := ClosedSurfaceTowers.Cv.locallyConstant_hom_ext_of_generators h (IsPGroup.of_card he) (QuotientGroup.mk' N) 1 ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk) (IsLocallyConstant.const _)
    (fun i => k _ (congrFun z (.inl i))) (fun i => k _ (congrFun z (.inr i))) fun i => k _ (z' i)
  exact lt_irrefl _ ((hN u).1 ((QuotientGroup.eq_one_iff _).1 (DFunLike.congr_fun this u)))
variable {X : ClosedCurveField p} {M : IntermediateField (Qb p) X.Ω} {C : Set (ValuationSubring M)} {A : Cu X Q} {k : ProPGrothendieck.Ge M →* Q} (hp : p ≠ 2) {g : ℕ} {l : Fin (2 * g) → MetabelianPolynomialFunctions (Qb p) Q}
  (li : LinearIndependent (Qb p) l) (hl : ∀ i, Ad' (l i) ∧ ∀ u ∈ MaxProPUnramifiedKernel M ∅ p, (l i).1 (k u) = 0) (G : IsProPCurveGroup p C k) (hJ : A.J = X.PointwiseFixingSubgroup M) (hI : InducesGroupMap A.J A.π .refl k)
omit [IsTopologicalGroup Q] in
include G hJ in
theorem coe_field_eq_fibreSums_top : (M : Set X.Ω) = A.LayerFunctionSet ⊤ := by
  have := G.1.2.2.2.1
  exact Set.ext fun z => ⟨fun m s o => mem_Fx_iff_forall_apply_eq.1 (hJ ▸ o.1) z m, fun m => th_fix fun u => m (restrictScalarsAut₂ u) ⟨hJ ▸ mem_Fx_iff_forall_apply_eq.2 fun x o => u.1.commutes ⟨x, o⟩, trivial⟩⟩
include hp li hl G in
theorem exists_isProPSurfaceGroup_complete_curve {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] {k₀ : ProPGrothendieck.Ge M →* P} (G₀ : IsProPCurveGroup p ∅ k₀) (g6 : 6 ≤ g) :
    ∃ (_ : CompactSpace P) (_ : TotallyDisconnectedSpace P) (g : ℕ) (a b : Fin g → P), (∀ U : OpenSubgroup P, ∃ e, U.toSubgroup.index = p ^ e) ∧ IsProPSurfaceGroup p a b ∧ Nonempty (NodalCurveWithGroup p P g) ∧ 6 ≤ g := by
  choose m c e using fun i => exists_lift_of_maxProPUnramifiedKernel_le_ker G₀ ((MonoidHom.mk' (fun x => Multiplicative.ofAdd ((l i).1 x)) (hl i).1).comp k) ((Po_continuous (l i)).comp G.2.1) (hl i).2
  replace e : ∀ i u, (m i (k₀ u)).toAdd = (l i).1 (k u) := fun i u => congrArg Multiplicative.toAdd (e i u)
  let j : Fin 12 → Fin (2 * g) := Fin.castLE (by omega)
  refine exists_surface_group_six_le_genus hp G₀ (fun i x => (m (j i) x).toAdd) (Fintype.linearIndependent_iff.2 fun t o => Fintype.linearIndependent_iff.1 (li.comp j (Fin.castLE_injective _)) t
    (Subtype.ext (funext (G.2.2.1.forall.2 fun u => ?_)))) (fun i => c _) fun i x y => congrArg Multiplicative.toAdd (map_mul (m (j i)) x y)
  simpa [e] using congrFun o (k₀ u)
variable [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
include hp li hl G hJ hI in
theorem exists_cusps_of_two_missing_points {n : ℕ} {V : Fin n → X.ValuationRings} (hV : ∀ i, IsPlaceTrivialOnConstants (Qb p) (V i) ∧ (V i).comap (algebraMap M X.Ω) ∈ C ∧ ∀ j, ∀ u ∈ ProPGrothendieck.Ge M, (V i).comap (u : X.Ω →+* X.Ω) = V j → i = j) (n2 : 2 ≤ n) :
    ∃ (g' n' : ℕ) (a b : Fin g' → Q) (y : Fin (n' + 1 + 1) → Q), A.IsCuspMarking ⊤ a b y ∧ g ≤ g' ∧ n ≤ n' + 2 := by
  classical
  have := G.1.2.2.2.1
  obtain ⟨-, -, hP⟩ := compact_totallyDisconnected_proP_of_qt M (qt_of_gh G)
  have : IsAlgClosure M X.Ω := ⟨inferInstance, inferInstance⟩
  have : CompactSpace (⊤ : Subgroup Q) := isCompact_iff_compactSpace.1 isCompact_univ
  obtain ⟨g', gn⟩ := exists_genus_of_curve G.1
  obtain ⟨r, re⟩ : ∃ r : (X.Ω ≃ₐ[M] X.Ω) →* (⊤ : Subgroup Q), ∀ γ, (r γ).1 = k (geometricGroupEquiv₂ M γ) := ⟨(k.comp (geometricGroupEquiv₂ M).toMonoidHom).codRestrict ⊤ fun _ => trivial, fun _ => rfl⟩
  have rs : Function.Surjective r := fun v => (G.2.2.1 v.1).elim fun u e => ⟨u.1, Subtype.ext ((re _).trans e)⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset (Place (Qb p) M), ∀ b, b ∈ S ↔ b.1 ∈ C := ⟨(G.1.2.2.2.2.preimage Subtype.val_injective.injOn).toFinset, fun b => Set.Finite.mem_toFinset _⟩
  have gr : CurveSurfaceGroup.Grp p S r := by
    refine ⟨continuous_induced_rng.2 ((G.2.1.comp (continuous_geometricGroupEquiv M)).congr fun γ => (re γ).symm), rs, fun γ => ?_⟩
    rw [Subtype.ext_iff, re, OneMemClass.coe_one, ← MonoidHom.mem_ker, G.2.2.2]
    simp only [MaxProPUnramifiedKernel, Subgroup.mem_sInf, Set.mem_ofPred_eq, and_imp]
    refine (mem_inter_pIndex_normal_of_mulEquiv (geometricGroupEquiv₂ M) p (fun N => ⟨fun h => h.preimage continuous_subtype_val, fun h => h.preimage (continuous_geometricGroupEquiv M)⟩) (fun N => ⟨fun h V v n s k => ?_, fun h b V δ n k => ?_⟩) γ).symm
    · obtain ⟨b, hb⟩ := (pl_iff_exists_place_comap_eq₂ (L := M) V).1 (Pl_Qb_iff_Pl_padic.1 v)
      exact h b V s.1 (fun o => n (hb ▸ (hS b).1 o)) ⟨hb, (inertia_iff_decomposition (Pl_Qb_iff_Pl_padic.1 v) _).1 k⟩
    · have v := (pl_iff_exists_place_comap_eq₂ (L := M) V).2 ⟨b, k.1⟩
      exact h V (Pl_Qb_iff_Pl_padic.2 v) (fun o => n ((hS b).2 (k.1 ▸ o))) _ ((inertia_iff_decomposition v δ).2 k.2)
  choose c hc using fun i => (pl_iff_exists_place_comap_eq₂ (L := M) (V i)).1 (Pl_Qb_iff_Pl_padic.1 (hV i).1)
  have cn : n ≤ S.card := by
    simpa using Finset.card_le_card_of_injOn (s := Finset.univ) c (fun i _ => (hS _).2 (hc i ▸ (hV i).2.1)) fun i _ j _ e => by
      obtain ⟨s, m, o⟩ := (comap_eq_comap_iff_exists_smul_eq (L := M) (V j) (V i)).1 (by rw [hc, hc, e])
      exact (hV i).2.2 j _ (geometricGroupEquiv₂ M ((algEquivMulEquivFixing X M).symm ⟨s, m⟩)).2 (SetLike.ext fun x => smul_valuationSubring_eq_iff₂.1 o x)
  obtain ⟨n', hn⟩ : ∃ n', S.card = n' + 1 + 1 := ⟨S.card - 2, by omega⟩
  obtain ⟨b, bi, hb⟩ : ∃ b : Fin (n' + 1 + 1) → Place (Qb p) M, Function.Injective b ∧ ∀ V, V ∈ S ↔ ∃ c, b c = V :=
    ⟨fun c => (Finset.equivFinOfCardEq hn).symm c, Subtype.val_injective.comp (Equiv.injective _),
      fun W => ⟨fun m => ⟨Finset.equivFinOfCardEq hn ⟨W, m⟩, by simp⟩, by rintro ⟨c, rfl⟩; exact Subtype.prop _⟩⟩
  have gn' := gn
  obtain ⟨_, _, _, rfl⟩ := gn'
  choose U hU using fun c => (CurveSurfaceGroup.inertia_image_finite_pGroup_holds p (Qb p) M X.Ω X.ζ (b c) X.ep).1
  choose γ hγ using fun c => ((CurveSurfaceGroup.curveGroupExists_holds p (Qb p) M X.Ω S).2.2 _ r gr).2 X.ζ X.ep (b c) (U c) (hU c)
  obtain ⟨hT, α, β, y, cj, pre, -⟩ := CurveSurfaceGroup.curveGroupMarkedType_holds p hp M X.Ω _ r S X.ζ _ b (fun c => r (γ c)) gr X.ep ⟨bi, hb, fun c => ⟨_, ⟨_, hγ c⟩, IsConj.refl _⟩⟩
  have : ∀ c, ∃ (W : X.ValuationRings) (δ : _), CurveSurfaceGroup.NuO p X.ζ (b c) W δ ∧ r δ = y c := fun c => by
    obtain ⟨u, e⟩ := isConj_iff.1 (cj c)
    obtain ⟨η, rfl⟩ := rs u
    exact ⟨_, _, mk_nu (hγ c) η, by rw [map_mul, map_mul, map_inv, e]⟩
  choose W δ hδ e using this
  have v : ∀ c, IsPlaceTrivialOnConstants ℚ_[p] (W c) := fun c => (pl_iff_exists_place_comap_eq₂ _).2 ⟨_, (hδ c).1.1⟩
  have pi := fun c => mk_pi hJ hI (s := (algEquivMulEquivFixing X M (δ c)).1) (u := geometricGroupEquiv₂ M (δ c)) fun _ => rfl
  have py : ∀ c, A.π (algEquivMulEquivFixing X M (δ c)).1 = y c := fun c => by rw [(pi c).2, ← re, e]
  have y1 : ∀ c, (y c).1 ≠ 1 := fun c o => by
    obtain ⟨c', n⟩ := exists_ne c
    obtain ⟨t, ⟨-, -, -, h⟩, -⟩ := pre.2 _ CurveSurfaceGroup.as_zmodp 1 1 (Pi.mulSingle c (.ofAdd 1) / Pi.mulSingle c' (.ofAdd 1)) (by
      simp [CuspedSurfaceGroupWeights.rel, List.prod_ofFn, Finset.prod_div_distrib, -List.ofFn_succ])
    have := h c
    rw [show y c = 1 from Subtype.ext o, map_one, Pi.div_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne n.symm, div_one] at this
    exact zero_ne_one (α := ZMod p) this
  have eL := coe_field_eq_fibreSums_top G hJ
  refine ⟨_, n', _, _, _, ⟨mk_pre isOpen_univ (exists_index_openSubgroup_eq_pow_of_proP Fact.out hP) pre, ⟨M, eL, gn⟩, W, fun c => (algEquivMulEquivFixing X M (δ c)).1, fun c =>
    ⟨⟨v c, _, (pi c).1, smul_valuationSubring_eq_iff₂.2 fun z => ((hδ c).1.2 z).symm, py c ▸ y1 c⟩, eL ▸ (cg_iff_nuO gn (hδ c).1.1 _ _ fun _ => rfl).2 (hδ c), py c⟩, fun Z s => ?_⟩, ?_, by omega⟩
  · obtain ⟨d, hd⟩ := (pl_iff_exists_place_comap_eq₂ (L := M) Z).1 s.1
    obtain ⟨j, rfl⟩ := (hb d).1 ((hS d).2 (hd ▸ mk_inc hJ hI G s))
    have hO : ∀ s, s ∈ A.LayerAutomorphismSet ⊤ ↔ s ∈ X.PointwiseFixingSubgroup M := fun s => ⟨fun m => hJ ▸ m.1, fun m => ⟨hJ ▸ m, trivial⟩⟩
    simp only [hO, ← comap_eq_comap_iff_exists_smul_eq, hd, (hδ _).1.1]
    exact ⟨j, rfl, fun i h => bi (Subtype.ext h.symm)⟩
  have := (Fintype.linearIndependent_iff (v := fun i j => (l i).1 (Sum.elim α β j).1).2 fun t o => Fintype.linearIndependent_iff.1 li t (Subtype.ext (funext fun u =>
    congrFun (additive_eq_zero_of_generators_and_cusps hT pre (m := fun u => (∑ i, t i • l i).1 u.1) ((Po_continuous _).comp continuous_subtype_val) (fun x y => by simp [(hl _).1 x y, mul_add, Finset.sum_add_distrib])
      (funext fun j => by simpa using congrFun o j) fun c => by
        have : ∀ i, (l i).1 (y c).1 = 0 := fun i => by
          rw [← e, re]
          exact (hl i).2 _ (Subgroup.mem_sInf.2 fun N h => h.2.2.2 _ (Pl_Qb_iff_Pl_padic.2 (v c)) id _ ((inertia_iff_decomposition (v c) _).2 (hδ c).1.2))
        simp [this]) ⟨u, trivial⟩))).fintype_card_le_finrank
  simp at this
  omega
include hp G hJ hI in
theorem homomorphisms_detect_cusps {g n : ℕ} {α β : Fin g → Q} {y : Fin (n + 1 + 1) → Q} (mc : A.IsCuspMarking ⊤ α β y) (r1 : 1 ≤ g + g + n) (V : X.ValuationRings) (v : IsPlaceTrivialOnConstants ℚ_[p] V) (s : X.Au) (m : s ∈ A.J) (e : s • V = V)
    (h : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l → l (A.π s) = 0) : A.π s = 1 := by_contra fun n0 => by
  obtain ⟨⟨f, pr⟩, -, W, σ, hW, hu⟩ := mc
  obtain ⟨j, ⟨u, ⟨a, -⟩, rfl⟩, -⟩ := hu V ⟨v, s, m, e, n0⟩
  obtain ⟨w, hw⟩ := image_inertia_procyclic hp G v
  replace hw : ∀ s ∈ A.J, s • u • W j = u • W j → A.π s ∈ closure (Set.range fun n : ℕ => w ^ n) := fun s m e => by
    obtain ⟨u, h1, h2⟩ := hI _ m
    exact h2 ▸ hw u fun x => (smul_valuationSubring_eq_iff₂.1 e x).symm.trans (iff_of_eq (congrArg (· ∈ _) (h1 x)))
  obtain ⟨z, o, -⟩ := (exponentialLogarithm_ec_holds p Q ⊤ (g + g + n) _ hp r1 f).2.2.2.1 1 1 ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩
  generalize ec (p := p) (⊤ : Subgroup Q) _ _ _ = l at z o
  have b : σ j ∈ A.J := hJ ▸ coe_field_eq_fibreSums_top G hJ ▸ (hW j).2.1.1
  refine n0 (eq_one_of_hom_eq_zero_procyclic f.2.1 z (hw _ (mul_mem (mul_mem a b) (inv_mem a)) (by rw [mul_smul, inv_smul_smul, mul_smul, (hW j).2.1.2.1])) (hw s m e) ?_ (h l z))
  rw [A.mp.mul _ (mul_mem a b) _ (inv_mem a), A.mp.mul _ a _ b, co_inv A.mp a, (hW j).2.2, mv_add z trivial trivial, mv_add z trivial trivial, mv_neg z trivial, add_neg_cancel_comm]
  replace o : ∀ i : Fin (n + 1), l (y i.succ) = 1 := fun i => (congrArg l (Fin.append_right _ (y ∘ .succ) i)).symm.trans (congrFun o (Fin.natAdd (g + g) i))
  refine j.cases (fun q => ?_) fun i => (o i).trans_ne one_ne_zero
  obtain ⟨μ, hμ⟩ : ∃ μ : Q →* Multiplicative ℂ_[p], ∀ q, μ q = .ofAdd (l q) := ⟨.mk' (fun q => Multiplicative.ofAdd (l q)) fun _ _ => mv_add z trivial trivial, fun _ => rfl⟩
  have := congrArg μ pr
  rw [map_mul, show μ (ProPGrothendieck.rel α β) = 1 by rw [ProPGrothendieck.rel, map_list_prod, List.map_ofFn, List.prod_ofFn]; exact Finset.prod_eq_one fun i _ => by simp,
    one_mul, map_one, map_list_prod, List.map_ofFn, List.prod_ofFn, Fin.prod_univ_succ] at this
  simp only [Function.comp_apply, hμ, o, q] at this
  exact Nat.cast_add_one_ne_zero (R := ℂ_[p]) n (by simpa using congrArg Multiplicative.toAdd this)
omit [IsTopologicalGroup Q] [TotallyDisconnectedSpace Q] in
theorem exists_isTrivialOnHoms_of_mem_kernel {s} (m : s ∈ A.HomTrivialGaloisSubgroup) : ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ IsTrivialOnHoms p ⊤ κ := by
  induction m using Subgroup.closure_induction with
  | mem _ h => exact h
  | one => exact ⟨1, ⟨continuous_id, fun g m => by simpa using m⟩, continuous_id, fun _ _ _ _ => rfl⟩
  | mul _ _ _ _ a b =>
    obtain ⟨κ, a, c⟩ := a
    obtain ⟨κ', b, d⟩ := b
    exact ⟨_, galoisAction_mul a b, (galoisAction_mul a b).1, fun l z u _ => (c.2 l z _ trivial).trans (d.2 l z u trivial)⟩
  | inv _ _ a =>
    obtain ⟨κ, a, c⟩ := a
    exact ⟨_, galois_action_graph_inv a, (galois_action_graph_inv a).1, fun l z u _ => (c.2 l z _ trivial).symm.trans (congrArg l (MulAut.apply_inv_self _ κ u))⟩
omit [IsTopologicalGroup Q] [TotallyDisconnectedSpace Q] in
theorem mem_kernel_iff_conj_mem_kernel {s κ} (a : A.IsCompatibleAutomorphismPair s κ) (γ) : γ ∈ A.HomTrivialGaloisSubgroup ↔ s * γ * s⁻¹ ∈ A.HomTrivialGaloisSubgroup := by
  have : ∀ {s κ γ}, A.IsCompatibleAutomorphismPair s κ → γ ∈ A.HomTrivialGaloisSubgroup → s * γ * s⁻¹ ∈ A.HomTrivialGaloisSubgroup := fun {s κ γ} a m => by
    obtain ⟨μ, b, c⟩ := exists_isTrivialOnHoms_of_mem_kernel m
    have d := galoisAction_mul (galoisAction_mul a b) (galois_action_graph_inv a)
    exact Subgroup.subset_closure ⟨_, d, d.1, fun l z u _ => (c.2 _ (Zc_comp_continuous_mulHom κ a.1 z) _ trivial).trans (congrArg l (MulAut.apply_inv_self _ κ u))⟩
  exact ⟨this a, fun m => by simpa [mul_assoc] using this (galois_action_graph_inv a) m⟩
include hp in
theorem forAllCurveGroups_inf_kernel (tg : A.IsProPGroupOfCurve₂) : ForAllCurveGroups X fun _ _ _ A₀ => A.IsStableHomTrivialSubgroup (A₀.HomTrivialGaloisSubgroup ⊓ A.HomTrivialGaloisSubgroup) := fun _ _ _ _ _ _ _ _ t => nearOne_mono (nearOne_and (eventually_exists_galois_action hp t) (eventually_exists_galois_action hp tg)) fun s ⟨⟨_, a, _⟩, _, b, _⟩ =>
  ⟨fun m κ c => (exists_isTrivialOnHoms_of_mem_kernel m.2).elim fun μ d => (galoisActionAndLayers_holds p X hp _ A tg).2.1 s μ κ d.1 c ▸ d.2, fun γ => and_congr (mem_kernel_iff_conj_mem_kernel a γ) (mem_kernel_iff_conj_mem_kernel b γ)⟩
theorem curveTypeReduction_of_nonscalar (kt : AdmissibleCurveCondition) (aic : AIc) (aif : AIf) (nsc : NSc) (ns2 : NonscalarOfMapToCompleteCurve) (ns3 : NonscalarForPuncturedCurve) : CurveTypeReduction := by
  rintro p _ X hp Q _ _ _ _ _ _ A _ M C k G hJ hI ⟨g, n, l, V, li, hl, hV, H⟩
  have tg : A.IsProPGroupOfCurve₂ := ⟨M, C, k, G, hJ, hI⟩
  have ch : ∀ {R : Type} [Group R] [TopologicalSpace R], SubgroupLayerCondition (⊤ : Subgroup R) := fun _ _ _ => Iff.rfl
  have bt : algebraicClosure (Qb p) X.Ω = ⊥ := eq_bot_iff.2 fun x m => isAlgebraic_Qb_iff_mem_Cs.1 (mem_algebraicClosure_iff.1 m)
  replace H : 3 ≤ n ∧ 7 ≤ g + n ∨ 6 ≤ g ∧ (2 ≤ n ∨ k.ker = MaxProPUnramifiedKernel M ∅ p) ∧ ∀ t : M, Module.finrank (IntermediateField.adjoin (Qb p) {t}) M ≠ 2 :=
    H.imp_right fun o => ⟨o.1, o.2.1, fun t => by
      have := o.2.2 t
      rw [show algebraicClosure (PadicAlgCl p) X.Ω = ⊥ from bt, sup_bot_eq, sup_bot_eq, ProPGrothendieck.SurfaceActionLimitTower.C.relfinrank_adjoin_coe_eq_finrank] at this
      exact this t.2⟩
  have cv : Cv M ∅ := ⟨G.1.1, G.1.2.1, G.1.2.2.1, G.1.2.2.2.1, Set.finite_empty⟩
  by_cases n2 : 2 ≤ n
  swap
  · obtain ⟨g6, e, nh⟩ := H.resolve_left (by omega)
    have G' : IsProPCurveGroup p ∅ k := ⟨cv, G.2.1, G.2.2.1, e.resolve_left n2⟩
    obtain ⟨_, _, h, a, b, pr, sf, ⟨t⟩, h6⟩ := exists_isProPSurfaceGroup_complete_curve hp li hl G G' g6
    let Y : ClosedProPSurfaceGroup p := { Q := Q, g := h, a := a, b := b, odd := hp, pro := pr, sf := sf }
    obtain ⟨x, s⟩ := exists_Sy_top Y
    have nc := dualBasis_not_Cs (Y := Y) A G' hJ hI
    obtain ⟨r1, r2, r3, f, r4, r5⟩ := exists_six_independent_forms_with_cusps hp hJ (coe_field_eq_fibreSums_top G hJ) (gn_of_gq (Y := Y) G') (V := Fin.elim0) (·.elim0) (fun W c => (nc W c).elim) (.inr ⟨h6, zero_ne_one, nh⟩)
    obtain ⟨r6, r7⟩ := rank_six_and_three_le_card_zeros hp r4 r5 tg
    have ok : A.IsAdmissibleRankSixCurveGroup := ⟨tg, ⟨r1, r2, r3, r7, fun W v s m e _ => by_contra fun o => nc W ⟨v, s, m, e, o⟩⟩, r6⟩
    refine ⟨ok, fun P _ _ _ _ _ _ A₀ t₀ => aic p Y t ⊤ _ x s ch X A tg nc rfl ok _ (forAllCurveGroups_inf_kernel hp tg P A₀ t₀) ?_⟩
    have : ¬ A.SubgroupScalarNearOne (A₀.HomTrivialGaloisSubgroup ⊓ A.HomTrivialGaloisSubgroup ⊓ A.HomTrivialGaloisSubgroup) := nsc p Y t ⊤ _ x s ch X A tg nc rfl r3 h6 P A₀ t₀ Q A tg
    rwa [inf_assoc, inf_idem] at this
  obtain ⟨g', n', a, b, y, mc, g1, n1⟩ := exists_cusps_of_two_missing_points hp li hl G hJ hI hV n2
  have q : 1 ≤ g' + g' + n' := by omega
  obtain ⟨L, eL, gn⟩ := mc.2.1
  obtain rfl : L = M := SetLike.coe_injective (eL.trans (coe_field_eq_fibreSums_top G hJ).symm)
  obtain ⟨W, σ, hW, hu⟩ := mc.2.2
  obtain ⟨r1, r2, r3, f, r4, r5⟩ := exists_six_independent_forms_with_cusps hp hJ eL gn (fun i => (hW i).1) hu (H.imp (fun o => by omega) fun o => ⟨by omega, by omega, o.2.2⟩)
  obtain ⟨r6, r7⟩ := rank_six_and_three_le_card_zeros hp r4 r5 tg
  have ok : A.IsAdmissibleRankSixCurveGroup := ⟨tg, ⟨r1, r2, r3, r7, homomorphisms_detect_cusps hp G hJ hI mc q⟩, r6⟩
  refine ⟨ok, fun P _ _ _ _ _ _ A₀ t₀ => aif p X hp Q A ⊤ (g' + g' + n') _ q mc.1.1 rfl tg ok _ (forAllCurveGroups_inf_kernel hp tg P A₀ t₀) ?_⟩
  rcases H with H | ⟨g6, -, nh⟩
  · exact ns3 p X hp Q A ⊤ (g' + g' + n') _ q mc.1.1 rfl tg (kt p X hp Q A ok) g' (n' + 1) a b y mc (by omega) (by omega) P A₀ t₀
  obtain ⟨R, _, _, _, _, k₀, G₀⟩ := exists_isProPCurveGroup (p := p) cv
  obtain ⟨φ, cφ, hφ⟩ := exists_lift_of_maxProPUnramifiedKernel_le_ker G k₀ G₀.2.1 (G₀.2.2.2 ▸ sInf_le_sInf fun U a => ⟨a.1, a.2.1, a.2.2.1, fun V v _ => a.2.2.2 V v id⟩)
  obtain ⟨_, _, h, a', b', pr, sf, ⟨t⟩, h6⟩ := exists_isProPSurfaceGroup_complete_curve hp li hl G G₀ g6
  let Y : ClosedProPSurfaceGroup p := { Q := R, g := h, a := a', b := b', odd := hp, pro := pr, sf := sf }
  obtain ⟨x, s⟩ := exists_Sy_top Y
  let A' : Cu X R := ⟨_, _, _, φ ∘ A.π, A.mp.rc, A.mp.ft, A.mp.ne, fun s a s' b => by simp only [Function.comp, A.mp.mul s a s' b, map_mul], fun N => A.mp.con (N.comap φ cφ),
    fun V v s a b => by simp only [Function.comp, A.mp.ur V v s a b, map_one]⟩
  have I' : InducesGroupMap A'.J A'.π .refl k₀ := fun s m => (hI s m).imp fun a e => ⟨e.1, (hφ a).symm.trans (congrArg φ e.2)⟩
  exact ns2 p Y t ⊤ _ x s ch X A' ⟨L, ∅, k₀, G₀, hJ, I'⟩ (dualBasis_not_Cs (Y := Y) A' G₀ hJ I') rfl (Nh_of_finrank_ne_two (Y := Y) A' G₀ hJ I' nh) h6 P A₀ t₀ Q A tg φ ⟨rfl, rfl, rfl, rfl⟩
end ProPGrothendieck.HyperbolicCurves
