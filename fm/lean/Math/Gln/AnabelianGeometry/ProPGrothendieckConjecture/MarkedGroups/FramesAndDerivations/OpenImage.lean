import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.CappedGroupAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightsOverCurve.NoFiniteOrbit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.Assembly.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology
open ProPGrothendieck.MarkedSurfaceGroups (ClosedSurfaceCharacters HasOpenSymplecticImage₂ MarkedGroupWithDouble)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom isBasePointData)
open scoped Classical
theorem framesOpenImage_WG_holds : E.WeightsAtPoint :=
  have n1 := E.le_N1 E.leadingTermCalculus_holds (E.le_N0 E.leadingTermCalculus_holds E.le_LE E.power_series_divisibility_holds)
  have gm := E.twoMinorsCriterion_of_leadingTermCalculus E.leadingTermCalculus_holds
  have gd := E.movedGeneratorFamilyGood_of_identityPrinciple E.le_C4 (E.le_C5 E.leadingTermCalculus_holds E.symplecticMovesLeadingTerms_holds n1) (E.markedLeadingTerms_of_twoMinorsCriterion E.leadingTermCalculus_holds gm) (E.le_ID E.leadingTermCalculus_holds gm)
  E.weightsAtPoint_of_markedWeightsZeroOne E.cuspLoopProperties_holds (E.markedLargeOrbits_of_inducedFamilyExtraLine gd E.general_position_lifting_holds E.inducedFamilyExtraLine_holds) (E.markedWeightsZeroOne_of_markedIntegralWeights (E.onePunctureCommutingDerivation_of_good E.le_KF gd) (E.markedIntegralWeights_of_markedSubgroupExists (E.markedSubgroupExists_of_independentFormsCriterion E.le_LE (E.form_nonzero_of_leadingTermCalculus E.leadingTermCalculus_holds E.changeOfCentre_holds E.power_series_divisibility_holds n1) (E.independentFormsCriterion_of_leadingTermCalculus E.leadingTermCalculus_holds)) E.le_I0 (E.le_I1 E.le_I0)))
variable {p : ℕ} [Fact p.Prime]
def hasOpenImage (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} (a b : Fin g → Q) (G : MulAut Q → Prop) : Prop :=
  ∃ N : ℕ, ∀ v w : Fin g → Q, (∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p v w l m = om p a b l m) →
  (∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, (p : ℤ_[p]) ^ N ∣ (l (v i / a i)).toAdd ∧ (p : ℤ_[p]) ^ N ∣ (l (w i / b i)).toAdd) →
  ∃ e, G e ∧ ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, l (e (a i)) = l (v i) ∧ l (e (b i)) = l (w i)
theorem hasWeightsZeroOneAlong_of_hasOpenImage {Q Γ E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {g : ℕ} {a b : Fin g → Q} {u : Multiplicative ℤ_[p] →* Q}
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] {r} {B : Subgroup Γ} {In} {j : Q →* E} {π : E →* Γ}
    {κ : E →* MulAut Q} (hg : 1 ≤ g) (hp : p ≠ 2) (pr : ProP p Q) (fr : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α β : Fin g → P, ∃! t : Q →* P, IsLocallyConstant t ∧ t ∘ a = α ∧ t ∘ b = β)
    (cu : Continuous u) (u1 : u (.ofAdd 1) = rel a b) (h0 : isBasePointData r B In) (h1 : Continuous j) (h2 : Function.Injective j) (h3 : Continuous π) (h4 : Function.Surjective π) (h5 : π.ker = j.range)
    (h6 : ∀ e q, j (κ e q) = e * j q * e⁻¹) (h7 : ∀ e, In (π e) → ∃ q, κ e = MulAut.conj q) (h8 : ∀ e, ∃ q, κ e (rel a b) = q * u (.ofAdd (padicCyclotomicChar (r (π e)) : ℤ_[p]ˣ)) * q⁻¹)
    (h9 : hasOpenImage p a b fun k => ∃ e, r (π e) = 1 ∧ κ e = k) : HasWeightsZeroOneAlong p (fun e => κ e) (r ∘ π) (π ⁻¹' B) := by
  obtain ⟨N, h9⟩ := h9
  obtain rfl | hg := hg.eq_or_lt
  · exact framesOpenImage_WG_holds p Q a b u hp pr fr cu u1 Γ E r B In j π κ h0 h1 h2 h3 h4 h5 h6 h7 h8 ⟨N, h9⟩
  · exact MarkedSurfaceGroups.weightsOverCurve_WG_holds p Q g a b u hp pr ⟨hg, fr⟩ cu u1 Γ E r B In j π κ N h0 h1 h2 h3 h4 h5 h6 h7 h8 fun v w s t => let ⟨_, ⟨e, o, rfl⟩, k⟩ := h9 v w s t; ⟨e, o, k⟩
theorem w1_prod {G : Type} [Group G] {n : ℕ} (f : Fin n → G) (c : Fin n) (h : ∀ d ≠ c, f d = 1) : (List.ofFn f).prod = f c := by
  have : f = powersHom G (f c) ∘ Pi.mulSingle c (.ofAdd 1) := funext fun d => by
    by_cases e : d = c
    · simp [e]
    · simp [e, h d e]
  rw [this, ← List.map_ofFn, ← map_list_prod, List.prod_ofFn, Finset.prod_pi_mulSingle']
  simp
theorem w1_map {G H : Type} [Group G] [Group H] (t : G →* H) {g : ℕ} (a b : Fin g → G) : t (rel a b) = rel (t ∘ a) (t ∘ b) := by
  simp [rel, map_list_prod, List.map_ofFn, Function.comp_def]
variable (M : MarkedGroupWithDouble p) (c : Fin (M.n + 1))
instance w1_n : (CapKernel M.x c).Normal := Subgroup.is_normal_topologicalClosure _
theorem w1_cl : IsClosed (CapKernel M.x c : Set M.Q) := Subgroup.isClosed_topologicalClosure _
theorem w1_x {d} (h : d ≠ c) : M.x d ∈ CapKernel M.x c := Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨_, h, rfl⟩)
theorem w1_le (H : Subgroup M.Q) [H.Normal] (o : IsClosed (H : Set M.Q)) (h : ∀ d ≠ c, M.x d ∈ H) : CapKernel M.x c ≤ H :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (by rintro _ ⟨d, m, rfl⟩; exact h d m)) o
theorem w1_st {k v τ} (h : M.RaisesMarksToPower k v τ) : CapKernel M.x c ≤ (CapKernel M.x c).comap k.toMonoidHom := w1_le M c _ ((w1_cl M c).preimage h.1) fun d m => by
  change k _ ∈ CapKernel M.x c
  rw [h.2]
  refine (w1_n M c).conj_mem _ (PadicInt.denseRange_natCast.induction_on (p := fun s => M.u d (.ofAdd s) ∈ CapKernel M.x c) _ ((w1_cl M c).preimage ((M.lop _).1.comp continuous_ofAdd)) fun m' => ?_) _
  rw [← nsmul_one, ofAdd_nsmul, map_pow, (M.lop d).2]
  exact pow_mem (w1_x M c m) m'
theorem w1_rel : rel (QuotientGroup.mk' (CapKernel M.x c) ∘ M.a) (QuotientGroup.mk' (CapKernel M.x c) ∘ M.b) = (QuotientGroup.mk' (CapKernel M.x c) (M.x c))⁻¹ := by
  have h := congrArg (QuotientGroup.mk' (CapKernel M.x c)) M.mk'.2.2.1
  rw [CuspedSurfaceGroupWeights.rel, map_mul, map_list_prod _ (List.ofFn M.x), List.map_ofFn, w1_prod (QuotientGroup.mk' (CapKernel M.x c) ∘ M.x) c fun d m => (QuotientGroup.eq_one_iff _).2 (w1_x M c m)] at h
  exact eq_inv_of_mul_eq_one_left ((congrArg (· * _) (w1_map _ _ _).symm).trans h)
theorem w1_lift {P : Type} [Group P] [TopologicalSpace P] [T1Space P] (t : M.Q →* P) (o : Continuous t) (h : ∀ d ≠ c, t (M.x d) = 1) :
    ∃ s : M.Q ⧸ CapKernel M.x c →* P, Continuous s ∧ t = s.comp (QuotientGroup.mk' _) :=
  ⟨QuotientGroup.lift _ t (w1_le M c t.ker (isClosed_singleton.preimage o) h), (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 o, rfl⟩
theorem w1_fr (P : Type) [Group P] [Finite P] (o : IsPGroup p P) (α β : Fin M.g → P) : ∃! t : M.Q ⧸ CapKernel M.x c →* P, IsLocallyConstant t ∧
    t ∘ QuotientGroup.mk' (CapKernel M.x c) ∘ M.a = α ∧ t ∘ QuotientGroup.mk' (CapKernel M.x c) ∘ M.b = β := by
  let : TopologicalSpace P := ⊥
  have : DiscreteTopology P := ⟨rfl⟩
  obtain ⟨t, ⟨t1, t2, t3, t4⟩, t5⟩ := M.mk'.2.2.2 P o α β (Pi.mulSingle c (rel α β)⁻¹) (by
    rw [CuspedSurfaceGroupWeights.rel, w1_prod _ c fun d m => Pi.mulSingle_eq_of_ne m _, Pi.mulSingle_eq_same]; exact mul_inv_cancel _)
  obtain ⟨s, s1, rfl⟩ := w1_lift M c t t1.continuous fun d m => by rw [t4, Pi.mulSingle_eq_of_ne m]
  refine ⟨s, ⟨(IsLocallyConstant.iff_continuous _).2 s1, funext t2, funext t3⟩, fun r ⟨r1, r2, r3⟩ => QuotientGroup.monoidHom_ext _
    (t5 _ ⟨r1.comp_continuous continuous_quot_mk, congrFun r2, congrFun r3, fun d => ?_⟩)⟩
  by_cases m : d = c
  · rw [m, Pi.mulSingle_eq_same, ← r2, ← r3, ← w1_map, w1_rel, map_inv, inv_inv]; rfl
  · rw [Pi.mulSingle_eq_of_ne m]
    exact (congrArg r ((QuotientGroup.eq_one_iff _).2 (w1_x M c m))).trans (map_one r)
theorem w1_op {G G'} (h : HasOpenSymplecticImage₂ p M.a M.b M.x G) (e : ∀ k ∈ G, ∃ k' : MulAut (M.Q ⧸ CapKernel M.x c), G' k' ∧ ∀ y : M.Q, k' y = k y) :
    hasOpenImage p (QuotientGroup.mk' (CapKernel M.x c) ∘ M.a) (QuotientGroup.mk' (CapKernel M.x c) ∘ M.b) G' := by
  obtain ⟨n, h⟩ := h
  refine ⟨n, fun v w h1 h2 => ?_⟩
  obtain ⟨v, rfl⟩ := (QuotientGroup.mk_surjective (s := CapKernel M.x c)).comp_left v
  obtain ⟨w, rfl⟩ := (QuotientGroup.mk_surjective (s := CapKernel M.x c)).comp_left w
  obtain ⟨k, m, h⟩ := h v w (fun l o m o' => by
    obtain ⟨s, a, rfl⟩ := w1_lift M c l o.1 fun d _ => o.2 d
    obtain ⟨s', a', rfl⟩ := w1_lift M c m o'.1 fun d _ => o'.2 d
    exact h1 s s' a a') fun l o => by
    obtain ⟨s, a, rfl⟩ := w1_lift M c l o.1 fun d _ => o.2 d
    exact h2 s a
  obtain ⟨k', m', e⟩ := e k m
  refine ⟨k', m', fun l o i => ?_⟩
  refine (h (l.comp (QuotientGroup.mk' _)) ⟨o.comp continuous_quot_mk, fun d => ?_⟩ i).imp (congrArg l (e _)).trans (congrArg l (e _)).trans
  by_cases m : d = c
  · have r := congrArg l (w1_rel M c)
    rw [w1_map, rel, List.prod_ofFn, Finset.prod_eq_one fun i _ => by simp [mul_assoc], map_inv] at r
    rw [m]; exact inv_eq_one.1 r.symm
  · exact (congrArg l ((QuotientGroup.eq_one_iff _).2 (w1_x M c m))).trans (map_one l)
theorem w1_holds : W1 := by
  intro p _ M Γ E _ _ _ _ _ _ _ _ _ r B In j π κ h0 h1 h2 h3 h4 h5 h6 h7 h8 mo hg c O F le hF z
  obtain ⟨h, -⟩ | ⟨-, ob, -⟩ := mo
  · omega
  have := w1_cl M c
  have := totallyDisconnectedSpace_quotient_of_isClosed _ (w1_cl M c)
  choose τ h8 using h8
  obtain ⟨κ0, k0⟩ : ∃ κ0 : E →* MulAut (M.Q ⧸ CapKernel M.x c), ∀ e (y : M.Q), κ0 e y = κ e y := ⟨.mk' (fun e => MonoidHom.toMulEquiv (QuotientGroup.map _ _ _ (w1_st M c (h8 e)))
    (QuotientGroup.map _ _ _ (w1_st M c (h8 e⁻¹))) (by ext y; simp) (by ext y; simp)) fun a b => by
      ext y
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      simp, fun _ _ => rfl⟩
  have cj : ∀ e q, κ e = MulAut.conj q → κ0 e = MulAut.conj (q : M.Q ⧸ CapKernel M.x c) := fun e q h => MulEquiv.ext fun y => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    rw [k0, h]; rfl
  have nK : ((CapKernel M.x c).map j).Normal := ⟨fun _ ⟨y, m, e⟩ g => ⟨κ g y, w1_st M c (h8 g) m, e ▸ h6 g y⟩⟩
  have : IsClosed ((CapKernel M.x c).map j : Set E) := ((w1_cl M c).isCompact.image h1).isClosed
  obtain ⟨κ1, k1⟩ : ∃ κ1 : E ⧸ (CapKernel M.x c).map j →* MulAut (M.Q ⧸ CapKernel M.x c), ∀ e : E, κ1 e = κ0 e := ⟨QuotientGroup.lift _ κ0 (by
    rintro _ ⟨y, m, rfl⟩
    rw [MonoidHom.mem_ker, cj _ y (MulEquiv.ext fun q => h2 (by simp [h6])), (QuotientGroup.eq_one_iff _).2 m, map_one]), fun _ => rfl⟩
  obtain ⟨π1, p1⟩ : ∃ π1 : E ⧸ (CapKernel M.x c).map j →* Γ, ∀ e : E, π1 e = π e := ⟨QuotientGroup.lift _ π (h5 ▸ Subgroup.map_le_range _ _), fun _ => rfl⟩
  obtain ⟨j1, i1⟩ : ∃ j1 : M.Q ⧸ CapKernel M.x c →* E ⧸ (CapKernel M.x c).map j, ∀ y : M.Q, j1 y = j y := ⟨QuotientGroup.map _ _ j (Subgroup.le_comap_map _ _), fun _ => rfl⟩
  have W := hasWeightsZeroOneAlong_of_hasOpenImage (j := j1) (π := π1) (κ := κ1) (u := ((QuotientGroup.mk' (CapKernel M.x c)).comp (M.u c)).comp invMonoidHom) hg M.Y.odd (fun H o n => by
      rw [← H.index_comap_of_surjective (QuotientGroup.mk'_surjective _)]
      exact M.pro _ (o.preimage continuous_quot_mk) inferInstance) (w1_fr M c) (continuous_quot_mk.comp ((M.lop c).1.comp continuous_inv))
    (by rw [w1_rel, ← (M.lop c).2]; exact map_inv ((QuotientGroup.mk' (CapKernel M.x c)).comp (M.u c)) _) h0
    ((QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ((QuotientGroup.continuous_mk.comp h1).congr fun y => (i1 y).symm))
    ((injective_iff_map_eq_one _).2 (QuotientGroup.forall_mk.2 fun y h => by
      rwa [i1, QuotientGroup.eq_one_iff, Subgroup.mem_map_iff_mem h2, ← QuotientGroup.eq_one_iff] at h))
    ((QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (h3.congr fun y => (p1 y).symm)) (fun g => let ⟨e, h⟩ := h4 g; ⟨e, (p1 e).trans h⟩)
    (Subgroup.ext (QuotientGroup.forall_mk.2 fun e => ⟨fun h => let ⟨y, k⟩ := h5.le ((p1 e).symm.trans h); ⟨y, k ▸ i1 y⟩, fun ⟨y, k⟩ => by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      rw [← k, MonoidHom.mem_ker, i1, p1]; exact h5.ge ⟨y, rfl⟩⟩))
    (QuotientGroup.forall_mk.2 fun e => QuotientGroup.forall_mk.2 fun y => by rw [k1, k0, i1, i1, h6]; rfl)
    (QuotientGroup.forall_mk.2 fun e h => let ⟨q, k⟩ := h7 e (p1 e ▸ h); ⟨q, (k1 e).trans (cj e q k)⟩)
    (QuotientGroup.forall_mk.2 fun e => ⟨τ e c, by
      rw [w1_rel, map_inv, k1, QuotientGroup.mk'_apply, k0, (h8 e).2, p1]
      simp [mul_assoc]⟩) (w1_op M c ob (by rintro _ ⟨e, m, rfl⟩; exact ⟨κ0 e, ⟨e, p1 e ▸ m, k1 e⟩, k0 e⟩))
  let O1 : OpenSubgroup (M.Q ⧸ CapKernel M.x c) := ⟨O.toSubgroup.map (QuotientGroup.mk' _), QuotientGroup.isOpenMap_coe _ O.isOpen⟩
  have mO : ∀ y : M.Q, (y : M.Q ⧸ CapKernel M.x c) ∈ O1 ↔ y ∈ O := fun y => SetLike.ext_iff.1 (Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' _).trans_le le)) y
  obtain ⟨F1, f1⟩ : ∃ F1 : M.Q ⧸ CapKernel M.x c → ℂ_[p], ∀ y : M.Q, F1 y = F y := ⟨Quotient.lift F fun a b h => by
    have k := QuotientGroup.leftRel_apply.1 h
    rw [← mul_inv_cancel_left a b]
    by_cases m : a ∈ O.toSubgroup
    · rw [hF.2.2 _ m _ (le k), z _ k, add_zero]
    · rw [hF.2.1 _ m, hF.2.1 _ (_root_.mt (O.toSubgroup.mul_mem_cancel_right (le k)).1 m)], fun _ => rfl⟩
  have c1 : Continuous F1 := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (hF.1.congr fun y => (f1 y).symm)
  replace W := W O1 (.mk' (fun v => .ofAdd (F1 v)) fun ⟨_, a, m, e⟩ ⟨_, b, m', e'⟩ => by
    subst e e'
    exact congrArg Multiplicative.ofAdd ((f1 (a * b)).trans ((hF.2.2 a m b m').trans (congrArg₂ _ (f1 a).symm (f1 b).symm)))) (continuous_ofAdd.comp (c1.comp continuous_subtype_val))
  let Φ : (O1 → ℂ_[p]) →ₗ[ℂ_[p]] M.Q → ℂ_[p] := ⟨⟨fun ψ y => if h : y ∈ O then ψ ⟨y, (mO y).2 h⟩ else 0, fun a b => funext fun y => by by_cases h : y ∈ O <;> simp [h]⟩,
    fun a b => funext fun y => by by_cases h : y ∈ O <;> simp [h]⟩
  have a1 : ∀ ψ y (h : y ∈ O), Φ ψ y = ψ ⟨y, (mO y).2 h⟩ := fun _ _ h => dif_pos h
  have a2 : ∀ ψ, ∀ y ∉ O, Φ ψ y = 0 := fun _ _ h => dif_neg h
  have cκ : Continuous fun x : E × M.Q => κ x.1 x.2 := (h1.isClosedEmbedding h2).isEmbedding.continuous_iff.2 (by simp only [Function.comp_def, h6]; fun_prop)
  have ev : ∀ᶠ e in 𝓝 (1 : E), ∀ y ∈ Set.univ, y⁻¹ * κ e y ∈ O := isCompact_univ.eventually_forall_of_forall_eventually fun y _ =>
    (O.isOpen.preimage (continuous_snd.inv.mul cκ)).mem_nhds (by simp)
  convert Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span Φ W) using 1
  · refine funext fun y => ?_
    by_cases h : y ∈ O
    · rw [a1 _ _ h]; exact (f1 y).symm
    · rw [a2 _ _ h, hF.2.1 y h]
  rintro _ ⟨ψ, ⟨s1, s2, m, s3, s4⟩, rfl⟩
  refine ⟨⟨continuous_iff_continuousAt.2 fun y => ?_, a2 ψ, fun a m b m' => by rw [a1 _ _ m, a1 _ _ m', a1 _ _ (mul_mem m m'), ← s2]; rfl⟩, m, s3, ?_⟩
  · by_cases h : y ∈ O
    · exact (continuousOn_iff_continuous_domRestrict.2 ((s1.comp ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk fun v : (O : Set M.Q) => (mO _).2 v.2)).congr
        fun v => (a1 ψ _ v.2).symm)).continuousAt (O.isOpen.mem_nhds h)
    · exact (continuousOn_const.congr (a2 ψ)).continuousAt (O.isClosed.isOpen_compl.mem_nhds h)
  · filter_upwards [ev, (QuotientGroup.continuous_mk.tendsto (1 : E)).eventually s4] with e e1 e2 s y
    have k : κ e y ∈ O ↔ y ∈ O := by rw [← mul_inv_cancel_left y (κ e y)]; exact O.toSubgroup.mul_mem_cancel_right (e1 y trivial)
    by_cases h : y ∈ O
    · rw [a1 _ _ h, a1 _ _ (k.2 h), e2 (show π1 e ∈ B from p1 e ▸ s) ⟨y, (mO y).2 h⟩ _ (by rw [k1]; exact (k0 e y).symm), Function.comp_apply, p1]; rfl
    · rw [a2 _ _ h, a2 _ _ (_root_.mt k.1 h), show (r ∘ π) e • (0 : ℂ_[p]) = 0 from smul_zero (r (π e)), mul_zero]
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
