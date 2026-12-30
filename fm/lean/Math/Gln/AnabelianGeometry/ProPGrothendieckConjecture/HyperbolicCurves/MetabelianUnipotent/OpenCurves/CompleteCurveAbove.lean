import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CohomologyCoordinates
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.GoodLineRows
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part04

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion ProPGrothendieck.MarkedLine AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P R : Type} [Group P] [TopologicalSpace P] [Group R] [TopologicalSpace R] (Z : Cu X R) (B : Cu X P)
def killsInertia₂ (l : P → ℂ_[p]) : Prop := ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ γ ∈ B.J, γ • V = V → l (B.π γ) = 0
def isCompleteCurveAbove : Prop := Z.J ≤ B.J ∧ ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → (killsInertia₂ B l → ∃ l', NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l' ∧ ∀ g ∈ Z.J, l' (Z.π g) = l (B.π g)) ∧ ((∀ g ∈ Z.J, l (B.π g) = 0) → l = 0)
def trivialOnInertiaFiltration (s : X.Au) : Prop := ∃ κ, B.IsCompatibleAutomorphismPair s κ ∧ ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → killsInertia₂ B ((-1 : ℂ_[p]) • l + l ∘ κ) ∧ (killsInertia₂ B l → l ∘ κ = l)
variable {Z B}
theorem mem_J_and_proj_eq_of_agree {M : IntermediateField (Qb p) X.Ω} {k : ProPGrothendieck.Ge M →* P} (J : B.J = X.PointwiseFixingSubgroup M) (i : InducesGroupMap B.J B.π .refl k) (u : ProPGrothendieck.Ge M) {g : X.Au} (e : ∀ z, g z = u.1 z) : g ∈ B.J ∧ B.π g = k u := by
  have m : g ∈ B.J := J ▸ mem_Fx_iff_forall_apply_eq.2 fun x o => (e x).trans (u.1.commutes ⟨x, o⟩)
  obtain ⟨v, a, b⟩ := i g m
  exact ⟨m, b.symm.trans (congrArg k (Subtype.ext (AlgEquiv.ext fun z => (a z).symm.trans (e z))))⟩
theorem isCompleteCurveAbove_of_le [T2Space R] {M L : IntermediateField (Qb p) X.Ω} {C} {k : ProPGrothendieck.Ge M →* P} {k' : ProPGrothendieck.Ge L →* R} (G : IsProPCurveGroup p C k) (J : B.J = X.PointwiseFixingSubgroup M) (i : InducesGroupMap B.J B.π .refl k)
    (G' : IsProPCurveGroup p ∅ k') (J' : Z.J = X.PointwiseFixingSubgroup L) (i' : InducesGroupMap Z.J Z.π .refl k') (le : M ≤ L) : isCompleteCurveAbove Z B := by
  have := G.1.2.2.2.1
  have := G'.1.2.2.2.1
  have := compactSpace_Ge L
  have := isGalois_of_isAlgClosed_of_charZero M
  refine ⟨J ▸ J' ▸ Fx_le_Fx_of_subset le, fun l z => ?_⟩
  let φ : P →* Multiplicative ℂ_[p] := .mk' (fun v => .ofAdd (l v)) fun a b => trivial_cocycle_map_mul z trivial trivial
  have cl : Continuous l := continuousOn_univ.1 z.2.1
  refine ⟨fun un => ?_, fun o => funext (G.2.2.1.forall.2 fun u => ?_)⟩
  · obtain ⟨ρ, ρc, hρ, -⟩ := AbsoluteGenusZero.exists_continuous_inclusion_geometricGroup le
    obtain ⟨q, qc, hq⟩ := CurveSurfaceGroup.as_lift k' ((φ.comp k).comp ρ) G'.2.1 G'.2.2.1 ((cl.comp G.2.1).comp ρc) fun γ o => by_contra fun n => by
      obtain ⟨U, u1, u2, u3, u4⟩ := AbsoluteGenusZero.exists_open_normal_subgroup_norm_lt (l := fun γ => l (k (ρ γ))) ((cl.comp G.2.1).comp ρc) (fun a b => by rw [map_mul, map_mul, trivial_cocycle_map_mul z trivial trivial])
        (norm_pos_iff.2 (show l (k (ρ γ)) ≠ 0 from n))
      refine lt_irrefl _ ((u4 γ).1 (Subgroup.mem_sInf.1 (G'.2.2.2.le o) U ⟨u1, u2, u3, fun V v _ s hs => (u4 s).2 ?_⟩))
      obtain ⟨a, b⟩ := mem_J_and_proj_eq_of_agree J i (ρ s) (g := restrictScalarsAut₂ s) fun y => (hρ s y).symm
      rw [← b, un V (Pl_Qb_iff_Pl_padic.1 v) _ a (smul_valuationSubring_eq_iff₂.2 fun y => ((inertia_iff_decomposition (Pl_Qb_iff_Pl_padic.1 v) s.1).1 hs y).symm), norm_zero]
      exact norm_pos_iff.2 n
    refine ⟨fun x => (q x).toAdd, ⟨continuousOn_const, Continuous.continuousOn qc, rfl, fun a _ b _ => by simp⟩, fun g m => ?_⟩
    obtain ⟨v, a, b⟩ := i' g m
    rw [← b, (mem_J_and_proj_eq_of_agree J i (ρ v) fun y => (a y).trans (hρ v y).symm).2]
    exact congrArg Multiplicative.toAdd (hq v)
  · obtain ⟨S, fS, hS⟩ := homomorphismSpace_gm_of_rc Z.mp.rc
    let U := fixingSubgroup (X.Ω ≃ₐ[M] X.Ω) S
    have : Finite (_ ⧸ U) := U.quotient_finite_of_isOpen (U.isOpen_of_mem_nhds (g := 1) (mem_of_superset ((eventually_all_finite fS).2 fun y _ =>
      (stabilizer_isOpen_of_isIntegral (K := M) y).mem_nhds (Subgroup.one_mem _)) fun e he => (mem_fixingSubgroup_iff _).2 he))
    obtain ⟨n, n0, -, m⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero_of_finite (H := U)) u.1
    have := o (restrictScalarsAut₂ (u ^ n)) (hS _ (mem_Fx_iff_forall_apply_eq.2 fun y a => a.elim ((mem_fixingSubgroup_iff _).1 m y) (by
      rintro ⟨c, rfl⟩; exact (u ^ n).1.commutes (algebraMap _ M c))))
    rw [(mem_J_and_proj_eq_of_agree J i (u ^ n) fun _ => rfl).2, map_pow] at this
    have e : n • l (k u) = 0 := (congrArg Multiplicative.toAdd (map_pow φ (k u) n)).symm.trans this
    exact (smul_eq_zero.1 e).resolve_left n0.ne'
theorem comp_eq_of_killsInertia_of_isTrivialOnHoms (b : isCompleteCurveAbove Z B) {s μ κ} (a : Z.IsCompatibleAutomorphismPair s μ) (t : IsTrivialOnHoms p ⊤ μ) (c : B.IsCompatibleAutomorphismPair s κ) {l} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (u : killsInertia₂ B l) : l ∘ κ = l := by
  obtain ⟨l', z', e⟩ := (b.2 l z).1 u
  have := (b.2 _ (d1_lin (-1) z (zc_comp_mulAut_of_mapsTo z c.1 fun _ => id))).2 fun g m => by
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply]
    rw [← (c.2 g (b.1 m)).2.2, ← e _ (a.2 g m).1, (a.2 g m).2.2, t.2 l' z' _ trivial, e g m]
    simp
  rw [neg_smul, one_smul] at this
  exact (neg_add_eq_zero.1 this).symm
section
variable [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
theorem near_killsInertia_comp_sub (hp : p ≠ 2) (tg : B.IsProPGroupOfCurve₂) : HoldsNearIdentity₃ X fun s => ∀ κ, B.IsCompatibleAutomorphismPair s κ → zC p (X.χ s) = 1 → ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → killsInertia₂ B ((-1 : ℂ_[p]) • l + l ∘ κ) := by
  obtain ⟨m, n, e, f, -, -, -, -, -, un⟩ := weightsZeroAndOne_holds p X hp P B tg ⟨⊤, normal_of_ch fun _ _ _ => Iff.rfl⟩
  let v : X.Au → (Fin m → ℂ_[p]) × (Fin n → ℂ_[p]) := fun γ => (fun i => e i (B.π γ), fun i => f i (B.π γ))
  obtain ⟨T, t1, t2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℂ_[p]) (v '' {γ | γ ∈ B.J ∧ ∃ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V ∧ γ • V = V})).1 (IsNoetherian.noetherian _)
  choose γ hγ eγ using fun w : T => t1 w.2
  choose mγ V v1 v2 using hγ
  refine nearOne_mono (nearOne_forall fun w => galois_action_on_inertia_cyclotomic hp B (v1 w) (mγ w) (v2 w)) fun s o κ g c l z W w δ d1 d2 => ?_
  obtain ⟨a, ha, -⟩ := un _ (d1_lin (-1) z (zc_comp_mulAut_of_mapsTo z g.1 fun _ => id))
  have : ∀ y ∈ Submodule.span ℂ_[p] (T : Set ((Fin m → ℂ_[p]) × (Fin n → ℂ_[p]))), ∑ i, a.1 i * y.1 i + ∑ i, a.2 i * y.2 i = 0 := fun y h => by
    induction h using Submodule.span_induction with
    | mem y h =>
      rw [← show _ = y from eγ ⟨y, h⟩]
      refine (ha _ trivial).symm.trans ?_
      simp [o _ κ g l z, c]
    | zero => simp
    | add _ _ _ _ h h' => simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; linear_combination h + h'
    | smul t _ _ h => simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_left_comm _ t, ← Finset.mul_sum, ← mul_add, h, mul_zero]
  exact (ha _ trivial).trans (this (v δ) (t2.le (Submodule.subset_span ⟨δ, ⟨d1, W, w, d2⟩, rfl⟩)))
theorem near_trivialOnInertiaFiltration (hp : p ≠ 2) (tg : B.IsProPGroupOfCurve₂) (b : isCompleteCurveAbove Z B) : HoldsNearIdentity₃ X fun s => (∃ μ, Z.IsCompatibleAutomorphismPair s μ ∧ IsTrivialOnHoms p ⊤ μ) → zC p (X.χ s) = 1 → trivialOnInertiaFiltration B s :=
  nearOne_mono (nearOne_and ((galoisActionAndLayers_holds p X hp P B tg).2.2.1 ⊤).1 (near_killsInertia_comp_sub hp tg)) fun _ ⟨⟨κ, g, _⟩, o⟩ ⟨_, a, t⟩ c => ⟨κ, g, fun l z => ⟨o κ g c l z, comp_eq_of_killsInertia_of_isTrivialOnHoms b a t g z⟩⟩
omit [IsTopologicalGroup P] [TotallyDisconnectedSpace P] in
theorem commutator_mem_Kg_of_trivialOnInertiaFiltration {s s'} (a : trivialOnInertiaFiltration B s) (b : trivialOnInertiaFiltration B s') : s * s' * s⁻¹ * s'⁻¹ ∈ B.HomTrivialGaloisSubgroup := by
  obtain ⟨κ, g, a⟩ := a
  obtain ⟨κ', g', b⟩ := b
  have c := galoisAction_mul (galoisAction_mul (galoisAction_mul g g') (galois_action_graph_inv g)) (galois_action_graph_inv g')
  refine Subgroup.subset_closure ⟨_, c, c.1, fun l z u _ => ?_⟩
  have e := congrFun ((b _ (d1_lin (-1) z (zc_comp_mulAut_of_mapsTo z g.1 fun _ => id))).2 (a l z).1) (κ⁻¹ (κ'⁻¹ u))
  have e' := congrFun ((a _ (d1_lin (-1) z (zc_comp_mulAut_of_mapsTo z g'.1 fun _ => id))).2 (b l z).1) (κ⁻¹ (κ'⁻¹ u))
  simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, MulAut.apply_inv_self] at e e'
  simp only [MulAut.mul_apply]
  linear_combination e - e'
end
theorem exists_pullback_homs_of_isCompleteCurveAbove (b : isCompleteCurveAbove Z B) (on : ∀ q, ∃ s ∈ Z.J, Z.π s = q) (nc : ∀ V, ¬ B.IsCuspPlace V) : ∃ u : (P → ℂ_[p]) →ₗ[ℂ_[p]] R → ℂ_[p], IsInjectiveLinearOnHoms Z B u := by
  choose σ m e using on
  have k : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (l ∘ B.π ∘ σ) ∧ ∀ g ∈ Z.J, (l ∘ B.π ∘ σ) (Z.π g) = l (B.π g) := fun l z => by
    obtain ⟨l', z', h⟩ := (b.2 l z).1 fun V v γ c d => by rw [not_not.1 fun o => nc V ⟨v, γ, c, d, o⟩, trivial_cocycle_map_one z]
    obtain rfl : l' = l ∘ B.π ∘ σ := funext fun q => (congrArg l' (e q)).symm.trans (h _ (m q))
    exact ⟨z', h⟩
  refine ⟨LinearMap.funLeft _ _ (B.π ∘ σ), fun l z => ⟨(k l z).1, fun o => (b.2 l z).2 fun g c => ((k l z).2 g c).symm.trans (congrFun o _), fun _ _ _ => rfl⟩,
    ∅, Set.finite_empty, fun s _ μ κ g g' l z => ⟨funext fun q => ?_, rfl⟩⟩
  refine (congrArg l (g'.2 _ (b.1 (m q))).2.2).symm.trans (((k l z).2 _ (g.2 _ (m q)).1).symm.trans ?_)
  rw [(g.2 _ (m q)).2.2, e]
  rfl
end ProPGrothendieck.HyperbolicCurves
end

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion ProPGrothendieck.MarkedLine AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
theorem hom_eq_zero_of_surface_generators [CompactSpace Q] {g : ℕ} {a b : Fin g → Q} {x : Fin 0 → Q} (h : CurveSurfaceGroup.Pre p a b x) {m : Q → ℂ_[p]} (c : Continuous m)
    (d : ∀ x y, m (x * y) = m x + m y) (z : m ∘ Sum.elim a b = 0) : m = 0 := funext fun u => by_contra fun n => by
  obtain ⟨N, _, o, ⟨e, he⟩, hN⟩ := AbsoluteGenusZero.exists_open_normal_subgroup_norm_lt c d (norm_pos_iff.2 n)
  have : Finite (Q ⧸ N) := Subgroup.quotient_finite_of_isOpen _ o
  have : DiscreteTopology (Q ⧸ N) := QuotientGroup.discreteTopology o
  have k : ∀ i, QuotientGroup.mk' N (Sum.elim a b i) = 1 := fun i => (QuotientGroup.eq_one_iff _).2 ((hN _).2 (by
    rw [show m _ = 0 from congrFun z i, norm_zero]; exact norm_pos_iff.2 n))
  have := ClosedSurfaceTowers.Cv.locallyConstant_hom_ext_of_generators h (IsPGroup.of_card he) (QuotientGroup.mk' N) 1 ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk) (IsLocallyConstant.const _)
    (fun i => k (.inl i)) (fun i => k (.inr i)) fun i => i.elim0
  exact lt_irrefl _ ((hN u).1 ((QuotientGroup.eq_one_iff _).1 (DFunLike.congr_fun this u)))
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem completeCurveAbove_exists_surface_pro_p_group [T2Space Q] (hp : p ≠ 2) {M : IntermediateField (Qb p) X.Ω} {k : ProPGrothendieck.Ge M →* Q} (G : IsProPCurveGroup p ∅ k) {h : ℕ} (h2 : 2 ≤ h) (m : Ix h → Q → ℂ_[p]) (li : LinearIndependent ℂ_[p] m)
    (z : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (m i)) : ∃ (_ : CompactSpace Q) (_ : TotallyDisconnectedSpace Q) (g : ℕ) (a b : Fin g → Q),
      (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) ∧ IsProPSurfaceGroup p a b ∧ Nonempty (NodalCurveWithGroup p Q g) := by
  have := G.1.2.2.2.1
  have d := fun i x y => trivial_cocycle_map_mul (z i) (a := x) (b := y) trivial trivial
  obtain ⟨_, _, hP⟩ := compact_totallyDisconnected_proP_of_qt M (C := ∅) ⟨G.2.1, G.2.2.1, G.2.2.2.ge, G.2.2.2 ▸ normal_map_Nu M ∅ p⟩
  have hQ := exists_index_openSubgroup_eq_pow_of_proP Fact.out hP
  have : CharZero (algebraicClosure (Qb p) X.Ω) := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have : IsAlgClosed (algebraicClosure (Qb p) X.Ω) := IsAlgClosure.isAlgClosed (Qb p)
  obtain ⟨gn, hA, -, -, ψ, S, hψ, -, -, hS, hN⟩ := geometricGroup_comparison p (Qb p) X.Ω M ∅ G.1
  obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun V hV => (hS V).1 hV
  obtain ⟨g, a, b, x, h⟩ := exists_presentation_of_curveSurfaceGroup_empty (π := k.comp ψ.toMonoidHom) ⟨(IsAlgClosed.lift : _ →ₐ[Qb p] Qb p).toRingHom⟩ gn
    ⟨G.2.1.comp hψ, G.2.2.1.comp ψ.surjective, fun γ => by rw [← hN, ← G.2.2.2]; rfl⟩
  have hg : 2 ≤ g := by
    have := (Fintype.linearIndependent_iff (v := fun i => m i ∘ Sum.elim a b).2 fun t e => Fintype.linearIndependent_iff.1 li t (hom_eq_zero_of_surface_generators h
      (by rw [Finset.sum_fn]; exact continuous_finsetSum _ fun i _ => (continuousOn_univ.1 (z i).2.1).const_smul (t i))
      (fun x y => by simp only [Finset.sum_apply, Pi.smul_apply, d, smul_add, Finset.sum_add_distrib])
      (funext fun j => by simpa only [Finset.sum_apply, Function.comp_apply, Pi.smul_apply] using congrFun e j))).fintype_card_le_finrank
    simp at this
    omega
  have s := isProPSurfaceGroup_of_presentation_no_punctures hg h
  obtain ⟨S, -⟩ := curveRestriction_T0 p { Q := Q, g := g, a := a, b := b, odd := hp, pro := hQ, sf := s } X M k G
  exact ⟨‹_›, ‹_›, g, a, b, hQ, s, ⟨S⟩⟩
end
theorem exists_isProPCurveGroup_empty {M : IntermediateField (Qb p) X.Ω} (c : Cv M ∅) : ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : T2Space Q) (k : ProPGrothendieck.Ge M →* Q), IsProPCurveGroup p ∅ k := by
  have : (MaxProPUnramifiedKernel M ∅ p).Normal := ⟨fun n m g => Subgroup.mem_sInf.2 fun U u => u.1.conj_mem n (Subgroup.mem_sInf.1 m U u) g⟩
  have : IsClosed (MaxProPUnramifiedKernel M ∅ p : Set (ProPGrothendieck.Ge M)) := by
    rw [MaxProPUnramifiedKernel, Subgroup.coe_sInf]
    exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1
  exact ⟨ProPGrothendieck.Ge M ⧸ MaxProPUnramifiedKernel M ∅ p, _, _, inferInstance, inferInstance, QuotientGroup.mk' _, c, QuotientGroup.continuous_mk, QuotientGroup.mk'_surjective _, QuotientGroup.ker_mk' _⟩
theorem exists_dual_basis_homs₂ {Y : ClosedProPSurfaceGroup p} {h : ℕ} {x : Ix h → Y.Q} (hs : Y.IsSurfaceSystemOf ⊤ x) : ∃ d : Ix h → Y.Q → ℂ_[p], (∀ i, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (d i)) ∧ (∀ i, d i ∘ x = Pi.single i 1) ∧
    ∀ m, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 m → ∀ u, m u = ∑ i, d i u * m (x i) := by
  obtain ⟨d, d1, d2, d3⟩ := exists_dual_basis_additive hs
  exact ⟨fun i u => (d i).1 u, fun i => Zc_of_continuous_additive (Po_continuous _) (d1 i), fun i => funext fun j => by by_cases e : i = j <;> simp [d2, e, eq_comm (a := j)], d3⟩
theorem exists_complete_curve_above_three {Y : ClosedProPSurfaceGroup p} {h : ℕ} {x : Ix h → Y.Q} (hs : Y.IsSurfaceSystemOf ⊤ x) (h2 : 2 ≤ h) {A : Cu X Y.Q} (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) {P P' : Type} [Group P] [TopologicalSpace P] [Group P'] [TopologicalSpace P']
    {B : Cu X P} {B' : Cu X P'} (t : B.IsProPGroupOfCurve₂) (t' : B'.IsProPGroupOfCurve₂) : ∃ (Y₀ : ClosedProPSurfaceGroup p) (_ : NodalCurveWithGroup p Y₀.Q Y₀.g) (Z : Cu X Y₀.Q) (u : _), Z.IsProPGroupOfCurve₂ ∧ (∀ V, ¬ Z.IsCuspPlace V) ∧ IsInjectiveLinearOnHoms Z A u ∧ isCompleteCurveAbove Z A ∧ isCompleteCurveAbove Z B ∧ isCompleteCurveAbove Z B' := by
  obtain ⟨M, _, k, G, J, i⟩ := tg
  obtain ⟨M₀, _, k₀, G₀, J₀, i₀⟩ := t
  obtain ⟨M₁, _, k₁, G₁, J₁, i₁⟩ := t'
  have := G.1.2.2.2.1
  have al : Algebra.IsAlgebraic (M ⊔ (M₀ ⊔ M₁) :) X.Ω := isAlgebraic_intermediateField_of_algebraMap_mem (A := M) _ fun a => (le_sup_left : M ≤ _) a.2
  obtain ⟨Q, _, _, _, _, k', G'⟩ := exists_isProPCurveGroup_empty (M := M ⊔ (M₀ ⊔ M₁)) ⟨IntermediateField.fg_sup G.1.1 (IntermediateField.fg_sup G₀.1.1 G₁.1.1), (trdeg_eq_of_isAlgebraic_intermediateField _).symm.trans X.dim,
    IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _, al, Set.finite_empty⟩
  obtain ⟨Z, J', i'⟩ := exists_Cu_of_Gh Y.odd G'
  have b := isCompleteCurveAbove_of_le G J i G' J' i' le_sup_left
  obtain ⟨u, uq⟩ := exists_pullback_homs_of_isCompleteCurveAbove b (G'.2.2.1.forall.2 fun v => ⟨restrictScalarsAut₂ v, mem_J_and_proj_eq_of_agree J' i' v fun _ => rfl⟩) nc
  obtain ⟨d, d1, d2, -⟩ := exists_dual_basis_homs₂ hs
  obtain ⟨_, _, g, a, a', pr, sf, ⟨S⟩⟩ := completeCurveAbove_exists_surface_pro_p_group Y.odd G' h2 (fun i => u (d i)) (Fintype.linearIndependent_iff.2 fun c e j => by
    have z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (∑ i, c i • d i) := Finset.sum_induction _ (NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1) (fun _ _ a b => by simpa using d1_lin 1 a b) (d1_zero _) fun i _ => by simpa using d1_lin (c i) (d1 i) (d1_zero _)
    have := congrFun ((uq.1 _ z).2.1 (by simpa only [map_sum, map_smul] using e)) (x j)
    simpa only [Finset.sum_apply, Pi.smul_apply, show ∀ i, d i (x j) = _ from fun i => congrFun (d2 i) j, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.zero_apply] using this) fun i => (uq.1 _ (d1 i)).1
  exact ⟨{ Q := Q, g := g, a := a, b := a', odd := Y.odd, pro := pr, sf := sf }, S, Z, u, ⟨_, ∅, k', G', J', i'⟩, fun _ c => mk_inc J' i' G' c, uq, b,
    isCompleteCurveAbove_of_le G₀ J₀ i₀ G' J' i' (le_sup_left.trans le_sup_right), isCompleteCurveAbove_of_le G₁ J₁ i₁ G' J' i' (le_sup_right.trans le_sup_right)⟩
theorem complete_curve_above_holds : NSc := by
  rintro p _ Y S _ h x hs ch X A tg nc rfl nh h6 P _ _ _ _ _ _ B t P' _ _ _ _ _ _ B' t' bd
  classical
  have hp := Y.odd
  obtain ⟨Y₀, S₀, Z, u, tz, nz, uq, b, b₀, b₁⟩ := exists_complete_curve_above_three hs (by omega) tg nc t t'
  have K : ∀ {T}, A2' T → T p X Y₀ Y Z A u h x := fun H => H p Y S ⊤ h x hs ch X A tg nc rfl Y₀ S₀ Z u tz nz nh h6 uq
  have nb : ¬ ScalarActionNearOne Z A := fun o => K (subdiscScalars_of_twistedCanonicalSystems subdiscAnalyticVanishing_holds (d4_of nonhyperellipticGenusSixCondition_holds d2p_holds) (f9_of subdiscAnalyticVanishing_holds b9_holds) twistedCanonical_holds)
    (K (scalarOnFormsGeneral_of_existsOtherParameter nonhyperellipticGenusSixCondition_holds d2p_holds g3_holds (g6_of rowDerivativeAnalytic_holds d2p_holds) parameter_independence_holds) o) o
  obtain ⟨d, d1, d2, d3⟩ := exists_dual_basis_homs₂ hs
  obtain ⟨i, d0⟩ : ∃ i ψ, A.KillsWeightOneKernel ψ ∧ ψ.1 (x i) ≠ 1 := by
    obtain ⟨m, a, w, n⟩ := exists_weight_one_ne_zero_of_no_cusp S hs ch tg nc
    obtain ⟨l, hb, fo⟩ := (subdiscAnalyticVanishing_holds p Y S _ h x hs ch X A tg nc rfl 0 (zero_mem _)).2.2
    obtain ⟨i, o⟩ : ∃ i, l (x i) ≠ 0 := by
      by_contra! o
      exact n (((fo a).1 (by simp [d3 l hb.1 a, o])).2 m w w.1)
    obtain ⟨z0, z1, z2⟩ := NormedField.exists_norm_lt ℂ_[p] (k2_p0 (p := p))
    obtain ⟨ψ, e, -⟩ := exists_character_eq_lineCharacter hp hb z2
    exact ⟨i, ψ, fun a m => by rw [e, lineCharacter, (fo a).2 m, mul_zero, NormedSpace.exp_zero], e ▸ sub_ne_zero.1 (lineCharacter_sub_one_ne_zero hp hb z2 (norm_pos_iff.1 z1) o)⟩
  obtain ⟨r, e, en⟩ := exists_enumeratesComplementOfPair i
  have r2 : 2 ≤ r := by
    have a : Finset.univ ⊆ insert i (insert i.swap (Finset.univ.image e)) := fun j _ => by
      have := (en.2 j).2
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      tauto
    have b := (Finset.card_le_card a).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le))))
    simp at b
    omega
  obtain ⟨T, fT, hT⟩ := nearOne_and (nearOne_and bd (kernelIsotropy_holds p Y S ⊤ h x hs ch X A tg nc).2) (nearOne_and (near_trivialOnInertiaFiltration hp tg b) (nearOne_and (near_trivialOnInertiaFiltration hp t b₀) (near_trivialOnInertiaFiltration hp t' b₁)))
  obtain ⟨δ, -, ⟨ψ, p1, p2⟩, p3⟩ := K j_bd nb r i e T en fT d0
  obtain ⟨y, bg⟩ := p3 ψ p1 p2
  have H := analyticCocycleFamilyData_of_analytic_koszulCocycle S characterDiscOfFreeGroup_holds properRingLawsAndGerms_holds properSmallGrowthVanishing_holds qc_holds hs ch (fun i j => (koszulCocycleRows_holds p Y S _ h x hs ch X A i j).1) i
  have G := bd_h H en (sub_ne_zero.2 y)
  have ch₀ : SubgroupLayerCondition (⊤ : Subgroup Y₀.Q) := fun _ _ _ => Iff.rfl
  let N : Subgroup (MulAut Y.Q) := trivialOnHomsSubgroup₃ p ch ⊓
    { carrier := {κ | ∃ s ∈ X.PointwiseFixingSubgroup T, IsHomTrivialGaloisPair Z A s κ}
      mul_mem' := fun ⟨s, m, g, μ, a, c⟩ ⟨s', m', g', μ', a', c'⟩ => ⟨_, mul_mem m m', galoisAction_mul g g', _, galoisAction_mul a a', (trivialOnHomsSubgroup₃ p ch₀).mul_mem c c'⟩
      one_mem' := ⟨1, one_mem _, ⟨continuous_id, fun g m => by simpa using m⟩, 1, ⟨continuous_id, fun g m => by simpa using m⟩, (trivialOnHomsSubgroup₃ p ch₀).one_mem⟩
      inv_mem' := fun ⟨s, m, g, μ, a, c⟩ => ⟨_, inv_mem m, galois_action_graph_inv g, _, galois_action_graph_inv a, (trivialOnHomsSubgroup₃ p ch₀).inv_mem c⟩ }
  have m : ∀ g : N, g.1 ∈ characterStabilizer₇ ψ := fun g => ⟨g.2.1.1, character_comp_eq_of_tv H g.2.1 ψ⟩
  let τ : N →* Matrix (Fin r) (Fin r) ℂ_[p] := ⟨⟨fun g => normalisedAutomorphismMatrix x _ _ _ g.1, cocycle_rep_one G⟩, fun g g' => cocycle_rep_mul G (m g) (m g')⟩
  have top := span_commutators_eq_top τ r2 (hasMaximalConjugationSpan_of_smul (by
    rintro _ ⟨κ, ⟨a, c⟩, rfl⟩
    refine ⟨(ψ.1 (x i) - 1) ^ 2, _, ⟨⟨κ, c, a⟩, rfl⟩, ?_⟩
    change my _ _ _ _ _ _ = _ • normalisedAutomorphismMatrix _ _ _ _ κ
    rw [normalisedAutomorphismMatrix, smul_inv_smul₀ G.ne, my, character_comp_eq_of_tv H c ψ]; rfl) bg)
  have ne : ∀ g : N, ∃ s ∈ X.PointwiseFixingSubgroup T, A.IsCompatibleAutomorphismPair s g.1 ∧ trivialOnInertiaFiltration A s ∧ trivialOnInertiaFiltration B s ∧ trivialOnInertiaFiltration B' s := fun ⟨κ, c, s, o, g, a⟩ => by
    obtain ⟨⟨-, q⟩, q1, q2, q3⟩ := hT s o
    have f : ∀ j, d j ∘ κ ∘ x = Pi.single j 1 := fun j => d2 j ▸ funext fun n => c.2 _ (d1 j) _ trivial
    have := q κ g _ _ (d1 (.inl ⟨0, by omega⟩)) (d1 (.inr ⟨0, by omega⟩))
    rw [f, f, d2, d2] at this
    have v : zC p (X.χ s) = 1 := by simpa [sy, Pi.single_apply] using this.symm
    exact ⟨s, o, g, q1 a v, q2 a v, q3 a v⟩
  let j : Fin r := ⟨0, by omega⟩
  let j' : Fin r := ⟨1, by omega⟩
  have jj : j ≠ j' := by simp [j, j']
  have := (top.ge.trans (Submodule.span_le (p := LinearMap.ker (Matrix.entryLinearMap ℂ_[p] ℂ_[p] j j')).2 ?_)) (Submodule.mem_top (x := Matrix.single j j' 1))
  · simp at this
  rintro _ ⟨g, g', rfl⟩
  obtain ⟨s, o, a, a1, a2, a3⟩ := ne g
  obtain ⟨s', o', a', c1, c2, c3⟩ := ne g'
  obtain ⟨-, c, q⟩ := (mem_scalarActingAutomorphisms_iff G (m (g * g' * g⁻¹ * g'⁻¹))).2 ((hT _ (mul_mem (mul_mem (mul_mem o o') (inv_mem o)) (inv_mem o'))).1.1
    ⟨⟨commutator_mem_Kg_of_trivialOnInertiaFiltration a2 c2, commutator_mem_Kg_of_trivialOnInertiaFiltration a3 c3⟩, commutator_mem_Kg_of_trivialOnInertiaFiltration a1 c1⟩ _ (galoisAction_mul (galoisAction_mul (galoisAction_mul a a') (galois_action_graph_inv a)) (galois_action_graph_inv a')) ψ p1)
  exact (congrFun (congrFun q j) j').trans (by simp [jj])
end ProPGrothendieck.HyperbolicCurves
