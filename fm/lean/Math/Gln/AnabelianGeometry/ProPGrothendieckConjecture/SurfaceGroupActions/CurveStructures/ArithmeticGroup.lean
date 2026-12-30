import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ArithmeticGroupStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
section
variable {p : ℕ} [Fact p.Prime] {X X' : ClosedCurveField p} {M M' : IntermediateField (Qb p) X.Ω}
theorem exists_geometric_eq_ringEquiv_of_fixes (r : X.Ω ≃+* X.Ω) (hr : ∀ x ∈ M, r x = x) : ∃ u : ProPGrothendieck.Ge M, ∀ x, u.1 x = r x :=
  ⟨⟨{ r with commutes' := fun x => hr x x.2 }, (mem_Ge_iff_fixes_algebraic M _).2 fun x hx => hr x (by
    obtain ⟨a, rfl⟩ := isAlgebraic_Qb_iff_mem_Cs.1 hx; exact M.algebraMap_mem a)⟩, fun _ => rfl⟩
theorem exists_geometric_conj_ringEquiv (r : X.Ω ≃+* X.Ω) (hr : ∀ x, r x ∈ M ↔ x ∈ M') (u : ProPGrothendieck.Ge M') : ∃ v : ProPGrothendieck.Ge M, ∀ x, v.1 (r x) = r (u.1 x) := by
  obtain ⟨v, hv⟩ := exists_geometric_eq_ringEquiv_of_fixes (M := M) ((r.symm.trans u.1.toRingEquiv).trans r) fun x hx => by
    obtain ⟨y, rfl⟩ := r.surjective x
    simpa using u.1.commutes ⟨y, (hr y).1 hx⟩
  exact ⟨v, fun x => by simp [hv]⟩
theorem exists_aut_conj_res_eq (i : X.Ω ≃ₐ[Qb p] X'.Ω) (s : X'.Au) : ∃ t : X.Au, (∀ x, i (t x) = s (i x)) ∧ X.res t = X'.res s := by
  let t : X.Au := ((i.restrictScalars ℚ_[p]).trans s).trans (i.symm.restrictScalars ℚ_[p])
  have h : ∀ x, i (t x) = s (i x) := fun x => i.apply_symm_apply _
  have c : ∀ a, i (X.c a) = X'.c a := i.commutes
  exact ⟨t, h, AlgEquiv.ext fun a => X'.c.injective (by rw [c_res_eq_apply_c, ← c, ← c, c_res_eq_apply_c, h])⟩
theorem hodgeTateWeightZeroPart_le_of_curve_iso {Q : Type} [Group Q] [TopologicalSpace Q] (h : ProPGrothendieck.Ge M →* Q) (h' : ProPGrothendieck.Ge M' →* Q) (θ : X.Ω ≃ₐ[Qb p] X.Ω) (h1 : ∀ x, θ x ∈ M ↔ x ∈ M')
    (h2 : ∀ (u : ProPGrothendieck.Ge M) (u' : ProPGrothendieck.Ge M'), (∀ x, u.1 (θ x) = θ (u'.1 x)) → h u = h' u') (O : Subgroup Q) : HodgeTateWeightZeroPart p h O ≤ HodgeTateWeightZeroPart p h' O := by
  classical
  refine Submodule.span_mono fun ψ ⟨c, a, S, H⟩ => ⟨c, a, S.image θ.symm, fun s hs σ cσ hσ u v a b huv ha hb => ?_⟩
  obtain ⟨t, ht, -⟩ := exists_aut_conj_res_eq θ.symm s
  have e : ∀ x, t (θ x) = θ (s x) := fun x => θ.symm.injective (by simp [ht])
  obtain ⟨u', hu⟩ := exists_geometric_conj_ringEquiv θ.toRingEquiv h1 u
  obtain ⟨v', hv⟩ := exists_geometric_conj_ringEquiv θ.toRingEquiv h1 v
  refine H t (fun x hx => θ.symm.injective ((ht x).trans (hs _ (Finset.mem_image_of_mem _ hx)))) σ cσ (fun x y k => hσ x y (θ.injective ?_)) u' v' a b
    (θ.surjective.forall.2 fun x => ?_) ((h2 _ _ hu).trans ha) ((h2 _ _ hv).trans hb)
  · rw [← e, θ.commutes, θ.commutes, k]
  · rw [e]
    exact (hv _).trans ((congrArg θ (huv x)).trans ((e _).symm.trans (congrArg t (hu x).symm)))
variable {Y : ClosedProPSurfaceGroup p} {h : ProPGrothendieck.Ge M →* Y.Q} {Z : Ac Y} {B : Set X.Ω} {π : X.PointwiseFixingSubgroup B →* Z.E} (fB : B.Finite) (h1 : ∀ s, Z.pr (π s) = X.res s ∧ ∀ x, s.1 x ∈ M ↔ x ∈ M)
  (h2 : ∀ U : Subgroup Z.E, IsOpen (U : Set Z.E) ↔ ∃ C : Set X.Ω, C.Finite ∧ ∀ s : X.PointwiseFixingSubgroup B, s.1 ∈ X.PointwiseFixingSubgroup C → π s ∈ U)
  (h3 : ∀ s (u v : ProPGrothendieck.Ge M), (∀ x, v.1 (s.1 x) = s.1 (u.1 x)) → h v = Z.κ (π s) (h u))
include fB h1 h2 h3
theorem wk_zero_eq_comap_fz (hs : Function.Surjective h) (O : OpenSubgroup Y.Q) :
    Z.WeightHomSpan₂ ⊤ O 0 = (HodgeTateWeightZeroPart p h O.toSubgroup).comap (LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : O → Y.Q)) := by
  refine Eq.trans ?_ (Submodule.span_preimage_eq ⟨0, by exact ⟨continuous_const, by simp, ∅, by simp⟩⟩
    fun ψ _ => by exact LinearMap.funLeft_surjective_of_injective _ _ _ Subtype.val_injective ψ)
  refine congrArg (Submodule.span ℂ_[p]) (Set.ext fun l => ?_)
  refine ⟨fun ⟨hl, U, hU⟩ => ?_, fun ⟨c, a, S, H⟩ => ?_⟩
  · obtain ⟨C, fC, hC⟩ := (h2 U).1 U.isOpen
    refine ⟨continuousOn_iff_continuous_domRestrict.1 hl.2.1, fun u v => by simpa using (hl.2.2.2 u u.2 v v.2).2, (fB.union fC).toFinset,
      fun s hs σ cσ hσ u v a b huv ha hb => ?_⟩
    let t : X.PointwiseFixingSubgroup B := ⟨s, mem_Fx_iff_forall_apply_eq.2 fun x hx => hs x (by simp [hx])⟩
    have e : ⇑σ = (X.res s • ·) := UniformSpace.Completion.ext cσ (galoisExtendCompletion_continuous _) fun a =>
      (hσ a _ (c_res_eq_apply_c s a).symm).trans (padicAbsGalois_smul_coe _ a).symm
    have k := (hU (π t) trivial (hC t (mem_Fx_iff_forall_apply_eq.2 fun x hx => hs x (by simp [hx]))) a a.2).2
    rw [pow_zero, one_mul, (h1 t).1, ← ha, ← h3 t u v huv, ha, hb] at k
    rw [e]; exact k
  · obtain ⟨U, hU⟩ := exists_openSubgroup_kappa_mapsTo Z O
    refine ⟨⟨continuousOn_const, continuousOn_iff_continuous_domRestrict.2 c, rfl, fun u hu v hv => ⟨by simp, by simpa using a ⟨u, hu⟩ ⟨v, hv⟩⟩⟩,
      U ⊓ ⟨((X.PointwiseFixingSubgroup S).subgroupOf _).map π, (h2 _).2 ⟨S, S.finite_toSet, fun s hs => ⟨s, hs, rfl⟩⟩⟩, ?_⟩
    rintro _ - ⟨k, s, hs', rfl⟩ q hq
    obtain ⟨u, rfl⟩ := hs q
    obtain ⟨v, hv⟩ := exists_geometric_conj_ringEquiv s.1.toRingEquiv (h1 s).2 u
    refine ⟨hU _ k _ hq, ?_⟩
    rw [pow_zero, one_mul, (h1 s).1]
    exact H s (mem_Fx_iff_forall_apply_eq.1 hs') (MulSemiringAction.toRingHom _ _ (X.res s)) (galoisExtendCompletion_continuous _)
      (fun x y e => (padicAbsGalois_smul_coe _ x).trans (congrArg _ (X.c.injective ((c_res_eq_apply_c _ x).trans e)))) u v ⟨_, hq⟩ ⟨_, hU _ k _ hq⟩ hv rfl (h3 s u v hv)
theorem ar_top_of_compatible (S : NodalCurveWithGroup p Y.Q Y.g) (i : X.Ω ≃ₐ[Qb p] S.X.Ω) (k : S.k = 0) (i1 : ∀ x, i x ∈ S.M 0 ↔ x ∈ M)
    (i2 : ∀ (u : ProPGrothendieck.Ge M) (s : S.X.Au), (∀ x, s (i x) = i (u.1 x)) → S.π 0 s = h u) : Z.IsVertexArithmeticGroupNearOne ⊤ S := by
  intro w U
  obtain rfl : w = 0 := Fin.ext (by have := (weightCriterion_tw_holds p Y S k).1; have := w.2; simp only [Fin.val_zero]; omega)
  obtain ⟨C, fC, hC⟩ := (h2 U).1 U.isOpen
  refine ⟨i '' (B ∪ C), (fB.union fC).image _, fun s hs => ?_⟩
  obtain ⟨t, ht, hr⟩ := exists_aut_conj_res_eq i s
  have f : t ∈ X.PointwiseFixingSubgroup (B ∪ C) := mem_Fx_iff_forall_apply_eq.2 fun x hx => i.injective ((ht x).trans (mem_Fx_iff_forall_apply_eq.1 hs _ ⟨x, hx, rfl⟩))
  let t' : X.PointwiseFixingSubgroup B := ⟨t, Fx_le_Fx_of_subset Set.subset_union_left f⟩
  refine ⟨π t', trivial, hC t' (Fx_le_Fx_of_subset Set.subset_union_right f), (h1 t').1.trans hr, fun γ hγ => ?_⟩
  obtain ⟨δ, hδ, -⟩ := exists_aut_conj_res_eq i γ
  obtain ⟨u, hu⟩ := exists_geometric_eq_ringEquiv_of_fixes (M := M) δ.toRingEquiv fun x hx => i.injective ((hδ x).trans (mem_Fx_iff_forall_apply_eq.1 hγ _ ((i1 x).2 hx)))
  obtain ⟨v, hv⟩ := exists_geometric_conj_ringEquiv t.toRingEquiv (h1 t').2 u
  have e : ∀ x, γ (i x) = i (u.1 x) := fun x => (hδ x).symm.trans (congrArg i (hu x).symm)
  have e' : ∀ x, (s * γ * s⁻¹) (i x) = i (v.1 x) := t.surjective.forall.2 fun x => by
    rw [ht, ← AlgEquiv.mul_apply, inv_mul_cancel_right, AlgEquiv.mul_apply, e, ← ht]
    exact congrArg i (hv x).symm
  refine ⟨mem_Fx_iff_forall_apply_eq.2 (i.surjective.forall.2 fun x hx => (e' x).trans (congrArg i (v.1.commutes ⟨x, (i1 x).1 hx⟩))), ?_⟩
  rw [i2 u γ e, i2 v _ e']
  exact h3 t' u v hv
end
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem tl_of_t0_t1_t2 : T0 → T1 → T2 → ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion := by
  intro t0 t1 t2 p _ Ω Q _ _ _ _ _ _ _ _ _ g a b M M' h h' hp hs G G'
  have := G.1.2.2.2.1
  obtain ⟨_, _, hP⟩ := compact_totallyDisconnected_proP_of_qt M (C := ∅) ⟨G.2.1, G.2.2.1, G.2.2.2.ge, G.2.2.2 ▸ normal_map_Nu M ∅ p⟩
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  have hd : Algebra.trdeg (Qb p) Ω = 1 := by rw [← trdeg_add_eq (Qb p) M (A := Ω), G.1.2.1, trdeg_eq_zero (R := M), add_zero]
  let X : ClosedCurveField p := { Ω := Ω, dim := hd, ζ := ζ, ep := hζ }
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := exists_index_openSubgroup_eq_pow_of_proP Fact.out hP, sf := hs }
  refine ⟨fun H => ?_, fun ⟨θ, h1, h2⟩ O => (hodgeTateWeightZeroPart_le_of_curve_iso (X := X) h h' θ h1 h2 _).antisymm (hodgeTateWeightZeroPart_le_of_curve_iso (X := X) h' h θ.symm
    (fun x => (h1 _).symm.trans (by rw [θ.apply_symm_apply])) (fun u u' e => (h2 u' u fun x => θ.symm.injective ?_).symm) _)⟩
  swap
  · rw [θ.symm_apply_apply]
    exact (e _).symm.trans (congrArg u.1 (θ.symm_apply_apply x))
  have : Algebra.IsAlgebraic ℚ SeriesGrowthTranscendence.Ab := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra SeriesGrowthTranscendence.Ab ℂ_[p] := (IsAlgClosed.lift : SeriesGrowthTranscendence.Ab →ₐ[ℚ] ℂ_[p]).toRingHom.toAlgebra
  obtain ⟨S, i, k, i1, i2⟩ := t0 p Y X M h G
  obtain ⟨S', j, k', j1, j2⟩ := t0 p Y X M' h' G'
  obtain ⟨Z, B, π, fB, ex, cf, -, h1, h2, h3⟩ := t1 p Y X M h G
  obtain ⟨Z', B', π', fB', ex', cf', -, h1', h2', h3'⟩ := t1 p Y X M' h' G'
  have F : ∀ (Z : Ac Y) S, Z.IsExactOpenImage → Z.ExistsTowerActedOn ⊤ → Z.IsVertexArithmeticGroupNearOne ⊤ S → ∀ O n (x : Ix n → _), Y.IsSurfaceSystemOf O x → _ := fun Z S ex cf ar O n x sy =>
    have w := weightCriterion_cw_holds p Y Z ⊤ (lo_top_of_ex ex) cf
    weightCriterion_fl_of_ht_fb_hf padicSimpson_ht fb_holds₃ fieldNaturality_holds p Y Z ⊤ (lo_top_of_ex ex) O n x S sy w.1 ⟨⊤, fun e he _ => w.2.2 e he⟩ ar
  have W : ∀ N : OpenSubgroup Y.Q, Z.WeightHomSpan₂ ⊤ N 0 = Z'.WeightHomSpan₂ ⊤ N 0 := fun N =>
    (wk_zero_eq_comap_fz fB h1 h2 h3 G.2.2.1 N).trans ((congrArg _ (H N)).trans (wk_zero_eq_comap_fz fB' h1' h2' h3' G'.2.2.1 N).symm)
  obtain ⟨θ, e1, e2⟩ := t2 p Y S S' k k' fun O n x sy => by
    have f := F Z S ex cf (ar_top_of_compatible fB h1 h2 h3 S i k i1 i2) O n x sy
    have f' := F Z' S' ex' cf' (ar_top_of_compatible fB' h1' h2' h3' S' j k' j1 j2) O n x sy
    refine ⟨f.2, fun m z hz => ?_⟩
    rw [f.1 m z hz, f'.1 m z hz]
    simp only [Ac.W0, W]
  refine ⟨(j.trans θ).trans i.symm, fun x => (i1 _).symm.trans ?_, fun u u' e => ?_⟩
  · rw [← j1, ← e1]
    exact iff_of_eq (congrArg _ (i.apply_symm_apply _))
  have K : ∀ (M : IntermediateField (Qb p) X.Ω) (S : NodalCurveWithGroup p Y.Q Y.g) (i : X.Ω ≃ₐ[Qb p] S.X.Ω), (∀ x, i x ∈ S.M 0 ↔ x ∈ M) → ∀ u : ProPGrothendieck.Ge M,
      ∃ s ∈ S.X.PointwiseFixingSubgroup (S.M 0), ∀ x, s (i x) = i (u.1 x) := fun M S i i1 u => by
    obtain ⟨s, hs, -⟩ := exists_aut_conj_res_eq i.symm ((u.1.restrictScalars (Qb p)).restrictScalars ℚ_[p])
    have e : ∀ x, s (i x) = i (u.1 x) := fun x => i.symm.injective (by rw [hs, i.symm_apply_apply, i.symm_apply_apply]; rfl)
    exact ⟨s, mem_Fx_iff_forall_apply_eq.2 (i.surjective.forall.2 fun x hx => (e x).trans (congrArg i (u.1.commutes ⟨x, (i1 x).1 hx⟩))), e⟩
  obtain ⟨s, s1, s2⟩ := K M S i i1 u
  obtain ⟨t, t1, t2⟩ := K M' S' j j1 u'
  refine (i2 u s s2).symm.trans ((e2 s s1 t t1 (j.surjective.forall.2 fun x => ?_)).trans (j2 u' t t2))
  rw [t2, ← i.apply_symm_apply (θ (j x)), s2]
  exact (congrArg i (e x)).trans (i.apply_symm_apply _)
end ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
