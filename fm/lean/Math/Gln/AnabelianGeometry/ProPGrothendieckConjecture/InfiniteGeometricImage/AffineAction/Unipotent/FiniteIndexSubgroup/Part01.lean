import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.GroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Steps.Part01

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Filter Topology Matrix IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.IR ProPGrothendieck.IR.SingleIrreducibleLayer ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.F
theorem g1_mono {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {M M' : ∀ n, (E →* Matrix (Fin n) (Fin n) ℚ_[p]) → Prop} (h : ∀ n μ, M' n μ → M n μ) (w : PositiveAndGeneralWeights p M) : PositiveAndGeneralWeights p M' :=
  ⟨w.1.imp fun _ => Exists.imp fun _ a n μ m => a n μ (h n μ m), fun n μ P u e a => w.2 n μ P u e fun i => ⟨h _ _ (a i).1, (a i).2⟩⟩
theorem g1_zero (p : ℕ) [Fact p.Prime] : (0 : ℂ_[p]) ∈ rt (1 : Matrix (Fin 1) (Fin 1) ℚ_[p]) := by
  have e : lm p (SurfaceGroupOuterActions.bc (1 : Matrix (Fin 1) (Fin 1) ℚ_[p])) = 0 := by
    rw [show SurfaceGroupOuterActions.bc (1 : Matrix (Fin 1) (Fin 1) ℚ_[p]) = 1 from Matrix.map_one _ (map_zero _) (map_one _)]
    exact (tendsto_const_nhds.congr fun k => by simp).limUnder_eq
  rw [rt, e, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
  simp [Matrix.charpoly_zero]
theorem g1_b (lg : ∀ (p : ℕ) [Fact p.Prime], ∃ f : ℤ_[p]ˣ →* Multiplicative ℤ_[p], Continuous f ∧ ∀ u, f u = 1 ↔ IsOfFinOrder u) (wt : RepresentationWeightStatement) {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
    {K Ω E C : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {A : Finset Ω} [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω] [Group E] [Group C] [TopologicalSpace C] [MeasureValuedCocycles.Pf C] (pt : IsFiniteOverPurelyTranscendental₂ K) (td : Algebra.trdeg K Ω = 1)
    {L : C →* MulAut Y.Q} {J : Y.Q →* C} {η : C →* ℤ_[p]ˣ} {U : OpenSubgroup C} (tor : ∀ u : ℤ_[p]ˣ, IsOfFinOrder u → u ^ (p - 1) = 1) (li : Function.Injective L) (LJ : ∀ q, L (J q) = MulAut.conj q) (cJ : Continuous J) (cη : Continuous η)
    (hη : ∀ u v, SingleIrreducibleLayer.MapActsOnSecondHomologyBy p Y.a Y.b (L u) v ↔ η u = v) (iJ : Function.Injective J) (hU : ∀ q, ∀ u ∈ U, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (L (J q * u))) (δ : E →* C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) (cΔ : IsClosed (Set.range δ)) (dj : ∀ q, (J q, 1) ∈ δ.range)
    (N : Subgroup _) (c0 : IsClosed (N : Set (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)))) (nN : ∀ x, x ∈ N ↔ ∀ d ∈ δ.range, x * d * x⁻¹ ∈ δ.range)
    (o1 : IsOpen (N.map (.snd C _) : Set (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))) (ge : δ.range.map (.snd C _) = Ge _)
    (ie : ∀ d ∈ δ.range, S.IsInertiaAtClosedPoint A d.2 → ∃ q, J q = d.1) {G} (rg : G = δ.range.map (L.comp (.fst C _))) : ∃ (Z : Ac Y) (D : Subgroup Z.E) (u : _), IsClosedNormalCharacterKernelData D u ∧ D.map Z.κ ≤ G ∧ (D.map Z.κ).relIndex G ≠ 0 := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  have : MeasureValuedCocycles.Pf (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω) := {}
  let W : Subgroup (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) := (η.comp (.fst C (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))).ker
  have cW : IsClosed (W : Set (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))) := isClosed_eq (cη.comp continuous_fst) continuous_const
  have dN : δ.range ≤ N := fun x u => (nN x).2 fun d m => mul_mem (mul_mem u m) (inv_mem u)
  have ηJ : ∀ q, η (J q) = 1 := fun q => (hη _ _).1 fun l m _ _ => by simp [LJ, om]
  have mi : ∀ {B : Type} [Group B] (f : C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω) →* B) {H H' : Subgroup (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))}, H.relIndex H' ≠ 0 → (H.map f).relIndex (H'.map f) ≠ 0 := fun f _ _ i z =>
    i (Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map f _) ((Subgroup.relIndex_comap _ f _).trans z))
  have ov : ∀ H ≤ N, IsOpen (H.map (.snd C _) : Set (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) → ∀ R : Subgroup (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)), R.Normal → IsClosed (R : Set (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))) → (δ.range ⊓ R ⊓ H).relIndex δ.range ≠ 0 →
      S.HasOpenGeometricImage A ((MonoidHom.snd C _).comp H.subtype) ((δ.range ⊓ R).subgroupOf H) := fun H l o R nR cR i =>
    ⟨continuous_snd.comp continuous_subtype_val, by rwa [MonoidHom.range_comp, Subgroup.range_subtype], (cΔ.inter cR).preimage continuous_subtype_val, ⟨fun d m x => ⟨(nN _).1 (l x.2) _ m.1, nR.conj_mem _ m.2 _⟩⟩, by
      rw [← Subgroup.map_map, Subgroup.subgroupOf_map_subtype, ← ge]; exact ⟨Subgroup.map_mono (inf_le_left.trans inf_le_left), mi _ i⟩⟩
  have pf : ∀ H : Subgroup (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)), IsClosed (H : Set (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))) → MeasureValuedCocycles.Pf H := fun H c => have := isCompact_iff_compactSpace.1 c.isCompact; {}
  have fin : ∀ e, η (δ e).1 ^ (p - 1) = 1 := fun e => tor _ (by_contra fun z => by
    obtain ⟨l, cl, hl⟩ := lg p
    have := pf N c0
    obtain ⟨⟨s, φ, h⟩, -⟩ := wt p K Ω N A _ _ Y.odd pt td (ov N le_rfl o1 ⊤ inferInstance isClosed_univ (by rw [inf_top_eq, Subgroup.inf_relIndex_left, Subgroup.relIndex_eq_one.2 dN]; exact one_ne_zero))
    have h1 := h 1 1 ⟨⟨continuous_const, ⟨⊤, inferInstanceAs (⊤ : Subgroup N).Normal⟩,
      fun x _ => (l (η x.1.1)).toAdd, (continuous_pi fun _ => continuous_subtype_val.comp (cl.comp (cη.comp (continuous_fst.comp continuous_subtype_val)))).continuousOn, ?_,
      fun d m => ⟨fun _ _ => funext fun _ => by simp, fun _ => funext fun _ => by simp, fun t => funext fun _ => (ie _ m.1.1 t).elim fun q u => by simp [show η d.1.1 = 1 from (congrArg η u).symm.trans (ηJ q)]⟩⟩,
      fun _ => by simp⟩ 0 (g1_zero p)
    · rw [map_zero] at h1
      exact absurd h1 (by norm_num)
    refine eq_top_iff.2 fun v _ => ?_
    have n : ((l (η (δ e).1)).toAdd : ℚ_[p]) ≠ 0 := fun t => z ((hl _).1 (Subtype.ext t))
    rw [show v = (v 0 / _) • fun _ => ((l (η (δ e).1)).toAdd : ℚ_[p]) from funext fun i => by rw [Subsingleton.elim i 0]; exact (div_mul_cancel₀ _ n).symm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨δ e, dN ⟨e, rfl⟩⟩, ⟨⟨⟨e, rfl⟩, trivial⟩, trivial⟩, rfl⟩))
  have JL : ∀ e q, J (L e q) = e * J q * e⁻¹ := fun e q => li (by ext; simp [LJ])
  have : J.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ e; exact ⟨_, JL e q⟩⟩
  let V := (J.range ⊔ U.toSubgroup).comap (MonoidHom.fst C (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))
  have oV : IsOpen (V : Set (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))) := (Subgroup.isOpen_mono le_sup_right U.isOpen).preimage continuous_fst
  have iV : ∀ H, V.relIndex H ≠ 0 := fun H z => have := V.quotient_finite_of_isOpen oV; V.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero z)
  have cH : IsClosed ((N ⊓ V :) : Set (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))) := c0.inter (V.isClosed_of_isOpen oV)
  have iW : W.relIndex δ.range ≠ 0 := fun z => by
    have : NeZero (p - 1) := ⟨by have := hp.out.two_le; omega⟩
    rw [← Subgroup.index_comap] at z
    have := (congrArg Subgroup.index (MonoidHom.comap_ker (η.comp (.fst C (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))) δ)).symm.trans z
    rw [Subgroup.index_ker] at this
    exact Nat.card_ne_zero.2 ⟨inferInstance, .of_injective _ (Subgroup.inclusion_injective (K := rootsOfUnity (p - 1) ℤ_[p]) (by rintro _ ⟨e, rfl⟩; exact fin e))⟩ this
  have iH : (δ.range ⊓ W ⊓ (N ⊓ V)).relIndex δ.range ≠ 0 := Subgroup.relIndex_inf_ne_zero (by rwa [Subgroup.inf_relIndex_left])
    (Subgroup.relIndex_inf_ne_zero (by simp [Subgroup.relIndex_eq_one.2 dN]) (iV _))
  have o := ov _ inf_le_left (by
    have := Subgroup.quotient_finite_of_isOpen _ o1
    have : ((N ⊓ V).map (.snd C _)).FiniteIndex := ⟨by
      rw [← Subgroup.relIndex_top_right]
      exact Subgroup.relIndex_ne_zero_trans (mi _ (by rw [Subgroup.inf_relIndex_left]; exact iV _)) (by rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite)⟩
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (cH.isCompact.image continuous_snd).isClosed) W inferInstance cW iH
  have := pf _ cH
  let Z : Ac Y := { E := ↥(N ⊓ V), j := (J.prod 1).codRestrict _ fun q => ⟨dN (dj q), Subgroup.mem_sup_left ⟨q, rfl⟩⟩, κ := (L.comp (.fst C (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))).comp (Subgroup.subtype _), pr := 1
                    con := ⟨(cJ.prodMk continuous_const).subtype_mk _, fun _ _ e => iJ (congrArg (·.1.1) e), continuous_const⟩, inn := fun e q => ⟨Subtype.ext (Prod.ext (JL _ _) (show 1 = e.1.2 * 1 * e.1.2⁻¹ by simp)), rfl⟩ }
  have bm : ∀ {n μ}, S.IsOuterHomologyQuotient (n := n) (Z := Z) ((δ.range ⊓ W).subgroupOf _) μ → S.IsCoverHomologyQuotient A ((MonoidHom.snd C _).comp (Subgroup.subtype _)) ((δ.range ⊓ W).subgroupOf _) μ := fun ⟨c, P, f, u, v, w⟩ =>
    ⟨c, P, f, u, v, fun d m => ⟨(w d m).1, (w d m).2.1, fun t => (w d m).2.2 ((ie _ m.1.1 t).imp fun q e => (LJ q).symm.trans (congrArg L e))⟩⟩
  have sm : ∀ e, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) := fun e => by
    obtain ⟨_, ⟨q, rfl⟩, u, m, t⟩ := Subgroup.mem_sup_of_normal_left.1 e.2.2
    exact (congrArg L t ▸ hU q u m :)
  have := o.2.2.2.1
  refine ⟨Z, (δ.range ⊓ W).subgroupOf _, (η.comp (.fst C (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))).comp (Subgroup.subtype _), ⟨o.2.2.1, this, by rintro _ ⟨q, rfl⟩; exact ⟨dj q, ηJ q⟩, fun d m => m.2,
    cη.comp (continuous_fst.comp continuous_subtype_val), fun e => ⟨sm e, (sm e).1, (hη _ _).2 rfl⟩,
    g1_mono (fun n μ h => ⟨bm h, fun e => S.g1_lim h (sm e)⟩) (wt p K Ω _ A _ _ Y.odd pt td o)⟩, ?_⟩
  rw [← Subgroup.map_map, Subgroup.subgroupOf_map_subtype, rg]
  exact ⟨Subgroup.map_mono (inf_le_left.trans inf_le_left), mi _ iH⟩
end ProPGrothendieck.SO.A.U
