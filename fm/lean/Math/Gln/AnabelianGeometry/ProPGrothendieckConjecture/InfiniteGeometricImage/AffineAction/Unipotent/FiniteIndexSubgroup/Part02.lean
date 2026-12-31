import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.HomologyQuotientStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.FiniteIndexSubgroup.Part01

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Filter Topology Matrix IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.IR ProPGrothendieck.IR.SingleIrreducibleLayer ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.F
theorem exists_prime_pow_mem_open_subgroup {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {e : Z.E} (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) (U : Subgroup Z.E) (oU : IsOpen (U : Set Z.E)) (h : Z.κ.ker ≤ U) : ∃ k : ℕ, e ^ p ^ k ∈ U := by
  obtain ⟨x, -, a⟩ := isCompact_univ.ultrafilter_le_nhds ((Ultrafilter.of atTop).map fun i : ℕ => e ^ p ^ i) (by simp)
  have t : Tendsto (fun i : ℕ => e ^ p ^ i) ((Ultrafilter.of atTop : Ultrafilter ℕ) : Filter ℕ) (𝓝 x) := a
  have k : Z.κ x = 1 := MulEquiv.ext fun y => tendsto_nhds_unique ((((F.k_con Z).comp (.prodMk_left y)).tendsto x).comp t) (((tendsto_aut_pow_apply (fun N o _ => Y.pro ⟨N, o⟩) Y.sf s y).mono_left (Ultrafilter.of_le _)).congr fun i => by simp)
  exact (t.eventually_mem (oU.mem_nhds (h k))).exists
theorem g1_in {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) : (In Y).Normal := ⟨by
  rintro _ ⟨q, rfl⟩ g
  exact ⟨g q, MulEquiv.ext fun x => by simp⟩⟩
theorem g1_c (lg : ∀ (p : ℕ) [Fact p.Prime], ∃ f : ℤ_[p]ˣ →* Multiplicative ℤ_[p], Continuous f ∧ ∀ u, f u = 1 ↔ IsOfFinOrder u) (wr : QuotientUnramifiedProP) {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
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
  have JL : ∀ e q, J (L e q) = e * J q * e⁻¹ := fun e q => li (by ext; simp [LJ])
  have : J.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ e; exact ⟨_, JL e q⟩⟩
  let V := (J.range ⊔ U.toSubgroup).comap (MonoidHom.fst C (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))
  have oV : IsOpen (V : Set (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))) := (Subgroup.isOpen_mono le_sup_right U.isOpen).preimage continuous_fst
  have iV : ∀ H, V.relIndex H ≠ 0 := fun H z => have := V.quotient_finite_of_isOpen oV; V.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero z)
  have cH : IsClosed ((N ⊓ V :) : Set (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))) := c0.inter (V.isClosed_of_isOpen oV)
  have iN : (N ⊓ V).relIndex δ.range ≠ 0 := Subgroup.relIndex_inf_ne_zero (by rw [Subgroup.relIndex_eq_one.2 dN]; exact one_ne_zero) (iV _)
  have oH : IsOpen ((N ⊓ V).map (.snd C _) : Set (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) := by
    have := Subgroup.quotient_finite_of_isOpen _ o1
    have : ((N ⊓ V).map (.snd C _)).FiniteIndex := ⟨by
      rw [← Subgroup.relIndex_top_right]
      exact Subgroup.relIndex_ne_zero_trans (mi _ (by rw [Subgroup.inf_relIndex_left]; exact iV _)) (by rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite)⟩
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (cH.isCompact.image continuous_snd).isClosed
  have : MeasureValuedCocycles.Pf ↥(N ⊓ V) := have := isCompact_iff_compactSpace.1 cH.isCompact; {}
  let Z : Ac Y := { E := ↥(N ⊓ V), j := (J.prod 1).codRestrict _ fun q => ⟨dN (dj q), Subgroup.mem_sup_left ⟨q, rfl⟩⟩, κ := (L.comp (.fst C (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))).comp (Subgroup.subtype _), pr := 1
                    con := ⟨(cJ.prodMk continuous_const).subtype_mk _, fun _ _ e => iJ (congrArg (·.1.1) e), continuous_const⟩, inn := fun e q => ⟨Subtype.ext (Prod.ext (JL _ _) (show 1 = e.1.2 * 1 * e.1.2⁻¹ by simp)), rfl⟩ }
  have sm : ∀ e, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) := fun e => by
    obtain ⟨_, ⟨q, rfl⟩, u, m, t⟩ := Subgroup.mem_sup_of_normal_left.1 e.2.2
    exact (congrArg L t ▸ hU q u m :)
  have := g1_in Y
  have mR : ∀ e : Z.E, e ∈ (In Y).comap Z.κ ↔ ∃ q, J q = e.1.1 := fun e => exists_congr fun q => ⟨fun t => li ((LJ q).trans t), fun t => (LJ q).symm.trans (congrArg L t)⟩
  have cR : IsClosed (((In Y).comap Z.κ : Subgroup Z.E) : Set Z.E) := by
    have := ((isCompact_range cJ).isClosed.preimage (continuous_fst.comp (continuous_subtype_val (p := fun x => x ∈ N ⊓ V))))
    exact (Set.ext fun e => (mR e).trans Iff.rfl : (((In Y).comap Z.κ : Subgroup Z.E) : Set Z.E) = _) ▸ this
  have ww : ∀ R : Subgroup (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)), R.Normal → IsClosed (R : Set (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))) → (δ.range ⊓ R ⊓ (N ⊓ V)).relIndex δ.range ≠ 0 → PositiveAndGeneralWeights p (IsOpenHomologyQuotient (E := Z.E) ((δ.range ⊓ R).subgroupOf _) ((In Y).comap Z.κ)) := fun R nR c i =>
    wr p K Ω _ A _ _ Y.odd pt td (ov _ inf_le_left oH R nR c i) _ inferInstance cR fun d m => ⟨fun t => (mR d).2 (ie _ m.1 t), fun O l => exists_prime_pow_mem_open_subgroup (sm d) O.toSubgroup O.isOpen' fun x t => l (show Z.κ x ∈ In Y from t ▸ one_mem _)⟩
  have fin : ∀ d ∈ δ.range ⊓ V, η d.1 ^ (p - 1) = 1 := fun d md => tor _ (by_contra fun z => by
    obtain ⟨l, cl, hl⟩ := lg p
    obtain ⟨⟨s, φ, h⟩, -⟩ := ww ⊤ inferInstance isClosed_univ (by rwa [inf_top_eq, Subgroup.inf_relIndex_left])
    have h1 := h 1 1 ⟨⟨continuous_const, ⟨⊤, inferInstanceAs (⊤ : Subgroup Z.E).Normal⟩,
      fun x _ => (l (η x.1.1)).toAdd, (continuous_pi fun _ => continuous_subtype_val.comp (cl.comp (cη.comp (continuous_fst.comp continuous_subtype_val)))).continuousOn, ?_,
      fun d _ => ⟨fun d' _ => funext fun _ => by
        show ((l (η (d.1.1 * d'.1.1))).toAdd : ℚ_[p]) = (l (η d.1.1)).toAdd + (l (η d'.1.1)).toAdd
        simp, fun e => funext fun _ => by
        show ((l (η (e.1.1 * d.1.1 * e.1.1⁻¹))).toAdd : ℚ_[p]) = ((1 : Matrix (Fin 1) (Fin 1) ℚ_[p]) *ᵥ fun _ => ((l (η d.1.1)).toAdd : ℚ_[p])) _
        simp, fun t => funext fun _ => ((mR d).1 t).elim fun q u => by simp [show η d.1.1 = 1 from (congrArg η u).symm.trans (ηJ q)]⟩⟩,
      fun _ => by simp⟩ 0 (g1_zero p)
    · rw [map_zero] at h1
      exact absurd h1 (by norm_num)
    refine eq_top_iff.2 fun v _ => ?_
    have n : ((l (η d.1)).toAdd : ℚ_[p]) ≠ 0 := fun t => z ((hl _).1 (Subtype.ext t))
    rw [show v = (v 0 / _) • fun _ => ((l (η d.1)).toAdd : ℚ_[p]) from funext fun i => by rw [Subsingleton.elim i 0]; exact (div_mul_cancel₀ _ n).symm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨d, dN md.1, md.2⟩, ⟨⟨md.1, trivial⟩, trivial⟩, rfl⟩))
  have iW : W.relIndex δ.range ≠ 0 := Subgroup.relIndex_ne_zero_trans (K := δ.range ⊓ V) (fun z => by
    have : NeZero (p - 1) := ⟨by have := hp.out.two_le; omega⟩
    have := (congrArg Subgroup.index (MonoidHom.comap_ker (η.comp (.fst C (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))) (δ.range ⊓ V).subtype)).symm.trans z
    rw [Subgroup.index_ker] at this
    exact Nat.card_ne_zero.2 ⟨inferInstance, .of_injective _ (Subgroup.inclusion_injective (K := rootsOfUnity (p - 1) ℤ_[p]) (by rintro _ ⟨e, rfl⟩; exact fin _ e.2))⟩ this) (by rw [Subgroup.inf_relIndex_left]; exact iV _)
  have iH : (δ.range ⊓ W ⊓ (N ⊓ V)).relIndex δ.range ≠ 0 := Subgroup.relIndex_inf_ne_zero (by rwa [Subgroup.inf_relIndex_left]) iN
  have o := ov _ inf_le_left oH W inferInstance cW iH
  have := o.2.2.2.1
  refine ⟨Z, (δ.range ⊓ W).subgroupOf _, (η.comp (.fst C (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))).comp (Subgroup.subtype _), ⟨o.2.2.1, this, by rintro _ ⟨q, rfl⟩; exact ⟨dj q, ηJ q⟩, fun d m => m.2,
    cη.comp (continuous_fst.comp continuous_subtype_val), fun e => ⟨sm e, (sm e).1, (hη _ _).2 rfl⟩,
    g1_mono (fun n μ h => ⟨h, fun e => S.g1_lim h (sm e)⟩) (ww W inferInstance cW iH)⟩, ?_⟩
  rw [← Subgroup.map_map, Subgroup.subgroupOf_map_subtype, rg]
  exact ⟨Subgroup.map_mono (inf_le_left.trans inf_le_left), mi _ iH⟩
end ProPGrothendieck.SO.A.U
