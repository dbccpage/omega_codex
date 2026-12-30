import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Reduction.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleBaseCase

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open Filter Topology ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace ProPGrothendieck.SO.C Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem exists_induced_action_on_quotient {Q D E : Type} [Group Q] [TopologicalSpace Q] [MeasureValuedCocycles.Pf Q] [Group D] [TopologicalSpace D] [MeasureValuedCocycles.Pf D] [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] {α : E →* MulAut Q} (c : Continuous fun z : E × Q => α z.1 z.2) {A : Subgroup Q} (cA : IsClosed (A : Set Q))
    {r : A →* D} (cr : Continuous r) (sr : Function.Surjective r) : ∃ (Γ : Subgroup E) (κ : Γ →* MulAut D), IsClosed (Γ : Set E) ∧ (Continuous fun z : Γ × D => κ z.1 z.2) ∧ (∀ (e : Γ) (x : A), ∃ h, κ e (r x) = r ⟨α e x, h⟩) ∧
      ∀ e (k : MulAut D), (∀ x : A, α e⁻¹ x ∈ A ∧ ∃ h, k (r x) = r ⟨α e x, h⟩) → ∃ h, κ ⟨e, h⟩ = k := by
  have S : ∀ B : Subgroup Q, IsClosed (B : Set Q) → ∃ T : Subgroup E, IsClosed (T : Set E) ∧ ∀ e, e ∈ T ↔ ∀ x ∈ B, α e x ∈ B ∧ α e⁻¹ x ∈ B := fun B b =>
    ⟨⟨⟨⟨{e | ∀ x ∈ B, α e x ∈ B ∧ α e⁻¹ x ∈ B}, fun u v x m => by simpa using And.intro (u _ (v x m).1).1 (v _ (u x m).2).2⟩, fun x m => by rw [inv_one, map_one]; exact ⟨m, m⟩⟩, fun u x m => by simpa using (u x m).symm⟩, show IsClosed {e | ∀ x ∈ (B : Set Q), α e x ∈ B ∧ α e⁻¹ x ∈ B} by
      simpa only [Set.iInter_setOf] using isClosed_biInter fun x (_ : x ∈ B) => show IsClosed {e | α e x ∈ B ∧ α e⁻¹ x ∈ B} from (b.preimage (c.comp (.prodMk_left x))).inter (b.preimage (c.comp (continuous_inv.prodMk continuous_const))), fun _ => .rfl⟩
  obtain ⟨T, t1, t2⟩ := S A cA
  obtain ⟨U, u1, u2⟩ := S (r.ker.map A.subtype) (cA.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage cr))
  have mk : ∀ x : A, x.1 ∈ r.ker.map A.subtype ↔ r x = 1 := fun x => Subgroup.mem_map_iff_mem A.subtype_injective
  choose f hf using fun e : ↥(T ⊓ U) => show ∃ f : D →* D, ∀ x : A, f (r x) = r ⟨α e x, ((t2 _).1 e.2.1 _ x.2).1⟩ from
    ⟨r.liftOfSurjective sr ⟨r.comp (((α e).toMonoidHom.comp A.subtype).codRestrict A fun x => ((t2 _).1 e.2.1 _ x.2).1), fun x m => (mk _).1 ((u2 _).1 e.2.2 _ ((mk x).2 m)).1⟩, fun x => r.liftOfRightInverse_comp_apply _ _ _ x⟩
  have m : ∀ e e' y, f (e * e') y = f e (f e' y) := fun e e' => sr.forall.2 fun x => by simp [hf]
  have o : ∀ y, f 1 y = y := sr.forall.2 fun x => by simp [hf]
  have := isCompact_iff_compactSpace.1 cA.isCompact
  have : CompactSpace ↥(T ⊓ U) := isCompact_iff_compactSpace.1 (t1.inter u1).isCompact
  have q : Continuous (Prod.map (id : ↥(T ⊓ U) → _) r) := continuous_id.prodMap cr
  refine ⟨T ⊓ U, .mk' (fun e => ⟨⟨f e, f e⁻¹, fun y => by simp [← m, o], fun y => by simp [← m, o]⟩, map_mul _⟩) fun _ _ => MulEquiv.ext (m _ _), t1.inter u1, (q.isClosedMap.isQuotientMap q (Function.surjective_id.prodMap sr)).continuous_iff.2
    ((cr.comp ((c.comp (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _)).congr fun z => (hf z.1 z.2).symm), fun e x => ⟨_, hf e x⟩, fun e k h => ⟨⟨(t2 e).2 fun x m => ⟨(h ⟨x, m⟩).2.1, (h ⟨x, m⟩).1⟩, (u2 e).2 ?_⟩,
      MulEquiv.ext (sr.forall.2 fun x => (hf _ x).trans (h x).2.2.symm)⟩⟩
  rintro _ ⟨x, m : r x = 1, rfl⟩
  exact ⟨(mk ⟨_, (h x).2.1⟩).2 (by rw [← (h x).2.2, m, map_one]), (mk ⟨_, (h x).1⟩).2 (k.injective (by simp [(h _).2.2, m]))⟩
theorem actionNotSoluble_of_completeCurveLocalGroup (br : CurvesOfLayer) (dp : V.SecondGraphReductionStatement) (cl : V.LevelsConjugatesClasses) (xz : V.GraphClassExtensionByZero) (kj : CurvesOverTowers.ForallCurvesWithCusps fun _ _ _ A => CurvesOverTowers.K.ProPQuotientKernel₂ A ≤ A.J) (fq : CompleteCurveLocalGroup) (gs : IrreducibleMotivesCurve.IrreducibleImpliesNotSoluble) : IrreducibleMotivesCurve.ActionNotSoluble := by
  intro p hp Y k G k0 gd rg K Ω E _ _ _ _ _ _ _ _ X ι α a1 a2 hα lc
  have c := OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding (j := X.j.toMonoidHom) X.j.continuous X.inj hα
  have mv : ∀ O : Subgroup Y.Q, O ⊓ G.D 0 ∈ LayerVertexGroups G O := fun O => ⟨0, 1, congrArg _ (by ext; simp)⟩
  obtain ⟨O, dp⟩ := dp p Y k G k0 gd rg K Ω E X ι α a1 a2 hα lc
  obtain ⟨F, W, h, cu⟩ := br p Y k G k0 gd rg K Ω E X ι α a1 a2 hα lc O _ (mv _)
  obtain ⟨Z, C, c1, c2, c3, c4, c5, c6⟩ := fq p F Y.odd W (dp O le_rfl _ (mv _) F W h cu).2
  replace cl := (cl p Y k G k0 gd rg K Ω E X ι α a1 a2 hα lc F W h _ cu).2.2.1
  have cA : IsClosed (↑(O.toSubgroup ⊓ G.D 0) : Set Y.Q) := O.isClosed.inter (gd.1.1 0).1
  obtain ⟨-, u1, u2, -, u3, u4⟩ := cu
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have : MeasureValuedCocycles.Pf Z.Q := {}
  let h' : W.J →* ↥(O.toSubgroup ⊓ G.D 0) := .mk' (fun s => ⟨h s, u2.le ⟨s, s.2, rfl⟩⟩) fun s t => Subtype.ext ((u1 s s.2).2 t t.2)
  have sh : Function.Surjective h' := fun x => let ⟨s, a, b⟩ := u2.ge x.2; ⟨⟨s, a⟩, Subtype.ext b⟩
  obtain ⟨r, hr⟩ : ∃ r : ↥(O.toSubgroup ⊓ G.D 0) →* Z.Q, ∀ s, r (h' s) = C.π s := ⟨h'.liftOfSurjective sh ⟨.mk' (fun s => C.π s) fun s t => C.mp.mul _ (c1.ge s.2) _ (c1.ge t.2), fun s m => c3 _ ((u1 s s.2).1.1 (congrArg Subtype.val m))⟩,
    fun x => h'.liftOfRightInverse_comp_apply _ _ _ x⟩
  have cr : Continuous r := continuous_of_continuousAt_one r fun U u => by
    obtain ⟨V, a, o, m⟩ := mem_nhds_iff.1 (map_one r ▸ u)
    obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
    obtain ⟨H, b, d⟩ := c5 N
    obtain ⟨B, e⟩ := cl H b fun s m => (d s).2 ⟨kj p F Y.odd W m, c3 s m ▸ one_mem _⟩
    filter_upwards [mem_map.2 (mem_of_superset ((B.isOpen.preimage continuous_subtype_val).mem_nhds B.one_mem) fun x m => (sh x).elim fun s o => show r x ∈ N by subst o; exact hr s ▸ ((d s).1 (e s s.2 m)).2)] with x m using a (n m)
  have sr : Function.Surjective r := fun q => let ⟨s, a, b⟩ := c2 q; ⟨_, (hr ⟨s, c1.le a⟩).trans b⟩
  obtain ⟨Γ, κ, g1, g2, g3, g4⟩ := exists_induced_action_on_quotient c cA cr sr
  have := isCompact_iff_compactSpace.1 g1.isCompact
  have : MeasureValuedCocycles.Pf Γ := {}
  have aj : ∀ q, α (X.j q) = MulAut.conj q := fun q => MulEquiv.ext fun y => X.inj (by simp [hα])
  obtain ⟨U, u, n⟩ := gs p Z Γ κ g2 (by
    rintro _ ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := sr q
    exact ⟨_, (g4 (X.j x) _ fun y => by rw [← map_inv, aj, aj]; exact ⟨(x⁻¹ * y * x⁻¹⁻¹).2, (x * y * x⁻¹).2, show _ = r (x * y * x⁻¹) by simp⟩).2⟩) fun V => by
    obtain ⟨B, b, d⟩ := isOpen_induced_iff.1 V.isOpen
    obtain ⟨S, s, t⟩ := u4 B (b.mem_nhds (d.ge V.one_mem :))
    refine gl_mono₂ ?_ (c6 S s)
    rintro _ ⟨g, m, l, q, ga, rfl⟩
    obtain ⟨e, v, -, -, w⟩ := t g m
    simp only [one_mul, inv_one, mul_one] at w
    obtain ⟨i, j⟩ := g4 e l (sh.forall.2 fun s => have z := ga.2 s (c1.ge s.2); ⟨Set.mem_of_eq_of_mem ((α e).injective (by rw [← w _ (c1.le z.2.1)]; simp [h', mul_assoc])) (u2.le ⟨_, c1.le z.2.1, rfl⟩),
      w s s.2 ▸ u2.le ⟨_, c1.le z.1, rfl⟩, (congrArg l (hr s)).trans (z.2.2.symm.trans ((hr ⟨_, c1.le z.1⟩).symm.trans (congrArg r (Subtype.ext (w s s.2)))))⟩)
    exact ⟨⟨e, i⟩, (Set.ext_iff.1 d ⟨e, i⟩).1 v, q, by rw [j]⟩
  obtain ⟨B, b, d⟩ := isOpen_induced_iff.1 (u.1.preimage cr)
  obtain ⟨N, n1, n2⟩ := exists_Cr_subset_of_isOpen Y (b.inter O.isOpen) ⟨(Set.ext_iff.1 d 1).2 (by simp), O.one_mem⟩
  refine ⟨N, n1, fun ⟨P, _, m, p1, p2⟩ => n ⟨(P.comap (α.comp Γ.subtype)).map κ, Subgroup.map_le_range _ _, m, ?_, ?_⟩⟩
  · rw [← Subgroup.index_comap]
    refine mt (fun o => zero_dvd_iff.1 (o ▸ Subgroup.index_dvd_of_le (Subgroup.le_comap_map κ _))) ?_
    rw [Subgroup.index_comap]
    exact mt (Subgroup.relIndex_eq_zero_of_le_right (by rintro _ ⟨e, rfl⟩; exact ⟨_, rfl⟩)) p1
  rintro _ ⟨y, z, rfl⟩ l o
  obtain ⟨e, z', rfl⟩ := derivedSeries_le_map_derivedSeries (κ.subgroupMap_surjective _) m z
  replace p2 := p2 _ ⟨_, map_derivedSeries_le_derivedSeries ((α.comp Γ.subtype).subgroupComap P) m ⟨e, z', rfl⟩, rfl⟩
  obtain ⟨_, x, f, -, bs⟩ := exists_surface_generators_dual_basis Z u.1
  have ce : Continuous (κ e) := g2.comp (.prodMk_right _)
  refine funext fun y => (bs.2 l o _).trans (.trans (Finset.sum_congr rfl fun i _ => congrArg (zC p · * _) ?_) (bs.2 l o y).symm)
  have f1 := (bs.1 i).1
  have f2 := isForm_comp_of_isOpenInvariant f1 ce (Ke_of_Cr u ce)
  by_cases yU : y ∈ U
  swap
  · exact (f2.2.1 y yU).trans (f1.2.1 y yU).symm
  obtain ⟨y, rfl⟩ := sr y
  have := normal_of_Cr n1
  have := N.quotient_finite_of_isOpen n1.1
  have le : N ⊓ G.D 0 ≤ O.toSubgroup ⊓ G.D 0 := inf_le_inf_right _ fun _ m => (n2 m).2
  have rU : ∀ t : ↥(N ⊓ G.D 0), r (Subgroup.inclusion le t) ∈ U := fun t => (Set.ext_iff.1 d _).1 (n2 t.2.1).1
  obtain ⟨L, l1, l2, -⟩ := xz p Y k G k0 gd rg ⟨N, n1.1⟩ _ (mv N) (.mk' (fun t => ofAdd (f i (r (Subgroup.inclusion le t)))) fun s t => by rw [map_mul, map_mul, f1.2.2 _ (rU s) _ (rU t)]; rfl) (f1.1.comp (cr.comp (continuous_subtype_val.subtype_mk _))) fun j g t m => by
    obtain ⟨V, v, s, a, b, e⟩ := (u3 _ (le t.2)).1 ⟨j, g, m⟩
    exact (congrArg (f i) ((congrArg r (Subtype.ext e.symm)).trans ((hr ⟨s, a⟩).trans (c4 V v s a b)))).trans (show _ = (0 : ℤ_[p]) by simpa using f1.2.2 1 U.one_mem 1 U.one_mem)
  obtain ⟨M, m1, m2⟩ := IR.exists_extension_of_additive_on_open n1.1 (fun t => (L t).toAdd) l1 (map_mul L)
  obtain ⟨w, q⟩ := g3 e (y ^ N.index)
  have y1 := N.pow_index_mem y.1
  have y2 := n1.2 (α e.1.1) (c.comp (.prodMk_right e.1.1)) _ y1
  have := zC_injective (congrFun (p2 _ (isForm_padicComplex_comp m1)) (y.1 ^ N.index))
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 N.index_ne_zero_of_finite) (((SO.U.form_pow_eq_mul f2 yU _).symm.trans ?_).trans (SO.U.form_pow_eq_mul f1 yU _))
  rw [← map_pow, Function.comp_apply, q]
  exact (l2 ⟨_, y2, w.2⟩ ⟨_, y2⟩ rfl).symm.trans (((m2 ⟨_, y2⟩).symm.trans this).trans ((m2 ⟨_, y1⟩).trans (l2 ⟨_, y1, (y ^ N.index).2.2⟩ ⟨_, y1⟩ rfl)))
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
