import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.KummerTheory.Part04

noncomputable section
namespace ProPGrothendieck.Birational₂
open Subgroup
section
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (α : G ≃ₜ* H)
theorem mem_closure_map_iff_continuousMulEquiv (A : Subgroup G) (x : G) : α x ∈ (A.map α.toMonoidHom).topologicalClosure ↔ x ∈ A.topologicalClosure := by
  change α x ∈ _root_.closure (α.toHomeomorph '' A) ↔ _
  rw [← α.toHomeomorph.image_closure]
  exact α.injective.mem_set_image
omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem pr_map₂ {l : ℕ} {g : G} (h : IsProLElement₂ l g) : IsProLElement₂ l (α g) := fun V =>
  (h ⟨V.toOpenSubgroup.comap α.toMonoidHom α.continuous, V.isNormal'.comap _⟩).imp fun _ o => map_pow α g _ ▸ o
theorem valuationGroupData_map {l j : ℕ} {D S : Subgroup G} {y : Fin j → G} (h : Fr l D S y) : Fr l (D.map α.toMonoidHom) (S.map α.toMonoidHom) fun i => α (y i) := by
  refine ⟨fun i => ⟨⟨_, (h.mem i).1, rfl⟩, pr_map₂ α (h.mem i).2.1, fun k => ((h.mem i).2.2.1 k).map α, ?_⟩, fun i m o e => h.ind i m o ((mem_closure_map_iff_continuousMulEquiv α _ _).1 ?_),
    ⟨map_mono h.sub.1, ?_, α.toHomeomorph.isClosedMap _ h.sub.2.2.1, ?_⟩, ?_⟩
  · rintro _ ⟨d, m, rfl⟩
    have := (mem_closure_map_iff_continuousMulEquiv α _ _).2 ((h.mem i).2.2.2 d m)
    rw [MonoidHom.map_zpowers, map_mul, map_mul, map_inv] at this
    exact this
  · rw [MonoidHom.map_closure, Set.image_image, map_pow]
    exact e
  · rintro _ ⟨d, m, rfl⟩
    exact map_commutator D D α.toMonoidHom ▸ (mem_closure_map_iff_continuousMulEquiv α _ _).2 (h.sub.2.1 m)
  · rintro _ ⟨d, m, rfl⟩
    exact ⟨pr_map₂ α (h.sub.2.2.2 d m).1, fun i => ((h.sub.2.2.2 d m).2 i).map α⟩
  · obtain ⟨a, b, c, d, e⟩ := h.nab
    exact ⟨_, ⟨a, b, rfl⟩, _, ⟨c, d, rfl⟩, fun o => e (α.injective (by rw [map_mul, map_mul]; exact o))⟩
end
theorem existsCorrespondingValuation_of_senTheoryCharts (hy : RootFixingSubgroupProperties) (va : FrameValuationStatement) (wq : ValuationTrivialOnAlgebraicNumbers) (wp : PadicValuationGroupStatement) (ab : ValuationIndependenceStatement) (ts : TowerGivesGroupChain) (fm : ExistsValuationGroupData) (vc : ValuationComparisonUnderIso) : ExistsCorrespondingValuation := by
  intro X U V j t vv Y α p n _ ⟨c1, _, c3⟩ h
  have : CharZero Y.Ω := charZero_of_injective_algebraMap (algebraMap Y.L _).injective
  have : IsAlgClosure Y.F Y.Ω := ⟨inferInstance, inferInstance⟩
  suffices k : ∃ (l : ℕ) (S : _) (y : Fin j → X.G), l.Prime ∧ Fr l (V.decompositionSubgroup X.F) S y ∧ (∀ a ≠ 0, (∀ i, IterateFixesPowerRoots l (y i) a) ↔ V.valuation a = 1) ∧
      ∀ W, IsGreatestUnitValuation W (fun a => ∀ i, IterateFixesPowerRoots l (α (y i)) a) → ∀ c ∈ Y.kb, c ∈ W by
    obtain ⟨l, S, y, pl, fr, u, k⟩ := k
    have := Fact.mk pl
    obtain ⟨-, -, ⟨t', i⟩, W, gr, ke, -⟩ := va l _ _ j _ _ _ (valuationGroupData_map α fr)
    refine ⟨W, t', k W gr, ⟨i.1, fun c o => i.2 c (gr.1 _ o)⟩, fun g o => ke _ ⟨g, ValuationSubring.ext _ _ (g.surjective.forall.2 fun x => ?_), rfl⟩,
      fun U' => vc X U V j t vv Y α l S y U' W t' pl fr u gr⟩
    exact ValuationSubring.smul_mem_pointwise_smul_iff.trans (o x).symm
  rcases c3 with ⟨a, b⟩ | ⟨a, b, -⟩
  · have : ∀ q : ℕ, ∃ (S : _) (y : Fin j → X.G), q.Prime → Fr q (V.decompositionSubgroup X.F) S y ∧ ∀ a ≠ 0, (∀ i, IterateFixesPowerRoots q (y i) a) ↔ V.valuation a = 1 := fun q => by
      by_cases o : q.Prime
      · have := Fact.mk o
        obtain ⟨S, y, d, -, e⟩ := fm X U V j t vv q n ⟨c1, .inl a⟩
        exact ⟨S, y, fun _ => ⟨d, e⟩⟩
      exact ⟨⊥, 1, fun e => (o e).elim⟩
    choose S y f using this
    obtain ⟨q, o, k⟩ := wq p _ _ j _ _ _ fun q o => valuationGroupData_map α (f q o).1
    obtain ⟨i, -, -, d, -⟩ := ts ℚ Y.L (AlgebraicClosure Y.L) n b
    obtain rfl : i = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
    exact ⟨q, S q, y q, o, (f q o).1, (f q o).2, fun W g c m => k W g c
      ((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2 ((mem_algebraicClosure_iff.1 m).restrictScalars ℚ))⟩
  obtain ⟨S, y, fr, d, e⟩ := fm X U V j t vv p n ⟨c1, .inr a⟩
  obtain ⟨_, -, -, _, -⟩ := ts ℚ_[p] Y.L (AlgebraicClosure Y.L) n b
  let _ : Algebra ℚ_[p] Y.Ω := ((algebraMap Y.L Y.Ω).comp (algebraMap ℚ_[p] Y.L)).toAlgebra
  have : IsScalarTower ℚ_[p] Y.L Y.Ω := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℚ_[p] Y.F Y.Ω := .of_algebraMap_eq fun _ => rfl
  have al : ∀ c, IsAlgebraic Y.L c → IsAlgebraic ℚ_[p] (c : Y.Ω) := fun c m => m.restrictScalars _
  have fr' := valuationGroupData_map α fr
  obtain ⟨w1, w2⟩ := wp p _ _ j _ _ _ fr'
  refine ⟨p, S, y, Fact.out, fr, e, fun W g c m => w2.resolve_left (fun w => ?_) W g c (al c (mem_algebraicClosure_iff.1 m))⟩
  refine h.elim (fun k => d fun g m => (k g).1 ((_root_.mem_fixingSubgroup_iff _).2 fun c o => w _ ⟨g, m, rfl⟩ c (al c o))) fun k => ?_
  obtain ⟨cy, -, ⟨t', i⟩, W, gr, -, -, r⟩ := va p _ _ j _ _ _ fr'
  have : IsAlgClosed Y.kb := IsAlgClosure.isAlgClosed Y.L
  have : IsAlgClosed Y.kb.toSubfield := this
  obtain ⟨s, s1, s2⟩ := r Y.kb.toSubfield fun g m c o => w g m c (al c (mem_algebraicClosure_iff.1 o))
  have q := (ab Y.kb Y.Ω W j t' ⟨i.1, fun c ⟨b, o⟩ => i.2 c fun a => ?_⟩).2 s s1 fun c => s2 c.1 c.2
  swap
  · have := (q.restrictScalars (algebraMap Y.L Y.kb).injective).cardinalMk_le_trdeg
    rw [← trdeg_add_eq Y.L Y.F, trdeg_eq_zero (R := Y.F), add_zero, Cardinal.mk_fin] at this
    exact Nat.not_succ_le_self j (Nat.cast_le.1 (this.trans k))
  have z : ∏ i, t' i ^ c i ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (i.1 a)
  generalize ∏ i, t' i ^ c i = x at o z
  have b0 : W.valuation b.1 ≠ 0 := fun e => z (by simpa using o.trans e)
  have := (hy p _ (α (y a) ^ 2).toRingEquiv W (fo_of_pr (isProLElement_sq (fr'.mem a).2.1)) (cy a) (x / b)).1 b.1⁻¹ ((iterateFixesPowerRoots_sq_iff _ _).2 (gr.1 _ (by rw [map_div₀, o]; exact div_self b0) a))
    ((iterateFixesPowerRoots_sq_iff _ _).2 (w1 _ (al _ (mem_algebraicClosure_iff.1 b.2).inv) a))
  rw [div_inv_eq_mul, div_mul_cancel₀ _ (by simpa using b0)] at this
  exact (iterateFixesPowerRoots_sq_iff _ _).1 this
end ProPGrothendieck.Birational₂
