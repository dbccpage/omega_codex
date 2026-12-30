import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open ProPGrothendieck.IR ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise
def inConjugateEdgeGroup {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {k : ℕ} (G : CuspidalGraphOfGroups Q k 0) (y : Q) : Prop := ∃ i g, g * y * g⁻¹ ∈ Cyc (G.c i)
def DPe : Prop := SO.FiniteOrbits₃.ForallSurfaceGroupGraphs fun _ _ Y _ G => ∃ N : OpenSubgroup Y.Q, ∀ O ≤ N, ∀ A ∈ LayerVertexGroups G O.toSubgroup, ∃ y : Fin 4 → Y.Q, (∀ i, y i ∈ A ∧ inConjugateEdgeGroup G (y i)) ∧ ∀ i j, i ≠ j → ∀ a ∈ A, ¬ inConjugateEdgeGroup G (a * y i * a⁻¹ * y j)
def DPq : Prop := SO.FiniteOrbits₃.ForallSurfaceGroupGraphs fun _ _ Y _ G => ∃ N : OpenSubgroup Y.Q, ∀ O ≤ N, ∀ A ∈ LayerVertexGroups G O.toSubgroup, ∃ U : OpenSubgroup Y.Q, (∀ z ∈ A, inConjugateEdgeGroup G z → z ∈ U) ∧ (∀ a ∈ A, ∀ z ∈ A, z ∈ U → a * z * a⁻¹ ∈ U) ∧
  ∃ a ∈ A, ∃ b ∈ A, a * b * a⁻¹ * b⁻¹ ∉ U
theorem dp_join (de : DPe) (dq : DPq) (dc : DPc) : SecondGraphReductionStatement := by
  intro p _ Y k G k0 gd rg K Ω E _ _ _ _ _ _ _ _ X ι α _ _ _ _
  obtain ⟨N₁, h₁⟩ := de p Y k G k0 gd rg
  obtain ⟨N₂, h₂⟩ := dq p Y k G k0 gd rg
  refine ⟨N₁ ⊓ N₂, fun O hO A hA F W h cu => ?_⟩
  obtain ⟨-, hm, im, op, cs, -⟩ := cu
  let h' : W.J →* Y.Q := MonoidHom.mk' (fun s => h s) fun s t => (hm s s.2).2 t t.2
  have hA' : ∀ s ∈ W.J, h s ∈ A := fun s m => im.le ⟨s, m, rfl⟩
  constructor
  · obtain ⟨y, y1, y2⟩ := h₁ O (hO.trans inf_le_left) A hA
    choose V v1 s s1 s2 s3 using fun i => (cs (y i) (y1 i).1).1 (y1 i).2
    refine ⟨V, fun i => ⟨v1 i, fun j t ht e => by_contra fun ne => y2 i j ne (h t) (hA' t ht) ?_⟩⟩
    have m : t * s i * t⁻¹ * s j ∈ W.J := mul_mem (mul_mem (mul_mem ht (s1 i)) (inv_mem ht)) (s1 j)
    have e1 : h (t * s i * t⁻¹ * s j) = h t * y i * (h t)⁻¹ * y j := by
      have : h' (⟨t, ht⟩ * ⟨s i, s1 i⟩ * ⟨t, ht⟩⁻¹ * ⟨s j, s1 j⟩) = h' ⟨t, ht⟩ * h' ⟨s i, s1 i⟩ * (h' ⟨t, ht⟩)⁻¹ * h' ⟨s j, s1 j⟩ := by simp only [map_mul, map_inv]
      rw [← s3 i, ← s3 j]
      exact this
    refine (cs _ (e1 ▸ hA' _ m)).2 ⟨V j, v1 j, _, m, ?_, e1⟩
    rw [mul_smul, s2 j, mul_smul, mul_smul, inv_smul_eq_iff.2 e.symm, s2 i, e]
  · obtain ⟨U, u1, u2, a, ha, b, hb, nab⟩ := h₂ O (hO.trans inf_le_right) A hA
    obtain ⟨H, oH, mH⟩ := op U
    obtain ⟨a, ma, rfl⟩ := im.ge ha
    obtain ⟨b, mb, rfl⟩ := im.ge hb
    have rg' : h'.range = A := SetLike.coe_injective (Set.Subset.antisymm (by rintro _ ⟨s, rfl⟩; exact hA' s s.2) fun y hy => let ⟨s, m, e⟩ := im.ge hy; ⟨⟨s, m⟩, e⟩)
    have cm : H.subgroupOf W.J = U.toSubgroup.comap h' := Subgroup.ext fun s => (mH s).trans (and_iff_right s.2)
    suffices key : V.SecondAutomorphismAuxCondition (⟨W.J, ∅, W.lv, by simp, ⟨∅, Set.finite_empty, by simp⟩⟩ : CurveWithCusps F) from key
    refine dc p F Y.odd _ rfl ⟨H, ⟨oH.1, oH.2.1, fun V pl _ s m e => ?_⟩, ?_, ?_, a, ma, b, mb, fun o => nab ?_⟩
    · by_cases c : V ∈ W.C
      · exact (mH s).2 ⟨m, u1 _ (hA' s m) ((cs _ (hA' s m)).2 ⟨V, c, s, m, e, rfl⟩)⟩
      · exact oH.2.2 V pl c s m e
    · rw [cm]
      exact ⟨fun s hs t => by
        show h' (t * s * t⁻¹) ∈ U
        rw [map_mul, map_mul, map_inv]
        exact u2 _ (hA' t t.2) _ (hA' s s.2) hs⟩
    · have : U.toSubgroup.normalCore.FiniteIndex := by
        have := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen'
        have := Subgroup.finiteIndex_of_finite_quotient (H := U.toSubgroup)
        infer_instance
      obtain ⟨e, he⟩ := Y.pro ⟨_, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (U.toSubgroup.isClosed_of_isOpen U.isOpen'))⟩
      have d : H.relIndex W.J ∣ p ^ e := by
        rw [Subgroup.relIndex, cm, Subgroup.index_comap, rg', ← he]
        exact (Subgroup.relIndex_dvd_of_le_left A (Subgroup.normalCore_le _)).trans (Subgroup.relIndex_dvd_index_of_normal _ _)
      exact ((Nat.dvd_prime_pow Fact.out).1 d).imp fun _ o => o.2
    · have := ((mH _).1 o).2
      have e1 : h' (⟨a, ma⟩ * ⟨b, mb⟩ * ⟨a, ma⟩⁻¹ * ⟨b, mb⟩⁻¹) = h' ⟨a, ma⟩ * h' ⟨b, mb⟩ * (h' ⟨a, ma⟩)⁻¹ * (h' ⟨b, mb⟩)⁻¹ := by simp only [map_mul, map_inv]
      exact e1 ▸ this
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
