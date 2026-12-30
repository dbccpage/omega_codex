import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

def gr_UP (l : ℕ) {G F1 : Type} [Group G] [TopologicalSpace G] [Group F1] [TopologicalSpace F1] (q : G →* F1) : Prop :=
  Continuous q ∧ Function.Surjective q ∧ ∀ u : G, q u = 1 ↔ ∀ V : Subgroup G, V.Normal → IsOpen (V : Set G) →
    (∃ a : ℕ, V.index = l ^ a) → u ∈ V

theorem gr_lift {G F1 P : Type} [Group G] [Group F1] [Group P] (q : G →* F1) (hq : Function.Surjective q)
    (t : G →* P) (h : ∀ u : G, q u = 1 → t u = 1) : ∃ t' : F1 →* P, ∀ u : G, t' (q u) = t u :=
  ⟨q.liftOfRightInverse (Function.surjInv hq) (Function.rightInverse_surjInv hq)
    ⟨t, fun u hu => MonoidHom.mem_ker.2 (h u (MonoidHom.mem_ker.1 hu))⟩, fun u => by simp⟩

theorem gr_pow_of_dvd {l : ℕ} (hl : l.Prime) {m a : ℕ} (h : m ∣ l ^ a) : ∃ c : ℕ, m = l ^ c := by
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hl).1 h
  exact ⟨c, hc⟩

theorem gr_inf {l : ℕ} (hl : l.Prime) {G : Type} [Group G] (V W : Subgroup G) [W.Normal] {a b : ℕ}
    (hV : V.index = l ^ a) (hW : W.index = l ^ b) : ∃ c : ℕ, (V ⊓ W).index = l ^ c := by
  have h1 := Subgroup.relIndex_mul_index (inf_le_left : V ⊓ W ≤ V)
  rw [Subgroup.inf_relIndex_left] at h1
  obtain ⟨c, hc⟩ := gr_pow_of_dvd hl (hW ▸ Subgroup.relIndex_dvd_index_of_normal W V)
  exact ⟨c + a, by rw [← h1, hc, hV, pow_add]⟩

theorem gr_sub {l : ℕ} (hl : l.Prime) {G F1 : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [Group F1] [TopologicalSpace F1] (q : G →* F1) (hq : gr_UP l q) (W : Subgroup G)
    (hWo : IsOpen (W : Set G)) (hW : ∀ u : G, q u = 1 → u ∈ W) :
    ∃ V : Subgroup G, V.Normal ∧ IsOpen (V : Set G) ∧ (∃ a : ℕ, V.index = l ^ a) ∧ V ≤ W := by
  classical
  let S := {V : Subgroup G // V.Normal ∧ IsOpen (V : Set G) ∧ ∃ a : ℕ, V.index = l ^ a}
  have hc : IsCompact ((W : Set G)ᶜ) := (isClosed_compl_iff.2 hWo).isCompact
  obtain ⟨u, hu⟩ := hc.elim_finite_subfamily_closed (fun V : S => (V.1 : Set G))
    (fun V => V.1.isClosed_of_isOpen V.2.2.1) (Set.disjoint_iff_inter_eq_empty.2 <| by
      ext g
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iInter, Set.mem_empty_iff_false, iff_false,
        not_and, not_forall]
      intro hg
      by_contra h
      push Not at h
      exact hg (hW g ((hq.2.2 g).2 fun V h1 h2 h3 => h ⟨V, h1, h2, h3⟩)))
  have key : ∀ s : Finset S, ∃ V : Subgroup G, V.Normal ∧ IsOpen (V : Set G) ∧ (∃ a : ℕ, V.index = l ^ a) ∧
      ∀ i ∈ s, V ≤ i.1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨⊤, inferInstance, isOpen_univ, ⟨0, by simp⟩, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert i s _ ih =>
      obtain ⟨V, h1, h2, ⟨a, h3⟩, h4⟩ := ih
      haveI := i.2.1
      obtain ⟨b, hb⟩ := i.2.2.2
      obtain ⟨c, hc⟩ := gr_inf hl V i.1 h3 hb
      refine ⟨V ⊓ i.1, Subgroup.normal_inf_normal V i.1, h2.inter i.2.2.1, ⟨c, hc⟩, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact inf_le_right
      · exact inf_le_left.trans (h4 j hj)
  obtain ⟨V, h1, h2, h3, h4⟩ := key u
  refine ⟨V, h1, h2, h3, fun g hg => ?_⟩
  by_contra hgW
  have : g ∈ (W : Set G)ᶜ ∩ ⋂ i ∈ u, ((i : S).1 : Set G) := ⟨hgW, Set.mem_iInter₂.2 fun i hi => h4 i hi hg⟩
  rw [hu.inter_eq] at this
  exact this

theorem proP_of_largest_proL_quotient {l : ℕ} [Fact l.Prime] {G F1 : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [Group F1] [TopologicalSpace F1] (q : G →* F1) (hq : gr_UP l q) : ProP l F1 := by
  intro N hNo hN
  obtain ⟨V, -, -, ⟨a, ha⟩, hV⟩ := gr_sub (Fact.out : l.Prime) q hq (N.comap q) (hNo.preimage hq.1)
    fun u hu => by simp [Subgroup.mem_comap, hu, N.one_mem]
  obtain ⟨c, hc⟩ := gr_pow_of_dvd (Fact.out : l.Prime) (ha ▸ Subgroup.index_dvd_of_le hV)
  exact ⟨c, by rw [← Subgroup.index_comap_of_surjective N hq.2.1, hc]⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
