import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClusterSeparation

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter Topology
open AbsoluteGrothendieck.L0 (BaseChangeStatement Conv Eig EigBasis EmbeddingStatement Eqv EtaBoundByIndex FunAuxiliaryStatement GaussField₂ Hol IsHolomorphicOverRadius EtaEmbeddingNaturality EtaExistsUnique IndependenceStatement IsEig KK
  RestrictionToSigmaRingHom SplittingProperty Split ThetaConnection Tors beta chi dZ dd eps es expSeries_add₅ expSeries_zero₅ form onS onZ shift toV val)
open AbsoluteGrothendieck.W72 (Cong Lin IsNearModLattice Tate ev0 IsSublatticeBasisIso)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'}

theorem exists_reps_superset (hC : ClassesOfPoint p) (z : Pt M) (S : Finset z.G.CC) (h1 : ∀ x ∈ S, z.RepresentsMarkedClass₂ x)
    (h2 : ∀ x ∈ S, ∀ x' ∈ S, Eqv z.β x x' → x = x') :
    ∃ XX, z.Reps XX ∧ S ⊆ XX ∧ ∀ y ∈ XX, y ∉ S → ∀ x ∈ S, ¬ Eqv z.β x y := by
  classical
  obtain ⟨X0, a1, a2, a3⟩ := (hC X M z).2.2.2.1
  refine ⟨S ∪ X0.filter (fun y => ∀ x ∈ S, ¬ Eqv z.β x y), ⟨fun x hx => ?_, fun x hx y hy e => ?_, fun x hx => ?_⟩,
    Finset.subset_union_left, fun y hy hn => (Finset.mem_filter.1 ((Finset.mem_union.1 hy).resolve_left hn)).2⟩
  · rcases Finset.mem_union.1 hx with h | h
    exacts [h1 x h, a1 x (Finset.mem_filter.1 h).1]
  · rcases Finset.mem_union.1 hx with h | h <;> rcases Finset.mem_union.1 hy with h' | h'
    · exact h2 x h y h' e
    · exact absurd e ((Finset.mem_filter.1 h').2 x h)
    · exact absurd (eqv_beta_symm z e) ((Finset.mem_filter.1 h).2 y h')
    · exact a2 x (Finset.mem_filter.1 h).1 y (Finset.mem_filter.1 h').1 e
  · by_cases h : ∃ y ∈ S, Eqv z.β y x
    · obtain ⟨y, hy, e⟩ := h
      exact ⟨y, Finset.mem_union_left _ hy, e⟩
    · obtain ⟨y, hy, e⟩ := a3 x hx
      exact ⟨y, Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hy, fun u hu e' => h ⟨u, hu, eqv_beta_trans z e' e⟩⟩), e⟩

theorem nr_of_norm_sub_le {CC : Type} [NontriviallyNormedField CC] [CharZero CC] [IsUltrametricDist CC] {h : ℕ}
    {B : (Fin h → ℤ_[p]) → CC} {μ : ℝ} {y x x' : CC} (h1 : IsNearModLattice B μ y x) (h2 : ‖x' - x‖ ≤ μ) : IsNearModLattice B μ y x' := by
  obtain ⟨a, ha⟩ := h1
  refine ⟨a, ?_⟩
  rw [show x' - y - B a = (x - y - B a) + (x' - x) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha h2)

open Classical in
theorem sum_card_eqv_cluster_eq_card_eqv (hC : ClassesOfPoint p) (s : Step z z') {μ : ℝ} (hμ : 0 ≤ μ) (hs : z.Sep s.k μ)
    (hl : ∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ)
    (hr : ∀ y, (∃ a', y = z.β (s.π a')) ↔ ∃ a, Cong s.k a 0 ∧ y = z.β a)
    (hN : ∀ x', z'.RepresentsMarkedClass₂ x' → ∃ κ, s.Near x' κ ∧ ‖x' - s.φ κ‖ ≤ μ) {n : ℕ} (x0 : Fin n → z.G.CC)
    (x1 : Fin n → z'.G.CC) (c0 : ∀ f, z.RepresentsMarkedClass₂ (x0 f)) (c1 : ∀ f, z'.RepresentsMarkedClass₂ (x1 f)) (hd : ∀ f, ‖x1 f - s.φ (x0 f)‖ ≤ μ)
    (XX : Finset z'.G.CC) (hX : z'.Reps XX) (κ : z.G.CC) (hκ : z.RepresentsMarkedClass₂ κ) :
    ∑ x' ∈ XX.filter (fun x' => s.Clu x' κ), (Finset.univ.filter fun f => Eqv z'.β (x1 f) x').card =
      (Finset.univ.filter fun f => Eqv (fun a => z.β (s.π a)) (x0 f) κ).card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← nr_iff_eqv_of_Cl s hC hμ hs hr (c0 f) hκ]
    constructor
    · rintro ⟨x', ⟨h1, h2⟩, he⟩
      exact nr_of_norm_sub_le (nr_of_eqv s hμ hl ((clu_iff_nr s hC hs hr (hN x' (hX.1 x' h1)) hκ).mp h2) (eqv_beta_symm z' he))
        (by rw [norm_sub_rev]; exact hd f)
    · intro hn
      obtain ⟨x', hx', he⟩ := hX.2.2 _ (c1 f)
      exact ⟨x', ⟨hx', (clu_iff_nr s hC hs hr (hN x' (hX.1 x' hx')) hκ).mpr
        (nr_of_eqv s hμ hl (nr_of_norm_sub_le hn (hd f)) (eqv_beta_symm z' he))⟩, eqv_beta_symm z' he⟩
  · intro a ha b hb hab
    refine Finset.disjoint_left.mpr fun i hi hi' => hab ?_
    exact hX.2.1 a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
      (eqv_beta_trans z' (eqv_beta_symm z' (Finset.mem_filter.mp hi).2) (Finset.mem_filter.mp hi').2)

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
