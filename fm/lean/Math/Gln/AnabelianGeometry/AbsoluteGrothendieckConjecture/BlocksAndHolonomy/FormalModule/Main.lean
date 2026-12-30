import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.FormalModule.Splitting

namespace AbsoluteGrothendieck.HolonomyTower.Int
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0
noncomputable section

theorem integralityCriterion_holds₃ (p : ℕ) [Fact p.Prime] : IntegralityStatement p := by
  intro hOC CC _ _ _ _ io h R f n b L r Q wt c La X _ W l hLin hN hLa _ hind hW
  obtain ⟨⟨H, hH⟩, -, -, hX, ⟨ρ, hρ⟩, -, ⟨O, hO⟩, ⟨T, hT⟩, hOT, -, -, -, -, -, hvan, -, hint, -⟩ :=
    hOC CC io h L.β r b Q hLin
  let E : it_Env L r := ⟨H, hH, O, hO, T, hT, hOT, ρ, hρ, hX 0, hvan, hint⟩
  have hm : ∀ g, g ∈ La ↔ g ∈ c.CoordinateLattice r := fun g => by rw [← hLa]; rfl
  have hcap : ∀ (U : Submodule (LeafSeriesFractionField 1 CC) (Fin n → LeafSeriesFractionField 1 CC)) g, g ∈ cap La U ↔ g ∈ La ∧ g ∈ U :=
    fun U g => Iff.rfl
  have hsm : ∀ (s : LeafSeriesFractionField 1 CC) (U : Submodule Q.k (Fin n → LeafSeriesFractionField 1 CC)) g,
      g ∈ sm s U ↔ ∃ y ∈ U, s • y = g := fun s U g => Iff.rfl
  refine ⟨fun g hg => ?_, fun x hx hle => hx ?_, fun S hS => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (hsm _ _ _).1 hg
    obtain ⟨v, hv, he⟩ := exists_lattice_decomposition_sK_pow_smul E hN c hW ((hm y).1 hy)
    rw [he]
    exact Submodule.sum_mem_iSup fun x => (hcap _ _).2 ⟨(hm _).2 (hv x).1, (hv x).2⟩
  · have hpow : ∀ N : ℕ, ∀ g ∈ cap La ((W x).map c.co),
        ∃ y ∈ cap La ((W x).map c.co), g = sK 1 CC ^ N • y := by
      intro N g hg
      induction N with
      | zero => exact ⟨g, hg, by simp⟩
      | succ N ih =>
        obtain ⟨y, hy, rfl⟩ := ih
        obtain ⟨z, hz, rfl⟩ := (hsm _ _ _).1 (hle hy)
        exact ⟨z, hz, by rw [smul_smul, pow_succ]⟩
    have hzero : ∀ g ∈ cap La ((W x).map c.co), g = 0 := by
      intro g hg
      funext k
      refine hvan _ fun N => ?_
      obtain ⟨y, hy, he⟩ := hpow N g hg
      exact ⟨y k, E.ot.2 (lattice_entry_mem_localRing E hN c ((hm y).1 ((hcap _ _).1 hy).1) k), by rw [he]; rfl⟩
    have htop : (⨆ (j : X) (_ : j ≠ x), (W j).map c.co) = ⊤ := by
      refine eq_top_of_smul_lattice_mem E hN c (pow_ne_zero l sK_one_ne_zero) _ fun g hg => ?_
      obtain ⟨v, hv, he⟩ := exists_lattice_decomposition_sK_pow_smul E hN c hW hg
      rw [he]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hj : j = x
      · subst hj
        rw [hzero _ ((hcap _ _).2 ⟨(hm _).2 (hv j).1, (hv j).2⟩)]
        exact Submodule.zero_mem _
      · exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj (hv j).2)
    have hd := hind x
    beta_reduce at hd
    rw [htop] at hd
    exact disjoint_top.1 hd
  · refine spl_of_lattice_splitting E hN c hW (hind.disjoint_biSup_biSup (s := S) (t := Sᶜ) disjoint_compl_right)
      (fun x => ?_) fun g hg => ?_
    · by_cases hx : x ∈ S
      · exact Or.inl fun v hv => Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem hx hv)
      · exact Or.inr fun v hv => Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem hx hv)
    · obtain ⟨a, ha, b', hb, rfl⟩ := Submodule.mem_sup.1 (hS ((hm g).2 hg))
      refine ⟨a, (hm a).1 ((hcap _ _).1 ha).1, ((hcap _ _).1 ha).2, ?_⟩
      rw [add_sub_cancel_left]
      exact ((hcap _ _).1 hb).2

end
end AbsoluteGrothendieck.HolonomyTower.Int
