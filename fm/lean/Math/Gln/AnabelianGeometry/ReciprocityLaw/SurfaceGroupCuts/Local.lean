import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.LocalPeriodic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
open NumberField Weights AbsoluteGrothendieck

section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {X : Extension K}
  {ι : AlgebraicClosure K →+* PadicAlgCl p} {v : Place K}

theorem curve_or_graph {g n : ℕ} {a b : Fin g → X.Δ} {c : Fin n → X.Δ} (hp : p ≠ 2) (hv : Induces ι v)
    (hT : X.HodgeTateAt p) (hW : X.WeightsAt v) (cusps : HasCyclotomicCusps X ι) (hg : 2 < 2 * g + n)
    (h : IsSurfacePresentation a b c) (hc : HasLoops X c) :
    ∃ P : LocalExtension X ι, ProfiniteSurfaceGroupLocal.MkAll p P.π (P.ker ∘ c) ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p P.π ∧
      (n = 0 ∧ ProfiniteSurfaceGroupLocal.IsQuotE p P.π.ker.subtype P.π (P.ker ∘ c) g True ∨
        ∃ (k : ℕ) (G : MarkedGraphOfGroups.CuspidalGraphOfGroups P.π.ker k n), 0 < k + n ∧ ProfiniteNodalTheorem.Nod p P.π (P.ker ∘ c) g G) := by
  obtain ⟨P, marked, weights, one⟩ := LocalExtension.exists_weights hv hT hW cusps hg h hc
  have type := preAll_of_isSurfacePresentation P.ker h
  refine ⟨P, marked, weights, ?_⟩
  obtain hn | hn := n.eq_zero_or_pos
  · exact (ProPGrothendieck.MarkedSurfaceGroups.exists_level_graph_cusps_edges_cyclicTraceOnLevel hp P.isOpen P.continuous P.surjective ⟨hg, type⟩ marked weights one).imp
      (⟨hn, ·⟩) fun ⟨k, G, hG, _⟩ => ⟨_, G, by omega, hG⟩
  obtain ⟨k, G, hG⟩ := ProfiniteNodalTheorem.nodalTheoremProfinite_holds p hp _ _ P.π g n _ _ _
    ⟨P.isOpen, P.continuous, P.surjective, hn, hg, type, marked, weights⟩
  exact .inr ⟨k, G, by omega, hG⟩

theorem localCut_of_isClosedSurface (hX : X.IsClosedSurface) (hp : p ≠ 2) (hv : (p : 𝓞 K) ∈ v.asIdeal)
    (hT : X.HodgeTateAt p) (hW : X.WeightsAt v) (hne : (X.periodic p).Nonempty) :
    ∃ Γ, X.IsCut Γ ∧ X.periodic p ⊆ Γ.edgeElements :=
  have ⟨_, hι⟩ := exists_induces hv
  exists_cut_of_periodic hX.isHyperbolic hp hι hT hW (hasCyclotomicCusps_of_empty hX.cuspGroups) hne

end

variable (cusps : CuspsCyclotomic)
include cusps

theorem localDichotomy_of : LocalDichotomy := fun K _ _ X p _ ι v _ _ _ _ _ hX hp hv hT hW =>
  curve_or_graph hp hv hT hW (cusps K X p ι v hX hp hv hT hW)

theorem localCut_of : LocalCut := by
  intro K _ _ X p _ v hX hp hv hT hW
  obtain ⟨ι, hι⟩ := exists_induces hv
  exact exists_cut_of_periodic hX hp hι hT hW (cusps K X p ι v hX hp hι hT hW)

theorem periodicCyclotomic_of : PeriodicCyclotomic := by
  intro K _ _ X p _ ι v hX hp hv hT hW y hy
  refine (isCyclotomicClass_of_periodic hX hp hv hT hW (cusps K X p ι v hX hp hv hT hW) hy).mono
    fun z ⟨d, hd⟩ => ⟨d, ?_⟩
  simpa only [map_mul, MulAut.mul_apply, MulAut.conjNormal_val, MulAut.conj_apply] using hd.tendsto hy.1

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
