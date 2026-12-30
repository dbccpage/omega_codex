import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.TowerChain.Chain
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Assembly.Cardinality

namespace AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

theorem as_perf {k : Type} [Field k] {M : Type} [Field M] [Algebra k M] {S : Finset (Place k M)} {F : Type} [Group F]
    {ρ : GaM M →* F} (h : ∀ γ : GaM M, ρ γ = 1 → InAll S γ) : Perf S ρ :=
  fun _ _ _ _ _ _ ht γ => ht γ (h γ γ.2)

theorem as_cc {G F : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] {ρ : G →* F} (hc : Continuous ρ) {γ γ' : G} {x x' : F} (h : ConjCyc γ γ')
    (h1 : IsConj (ρ γ) x) (h2 : IsConj (ρ γ') x') : ConjCyc x x' := by
  have k : ∀ (a b : G) (t : F), b ∈ Cyc a → t * ρ b * t⁻¹ ∈ Cyc (t * ρ a * t⁻¹) := fun a b t hb => by
    let φ : G →* F := (MulAut.conj t).toMonoidHom.comp ρ
    have hφ : Continuous φ := (continuous_const.mul hc).mul continuous_const
    have : Cyc a ≤ (Cyc (φ a)).comap φ := Subgroup.topologicalClosure_minimal _
      ((Subgroup.zpowers_le).2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)))
      ((Subgroup.isClosed_topologicalClosure _).preimage hφ)
    exact this hb
  have le : ∀ a b : F, a ∈ Cyc b → Cyc a ≤ Cyc b := fun a b hab =>
    Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 hab) (Subgroup.isClosed_topologicalClosure _)
  have self : ∀ a : G, a ∈ Cyc a := fun a => Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  obtain ⟨t, ht⟩ := h
  obtain ⟨c, rfl⟩ := isConj_iff.1 h1
  obtain ⟨c', rfl⟩ := isConj_iff.1 h2
  have e : c' * ρ t * c⁻¹ * (c * ρ γ * c⁻¹) * (c' * ρ t * c⁻¹)⁻¹ = c' * ρ (t * γ * t⁻¹) * c'⁻¹ := by
    simp only [map_mul, map_inv]; group
  refine ⟨c' * ρ t * c⁻¹, ?_⟩
  rw [e]
  exact le_antisymm (le _ _ (k _ _ _ (ht ▸ self γ'))) (le _ _ (k _ _ _ (ht ▸ self _)))

variable (p : ℕ) [Fact p.Prime]

theorem as_card : Cardinal.mk (Qb p) ≤ Cardinal.continuum := (CurveFundamentalGroupGenerators.GeneratorsAssembly.as_card p).le

theorem curveGroupLocalHypotheses_of_localTheoremConverse (hT : TypeTheorem) (hU : Pui_Cut) (hM : BranchCycleArgument p) (hQ : PuncturedLineGroup.CurveQuotientField p) (hC : PuncturedLineGroup.LocalTheoremConverse p) :
    CurveGroupLocalHypotheses p := by
  intro hp Γ E _ _ _ _ _ _ π g n x h1 h2 h3 h4 h5 ⟨M, _, _, _, _, _, b, S, ρ, a, ε, Φ, hW, hP, hF⟩
  have := TowerChain.as_cpt p h2
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14⟩ := hW
  subst q1
  obtain ⟨α, β, x', ε', t1, -, t3, t4⟩ := hT (Qb p) M π.ker n b S ρ (as_card p) ⟨q2, q3⟩
    ⟨q4, q5, fun γ => ⟨hF trivial γ, q6 γ⟩⟩
  have hW' : IsQuotW p π.ker.subtype π x' _ M b S ρ a ε' Φ :=
    ⟨rfl, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, t3, t4⟩
  have hE : IsQuotE p π.ker.subtype π x' _ True := ⟨M, _, _, _, _, _, b, S, ρ, a, ε', Φ, hW', hP, hF⟩
  have hm := hM Γ E π M _ n x' b S ρ a ε' Φ hW'
  obtain ⟨KK, _, _, ac, hA⟩ := hQ Γ E π _ n x' True h2 hE
  refine ⟨α, β, x', fun c => ?_, ⟨t1, hm, (hC hp Γ E π _ n α β x' KK ac h1 h2 h3 h4 h5 t1 hm hA).2⟩, hE⟩
  obtain ⟨γ, g1, g2⟩ := q14 c
  obtain ⟨γ', g3, g4⟩ := t4 c
  exact as_cc q4 ((hU (Qb p) M ε ε' (b c) q13 t3).2 γ γ' g1 g3) g2 g4

theorem localTheoremEquivalence_of_curveGroupLocalHypotheses (h2 : IsGaloisGroupUnramifiedOutside p) (hC : CurveGroupLocalHypotheses p) : LocalTheoremEquivalenceForCurves p := by
  intro hp Γ E _ _ _ _ _ _ π g n a1 a2 a3 a4 a5
  refine ⟨fun ⟨α, β, x, h⟩ => ⟨x, h2 hp Γ E π g n α β x a1 a2 a3 a4 a5 h.1 h.2.1 h.2.2⟩, fun ⟨x, h⟩ => ?_⟩
  obtain ⟨α, β, x', -, h', -⟩ := hC hp Γ E π g n x a1 a2 a3 a4 a5 h
  exact ⟨α, β, x', h'⟩

theorem as_instP (hT : TypeTheorem) (hX : Ex_Cut p) (hM : BranchCycleArgument p) (hQ : PuncturedLineGroup.CurveQuotientField p) (hC : PuncturedLineGroup.LocalTheoremConverse p) :
    PadicInstanceOfLocalHypotheses p := by
  intro hp Γ M _ _ _ _ _ n b S a h1 h2 h3 h4 h5
  obtain ⟨E, _, _, _, _, _, _, π, ρ, Φ, e1, e2, e3, e4⟩ := hX Γ M n b S a h1 h2 h3
  have := TowerChain.as_cpt p e1
  obtain ⟨α, β, x, ε, t1, -, t3, t4⟩ := hT (Qb p) M π.ker n b S ρ (as_card p) h2 e3
  have hW := e4 x ε t3 t4
  have hE : IsQuotE p π.ker.subtype π x _ True := ⟨M, _, _, _, _, _, b, S, ρ, a, ε, Φ, hW,
    as_perf fun γ => (e3.2.2 γ).1, fun _ γ => (e3.2.2 γ).1⟩
  have hm := hM Γ E π M _ n x b S ρ a ε Φ hW
  obtain ⟨KK, _, _, ac, hA⟩ := hQ Γ E π _ n x True e1 hE
  exact ⟨E, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π, α, β, x, ρ, ε, Φ, e1, e2, e3, hW, t1, hm,
    (hC hp Γ E π _ n α β x KK ac h1 e1 e2 h4 h5 t1 hm hA).2⟩

theorem existsGraphMovingExtension_of_padicInstance (hI : PadicInstanceOfLocalHypotheses p) (hM : Mod_Cut p) : ExistsMarkedExtensionInstance p := by
  intro hp g n h1 h2
  classical
  obtain ⟨M, _, _, _, _, _, b, rfl, hb⟩ := hM.2 g n
  obtain ⟨Γ, a, a1, a2⟩ := hM.1 M n b
  obtain ⟨E, _, _, _, _, _, _, π, α, β, x, -, -, -, e1, e2, -, -, e3⟩ :=
    hI hp Γ M n b (Finset.univ.image b) a a1 ⟨hb, fun V => by simp⟩ a2 h1 h2
  exact ⟨Γ, E, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π, α, β, x, a1, e1, e2, e3⟩

end
end AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure
