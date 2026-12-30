import Gln.AbelianVarieties.ThetaFunctions.Assembly.Lemmas
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.AlgebraicMapDefs
import Gln.AbelianVarieties.ThetaFunctions.Exponential.DifferentialsBaseChange
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.CountableSubfield
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.ComplexEmbedding
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.ConjugateExponentialStatement
import Gln.AbelianVarieties.ThetaFunctions.Exponential.Conjugate
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.BaseChangeMorphism
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.OpenStabilizerHom
import Gln.AbelianVarieties.ThetaFunctions.Exponential.EtaleChart
import Gln.AbelianVarieties.ThetaFunctions.Meromorphic.Defs
import Gln.AbelianVarieties.ThetaFunctions.ThetaSeries.OsgoodLemma

namespace TorusMeromorphicFunctions.B.G

open Five ThetaGeometricPoints Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : Fld} {A : AbVar K} {σ : K →+* ℂ} {V : A.X.left.Opens}

open ValuativeLift ExponentialDifferentials in
theorem exists_ball_analytic_quotient_ev {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I → ℂ) →+ AdditiveValuedPoints A σ} (k : IsExp t u)
    (s : Γ(A.X.left, V)) (a : I → ℂ) : ∃ r > 0, ∀ b ∈ Metric.ball a r, ⊤ ≤ (u b).mor ⁻¹ᵁ V →
      ∃ p q : (I → ℂ) → ℂ, ∀ z ∈ Metric.ball a r, AnalyticAt ℂ p z ∧ AnalyticAt ℂ q z ∧
        (∃ᶠ w in 𝓝 z, q w ≠ 0) ∧ (q z ≠ 0 → ⊤ ≤ (u z).mor ⁻¹ᵁ V ∧ p z = q z * ev (u z).mor V s) := by
  obtain ⟨R, θ, _, y, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := (u a).mor (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨U, h₁, h₂, h₃⟩ := exists_sec (S := R) θ
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 (k.hol U 0).1 a fun x _ => by
    obtain ⟨y, e⟩ := y
    have := h₁ (Set.mem_univ y)
    rw [show x = IsLocalRing.closedPoint ℂ from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _]
    exact show _ ∈ U from e ▸ this
  have : Nonempty (R →+* ℂ) := ⟨(exists_rep (R := R) θ (u a).mor (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr (Metric.mem_ball_self r0) (Set.mem_univ x)))).choose⟩
  choose! Z hZ using fun z (m : z ∈ Metric.ball a r) => exists_rep (R := R) θ (u z).mor (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr m (Set.mem_univ x)))
  have an : ∀ x, AnalyticOnNhd ℂ (Z · x) (Metric.ball a r) := fun x => by
    obtain ⟨s', rfl⟩ := h₂ x
    exact ((AnalyticThetaSeries.K.analytic_of_differentiableOn (k.hol U s').1 (k.hol U s').2).mono hr).congr
      Metric.isOpen_ball fun z m => by
        rw [hZ z m]
        exact (ev_comp h₁ _).2 s'
  refine ⟨r, r0, fun b m v => ?_⟩
  obtain ⟨f, g, f0, e⟩ := ev_loc (S := R) θ (z₀ := Z b) (hZ b m ▸ v) s
  refine ⟨(Z · g), (Z · f), fun z n => ⟨an g z n, an f z n, fun q => f0
    ((an f).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball a r).isPreconnected n
      (q.mono fun w => not_not.1) m), fun q => ?_⟩⟩
  rw [hZ z n, (e ℂ _ q).2]
  exact ⟨(e ℂ _ q).1, (mul_div_cancel₀ _ q).symm⟩

theorem isLocallyAnalyticQuotient_ev {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I → ℂ) →+ AdditiveValuedPoints A σ} (k : IsExp t u)
    (s : Γ(A.X.left, V)) : IsLocallyAnalyticQuotient fun z => ev (u z).mor V s := by
  choose r r0 h using exists_ball_analytic_quotient_ev k s
  have n : ∀ a ∈ closure {z | ⊤ ≤ (u z).mor ⁻¹ᵁ V}, ∃ b ∈ Metric.ball a (r a), ⊤ ≤ (u b).mor ⁻¹ᵁ V :=
    fun a m => mem_closure_iff_nhds.1 m _ (Metric.ball_mem_nhds a (r0 a))
  have c : closure {z | ⊤ ≤ (u z).mor ⁻¹ᵁ V} = Set.univ := IsClopen.eq_univ ⟨isClosed_closure,
    Metric.isOpen_iff.2 fun a m => ⟨r a, r0 a, fun z q => by
      obtain ⟨b, b1, b2⟩ := n a m
      obtain ⟨f, g, e⟩ := h a b b1 b2
      refine mem_closure_iff_frequently.2 (((e z q).2.2.1.and_eventually
        (Metric.isOpen_ball.mem_nhds q)).mono fun w v => ((e w v.2).2.2.2 v.1).1)⟩⟩
    ⟨0, subset_closure k.mem⟩
  intro a
  obtain ⟨b, b1, b2⟩ := n a (c.ge trivial)
  obtain ⟨f, g, e⟩ := h a b b1 b2
  have := e a (Metric.mem_ball_self (r0 a))
  exact ⟨f, g, this.1, this.2.1, this.2.2.1, mem_of_superset (Metric.ball_mem_nhds a (r0 a))
    fun w v q => ((e w v).2.2.2 q).2⟩

theorem cpt_of {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : AddSubgroup E} (s : Submodule.span ℝ (Λ : Set E) = ⊤) :
    ∃ C, IsCompact C ∧ ∀ z, ∃ l ∈ Λ, z + l ∈ C := by
  let b := Module.Basis.ofSpan s.ge
  have : Finite _ := Module.Finite.finite_basis b
  refine ⟨_, (ZSpan.fundamentalDomain_isBounded b).isCompact_closure, fun z => ?_⟩
  obtain ⟨l, e, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b z
  exact ⟨l, (Submodule.span_le (p := Λ.toIntSubmodule)).2 (Module.Basis.ofSpan_subset s.ge) l.2,
    subset_closure (add_comm l.1 z ▸ e)⟩

end TorusMeromorphicFunctions.B.G
