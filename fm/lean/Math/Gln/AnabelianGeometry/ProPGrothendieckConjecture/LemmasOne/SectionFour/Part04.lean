import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionFour.Part03

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function Filter PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open scoped Classical
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} (E : El P b a ε)
def p0L : E.toSv.Z →ₗ[ℚ_[l]] ℂ_[l] where
  toFun e := P.θ (E.V.lg (0, 0) e)
  map_add' x y := by rw [map_add, map_add]
  map_smul' c x := by
    rw [((E.V.pe (0, 0)).1 x).2.1 c, map_mul, (P.cs _).1, RingHom.id_apply, Algebra.smul_def]; rfl
theorem p0L_g {σ : Au l} (hσ : IsIsometryFixingField k σ) (e) : p0L E (E.V.g σ e) = σ (p0L E e) := by
  show P.θ (E.V.lg (0, 0) (E.V.g σ e)) = _
  rw [((E.V.pe (0, 0)).1 e).2.2 σ hσ, ((P.ga σ hσ).2.2.2.2 _).1]; rfl
theorem p0_exp (ν : ℂ_[l]) (hν : ‖ν‖ ≤ ((l : ℝ) ^ 2)⁻¹) : ∃ x : E.toSv.Z, E.toSv.at x 0 ∈ E.C.toCe.G ρ ∧ p0L E x = ν := by
  obtain ⟨hρ0, hρ1, -, -, -, -⟩ := heightTwoPeriodRing_norm_bounds P
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have hΓ : ((0, 0) : PolarIndex 0) ∈ E.D.Γ := by rw [(legendre_parameter_rationality E).2.2.1]; exact Finset.mem_singleton_self _
  have he : E.C.h (DiscMonomial₂ E.toSv 0 (-1)) = DiscMonomial₂ E.toSv 0 (-1) := by simpa using projection_discMonomial E.toSv (0, 0) hΓ
  have hz : E.C.h (E.C.c ν * DiscMonomial₂ E.toSv 0 (-1)) = E.C.c ν * DiscMonomial₂ E.toSv 0 (-1) := by
    rw [((hL3 0 _ _ _ E.D E.C).2.1 ν _).2.2, he]
  have nz : ‖E.C.c ν * DiscMonomial₂ E.toSv 0 (-1)‖ ≤ ‖ν‖ :=
    (norm_mul_le _ _).trans ((mul_le_mul (norm_const_le₂ E.C.toLr ν) (norm_discMonomial_le_one _ _ _) (norm_nonneg _) (norm_nonneg _)).trans (mul_one _).le)
  obtain ⟨u, ⟨hu1, hu2⟩, -⟩ := (hN3 l _ E.C.toCe (bundledCover_splitting_padic_condition hL3 E.toSv)).2.1 _ (nz.trans hν)
  have l2 : ((l : ℝ) ^ 2)⁻¹ ≤ (l : ℝ)⁻¹ := inv_anti₀ (by linarith) (le_self_pow₀ hl1 two_ne_zero)
  have sm : ‖u - 1‖ ≤ ρ := hu1.trans (nz.trans (hν.trans (l2.trans P.ul.2.2.1)))
  have hU : U1 u := lt_of_le_of_lt sm hρ1
  have hg := class_mem_filtration_of_norm_sub_one_le E.C hU sm
  obtain ⟨x, hx⟩ := exists_system_level_zero_eq E (coverFiltration_mono E.C hρ1.le hg)
  refine ⟨x, hx ▸ hg, ?_⟩
  have e1 : lg0 E.toSv x = E.C.c ν * DiscMonomial₂ E.toSv 0 (-1) := by
    show E.V.L (E.toSv.at x 0) = _
    rw [hx, E.V.md.2.2.1 u hU, hu2, hz]
  show P.θ (E.V.lg (0, 0) x) = ν
  rw [((E.V.pe (0, 0)).2 x).2.1, show E.V.L (E.C.toCe.at x 0) = _ from e1]
  show E.C.co _ 0 (-(((0 : ℕ) : ℤ) + 1)) = ν
  rw [co_c_mul, coeff_discMonomial_apply]; simp
def p0U (u : E.toSv.Z →+ R) : Prop := P.IsPeriod₂ E.V.g u ∧ (∀ x, Tendsto (fun n => P.Φ^[n] (u x)) atTop (nhds 0)) ∧
  ∃ M : ℝ, ∀ x : E.toSv.Z, E.toSv.at x 0 ∈ E.C.toCe.G ρ → ‖u x‖ ≤ M
variable {E}
theorem p0U_add {u u'} (h : p0U E u) (h' : p0U E u') : p0U E (u + u') := by
  obtain ⟨h1, h2, M, h3⟩ := h
  obtain ⟨h1', h2', M', h3'⟩ := h'
  refine ⟨fun x => ⟨add_mem (h1 x).1 (h1' x).1, fun c => ?_, fun σ hσ => ?_⟩, fun x => ?_, M + M', fun x hx => (norm_add_le _ _).trans (add_le_add (h3 x hx) (h3' x hx))⟩
  · show u (c • x) + u' (c • x) = _ * (u x + u' x)
    rw [(h1 x).2.1, (h1' x).2.1, mul_add]
  · show u (E.V.g σ x) + u' (E.V.g σ x) = P.ac σ (u x + u' x)
    rw [(h1 x).2.2 σ hσ, (h1' x).2.2 σ hσ, map_add]
  · show Tendsto (fun n => P.Φ^[n] (u x + u' x)) atTop (nhds 0)
    simpa [iterate_map_add] using (h2 x).add (h2' x)
theorem sectionFour_lemma1 {u} (h : p0U E u) (d : k.1) : p0U E ((AddMonoidHom.mulLeft (P.al d)).comp u) := by
  obtain ⟨h1, h2, M, h3⟩ := h
  refine ⟨fun x => ⟨mul_mem ⟨_, (P.cs d).2.1⟩ (h1 x).1, fun c => ?_, fun σ hσ => ?_⟩, fun x => ?_, ‖(d : ℂ_[l])‖ * M, fun x hx => ?_⟩
  · show P.al d * u (c • x) = _ * (P.al d * u x)
    rw [(h1 x).2.1, mul_left_comm]
  · show P.al d * u (E.V.g σ x) = P.ac σ (P.al d * u x)
    rw [(h1 x).2.2 σ hσ, map_mul, (P.ga σ hσ).2.2.1]
  · have e : ∀ n, P.Φ^[n] (P.al d * u x) = P.al d * P.Φ^[n] (u x) := fun n => by
      rw [iterate_map_mul, iterate_fixed (P.cs d).2.1]
    show Tendsto (fun n => P.Φ^[n] (P.al d * u x)) atTop (nhds 0)
    simpa [e] using (h2 x).const_mul (P.al d)
  · show ‖P.al d * u x‖ ≤ _
    rw [(P.cs d).2.2.1]
    exact mul_le_mul_of_nonneg_left (h3 x hx) (norm_nonneg _)
end ProPGrothendieck.ProPGrothendieckLemmas
