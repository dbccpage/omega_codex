import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.AlgebraicityStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.Integrality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.FromGeometry
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.SatoTateVarieties.TrivialCentralFactor
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.IrreducibleCovers

open NumberField Filter RamanujanSelberg FiniteCoverTheory.Statement

namespace GeneralLinearForms.Link
open GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements

theorem VarietiesAutomorphy.algebraic (C : VarietiesAreParameters) (RH : GaussianCohomology.Weil.RiemannHypothesis) (I : Covers.Integral) (K : Type) [Field K] [NumberField K] : EachDegree K fun j a =>
    ((∀ᶠ v in cofinite, ∃ P : Polynomial ℤ, P.map (Int.castRingHom ℂ) = polynomial a j v) ∧ ∃ b, IsCompatible a b j) ∧
      ((Always fun _ N ι => ∀ Λ : LanglandsGroupTheory.Labels N K, InfinitePlacesLabelled Λ ι ∧ WeightsMatch Λ ι) → IsOfWeight j a) := by
  intro d c S hS α hα j l
  obtain ⟨L, _, _, Θ, hE, h⟩ := C
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  obtain ⟨⟨Λ⟩, r⟩ := ((h K d c S hS).2 α hα j l).absolute hA
  obtain ⟨b, ρ, e⟩ := r Λ
  have mon := VarietiesAutomorphy.eventually_monic RH hS hα l
  have ne (v : Pl K) : (√(v.asIdeal.absNorm : ℝ) : ℂ) ≠ 0 := by simpa using mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot
  have int : ∀ᶠ v in cofinite, ∃ P : Polynomial ℤ, P.map (Int.castRingHom ℂ) = polynomial (fun v => (α v j).map (· / (√(Ideal.absNorm v.asIdeal : ℝ) ^ j : ℝ))) j v :=
    mon.mono fun v ⟨P, m, k⟩ => ⟨P, by
      rw [polynomial, Multiset.map_map, ← k, (IsAlgClosed.splits _).eq_prod_roots_of_monic (m.map (Int.castRingHom ℂ))]
      exact congrArg _ (Multiset.map_congr rfl fun x _ => by simp [mul_div_cancel₀, ne v, -map_mul])⟩
  have still := ST.Var.still (ST.st_two Λ hE hA) (Λ.eventually_exists.and e) (mon.mono fun v ⟨P, m, k⟩ z mz => by
    obtain ⟨x, mx, rfl⟩ := Multiset.mem_map.1 mz
    have i : IsIntegral ℤ x := ⟨P, m, (Polynomial.mem_aroots.1 (k ▸ mx)).2⟩
    have s : IsAlgebraic ℚ (√(v.asIdeal.absNorm : ℝ) : ℂ) := .of_pow two_pos (by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]; exact isAlgebraic_natCast _)
    rw [div_eq_mul_inv, Complex.ofReal_pow]
    exact (i.tower_top (A := ℚ)).isAlgebraic.mul (s.pow j).inv)
  obtain ⟨w, k⟩ := I hE hA hι K Λ b j ρ _ e (fun t x => still x t) (.inr int)
  exact ⟨⟨int, b, k⟩, fun M => let ⟨Y, u, _, s⟩ := ((M hE hA hι Λ).2 _ b j).1 ⟨ρ, w, e⟩; ⟨Y, u, s⟩⟩

variable (C : VarietiesAreParameters) (RH : GaussianCohomology.Weil.RiemannHypothesis) (I : Covers.Integral)
include C RH I

theorem varietiesAreAlgebraic_of : VarietiesAreAlgebraic := fun K _ _ d c S s α h j l => (VarietiesAutomorphy.algebraic C RH I K d c S s α h j l).1

theorem joinVarietiesWeight_of (hG : A.Geo) : JoinVarietiesWeight := fun t Q F hK hC K _ _ d c S s α h j l =>
  (VarietiesAutomorphy.algebraic C RH I K d c S s α h j l).2 ((best_of hG t Q F hK hC).2.2.2 K).2.1.1

theorem joinVarietiesPotential_of (hG : A.Geo) : JoinVarietiesPotential := by
  intro t pot K _ _
  obtain ⟨⟨-, wa, ends, -⟩, ⟨M, -⟩, -⟩ := (Descent.conclusionsOfTransfersAndPotential_of_geometry hG t pot).2.2.2 K
  refine ⟨fun d c S hS => ?_, fun d c S s α h j l => (VarietiesAutomorphy.algebraic C RH I K d c S s α h j l).2 M⟩
  obtain ⟨L, _, _, Θ, hE, h⟩ := C
  obtain ⟨-, bare⟩ := seamedBare t
  have cy := FormsAsCovers.Close.cyclotomic
  have I2 : AutomorphicGLn.Statement.IsImaginaryQuadratic GaussianRationalField := FormsAsCovers.Close.isImaginaryQuadratic
  have : IsTotallyComplex GaussianRationalField := IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) GaussianRationalField (by norm_num)
  obtain ⟨X⟩ := (Descent.endP (fun K _ _ => ⟨((AdelicTransferComparison.toBoth t).2 ℚ K).1, ((bare ℚ).2.2.2.2 K).2⟩)
    (fun n hn f => hG GaussianRationalField n f hn (allowedExponents_of_halfIntegral_exponents GaussianRationalField I2.degree (G.tI (bare GaussianRationalField).1) n (by omega) f)) pot).1
  exact ⟨(h K d c S hS).1, fun α x j l => (VarietiesAutomorphy.au ((wa L Θ hE _).1 ((h K d c S hS).2 α x j l))).auto X.toFrame ends.1 ends.2.2.1⟩

end GeneralLinearForms.Link
