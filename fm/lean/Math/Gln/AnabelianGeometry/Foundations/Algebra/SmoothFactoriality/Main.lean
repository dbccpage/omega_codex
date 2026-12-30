import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.WeightZeroSystems
import Gln.AnabelianGeometry.Foundations.Valuations.FormalArcs.ExistsArc
import Gln.AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.HypersurfaceHeightOne
import Gln.AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.ResidueEvaluation
import Gln.AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.StandardEtaleKernel
import Gln.AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.LocalGenerator
import Gln.AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.VariableShift

noncomputable section
open Classical

namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution

open MvPolynomial PadicSections.G.FunctionFieldLanglands.TaylorTranslationMap

theorem smooth_factoriality_holds : HeightOnePrimesLocallyPrincipal := by
  intro k A _ _ _ _ _ _ P m hP hht hm
  by_cases hPm : P ≤ m
  swap
  · obtain ⟨s0, hs0P, hs0m⟩ := Set.not_subset.1 hPm
    exact ⟨s0, hs0P, s0, hs0m, fun y _ => dvd_mul_right s0 y⟩
  haveI : Algebra.FinitePresentation k A := Algebra.Smooth.finitePresentation
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : Algebra.IsSmoothAt k m := PadicSections.G.FunctionFieldLanglands.SmoothArcExistence.smoothAt k A m
  obtain ⟨f, hfm, n, instR, hsc, hstd⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (S := A) (p := m)
  let Af := Localization.Away f
  let Pr : StandardEtalePresentation (MvPolynomial (Fin n) k) Af :=
    hstd.nonempty_standardEtalePresentation.some
  let T := Localization.AtPrime m
  have hfu : IsUnit (algebraMap A T f) := IsLocalization.map_units T (⟨f, hfm⟩ : m.primeCompl)
  let ι : Af →+* T := IsLocalization.Away.lift f hfu
  have hι : ∀ a, ι (algebraMap A Af a) = algebraMap A T a := fun a => IsLocalization.Away.lift_eq f hfu a
  let ιk : Af →ₐ[k] T :=
    { ι with
      commutes' := fun c => by
        show ι (algebraMap k Af c) = algebraMap k T c
        rw [IsScalarTower.algebraMap_apply k A Af, hι, ← IsScalarTower.algebraMap_apply] }
  let ψ : MvPolynomial (Fin n) k →ₐ[k] T := ιk.comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin n) k) Af)
  obtain ⟨ev, hev⟩ := PadicSections.G.FunctionFieldLanglands.QuotientEvaluationMap.exists_ev k A m
  let x' := ι Pr.x
  let z0 := ev x'
  let zt : Fin n → k := fun i => ev (ψ (X i))
  let πm := π ψ x' z0 zt
  let F := Λ z0 zt Pr.f
  have hΛ : ∀ q, πm (Λ z0 zt q) = ι (Polynomial.aeval Pr.x q) := by
    intro q
    rw [π_Λ, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval_map]
    rfl
  have hev0 : ∀ a, ev (πm a) = eval 0 a := ev_π ψ x' z0 zt ev rfl (fun i => rfl)
  have hunit : ∀ a, eval 0 a ≠ 0 → IsUnit (πm.toRingHom a) := by
    intro a ha; exact (hev _).1 (by rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hev0]; exact ha)
  have evalnz : ∀ a, IsUnit (πm a) → eval 0 a ≠ 0 := by
    intro a ha; rw [← hev0]; exact (hev _).2 ha
  have ugx : IsUnit (ι (Polynomial.aeval Pr.x Pr.g)) := Pr.hasMap.2.map ι
  have uA : ∀ u : A, u ∉ m → IsUnit (algebraMap A T u) := fun u hu =>
    IsLocalization.map_units T (⟨u, hu⟩ : m.primeCompl)
  have rep := Pr.exists_mul_aeval_x_g_pow_eq_aeval_x
  let πr : MvPolynomial (Fin (n + 1)) k →+* T := πm.toRingHom
  have hπr : ∀ a, πr a = πm a := fun a => rfl
  have hunit' : ∀ a, eval 0 a ≠ 0 → IsUnit (πr a) := hunit
  have hsurj : ∀ t, ∃ a s, eval 0 s ≠ 0 ∧ πr a = t * πr s := by
    intro t
    obtain ⟨a0, u, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl t
    obtain ⟨p, j, hp⟩ := rep (algebraMap A Af a0)
    obtain ⟨pu, ju, hpu⟩ := rep (algebraMap A Af u)
    have e1 : πr (Λ z0 zt (p * Pr.g ^ ju)) =
        algebraMap A T a0 * ι (Polynomial.aeval Pr.x Pr.g) ^ j * ι (Polynomial.aeval Pr.x Pr.g) ^ ju := by
      rw [hπr, hΛ, map_mul, map_pow, map_mul, map_pow, ← hp, map_mul, map_pow, hι]
    have e2 : πr (Λ z0 zt (pu * Pr.g ^ j)) =
        algebraMap A T u * ι (Polynomial.aeval Pr.x Pr.g) ^ ju * ι (Polynomial.aeval Pr.x Pr.g) ^ j := by
      rw [hπr, hΛ, map_mul, map_pow, map_mul, map_pow, ← hpu, map_mul, map_pow, hι]
    refine ⟨Λ z0 zt (p * Pr.g ^ ju), Λ z0 zt (pu * Pr.g ^ j), ?_, ?_⟩
    · apply evalnz
      rw [← hπr, e2]
      exact ((uA u u.2).mul (ugx.pow _)).mul (ugx.pow _)
    · rw [e1, e2]
      have := IsLocalization.mk'_spec T a0 u
      rw [← this]
      ring
  have hker : ∀ a, πr a = 0 → ∃ s, eval 0 s ≠ 0 ∧ s * a ∈ Ideal.span {F} := by
    intro a ha
    obtain ⟨q, rfl⟩ := (Λ z0 zt).surjective a
    have h1 : ι (Polynomial.aeval Pr.x q) = 0 := by rw [← hΛ, ← hπr]; exact ha
    obtain ⟨⟨a', fp⟩, hy⟩ := IsLocalization.surj (Submonoid.powers f) (Polynomial.aeval Pr.x q)
    have h2 : algebraMap A T a' = 0 := by
      rw [← hι]; simp only at hy; rw [← hy, map_mul, h1, zero_mul]
    obtain ⟨w, hw⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl T a').1 h2
    have h3 : algebraMap A Af w * Polynomial.aeval Pr.x q = 0 := by
      have hfp : IsUnit (algebraMap A Af fp) := IsLocalization.map_units Af fp
      refine (hfp.mul_left_eq_zero).1 ?_
      simp only at hy
      rw [mul_assoc, hy, ← map_mul, hw, map_zero]
    obtain ⟨pw, jw, hpw⟩ := rep (algebraMap A Af w)
    have h4 : Polynomial.aeval Pr.x (pw * q) = 0 := by
      rw [map_mul, ← hpw, mul_comm (algebraMap A Af w), mul_assoc, h3, mul_zero]
    obtain ⟨j, c, hc⟩ := PadicSections.G.FunctionFieldLanglands.KernelOfAeval.ker_aeval Pr (pw * q) h4
    refine ⟨Λ z0 zt (Pr.g ^ j * pw), ?_, ?_⟩
    · apply evalnz
      rw [hΛ, map_mul, map_pow, map_mul, ← hpw]
      simp only [map_mul, map_pow, hι]
      exact (ugx.pow _).mul ((uA w w.2).mul (ugx.pow _))
    · rw [Ideal.mem_span_singleton]
      refine ⟨Λ z0 zt c, ?_⟩
      rw [← map_mul, ← map_mul, ← hc, mul_assoc]
  have hF : πr F = 0 := by rw [hπr, hΛ, Pr.hasMap.1, map_zero]
  have hmon : (finSuccEquiv k n F).Monic := by
    rw [finSuccEquiv_eq_taylor_map]
    show (Polynomial.taylor _ _).leadingCoeff = 1
    rw [Polynomial.leadingCoeff_taylor]
    exact Pr.monic_f.map _
  have hd0 : coeff (Finsupp.single 0 1) F ≠ 0 := by
    have hc1 : coeff (Finsupp.single 0 1) F = eval 0 ((finSuccEquiv k n F).coeff 1) := by
      rw [MvPolynomial.eval_zero, constantCoeff_eq, finSuccEquiv_coeff_coeff]
      congr 1
      ext i
      cases i using Fin.cases with
      | zero => simp
      | succ i => simp
    rw [hc1, finSuccEquiv_eq_taylor_map, Polynomial.taylor_coeff_one]
    have hev' : (eval (0 : Fin n → k)).comp (τ' zt).toRingEquiv.toRingHom = (ev.comp ψ).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [τ']
      · intro i; simp [τ', zt]
    have hu' : IsUnit (ι (Polynomial.aeval Pr.x Pr.f.derivative)) := Pr.hasMap.isUnit_derivative_f.map ι
    have hval : ev (ι (Polynomial.aeval Pr.x Pr.f.derivative)) =
        (Pr.f.derivative.map (ev.comp ψ).toRingHom).eval z0 := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval_map]
      have := Polynomial.hom_eval₂ Pr.f.derivative (ι.comp (algebraMap _ Af)) ev.toRingHom (ι Pr.x)
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at this
      rw [this]
      rfl
    have hlhs : eval 0 (Polynomial.eval (C z0) (Polynomial.derivative
        (Pr.f.map (τ' zt).toRingEquiv.toRingHom))) =
        (Pr.f.derivative.map (ev.comp ψ).toRingHom).eval z0 := by
      rw [Polynomial.eval, Polynomial.hom_eval₂, ← Polynomial.eval_map, Polynomial.derivative_map,
        Polynomial.map_map, RingHom.comp_id, hev', eval_C]
    rw [hlhs, ← hval]
    exact (hev _).2 hu'
  have hdisj : Disjoint (m.primeCompl : Set A) (P : Set A) :=
    Set.disjoint_left.2 (fun a ha haP => ha (hPm haP))
  haveI : (P.map (algebraMap A T)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl T P hP hdisj
  have hht' : (P.map (algebraMap A T)).height = 1 := by
    rw [IsLocalization.height_map_of_disjoint m.primeCompl P hdisj, hht]
  obtain ⟨b, hb⟩ := PadicSections.G.FunctionFieldLanglands.LineRestrictionCoeff.hypersurface_height_one_prime_principal T πr hunit' hsurj F hker hF hmon hd0
    (P.map (algebraMap A T)) hht'
  haveI : m.IsPrime := hm.isPrime
  exact PadicSections.G.FunctionFieldLanglands.LocalGeneratorPullback.pullback m P hPm b hb

end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
