import Mathlib

noncomputable section
open Classical

namespace PadicSections.G.FunctionFieldLanglands.ArcLiftInjective

variable {ka F : Type} [Field ka] [Field F] [Algebra ka F]

theorem shift_injective (n : ℕ) (s : Fin n → PowerSeries F) (hs : AlgebraicIndependent F s)
    (c : Fin n → F) :
    Function.Injective (MvPolynomial.aeval (R := ka)
      (fun i => PowerSeries.C (c i) + s i) : MvPolynomial (Fin n) ka → PowerSeries F) := by
  let sh : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
    MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (c i)
  let sh' : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
    MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (c i)
  have hsh : sh'.comp sh = AlgHom.id F _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [sh, sh']
  have hinj : Function.Injective sh := by
    intro x y h
    have := congrArg sh' h
    rwa [← AlgHom.comp_apply, hsh, ← AlgHom.comp_apply, hsh] at this
  have hs' : Function.Injective (MvPolynomial.aeval (R := F) s) :=
    (algebraicIndependent_iff_injective_aeval).1 hs
  have heq : ∀ x : MvPolynomial (Fin n) ka,
      MvPolynomial.aeval (R := ka) (fun i => PowerSeries.C (c i) + s i) x =
        MvPolynomial.aeval (R := F) s (sh (MvPolynomial.map (algebraMap ka F) x)) := by
    intro x
    induction x using MvPolynomial.induction_on with
    | C a => simp [sh, MvPolynomial.algebraMap_eq, PowerSeries.algebraMap_apply]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.map_X, sh]
      simp [add_comm]
  intro x y h
  rw [heq, heq] at h
  exact MvPolynomial.map_injective _ (algebraMap ka F).injective (hinj (hs' h))

theorem lift_injective {R S T : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [CommRing T] [Algebra R T] (P : StandardEtalePresentation R S)
    (ψ : S →ₐ[R] T) (hR : Function.Injective (algebraMap R T)) : Function.Injective ψ := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  by_contra hy0
  obtain ⟨p, k, hpk⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x y
  have hg : Polynomial.aeval P.x P.g ≠ 0 := P.hasMap.2.ne_zero
  have hw0 : Polynomial.aeval P.x p ≠ 0 := by
    rw [← hpk]; exact mul_ne_zero hy0 (pow_ne_zero _ hg)
  have hx : IsIntegral R P.x := ⟨P.f, P.monic_f, by simpa [Polynomial.aeval_def] using P.hasMap.1⟩
  have hw : IsIntegral R (Polynomial.aeval P.x p) := by
    have hmem : Polynomial.aeval P.x p ∈ Algebra.adjoin R {P.x} := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p, rfl⟩
    exact IsIntegral.of_mem_of_fg _ hx.fg_adjoin_singleton _ hmem
  have hmem : Polynomial.aeval P.x p ∈ RingHom.ker ψ := by
    rw [RingHom.mem_ker, ← hpk, map_mul, hy, zero_mul]
  have hne := Ideal.comap_ne_bot_of_integral_mem hw0 hmem hw
  apply hne
  rw [eq_bot_iff]
  intro r hr
  rw [Ideal.mem_comap, RingHom.mem_ker] at hr
  rw [Ideal.mem_bot]
  apply hR
  rw [map_zero, ← hr]
  exact (ψ.commutes r).symm

end PadicSections.G.FunctionFieldLanglands.ArcLiftInjective
