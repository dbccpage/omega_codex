import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.SatoTateVarieties.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.SatoTateVarieties.AlgebraicParameters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.Automorphy

open NumberField Filter

namespace GeneralLinearForms.Link.ST
open GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂

theorem joinLawVarieties_of (C : V.Core) : JoinLawVarieties := fun J _ a ha => by
  obtain ⟨L, _, _, Θ, Z, N, h, ab, all⟩ := C
  obtain ⟨ι, i⟩ := FiniteCoverTheory.Main.setting.infinite N h
  obtain ⟨Λ⟩ := (FiniteCoverTheory.Main.setting.labels h ab i ℚ).1
  refine Var.law_of_represents (Θ := Θ) h (fun i => ?_) fun i => ?_ <;> obtain ⟨d, c, S, M, α, j, s, x, l, e⟩ := ha i <;> rw [e]
  · exact ((all d c S s).2 M α x j l).represents Λ
  obtain ⟨e, he⟩ := rational_places_aux_one
  have big : ∀ᶠ p : Nat.Primes in cofinite, M ≤ p.1 := Subtype.val_injective.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ eventually_ge_atTop _)
  refine (e.symm.injective.tendsto_cofinite.eventually big).mono fun v big => ?_
  obtain ⟨p, rfl⟩ := e.surjective v
  rw [e.symm_apply_apply] at big
  rw [(he p).1]
  have := Fact.mk p.2
  obtain ⟨size, count⟩ := x p big p.2
  exact Var.algebraic_div (A := (α · p)) p.2.one_lt size (fun m => ⟨_, count (GaloisField p (m + 1)) _ (GaloisField.card p _ m.succ_ne_zero)⟩) l

theorem joinLawAt_of (C : VarietiesAreParameters) (K : Type) [Field K] [NumberField K] : JoinLawAt K := fun J _ a ha => by
  obtain ⟨L, _, _, Θ, h, all⟩ := C
  refine Var.law_of_represents (Θ := Θ) h (fun i => ?_) fun i => ?_ <;> obtain ⟨d, c, S, α, j, s, x, l, e⟩ := ha i <;> rw [e]
  · exact (all K d c S s).2 α x j l
  refine x.mono fun v ⟨size, count⟩ => Var.algebraic_div (GaussianFoundations.Ideles.one_lt_pnorm v) size (fun m => ?_) l
  let _ := Ideal.Quotient.field v.asIdeal
  obtain ⟨p, _⟩ := CharP.exists (𝓞 K ⧸ v.asIdeal)
  have := Fact.mk (CharP.char_is_prime (𝓞 K ⧸ v.asIdeal) p)
  refine ⟨_, count (FiniteField.Extension (𝓞 K ⧸ v.asIdeal) p (m + 1)) ((algebraMap (𝓞 K ⧸ v.asIdeal) _).comp (Ideal.Quotient.mk _)) _ ?_
    (FiniteField.natCard_extension ..)⟩
  rw [RingHom.ker_comp_of_injective _ (algebraMap (𝓞 K ⧸ v.asIdeal) _).injective, Ideal.mk_ker]

end GeneralLinearForms.Link.ST
