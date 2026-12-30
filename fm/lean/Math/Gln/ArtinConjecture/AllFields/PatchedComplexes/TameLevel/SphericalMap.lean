import Gln.ArtinConjecture.AllFields.PatchedComplexes.TameLevel.LocalModules
import Gln.ArtinConjecture.AllFields.PatchedComplexes.TameLevel.PrincipalSeries
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Tm
open Cx Ch Cx.Lc Cx.HeckeOperators Cx.Ind Function
open Cx.BorelIwasawa hiding dg
variable {p N : ℕ} [Fact p.Prime] {K R W σ : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup σ] [Module R σ] {X : Side p K} {S T : Set (Pl K)} {v : Pl K} {δ : Fin N → (Af K)ˣ →* Rˣ}
  {Λ : Type} [CommRing Λ] [Algebra R Λ] {A : Set (Pos K)}

theorem coord_nat {B σ' W' : Type} [AddCommGroup σ'] [Module R σ'] [AddCommGroup W'] [Module R W'] (E : (B →₀ σ) ≃ₗ[R] W) (E' : (B →₀ σ') ≃ₗ[R] W')
    (f : W →ₗ[R] W') (u : σ →+ σ') (h : ∀ b m, f (E (.single b m)) = E' (.single b (u m))) (x b) : E'.symm (f x) b = u (E.symm x b) := by
  obtain ⟨w, rfl⟩ := E.surjective x
  induction w using Finsupp.induction_linear <;> simp [*, Finsupp.single_apply, apply_ite u]

variable (X S v δ A Λ)

abbrev raiseLevelChains : (X.ord S δ A Λ).Ch →ₗ[R] (X.ord (insert v S) δ A Λ).Ch := Sys.map _ _ id (raise X v δ)

def kosOp (i : Fin N) : Module.End R (X.ord S δ A Λ).Ch := hecke v (i + 1) _ - cf (fun j => (δ j (unif v) : R)) (i + 1) • 1

def localHeckeOperator₂ (i : Fin N) : Module.End Λ (Lat (v.adicCompletion K) Λ N) := ((-1) ^ (i.1 + 1) * Ideal.absNorm v.asIdeal ^ (i.1 + 1).choose 2 : Λ) • tt (completionValuationRing v) (i + 1) -
  cf (fun j => (Ideal.absNorm v.asIdeal : Λ) ^ j.rev.1 * yy X v δ Λ j) (i + 1) • 1

variable {X S v δ A Λ} (c : IsChar p S δ) (hv : v ∉ S) (hA : X.IsSupp S A) (un : diamondIdeal v δ ≤ RingHom.ker (algebraMap R Λ))
include c hv hA un

theorem exists_model : ∃ (B : Type) (E : (X.ord S δ A Λ).Ch ≃ₗ[R] B →₀ Lat _ Λ N) (E' : (X.ord (insert v S) δ A Λ).Ch ≃ₗ[R] B →₀ unramifiedPrincipalSeries₃ (completionValuationRing v) (yy X v δ Λ)),
    (∀ i x b, E (kosOp X S v δ Λ A i x) b = localHeckeOperator₂ X v δ Λ i (E x b)) ∧ ∀ x b, (E' (raiseLevelChains X S v δ Λ A x) b).1 = poissonTransform (completionValuationRing v) (yy X v δ Λ) (E x b) := by
  obtain ⟨B, s, e, o, h⟩ := exists_sum c hv hA
  obtain ⟨E, a⟩ := h (isAt_lat X δ Λ c.lev hv) fun _ _ => .rfl
  obtain ⟨E', a'⟩ := h (isAt_insert_prin_subtype X c.lev hv un) (by simp +contextual)
  refine ⟨B, E.symm, E'.symm, fun i => coord_nat E E _ (localHeckeOperator₂ X v δ Λ i).toAddMonoidHom fun b m => ?_, fun x b =>
    congrArg Subtype.val (coord_nat E E' _ ((poissonTransform _ _).codRestrict _ (pois_mem_prin _ _)).toAddMonoidHom (fun b m => ?_) x b)⟩
  · simp only [LinearMap.toAddMonoidHom_coe, localHeckeOperator₂, kosOp, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, absNorm_pow_mul_yy c.lev hv]
    rw [← map_signedEsymm (algebraMap R Λ), algebraMap_smul, Finsupp.single_sub, ← Finsupp.smul_single (cf _ _), map_sub, E.map_smul, sub_left_inj, a, a, hecke,
      (X.isMap_hecke c.lev hv hA _).map_of (ten_jl_mem_ps c.lev hv (o b) m), List.map_id, heckeP_ten_jl c.lev hv (o b) m i.2]
  · rw [a, a', (isMap_raise c.lev hv c hA un).map_of (ten_jl_mem_ps c.lev hv (o b) m), List.map_id, raise_tensorAt (o b)]; rfl

theorem raiseLevelChains_kosOp (i x) : raiseLevelChains X S v δ Λ A (kosOp X S v δ Λ A i x) = 0 := by
  obtain ⟨B, E, E', t, r⟩ := exists_model c hv hA un
  refine E'.map_eq_zero_iff.1 (Finsupp.ext fun b => Subtype.ext ?_)
  simp only [r, t, localHeckeOperator₂, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, LinearMap.map_smul, ← card_residueField_completionValuationRing]
  exact sub_eq_zero.2 (smul_pois_tt_eq_cf_smul_pois (completionValuationRing v) _ i.2 _)

theorem almost_chains (su : Surjective (algebraMap R Λ)) (hp : (p : Λ) = 0) :
    Almost (kosOp X S v δ Λ A) (disc fun j => (δ j (unif v) : R)) (raiseLevelChains X S v δ Λ A · = 0) ∧
      ∀ y, ∃ x, raiseLevelChains X S v δ Λ A x = (disc fun j => (δ j (unif v) : R)) • y := by
  obtain ⟨B, E, E', t, r⟩ := exists_model c hv hA un
  obtain ⟨ζ, z⟩ := X.mu
  have dv := EpsilonCharacter.dvd_absNorm (v := v) (n := p) (fun h => hv (c.lev.wild h)) (z.map_of_injective (algebraMap K _).injective)
  have q : (Ideal.absNorm v.asIdeal : Λ) = 1 := by
    simpa [hp, Nat.cast_pred (Nat.pos_of_ne_zero (EpsilonCharacter.absNorm_ne v)), sub_eq_zero] using Nat.cast_dvd_cast (α := Λ) dv
  have e : (disc fun j => (yy X v δ Λ j : Λ)) = algebraMap R Λ (disc fun j => (δ j (unif v) : R)) := by
    simp only [disc, map_prod, map_sub, ← absNorm_pow_mul_yy (X := X) c.lev hv, q, one_pow, one_mul]
  obtain ⟨a, o⟩ := almost_lat (completionValuationRing v) (Loc.isDeep_units_adic v dv hp) (yy X v δ Λ)
  simp only [localHeckeOperator₂, q, one_pow, one_mul, mul_one] at t
  rw [e] at a o
  refine ⟨(a.restrict su).sum E t fun x z b => by rw [← r, z, map_zero]; rfl, fun y => ?_⟩
  choose m k using fun b => o _ (E' y b).2
  refine ⟨E.symm (.indicator (E' y).support fun b _ => m b), E'.injective (Finsupp.ext fun b => Subtype.ext ?_)⟩
  by_cases h : E' y b = 0 <;> simp [r, h, k]

end ArtinAllFields.Tm
