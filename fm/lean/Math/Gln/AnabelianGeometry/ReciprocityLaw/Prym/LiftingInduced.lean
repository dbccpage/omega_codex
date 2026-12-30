import Gln.AnabelianGeometry.ReciprocityLaw.Prym.LiftingParts

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting
open Module Polynomial Function

theorem exists_eq_sum_expand {R : Type} [CommRing R] {q : ℕ} (hq : 0 < q) (f : R[X]) :
    ∃ g : Fin q → R[X], f = ∑ r, expand R q (g r) * X ^ r.1 := by
  induction f using Polynomial.induction_on' with
  | add f f' hf hf' =>
    obtain ⟨g, rfl⟩ := hf
    obtain ⟨g', rfl⟩ := hf'
    exact ⟨g + g', by simp [add_mul, Finset.sum_add_distrib]⟩
  | monomial n a =>
    refine ⟨Pi.single ⟨n % q, Nat.mod_lt n hq⟩ (monomial (n / q) a), ?_⟩
    rw [Fintype.sum_eq_single ⟨n % q, Nat.mod_lt n hq⟩ fun r hr => by simp [hr]]
    simp [Nat.div_add_mod']

variable {K V W ι : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {D : End K V} {j : V →ₗ[K] W} {A : ι → Submodule ℤ (V →ₗ[K] W)} {σ : ι → ι} {i : ι} {p q : ℕ}

theorem comp_pow_mem_iterate (hσ : ∀ i, ∀ j ∈ A i, j ∘ₗ D ∈ A (σ i)) (hj : j ∈ A i) (n : ℕ) :
    j ∘ₗ (D ^ n) ∈ A (σ^[n] i) := by
  induction n with
  | zero => exact hj
  | succ n ih => rw [pow_succ, iterate_succ_apply']; exact hσ _ _ ih

theorem comp_aeval_mem_of_isPeriodicPt (hσ : ∀ i, ∀ j ∈ A i, j ∘ₗ D ∈ A (σ i)) (hj : j ∈ A i)
    (hq : IsPeriodicPt σ q i) (g : ℤ[X]) : j ∘ₗ aeval (D ^ q) g ∈ A i := by
  induction g using Polynomial.induction_on' with
  | add g g' hg hg' => rw [map_add, LinearMap.comp_add]; exact add_mem hg hg'
  | monomial n a =>
    have mem := comp_pow_mem_iterate hσ hj (q * n)
    rw [(hq.mul_const n).eq, pow_mul] at mem
    convert (A i).smul_mem a mem using 1
    ext v
    simp

variable [CharZero K] [hp : Fact p.Prime]

theorem aeval_eq_zero_of_comp_eq_zero (hD : D ^ p = 1) (hj : j ≠ 0) (hfix : ∀ v, D v = v → j v = 0)
    {g : ℤ[X]} (hg : j ∘ₗ aeval D g = 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) : aeval ζ g = 0 := by
  rw [← aeval_map_algebraMap ℚ, ← minpoly.dvd_iff, ← cyclotomic_eq_minpoly_rat hζ hp.out.pos,
    (cyclotomic.irreducible_rat hp.out.pos).dvd_iff_not_isCoprime]
  rintro ⟨a, b, hab⟩
  have norm (v : V) : j (ratEval D (cyclotomic p ℚ) v) = 0 := hfix _ <| by
    simpa [hD, sub_eq_zero] using congrArg (ratEval D · v)
      ((mul_comm _ _).trans (cyclotomic_prime_mul_X_sub_one ℚ p))
  have eval : (ratEval D).comp (mapRingHom (algebraMap ℤ ℚ)) = (aeval D).toRingHom :=
    ringHom_ext' (Subsingleton.elim _ _) (by simp)
  have killed (v : V) : j (ratEval D (g.map (algebraMap ℤ ℚ)) v) = 0 :=
    (congrArg (fun e : ℤ[X] →+* End K V => j (e g v)) eval).trans (LinearMap.congr_fun hg v)
  rw [mul_comm a, mul_comm b] at hab
  refine hj (LinearMap.ext fun v => ?_)
  simpa only [map_add, map_mul, map_one, LinearMap.add_apply, End.mul_apply, End.one_apply, norm,
    killed, add_zero, LinearMap.zero_apply] using congrArg (fun P => j (ratEval D P v)) hab.symm

theorem exists_mem_cyclotomicPart_apply_ne_zero (hA : iSupIndep A)
    (hσ : ∀ i, ∀ j ∈ A i, j ∘ₗ D ∈ A (σ i)) (hq : minimalPeriod σ i = q) (hD : (D ^ q) ^ p = 1)
    (hjA : j ∈ A i) (hj : j ≠ 0) (hfix : ∀ v, (D ^ q) v = v → j v = 0) {M : ℕ} (hM : M ∣ q * p)
    (hMq : ¬ M ∣ q) : ∃ v ∈ cyclotomicPart D M, j v ≠ 0 := by
  by_contra! vanishes
  have pos : 0 < q := Nat.pos_of_ne_zero fun h => hMq (h ▸ dvd_zero M)
  have hN : q * p ≠ 0 := mul_ne_zero pos.ne' hp.out.ne_zero
  have hM0 : M ≠ 0 := ne_zero_of_dvd_ne_zero hN hM
  obtain ⟨f, hf⟩ := (cyclotomic.dvd_X_pow_sub_one M ℤ).trans (dvd_pow_sub_one_of_dvd hM)
  have killed (v : V) : j (aeval D f v) = 0 := vanishes _ <| by
    rw [mem_cyclotomicPart, ← map_cyclotomic M (algebraMap ℤ K), aeval_map_algebraMap,
      ← End.mul_apply, ← map_mul, ← hf]
    simp [pow_mul, hD]
  obtain ⟨g, hg⟩ := exists_eq_sum_expand pos f
  have independent : iSupIndep (A ∘ fun r : Fin q => σ^[r] i) := hA.comp fun r r' h =>
    Fin.ext (iterate_injOn_Iio_minimalPeriod (r.2.trans_eq hq.symm) (r'.2.trans_eq hq.symm) h)
  have each (r : Fin q) : (j ∘ₗ aeval (D ^ q) (g r)) ∘ₗ (D ^ r.1) = 0 :=
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 independent Finset.univ
      (fun r => (j ∘ₗ aeval (D ^ q) (g r)) ∘ₗ (D ^ r.1))
      (fun r _ => comp_pow_mem_iterate hσ
        (comp_aeval_mem_of_isPeriodicPt hσ hjA (hq ▸ isPeriodicPt_minimalPeriod σ i) _) _)
      (LinearMap.ext fun v => by simpa [hg] using killed v) r (Finset.mem_univ r)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ M := ⟨_, Complex.isPrimitiveRoot_exp M hM0⟩
  have primitive : IsPrimitiveRoot (ζ ^ q) p := IsPrimitiveRoot.iff_orderOf.2 <|
    orderOf_eq_prime (by rwa [← pow_mul, hζ.pow_eq_one_iff_dvd]) (mt (hζ.dvd_of_pow_eq_one q) hMq)
  have unit : IsUnit D := .of_pow_eq_one ((pow_mul D q p).trans hD) hN
  have root (r : Fin q) : aeval (ζ ^ q) (g r) = 0 :=
    aeval_eq_zero_of_comp_eq_zero hD hj hfix (LinearMap.ext <|
      ((End.isUnit_iff _).1 (unit.pow r.1)).2.forall.2 (LinearMap.congr_fun (each r))) primitive
  have first : aeval ζ (cyclotomic M ℤ) = 0 := by
    rw [cyclotomic_eq_minpoly hζ (Nat.pos_of_ne_zero hM0), minpoly.aeval]
  have second : aeval ζ f = 0 := by simp [hg, root]
  simpa [first, second, derivative_X_pow, pos.ne', hp.out.ne_zero, hζ.ne_zero hM0] using
    congrArg (fun P => aeval ζ (derivative P)) hf

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting
