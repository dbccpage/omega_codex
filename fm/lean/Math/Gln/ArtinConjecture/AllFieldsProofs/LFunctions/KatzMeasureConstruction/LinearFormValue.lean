import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.LinearFormValue
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace ArtinAllFieldsLemmas.LinearFormValue
open ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X

theorem cob_map {I J A : Type*} [AddCommGroup A] (f : I → J) :
    ∀ (s : List I) (c : List J → A), ArtinSoluble.Z.K.cob (fun t => c (t.map f)) s = ArtinSoluble.Z.K.cob c (s.map f)
  | [], _ => rfl
  | x :: s, c => by
    show c (s.map f) - ArtinSoluble.Z.K.cob (fun t => c ((x :: t).map f)) s =
      c (s.map f) - ArtinSoluble.Z.K.cob (fun t => c (f x :: t)) (s.map f)
    rw [← cob_map f s (fun t => c (f x :: t))]
    rfl

theorem unitPairList_eq_map {K : Type} [Field K] [NumberField K] (t : List Kˣ) :
    pr1 t = t.map (fun g => ((1 : GL (Fin 1) K), gl1 g)) := rfl

theorem unitPairList_map_mul {K : Type} [Field K] [NumberField K] (γ : Kˣ) (s : List Kˣ) :
    pr1 (s.map (γ * ·)) = (pr1 s).map (((1 : GL (Fin 1) K), gl1 γ) * ·) := by
  simp [pr1, List.map_map, Function.comp_def]

theorem length_unitPairList_stdList {K : Type} [Field K] [NumberField K] {n : ℕ} (u : Fin n → Kˣ) (π : Equiv.Perm (Fin n)) :
    (pr1 (stdList u π)).length = n + 1 := by
  simp [pr1, stdList]

theorem mem_of_gen {K : Type} [Field K] [NumberField K] {U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)} {n : ℕ} {u : Fin n → Kˣ}
    (hu : ∀ i, ArtinGalois.Z.iK K 1 (gl1 (u i)) ∈ U) {γ : Kˣ} (hγ : γ ∈ Subgroup.closure (Set.range u)) :
    ArtinGalois.Z.iK K 1 (gl1 γ) ∈ U := by
  induction hγ using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hu i
  | one => simp only [map_one]; exact one_mem U
  | mul x y _ _ hx hy => simp only [map_mul]; exact mul_mem hx hy
  | inv x _ hx => simp only [map_inv]; exact inv_mem hx

theorem component_one_mem_integralGLOne {K : Type} [Field K] [NumberField K] (U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)) (hU : IsOpenIn U) (w : RamanujanSelberg.Pl K) :
    ArtinGalois.Z.cpt w (1 : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) ∈ RamanujanSelberg.KO w 1 :=
  hU.2 1 U.one_mem w

end ArtinAllFieldsLemmas.LinearFormValue

open ArtinAllFieldsLemmas.LinearFormValue ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X in
theorem ArtinAllFieldsProofs.Z.X.headFormValue_holds : ArtinAllFieldsProofs.Z.X.HeadFormValue := by
  unfold ArtinAllFieldsProofs.Z.X.HeadFormValue
  intro hsplit hinv hcyc p _ ι E _ _ ιE hstd K _ _ _ hco S hS U hU A hA1 n u hn hu
  choose μ β hμ hrel hβ0 hβinv hβ using fun a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 => hco a 1
  refine ⟨μ, hμ, fun χ k hcont hcrit => ?_⟩
  set α := fun a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 => ArtinSoluble.X.Katz.polynomialWeightFraction (Φ E ιE K)
    (ArtinSoluble.X.Katz.ft (P ι E ιE K) (hA ι S (P ι E ιE K) U a χ k)) (katzMonomialSymbol E ιE K k) with hα
  set c := ArtinSoluble.X.Katz.per ι (Φ E ιE K) 1 (fun _ => Ω ι E ιE) (degOf E ιE K k) with hc
  have hterm : ∀ a ∈ A, ∀ π : Equiv.Perm (Fin n),
      μ a (pr1 (stdList u π)) (latticeTestFunctionLinearMap ι (Φ E ιE K) S (P ι E ιE K) U a (fun g => (χ g : ℂ_[p]))) =
        c * (ι (ArtinSoluble.X.Katz.gau (pr1 (stdList u π)) (α a)) +
          ArtinSoluble.Z.K.cob (fun s => β a (pr1 s) (α a)) (stdList u π)) := by
    intro a ha π
    obtain ⟨h1, h2, h3⟩ := hsplit p ι E ιE hstd K S hS U hU a (hA1 a ha) χ k hcont hcrit
    rw [h1, hβ a _ h2 h3 (katzMonomialSymbol E ιE K k) (degOf E ιE K k)
      (fun σ => MvPolynomial.isHomogeneous_X_pow (0, 0) _) _ ((length_unitPairList_stdList u π).trans hn)]
    simp only [unitPairList_eq_map]
    rw [cob_map (fun g : Kˣ => ((1 : GL (Fin 1) K), gl1 g)) (stdList u π) (fun s => β a s (α a))]
  have hzero : ∀ a ∈ A, ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℤ) •
      ArtinSoluble.Z.K.cob (fun s => β a (pr1 s) (α a)) (stdList u π) = 0 := by
    intro a ha
    refine hcyc Kˣ ℂ_[p] n u (fun s => β a (pr1 s) (α a)) ?_ ?_
    · simp [pr1, hβ0 a]
    · intro γ hγ s
      have hγU := mem_of_gen hu hγ
      have hm := (hsplit p ι E ιE hstd K S hS U hU a (hA1 a ha) χ k hcont hcrit)
      have hi := (hinv p ι E ιE hstd K S hS U hU a (hA1 a ha) χ k hcont hcrit).2 γ hγU
      have := hβinv a 1 (gl1 γ) (fun w => by simpa using component_one_mem_integralGLOne U hU w)
        (fun w => by simpa using hU.2 _ hγU w) (pr1 s) (α a)
      show β a (pr1 (s.map (γ * ·))) (α a) = β a (pr1 s) (α a)
      rw [unitPairList_map_mul]
      simp only [hα] at this ⊢
      rwa [hi] at this
  simp only [thetaForm, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_mul, map_intCast,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hz := hzero a ha
  simp only [zsmul_eq_mul] at hz
  calc ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℤ) •
        μ a (pr1 (stdList u π)) (latticeTestFunctionLinearMap ι (Φ E ιE K) S (P ι E ιE K) U a (fun g => (χ g : ℂ_[p])))
      = ∑ π : Equiv.Perm (Fin n), (c * (((Equiv.Perm.sign π : ℤ) : ℂ_[p]) * ι (ArtinSoluble.X.Katz.gau (pr1 (stdList u π)) (α a))) +
          c * (((Equiv.Perm.sign π : ℤ) : ℂ_[p]) * ArtinSoluble.Z.K.cob (fun s => β a (pr1 s) (α a)) (stdList u π))) :=
        Finset.sum_congr rfl fun π _ => by rw [hterm a ha π, zsmul_eq_mul]; ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum (a := c)
          (f := fun π => ((Equiv.Perm.sign π : ℤ) : ℂ_[p]) * ArtinSoluble.Z.K.cob (fun s => β a (pr1 s) (α a)) (stdList u π)),
          hz, mul_zero, add_zero, Finset.mul_sum]
