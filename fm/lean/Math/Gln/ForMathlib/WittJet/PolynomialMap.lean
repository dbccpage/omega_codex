import Gln.ForMathlib.WittJet.Order
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial

noncomputable section

theorem MvPolynomial.map_eq_sum {σ S V : Type*} [CommSemiring S] [AddCommMonoid V] [Module S V]
    (f : MvPolynomial σ S →ₗ[S] V) (P : MvPolynomial σ S) :
    f P = ∑ I ∈ P.support, P.coeff I • f (monomial I 1) := by
  simp only [← map_smul, ← map_sum, smul_eq_mul, mul_one, support_sum_monomial_coeff]

namespace WittJet

variable {ι : Type*} {p : ℕ} {K : Type*} [Field K] {dep : ι → ℕ} {V V' V'' : Type*}
  [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] [AddCommGroup V''] [Module K V'']
  {A : (WittIndex dep →₀ ℕ) → Submodule K V} {f : (ι → WittVector p K) → V}
  {u : (WittIndex dep →₀ ℕ) →₀ V} {C : Submodule K V}

variable (p K) in
def polynomialMap : ((WittIndex dep →₀ ℕ) →₀ V) →ₗ[K] (ι → WittVector p K) → V :=
  Finsupp.lsum K fun I => .pi fun ξ => eval K dep ξ (monomial I 1) • .id

theorem polynomialMap_apply (ξ) :
    polynomialMap p K u ξ = ∑ I ∈ u.support, eval K dep ξ (monomial I 1) • u I := by
  simp [polynomialMap, Finsupp.sum]

variable (p A) in
def polynomialMaps : Submodule K ((ι → WittVector p K) → V) :=
  (Finsupp.submodule A).map (polynomialMap p K)

theorem monomial_mem_polynomialMaps {I a} (mem : a ∈ A I) :
    (eval K dep · (monomial I 1) • a) ∈ polynomialMaps p A :=
  ⟨.single I a, (Finsupp.comap_lsingle_submodule A I).ge mem, by ext; simp [polynomialMap]⟩

theorem apply_zero_mem [Fact p.Prime] (hf : f ∈ polynomialMaps p A) : f 0 ∈ A 0 := by
  classical
  obtain ⟨u, hu, rfl⟩ := hf
  simpa [polynomialMap_apply, eval_zero, constantCoeff_monomial, ite_eq_right_iff.2 Eq.symm] using
    hu 0

theorem const_mem_polynomialMaps [Fact p.Prime] (hf : f ∈ polynomialMaps p A) :
    (fun _ => f 0) ∈ polynomialMaps p A := by
  simpa using monomial_mem_polynomialMaps (p := p) (apply_zero_mem hf)

theorem mul_mem_polynomialMaps {𝒜 : Type*} [Ring 𝒜] [Algebra K 𝒜]
    {A A' A'' : (WittIndex dep →₀ ℕ) → Submodule K 𝒜} {f g} (hf : f ∈ polynomialMaps p A)
    (hg : g ∈ polynomialMaps p A') (mem : ∀ {a b I J}, a ∈ A I → b ∈ A' J → a * b ∈ A'' (I + J)) :
    f * g ∈ polynomialMaps p A'' := by
  obtain ⟨⟨u, hu, rfl⟩, u', hu', rfl⟩ := And.intro hf hg
  convert sum_mem fun I (_ : I ∈ u.support) => sum_mem fun J (_ : J ∈ u'.support) =>
    monomial_mem_polynomialMaps (mem (hu I) (hu' J))
  ext1
  simp [polynomialMap_apply, Finset.sum_mul_sum, smul_smul, ← map_mul, add_comm]

theorem map_polynomialMap {σ : Type*} [Fintype σ] [DecidableEq σ]
    (μ : MultilinearMap K (fun _ : σ => V) V')
    (u : σ → (WittIndex dep →₀ ℕ) →₀ V) (ξ : σ → ι → WittVector p K) :
    μ (fun i => polynomialMap p K (u i) (ξ i)) = ∑ I ∈ Fintype.piFinset (u · |>.support),
      (∏ i, eval K dep (ξ i) (monomial (I i) 1)) • μ fun i => u i (I i) := by
  simp [polynomialMap_apply, μ.map_sum_finset, μ.map_smul_univ]

theorem add_mem_polynomialMaps [Fact p.Prime] (hf : f ∈ polynomialMaps p A) (w) {A'}
    (le : ∀ I, ∀ J ∈ (translate dep w (monomial I (1 : K))).support, A I ≤ A' J) :
    (f <| w + ·) ∈ polynomialMaps p A' := by
  obtain ⟨u, hu, rfl⟩ := hf
  convert sum_mem fun I (_ : I ∈ u.support) => sum_mem fun J hJ => monomial_mem_polynomialMaps <|
    (A' J).smul_mem ((translate dep w (monomial I (1 : K))).coeff J) (le I J hJ (hu I)) with ξ
  have value (P) : eval K dep ξ P = _ := map_eq_sum (eval K dep ξ).toLinearMap P
  simp [polynomialMap_apply, ← eval_translate_eq_eval_add, value (translate dep w _),
    Finset.sum_smul, smul_smul, mul_comm]

variable [Infinite K] [Fact p.Prime] [Fintype ι]

theorem apply_mem_of_forall_mem {σ : Type*} [Fintype σ] (w : σ → ι → WittVector p K)
    (mem : ∀ ε, (∀ s, ∀ v : WittIndex dep, ((w s + ε) v.1).coeff v.2 ≠ 0) →
      polynomialMap p K u ε ∈ C) (I) : u I ∈ C := by
  classical
  by_contra notMem
  obtain ⟨φ, ne_zero, le⟩ := Submodule.exists_le_ker_of_notMem notMem
  let F : JetRing K dep := ∑ J ∈ u.support, monomial J (φ (u J))
  have value (ε) : eval K dep ε F = φ (polynomialMap p K u ε) := by
    simp [F, polynomialMap_apply, eval, eval_monomial, mul_comm]
  let P (s v) : JetRing K dep := translate dep (w s) (X v : JetRing K dep)
  have ne (s v) : P s v ≠ 0 := fun zero => by
    simpa [P, translate_translate] using congr(translate dep (-w s) $zero)
  have product : (∏ s, ∏ v, P s v) * F = 0 := eval_injective (p := p) <| by
    ext ε
    simpa [P, value, eval_translate_eq_eval_add, Finset.prod_eq_zero_iff, or_iff_not_imp_left,
      -Sigma.exists] using (le <| mem ε ·)
  have zero : F = 0 := by simpa [Finset.prod_eq_zero_iff, ne] using product
  simpa [F, ne_zero, (ne_of_mem_of_not_mem C.zero_mem notMem).symm] using congr(($zero).coeff I)

end WittJet
