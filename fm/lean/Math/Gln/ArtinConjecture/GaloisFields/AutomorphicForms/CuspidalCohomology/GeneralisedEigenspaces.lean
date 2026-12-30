import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalCohomology.CoefficientOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
open NumberField
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL dbl)
open AutomorphicCohomology.DoubleCosetOrbitIsotypic (cmp_loc cmp_loc_ne)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.c1
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems

theorem mem_generalisedEigenspace_iff {ι T M : Type} [CommRing T] [AddCommGroup M] [Module T M] (x : ι → T) (y : M) :
    y ∈ (ArtinGalois.HarmonicCochainModel.generalisedEigenspaceOfSystem x : Submodule T M) ↔ ∀ p, ∃ k : ℕ, x p ^ k • y = 0 := by
  simp only [ArtinGalois.HarmonicCochainModel.generalisedEigenspaceOfSystem, Submodule.mem_iInf]
  refine forall_congr' fun p => ?_
  rw [Submodule.mem_iSup_of_directed _ (Monotone.directed_le fun a b hab z hz => by
    rw [Submodule.mem_torsionBy_iff] at hz ⊢
    rw [← Nat.sub_add_cancel hab, pow_add, mul_smul, hz, smul_zero])]
  simp only [Submodule.mem_torsionBy_iff]

theorem gen_iff {H M T ι : Type} [AddCommGroup H] [Module ℂ H] [CommRing T] [Algebra ℂ T] [AddCommGroup M] [Module T M]
    (E : H →+ M) (hEi : Function.Injective E) (hEc : ∀ (c : ℂ) x, E (c • x) = algebraMap ℂ T c • E x)
    (Op : ι → (H →ₗ[ℂ] H)) (X : ι → T) (c : ι → ℂ) (hop : ∀ p x, E (Op p x) = X p • E x) (x : H) :
    (∀ p, ∃ k : ℕ, ((Op p - c p • 1) ^ k) x = 0) ↔
      E x ∈ (ArtinGalois.HarmonicCochainModel.generalisedEigenspaceOfSystem (fun p => X p - algebraMap ℂ T (c p)) : Submodule T M) := by
  have step : ∀ p y, E ((Op p - c p • 1) y) = (X p - algebraMap ℂ T (c p)) • E y := fun p y => by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, hop]
    show X p • E y - E (c p • y) = _
    rw [hEc, sub_smul]
  have pw : ∀ p (k : ℕ) y, E (((Op p - c p • 1) ^ k) y) = (X p - algebraMap ℂ T (c p)) ^ k • E y := by
    intro p k
    induction k with
    | zero => intro y; simp
    | succ k ih => intro y; rw [pow_succ, pow_succ, Module.End.mul_apply, ih, step, mul_smul]
  rw [mem_generalisedEigenspace_iff]
  refine forall_congr' fun p => exists_congr fun k => ?_
  rw [← pw]
  exact ⟨fun h => by rw [h, map_zero], fun h => hEi (by rw [h, map_zero])⟩

theorem not_dies_ker_of_generalized_eigenvector {M ι : Type} [AddCommGroup M] [Module (MvPolynomial ι ℂ) M] (θ : MvPolynomial ι ℂ →ₐ[ℂ] ℂ) (y : M)
    (hy : y ≠ 0) (hg : y ∈ (ArtinGalois.HarmonicCochainModel.generalisedEigenspaceOfSystem (fun p => MvPolynomial.X p - MvPolynomial.C (θ (MvPolynomial.X p))) :
      Submodule (MvPolynomial ι ℂ) M)) :
    ¬ ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) M := by
  let c : ι → ℂ := fun p => θ (MvPolynomial.X p)
  have hθ : θ = MvPolynomial.aeval c := MvPolynomial.algHom_ext fun p => by simp [c]
  rw [hθ]
  rintro ⟨t, ht, hk⟩
  rw [mem_generalisedEigenspace_iff] at hg
  let J : Ideal (MvPolynomial ι ℂ) := Ideal.torsionOf (MvPolynomial ι ℂ) M y
  have hX : ∀ p, MvPolynomial.X p - algebraMap ℂ (MvPolynomial ι ℂ) (c p) ∈ J.radical := fun p => by
    obtain ⟨k, hk'⟩ := hg p
    exact ⟨k, (Ideal.mem_torsionOf_iff _ _).2 (by simpa [MvPolynomial.algebraMap_eq, c] using hk')⟩
  have hker : RingHom.ker (MvPolynomial.aeval c : MvPolynomial ι ℂ →ₐ[ℂ] ℂ) ≤ J.radical := ArtinGaloisProofs.l1a.ker_le c _ hX
  have htJ : t ∈ J := (Ideal.mem_torsionOf_iff _ _).2 (hk y)
  have top : J.radical = ⊤ := by
    have hmax : (RingHom.ker (MvPolynomial.aeval c : MvPolynomial ι ℂ →ₐ[ℂ] ℂ)).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ fun z => ⟨algebraMap ℂ _ z, (MvPolynomial.aeval c).commutes z⟩
    exact hmax.out.2 _ (lt_of_le_not_ge hker fun h => ht (h (Ideal.le_radical htJ)))
  rw [Ideal.radical_eq_top] at top
  have h1 : (1 : MvPolynomial ι ℂ) ∈ J := by rw [top]; trivial
  exact hy ((one_smul _ _).symm.trans ((Ideal.mem_torsionOf_iff _ _).1 h1))

theorem cG_id (n : ℕ) (R : Type) [CommRing R] : ArtinGalois.HarmonicCochainModel.cG (rfl : n + 1 = n + 1) R = MonoidHom.id _ := by
  ext g a b
  simp [ArtinGalois.HarmonicCochainModel.cG]

variable {B : Base} (D : Datum B)

theorem t_loc {w : RamanujanSelberg.Pl D.K} {t : FiniteAdelicGL₁₁ D} {tw : GL (Fin D.N) (w.adicCompletion D.K)}
    (h1 : ∀ w' : RamanujanSelberg.Pl D.K, w' ≠ w → comp D t w' = 1) (h2 : comp D t w = tw.val) : t = localToAdelicGL w tw :=
  ArtinGaloisProofs.l1a.gl_ext fun w' => by
    by_cases e : w' = w
    · subst e
      rw [cmp_loc]
      exact Units.ext (Matrix.ext fun a b => (comp_eq D t w' a b).symm.trans (congrFun (congrFun h2 a) b))
    · rw [cmp_loc_ne e]
      exact Units.ext (Matrix.ext fun a b => (comp_eq D t w' a b).symm.trans (congrFun (congrFun (h1 w' e) a) b))
end ArtinGaloisProofs.c1
