import Gln.ArtinConjecture.GaloisFields.Families.TwistedEulerProduct.Statement
set_option autoImplicit false
open Polynomial Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedEulerPolynomials₂

theorem plain_limit_mul {p : ℕ} [Fact p.Prime] {P P' : ℕ → (DworkFamily.St.Ql p)[X]} {Q Q' : (DworkFamily.St.Ql p)[X]}
    (h : ArtinGalois.Fam.PolynomialTendsto P Q) (h' : ArtinGalois.Fam.PolynomialTendsto P' Q') : ArtinGalois.Fam.PolynomialTendsto (fun n => P n * P' n) (Q * Q') := by
  intro i
  simp only [coeff_mul]
  exact tendsto_finsetSum _ fun x _ => (h x.1).mul (h' x.2)

theorem plain_limit_prod {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι) {P : ι → ℕ → (DworkFamily.St.Ql p)[X]}
    {Q : ι → (DworkFamily.St.Ql p)[X]} (h : ∀ i ∈ s, ArtinGalois.Fam.PolynomialTendsto (P i) (Q i)) :
    ArtinGalois.Fam.PolynomialTendsto (fun n => ∏ i ∈ s, P i n) (∏ i ∈ s, Q i) := by
  induction s using Finset.induction_on with
  | empty => intro i; simp only [Finset.prod_empty]; exact tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact plain_limit_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem plain_limit_unique {p : ℕ} [Fact p.Prime] {P : ℕ → (DworkFamily.St.Ql p)[X]} {Q Q' : (DworkFamily.St.Ql p)[X]}
    (h : ArtinGalois.Fam.PolynomialTendsto P Q) (h' : ArtinGalois.Fam.PolynomialTendsto P Q') : Q = Q' := by
  ext i
  exact tendsto_nhds_unique (h i) (h' i)

theorem plain_limit_ev {p : ℕ} [Fact p.Prime] {P : ℕ → (DworkFamily.St.Ql p)[X]} {Q R : (DworkFamily.St.Ql p)[X]}
    (h : ArtinGalois.Fam.PolynomialTendsto P Q) (hR : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, P n = R) : Q = R := by
  ext i
  refine tendsto_nhds_unique (h i) ?_
  exact tendsto_const_nhds.congr' (hR.mono fun n hn => by show _ = (P n).coeff i; rw [hn])

theorem rev_rev {S : Type} [Semiring S] (f : S[X]) (hf : f.coeff 0 ≠ 0) : f.reverse.reverse = f := by
  have h0 : f.natTrailingDegree = 0 := natTrailingDegree_eq_zero.2 (Or.inr hf)
  have hd : f.reverse.natDegree = f.natDegree := by rw [reverse_natDegree, h0, Nat.sub_zero]
  ext n
  rw [coeff_reverse, coeff_reverse, hd, revAt_invol]

theorem rev_map {S T : Type} [Semiring S] [Semiring T] (φ : S →+* T) (hφ : Function.Injective φ) (f : S[X]) :
    (f.map φ).reverse = f.reverse.map φ := by
  ext n
  rw [coeff_reverse, coeff_map, coeff_map, coeff_reverse, natDegree_map_eq_of_injective hφ]

theorem rev_prod {S : Type} [CommSemiring S] [NoZeroDivisors S] {ι : Type} (s : Finset ι) (F : ι → S[X]) :
    (∏ i ∈ s, F i).reverse = ∏ i ∈ s, (F i).reverse := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, reverse, natDegree_one, reflect_one, pow_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, reverse_mul_of_domain, ih]

theorem trailing_of_coeff0 {S : Type} [Semiring S] (f : S[X]) (hf : f.coeff 0 ≠ 0) : f.trailingCoeff = f.coeff 0 := by
  rw [trailingCoeff, natTrailingDegree_eq_zero.2 (Or.inr hf)]

theorem gauss {R K : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Algebra R K]
    [IsFractionRing R K] {ι : Type} (s : Finset ι) (g : R[X]) (hg : g.coeff 0 = 1) (F : ι → K[X])
    (hF : ∀ i ∈ s, (F i).coeff 0 = 1) (hp : ∏ i ∈ s, F i = g.map (algebraMap R K)) :
    ∀ i ∈ s, ∃ H : R[X], H.map (algebraMap R K) = F i := by
  intro i hi
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hmon : g.reverse.Monic := by
    rw [Monic, reverse_leadingCoeff, trailing_of_coeff0 g (by rw [hg]; exact one_ne_zero), hg]
  have hFi : (F i).coeff 0 ≠ 0 := by rw [hF i hi]; exact one_ne_zero
  have hdvd : (F i).reverse ∣ g.reverse.map (algebraMap R K) := by
    rw [← rev_map _ hinj, ← hp, rev_prod]
    exact Finset.dvd_prod_of_mem _ hi
  obtain ⟨g', hg'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (K := K) hmon hdvd
  rw [reverse_leadingCoeff, trailing_of_coeff0 _ hFi, hF i hi, C_1, mul_one] at hg'
  refine ⟨g'.reverse, ?_⟩
  rw [← rev_map _ hinj, hg', rev_rev _ hFi]

end ArtinGaloisProofs.TwistedEulerPolynomials₂
