import Gln.AnabelianGeometry.ReciprocityLaw.LocalToGlobal
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
open NumberField Filter Topology Matrix Polynomial

namespace Forms
variable {K : Type} [Field K] {ℓ N : ℕ} [Fact ℓ.Prime]

def mapPair {k k' : Type} [Field k] [Field k'] (P : AbelianCuspForms.Pair K k) (f : k →+* k') :
    AbelianCuspForms.Pair K k' where
  A := P.A
  simple := P.simple
  φ e := f (P.φ e)
  map_one e h := by rw [P.map_one e h, _root_.map_one]
  map_add a b c h := by rw [P.map_add a b c h, _root_.map_add]
  map_mul a b c h := by rw [P.map_mul a b c h, _root_.map_mul]

variable [NumberField K]

theorem polynomial_sum {I : Type} (s : Finset I) (α : I → Place K → Multiset ℂ) (v : Place K) :
    AbelianCuspForms.polynomial (∑ i ∈ s, α i) 1 v = ∏ i ∈ s, AbelianCuspForms.polynomial (α i) 1 v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AbelianCuspForms.polynomial]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih]
    simp only [AbelianCuspForms.polynomial, Pi.add_apply, Multiset.map_add, Multiset.prod_add]

theorem charpoly_of_hasPolynomial {t : AbelianCuspForms.Rep K ℓ N} {v : Place K} {P : (PadicAlgCl ℓ)[X]}
    (h : AbelianCuspForms.HasPolynomial t v P) {σ : GaloisGroup K} (hσ : IsFrobenius v σ) :
    (t σ).val.charpoly = P := by
  obtain ⟨𝔓, hprime, hover, hσ⟩ := hσ
  exact (h 𝔓 hprime hover σ).2 hσ

theorem continuous_eval_charpoly (t : AbelianCuspForms.Rep K ℓ N) (x : PadicAlgCl ℓ) :
    Continuous fun σ => (t σ).val.charpoly.eval x := by
  simp only [eval_charpoly]
  exact (continuous_const.sub (Units.continuous_val.comp t.continuous)).matrix_det

theorem exists_constituent {P : AbelianCuspForms.Pair K ℂ} {π : AbelianCuspForms.WeightForm K}
    (h : AbelianCuspForms.Matches P π) (ι : PadicAlgCl ℓ ≃+* ℂ) :
    ∃ (n d : ℕ) (t : AbelianCuspForms.Rep K ℓ n), AbelianCuspForms.Constituent P.A (fun e => ι.symm (P.φ e)) d t ∧
      ∀ᶠ v in cofinite, ∀ σ, IsFrobenius v σ →
        (t σ).val.charpoly.map ι.toRingHom = AbelianCuspForms.polynomial π.α 1 v := by
  obtain ⟨Q, hQ, h⟩ := h
  obtain ⟨n, d, t, ht, hv⟩ := h ℓ (ι.symm.toRingHom.comp P.E.subtype)
  refine ⟨n, d, t, ht, ?_⟩
  filter_upwards [hQ, hv] with v hQ hv σ hσ
  rw [charpoly_of_hasPolynomial hv hσ, ← hQ]
  ext i
  simp

theorem exists_form (h : AbelianCuspForms.CorrespondenceFinite K) (ι : PadicAlgCl ℓ ≃+* ℂ)
    (P : AbelianCuspForms.Pair K (PadicAlgCl ℓ)) {d : ℕ} {s : AbelianCuspForms.Rep K ℓ N}
    (hs : AbelianCuspForms.Constituent P.A P.φ d s) :
    ∃ π : AbelianCuspForms.WeightForm K, ∀ᶠ v in cofinite, ∀ σ, IsFrobenius v σ →
      (s σ).val.charpoly.map ι.toRingHom = AbelianCuspForms.polynomial π.α 1 v := by
  let P' := mapPair P ι.toRingHom
  obtain ⟨e, he⟩ := h.bijection
  obtain ⟨π, hπ⟩ := Quot.exists_rep (e (Quot.mk _ P'))
  obtain ⟨n, d', t, ht, hv⟩ := exists_constituent ((he P' π).1 hπ.symm) ι
  obtain ⟨Q, hQ⟩ := h.compatible P'
  have hs' : AbelianCuspForms.Constituent P.A (fun e => ι.symm (ι (P.φ e))) d s := by simpa using hs
  refine ⟨π, ?_⟩
  filter_upwards [hv, hQ, eventually_natCast_notMem K ℓ] with v hv hQ hℓ σ hσ
  have hQ := hQ ℓ hℓ (ι.symm.toRingHom.comp P'.E.subtype)
  rw [← hv σ hσ, charpoly_of_hasPolynomial (hQ _ _ s hs') hσ,
    charpoly_of_hasPolynomial (hQ _ _ t ht) hσ]

theorem exists_pair (h : AbelianCuspForms.CorrespondenceFinite K) (π : AbelianCuspForms.WeightForm K) :
    ∃ P, AbelianCuspForms.Matches P π := by
  obtain ⟨e, he⟩ := h.bijection
  obtain ⟨P, hP⟩ := Quot.exists_rep (e.symm (Quot.mk _ π))
  exact ⟨P, (he P π).1 (by rw [hP, e.apply_symm_apply])⟩

theorem map_charpoly {ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]} {v : Place K} {P : ℤ[X]}
    (h : FrobeniusPolynomial ρ v P) (ι : PadicAlgCl ℓ ≃+* ℂ) {σ : GaloisGroup K}
    (hσ : IsFrobenius v σ) :
    (matrixOver ρ _ σ).charpoly.map ι.toRingHom = P.map (Int.castRingHom ℂ) := by
  rw [matrixOver, charpoly_map, h σ hσ, Polynomial.map_map, Polynomial.map_map]
  exact congrArg (P.map ·) (Subsingleton.elim _ _)

open Cardinal in
variable (ℓ) in
theorem mk_padicAlgCl : Cardinal.mk (PadicAlgCl ℓ) = 𝔠 := by
  have h : Cardinal.mk ℚ_[ℓ] ≤ 𝔠 :=
    calc Cardinal.mk ℚ_[ℓ] ≤ Cardinal.mk (CauSeq ℚ (padicNorm ℓ)) := mk_quotient_le
      _ ≤ Cardinal.mk (ℕ → ℚ) := mk_subtype_le _
      _ = 𝔠 := by simp
  exact le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[ℓ] _).trans (max_le h aleph0_le_continuum))
    ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[ℓ]).trans
      (mk_le_of_injective (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective))

end Forms

open Forms

theorem nonempty_ringEquiv_complex (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (PadicAlgCl ℓ ≃+* ℂ) :=
  IsAlgClosed.ringEquiv_of_equiv_of_charZero (mk_padicAlgCl ℓ ▸ Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.1 ((mk_padicAlgCl ℓ).trans Cardinal.mk_complex.symm))

theorem formsOfAbelian (h : AbelianCuspForms.CorrespondenceFiniteAllNumberFields) : FormsOfAbelian := by
  rintro K _ _ ℓ N _ ρ ι ⟨r, P, n, d, s, hs, hρ⟩
  choose π hπ using fun i => exists_form (h K) ι (P i) (hs i)
  refine ⟨r, π, ?_⟩
  filter_upwards [eventually_all.2 hπ] with v hv σ hσ
  rw [← extend_apply, hρ, Polynomial.map_prod, polynomial_sum]
  exact Finset.prod_congr rfl fun i _ => hv i σ hσ

theorem abelianOfForms (h : AbelianCuspForms.CorrespondenceFiniteAllNumberFields) (c : Step.Chebotarev) (d : Step.Density) :
    AbelianOfForms := by
  intro K _ _ ℓ N r _ ρ ι π S hS hρ
  choose P hP using fun i => exists_pair (h K) (π i)
  choose n m s hs hπ using fun i => exists_constituent (hP i) ι
  have hT : {v : Place K | ∀ σ, IsFrobenius v σ →
      (extend ρ σ).val.charpoly = ∏ i, (s i σ).val.charpoly}.HasDirichletDensity 1 := by
    refine d.dirichlet K K S _ hS ?_
    filter_upwards [eventually_all.2 hπ, hρ] with w hπ hρ ⟨v, hv, hover⟩ σ hσ
    obtain rfl : v = w := IsDedekindDomain.HeightOneSpectrum.ext hover.over
    apply Polynomial.map_injective ι.toRingHom ι.injective
    rw [extend_apply, hρ hv σ hσ, Polynomial.map_prod, polynomial_sum]
    exact Finset.prod_congr rfl fun i _ => (hπ i σ hσ).symm
  refine ⟨r, fun i => mapPair (P i) ι.symm.toRingHom, n, m, s, hs,
    fun σ => Polynomial.funext fun x => ?_⟩
  rw [eval_prod]
  refine congrFun ((continuous_eval_charpoly (extend ρ) x).ext_on (c K _ hT)
    (continuous_finsetProd _ fun i _ => continuous_eval_charpoly (s i) x) ?_) σ
  rintro τ ⟨v, hv, hτ⟩
  simp only [hv τ hτ, eval_prod]

theorem abelianCompanion (h : AbelianCuspForms.CorrespondenceFiniteAllNumberFields) (c : Step.Chebotarev) (d : Step.Density) :
    Step.AbelianCompanion := by
  intro K _ _ p ℓ M N _ _ ρ ρ' S hρ hS hP
  obtain ⟨ι⟩ := nonempty_ringEquiv_complex p
  obtain ⟨ι'⟩ := nonempty_ringEquiv_complex ℓ
  obtain ⟨r, π, hπ⟩ := formsOfAbelian h K p M ρ ι hρ
  refine abelianOfForms h c d K ℓ N r ρ' ι' π S hS ?_
  filter_upwards [hπ, hP] with v hπ hP hv σ hσ
  obtain ⟨P, hP, hP'⟩ := hP hv
  rw [← hπ σ hσ, map_charpoly hP ι hσ, map_charpoly hP' ι' hσ]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
