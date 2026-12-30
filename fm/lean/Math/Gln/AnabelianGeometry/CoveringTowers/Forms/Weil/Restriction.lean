import Gln.AnabelianGeometry.CoveringTowers.Forms.Weil.Embeddings
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Abelian
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Descent
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Subquotient

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Forms.Weil

open NumberField Filter Polynomial Matrix AnabelianReciprocityLaw.Galois

open AnabelianReciprocityLaw (GaloisGroup)

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {p m n : ℕ} [Fact p.Prime]
  {f : GaloisGroup L →ₜ* GaloisGroup K}

theorem IsInduced.eventually_exists_under (hf : IsInduced f) {S : AnabelianReciprocityLaw.Place K → Prop}
    (hS : ∀ᶠ v in cofinite, S v) :
    ∀ᶠ w : AnabelianReciprocityLaw.Place L in cofinite, ∃ (v : AnabelianReciprocityLaw.Place K) (d : ℕ), S v ∧
      v.asIdeal.absNorm ^ d = w.asIdeal.absNorm ∧ (∀ τ, AnabelianReciprocityLaw.IsInertia w τ → AnabelianReciprocityLaw.IsInertia v (f τ)) ∧
      ∀ φ, AnabelianReciprocityLaw.IsFrobenius w φ → ∃ σ, AnabelianReciprocityLaw.IsFrobenius v σ ∧ AnabelianReciprocityLaw.IsInertia v (f φ * (σ ^ d)⁻¹) := by
  obtain ⟨e, he⟩ := hf
  obtain ⟨i, hi⟩ := InductionPlaces.exists_ringHom (f := f.toMonoidHom) he
  let _ := i.toAlgebra
  have under : Tendsto (fun w : AnabelianReciprocityLaw.Place L => w.under (𝓞 K)) cofinite cofinite := by
    refine .cofinite_of_finite_preimage_singleton fun v => Set.Finite.to_subtype ?_
    refine (Ideal.finite_factors (Ideal.map_ne_bot_of_ne_bot (S := 𝓞 L) v.ne_bot)).subset ?_
    rintro w rfl
    exact Ideal.dvd_iff_le.2 Ideal.map_comap_le
  let j := RingOfIntegers.mapRingHom e.symm.toRingHom
  have hj (σ : GaloisGroup L) (x : 𝓞 (AlgebraicClosure K)) : j (f σ • x) = σ • j x := by
    refine RingOfIntegers.ext (show e.symm (f σ x) = σ (e.symm x) from ?_)
    rw [e.symm_apply_eq, ← he, e.apply_symm_apply]
  filter_upwards [under.eventually hS] with w hw
  have lies (𝔔 : Ideal (𝓞 (AlgebraicClosure L))) (h : 𝔔.LiesOver w.asIdeal) :
      (𝔔.comap j).LiesOver (w.under (𝓞 K)).asIdeal :=
    ⟨(congrArg (Ideal.under (𝓞 K)) h.over).trans (Ideal.ext fun x =>
      iff_of_eq (congrArg (· ∈ 𝔔) (RingOfIntegers.ext (e.eq_symm_apply.2 (hi x)))))⟩
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, (w.under (𝓞 K)).asIdeal.absNorm ^ d = w.asIdeal.absNorm :=
    ⟨_, Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 K)).asIdeal w.asIdeal⟩
  refine ⟨_, d, hw, hd, ?_, ?_⟩
  · rintro τ ⟨𝔔, h₁, h₂, h⟩
    refine ⟨_, inferInstance, lies 𝔔 h₂, fun x => ?_⟩
    rw [Ideal.mem_comap, map_sub, hj]
    exact h _
  · rintro φ ⟨𝔔, h₁, h₂, h⟩
    have h₃ := lies 𝔔 h₂
    obtain ⟨σ, hσ⟩ := exists_frobenius_of_liesOver (w.under (𝓞 K)) (𝔔.comap j)
    refine ⟨σ, ⟨_, inferInstance, h₃, hσ⟩, 𝔔.comap j, inferInstance, h₃, fun x => ?_⟩
    have hφ (y) : f φ • y - y ^ w.asIdeal.absNorm ∈ 𝔔.comap j := by
      rw [Ideal.mem_comap, map_sub, hj, map_pow]
      exact h _
    have := sub_mem (hφ ((σ ^ d)⁻¹ • x)) (InductionPlaces.pow_smul_sub_mem hσ d ((σ ^ d)⁻¹ • x))
    rwa [hd, sub_sub_sub_cancel_right, smul_inv_smul, ← mul_smul] at this

theorem IsInduced.weilOfWeightOne (hf : IsInduced f) {r : AbelianCuspForms.Rep K p n}
    (hr : AbelianCuspForms.WeilOfWeightOne r) : AbelianCuspForms.WeilOfWeightOne (r.comp f) := by
  obtain ⟨M, _, _, ψ, P, hP⟩ := hr
  refine ⟨M, inferInstance, inferInstance, ψ, (skolem (P := fun (w : AnabelianReciprocityLaw.Place L) (P : (𝓞 M)[X]) =>
    AbelianCuspForms.HasPolynomial (r.comp f) w (P.map (ψ.comp (algebraMap _ M))) ∧
    ∀ c : M →+* ℂ, ∀ z ∈ (P.map (c.comp (algebraMap _ M))).roots,
      ‖z‖ = √(w.asIdeal.absNorm : ℝ))).1 ?_⟩
  obtain ⟨ψ, rfl⟩ := Descent.exists_extension ψ
  filter_upwards [hf.eventually_exists_under hP] with w ⟨v, d, hv, hd, hI, hF⟩
  have unramified (τ) : AnabelianReciprocityLaw.IsInertia v τ → r τ = 1 := fun ⟨𝔓, h₁, h₂, h⟩ => (hv.1 𝔓 h₁ h₂ τ).1 h
  obtain ⟨φ, hφ⟩ := exists_isFrobenius w
  obtain ⟨σ, ⟨𝔓, h₁, h₂, h⟩, hσ⟩ := hF φ hφ
  have hc := (hv.1 𝔓 h₁ h₂ σ).2 h
  have power : (r.comp f φ).val = (r σ).val ^ d := by
    have := unramified _ hσ
    rw [map_mul, map_inv, mul_inv_eq_one, map_pow] at this
    exact congrArg Units.val this
  obtain ⟨Q, hQ, hroots⟩ := Descent.exists_polynomial ψ (q := w.asIdeal.absNorm) one_ne_zero
    (charpoly_monic (r.comp f φ).val)
    (InductionTraces.coeff_charpoly_mem fun m => by
      rw [power, ← pow_mul]
      exact InductionTraces.trace_pow_mem_range _ (hc.trans (Polynomial.map_map ..).symm) _) (by
      rw [power, InductionTraces.roots_charpoly_pow, Multiset.forall_mem_map_iff]
      intro α hα
      rw [pow_one, pow_one, ← hd]
      exact (Descent.isWeilNumber_of_mem_roots ψ (charpoly_monic _) hc hv.2 hα).pow d)
  exact ⟨Q, hQ ▸ Descent.hasPolynomial (t := r.comp f) (fun τ hτ => unramified _ (hI τ hτ)) hφ, hroots⟩

theorem trace_eq_of_charpoly_eq {R : Type} [CommRing R] {A B : Matrix (Fin n) (Fin n) R}
    (h : A.charpoly = B.charpoly) : A.trace = B.trace := by
  rw [trace_eq_neg_charpoly_nextCoeff, trace_eq_neg_charpoly_nextCoeff, h]

theorem isAbelianRep_of_trace_eq {r : AbelianCuspForms.Rep K p m} {s : AbelianCuspForms.Rep K p n}
    (hr : IsAbelianRep r) (h : ∀ σ, (s σ).val.trace = (r σ).val.trace) : IsAbelianRep s := by
  obtain rfl : n = m := by simpa using h 1
  obtain ⟨a, P, b, d, t, ht, hr⟩ := hr
  exact ⟨a, P, b, d, t, ht, fun σ =>
    (InductionTraces.charpoly_eq_of_trace_pow fun j => by simpa using h (σ ^ j)).trans (hr σ)⟩

theorem IsInduced.isAbelianRep_iff (hf : IsInduced f) (h : AbelianCuspForms.GaloisFormAllNumberFields)
    (r : AbelianCuspForms.Rep K p n) : IsAbelianRep (r.comp f) ↔ IsAbelianRep r := by
  refine ⟨abelianDescent (abelianIffWeil h) (abelianSubquotient jordanHolder) K L p n _ f r
    hf.choose_spec, fun hr => ?_⟩
  obtain ⟨s, -, hs, hw⟩ := (abelianIffWeil h K p n r).1.1 hr
  exact isAbelianRep_of_trace_eq ((abelianIffWeil h L p n _).2 (hf.weilOfWeightOne hw))
    fun σ => trace_eq_of_charpoly_eq (hs (f σ)).symm

theorem exists_directSum {I : Type} [Fintype I] {d : I → ℕ} (s : ∀ i, AbelianCuspForms.Rep K p (d i))
    (hn : ∑ i, d i = n) :
    ∃ r : AbelianCuspForms.Rep K p n, (∀ σ, (r σ).val.charpoly = ∏ i, (s i σ).val.charpoly) ∧
      (∀ σ, (r σ).val.trace = ∑ i, (s i σ).val.trace) ∧ (IsAbelianRep r ↔ ∀ i, IsAbelianRep (s i)) := by
  let e := (Fintype.equivFin I).symm
  obtain ⟨r, hr⟩ := Abelian.exists_isDirectSum (fun i => s (e i)) ((e.sum_comp d).trans hn)
  have hc (σ) := (hr.charpoly σ).trans (e.prod_comp fun i => (s i σ).val.charpoly)
  refine ⟨r, hc, fun σ => ?_, fun h => e.surjective.forall.2 fun i => ?_,
    fun h => abelianProduct K p n _ r _ _ (fun i => h (e i)) hr.charpoly⟩
  · simp only [trace_eq_neg_charpoly_nextCoeff, hc, Finset.sum_neg_distrib]
    rw [Monic.nextCoeff_prod _ _ fun i _ => charpoly_monic _]
  · obtain ⟨j, hj⟩ := hr
    refine abelianSubquotient jordanHolder K p _ n _ r
      ⟨⊤, LinearMap.proj i ∘ₗ j.toLinearMap, fun _ _ _ => trivial, ?_, fun σ x _ => hj σ x i⟩ h
    rw [Submodule.map_top, LinearMap.range_eq_top]
    exact (Function.surjective_eval i).comp j.surjective

end MainClauses.AnabelianReciprocity.Tower.Forms.Weil
