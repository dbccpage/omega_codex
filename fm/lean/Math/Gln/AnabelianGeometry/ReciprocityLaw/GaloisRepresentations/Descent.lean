import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Induction
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.InductionPlaces
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.InductionTraces

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
open NumberField Filter Topology Matrix Polynomial

namespace Descent

section weil
variable {M k : Type} [Field M] [Field k] (ψ : AlgebraicClosure M →+* k)

def IsWeilNumber (q : ℕ) (α : k) : Prop :=
  ∃ β, ψ β = α ∧ IsIntegral ℤ β ∧ ∀ c : AlgebraicClosure M →+* ℂ, ‖c β‖ ^ 2 = q

theorem IsWeilNumber.pow {ψ : AlgebraicClosure M →+* k} {q : ℕ} {α : k} (h : IsWeilNumber ψ q α)
    (n : ℕ) : IsWeilNumber ψ (q ^ n) (α ^ n) := by
  obtain ⟨β, rfl, h, hc⟩ := h
  exact ⟨β ^ n, map_pow .., h.pow n, fun c => by
    rw [map_pow, norm_pow, pow_right_comm, hc, Nat.cast_pow]⟩

theorem roots_map (P : (𝓞 M)[X]) :
    (P.map ((ψ.comp (algebraMap M _)).comp (algebraMap _ M))).roots =
      (P.map ((algebraMap M (AlgebraicClosure M)).comp (algebraMap _ M))).roots.map ψ := by
  rw [← (IsAlgClosed.splits _).roots_map, Polynomial.map_map, RingHom.comp_assoc]

theorem exists_extension [IsAlgClosed k] (c : M →+* k) :
    ∃ c' : AlgebraicClosure M →+* k, c'.comp (algebraMap M _) = c :=
  let _ := c.toAlgebra
  ⟨_, (IsAlgClosed.lift : AlgebraicClosure M →ₐ[M] k).comp_algebraMap⟩

theorem isWeilNumber_of_mem_roots {q : ℕ} {Q : k[X]} (hQ : Q.Monic) {P : (𝓞 M)[X]}
    (hP : Q = P.map ((ψ.comp (algebraMap M _)).comp (algebraMap _ M)))
    (h : ∀ c : M →+* ℂ, ∀ z ∈ (P.map (c.comp (algebraMap _ M))).roots, ‖z‖ = √(q : ℝ)) {α : k}
    (hα : α ∈ Q.roots) : IsWeilNumber ψ q α := by
  subst hP
  rw [roots_map] at hα
  obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hα
  rw [← Polynomial.map_map, Polynomial.monic_map_iff] at hQ
  have hP : P.Monic := monic_of_injective RingOfIntegers.coe_injective hQ
  refine ⟨β, rfl, isIntegral_trans (A := 𝓞 M) β ⟨P, hP, ?_⟩, fun c => ?_⟩
  · rw [← eval_map]
    exact isRoot_of_mem_roots hβ
  · rw [h (c.comp (algebraMap M _)) (c β) (roots_map c P ▸ Multiset.mem_map_of_mem _ hβ)]
    exact Real.sq_sqrt q.cast_nonneg

theorem exists_polynomial [IsAlgClosed k] {q m : ℕ} (hm : m ≠ 0) {Q : k[X]} (hQ : Q.Monic)
    (hM : ∀ i, Q.coeff i ∈ (ψ.comp (algebraMap M _)).fieldRange)
    (h : ∀ α ∈ Q.roots, IsWeilNumber ψ (q ^ m) (α ^ m)) :
    ∃ P : (𝓞 M)[X], Q = P.map ((ψ.comp (algebraMap M _)).comp (algebraMap _ M)) ∧
      ∀ c : M →+* ℂ, ∀ z ∈ (P.map (c.comp (algebraMap _ M))).roots, ‖z‖ = √(q : ℝ) := by
  have hint := isIntegral_coeff_of_factors (R := ℤ) Q (hQ.leadingCoeff ▸ isIntegral_one)
    (IsAlgClosed.splits Q) fun α hα => by
      obtain ⟨β, hβ, hi, -⟩ := h α ((mem_roots hQ.ne_zero).2 hα)
      exact .of_pow (Nat.pos_of_ne_zero hm) (hβ ▸ hi.map ψ.toIntAlgHom)
  obtain ⟨P, rfl⟩ : ∃ P : (𝓞 M)[X], P.map ((ψ.comp (algebraMap M _)).comp (algebraMap _ M)) = Q := by
    refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => ?_)
    obtain ⟨x, hx⟩ := hM i
    have hi := hint i
    rw [← hx] at hi
    exact ⟨⟨x, (isIntegral_algHom_iff (ψ.comp (algebraMap M _)).toIntAlgHom
      (ψ.comp (algebraMap M _)).injective).1 hi⟩, hx⟩
  refine ⟨P, rfl, fun c z hz => ?_⟩
  obtain ⟨c, rfl⟩ := exists_extension c
  rw [roots_map] at hz h
  obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hz
  obtain ⟨γ, hγ, -, hc⟩ := h _ (Multiset.mem_map_of_mem _ hβ)
  obtain rfl : γ = β ^ m := ψ.injective (by rw [hγ, map_pow])
  have := hc c
  rw [map_pow, norm_pow, pow_right_comm, Nat.cast_pow,
    pow_left_inj₀ (by positivity) (by positivity) hm] at this
  rw [← this, Real.sqrt_sq (norm_nonneg _)]

end weil

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {ℓ N : ℕ} [Fact ℓ.Prime]

theorem hasPolynomial {t : AbelianCuspForms.Rep K ℓ N} {v : Place K} (h : ∀ τ, IsInertia v τ → t τ = 1)
    {σ : GaloisGroup K} (hσ : IsFrobenius v σ) : AbelianCuspForms.HasPolynomial t v (t σ).val.charpoly := by
  refine fun 𝔓 h₁ h₂ σ' => ⟨fun h' => h _ ⟨𝔓, h₁, h₂, h'⟩, fun h' => ?_⟩
  obtain ⟨c, hc⟩ := InductionPlaces.exists_isInertia hσ ⟨𝔓, h₁, h₂, h'⟩
  have := h _ hc
  simp only [map_mul, map_inv, mul_inv_eq_one] at this
  rw [← this, Units.val_mul, charpoly_mul_comm, ← Units.val_mul, inv_mul_cancel_left]

theorem weilOfWeightOne_induced {e : AlgebraicClosure L ≃+* AlgebraicClosure K}
    {f : GaloisGroup L →* GaloisGroup K} (hf : ∀ σ x, f σ (e x) = e (σ x)) (ho : IsOpenEmbedding f)
    [Fintype (GaloisGroup K ⧸ f.range)] {s : AbelianCuspForms.Rep L ℓ N} (hs : AbelianCuspForms.WeilOfWeightOne s) :
    AbelianCuspForms.WeilOfWeightOne (Induction.induced ho s) := by
  obtain ⟨M, _, _, ψ, P, hP⟩ := hs
  refine ⟨M, inferInstance, inferInstance, ψ, (skolem (P := fun (v : Place K) (P : (𝓞 M)[X]) =>
    AbelianCuspForms.HasPolynomial (Induction.induced ho s) v (P.map (ψ.comp (algebraMap _ M))) ∧
    ∀ c : M →+* ℂ, ∀ z ∈ (P.map (c.comp (algebraMap _ M))).roots,
      ‖z‖ = √(v.asIdeal.absNorm : ℝ))).1 ?_⟩
  obtain ⟨ψ, rfl⟩ := exists_extension ψ
  filter_upwards [InductionPlaces.eventually_isInertia hf hP,
    InductionPlaces.eventually_isFrobenius hf hP] with v hI hF
  obtain ⟨σ, hσ⟩ := exists_isFrobenius v
  have unramified (τ) (hτ : IsInertia v τ) : Induction.induced ho s τ = 1 := by
    refine Induction.induced_eq_one ho s fun c => ?_
    obtain ⟨w, τ', hw, ⟨𝔓, h₁, h₂, h⟩, hτ'⟩ := hI _ (InductionPlaces.isInertia_conj hτ c)
    exact ⟨τ', hτ', (hw.1 𝔓 h₁ h₂ τ').1 h⟩
  have key (m : ℕ) (c x) (hx : f x = c⁻¹ * σ ^ m * c) :
      (s x).val.trace ∈ (ψ.comp (algebraMap M _)).fieldRange ∧
      ∀ α ∈ (s x).val.charpoly.roots, IsWeilNumber ψ (v.asIdeal.absNorm ^ m) α := by
    replace hx : f x = (c⁻¹ * σ * c) ^ m :=
      hx.trans (by simpa only [inv_inv] using (conj_pow (a := c⁻¹) (b := σ) (i := m)).symm)
    obtain ⟨w, φ, n, hw, ⟨𝔓, h₁, h₂, h⟩, hφ, hn⟩ :=
      hF _ (InductionPlaces.isFrobenius_conj hσ c) m ⟨x, hx⟩
    obtain rfl := ho.injective (hx.trans hφ.symm)
    have hc := (hw.1 𝔓 h₁ h₂ φ).2 h
    rw [map_pow, Units.val_pow_eq_pow_val, InductionTraces.roots_charpoly_pow, ← hn,
      Multiset.forall_mem_map_iff]
    exact ⟨InductionTraces.trace_pow_mem_range _ (hc.trans (Polynomial.map_map ..).symm) n,
      fun α hα => (isWeilNumber_of_mem_roots ψ (charpoly_monic _) hc hw.2 hα).pow n⟩
  have traces (m : ℕ) :
      ((Induction.induced ho s σ).val ^ m).trace ∈ (ψ.comp (algebraMap M _)).fieldRange := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, Induction.trace_induced]
    refine sum_mem fun a _ => ?_
    by_cases h : ∃ x, f x = a.out⁻¹ * σ ^ m * a.out
    · obtain ⟨x, hx⟩ := h
      rw [← hx, ho.injective.extend_apply]
      exact (key m _ x hx).1
    · rw [Function.extend_apply' _ _ _ h]
      exact zero_mem _
  have : f.range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨Q, hQ, hroots⟩ := exists_polynomial ψ (q := v.asIdeal.absNorm)
    (Subgroup.FiniteIndex.index_ne_zero (H := f.range.normalCore)) (charpoly_monic _)
    (InductionTraces.coeff_charpoly_mem traces) fun α hα => by
      have h := Multiset.mem_map_of_mem (· ^ f.range.normalCore.index) hα
      rw [← InductionTraces.roots_charpoly_pow, ← Units.val_pow_eq_pow_val, ← map_pow] at h
      obtain ⟨c, x, hx, h⟩ := Induction.exists_mem_roots ho s (Subgroup.pow_index_mem _ σ) h
      exact (key _ c x hx).2 _ h
  exact ⟨Q, hQ ▸ hasPolynomial unramified hσ, hroots⟩

end Descent

theorem abelianDescent (h : AbelianIffWeil) (h' : AbelianSubquotient) : AbelianDescent := by
  intro K L _ _ _ _ ℓ N _ e f t hf ht
  have ho := InductionPlaces.isOpenEmbedding (f := f.toMonoidHom) hf f.continuous
  have := f.toMonoidHom.range.quotient_finite_of_isOpen ho.isOpen_range
  let _ := Fintype.ofFinite (GaloisGroup K ⧸ f.toMonoidHom.range)
  obtain ⟨s, -, hs, hw⟩ := (h L ℓ N _).1.1 ht
  obtain ⟨π, hπ, hπ'⟩ := Induction.exists_surjective ho (t.comp f) t.toMonoidHom fun _ => rfl
  refine h' K ℓ _ _ t (Induction.induced ho (t.comp f)) ⟨⊤, π, fun _ _ _ => trivial,
    by rwa [Submodule.map_top, LinearMap.range_eq_top], fun σ x _ => hπ' σ x⟩ ?_
  obtain ⟨r, P, n, d, u, hu, hc⟩ := (h K ℓ _ _).2 (Descent.weilOfWeightOne_induced hf ho hw)
  refine ⟨r, P, n, d, u, hu, fun σ => ?_⟩
  refine (InductionTraces.charpoly_eq_of_trace_pow fun m => ?_).trans (hc σ)
  simp only [← Units.val_pow_eq_pow_val, ← map_pow, Induction.trace_induced]
  simp only [trace_eq_sum_roots_charpoly, hs]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
