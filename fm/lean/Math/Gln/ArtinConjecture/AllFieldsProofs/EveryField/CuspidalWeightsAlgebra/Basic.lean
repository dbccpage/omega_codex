import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Charts
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.HeckeFiniteness
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.WeightsCommutativeAlgebra

theorem algebraMap_padicInt_mem_range {p : ℕ} [Fact p.Prime] {A Λ : Type} [CommRing A] [ArtinSoluble.CA.IsCNL A] [CommRing Λ] [ArtinSoluble.CA.IsCNL Λ]
    [Algebra ℤ_[p] Λ] (φ : A →+* Λ) [IsLocalHom φ] (hp : ¬ IsUnit (p : Λ)) (x : ℤ_[p]) :
    algebraMap ℤ_[p] Λ x ∈ φ.range := by
  have hA : IsAdicComplete (IsLocalRing.maximalIdeal A) A := ArtinSoluble.CA.IsCNL.isAdicComplete
  have hΛ : IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ := ArtinSoluble.CA.IsCNL.isAdicComplete
  have hpΛ : (p : Λ) ∈ IsLocalRing.maximalIdeal Λ := hp
  have hpA : (p : A) ∈ IsLocalRing.maximalIdeal A := by
    intro hu
    apply hp
    simpa using hu.map φ
  let f : ℕ → A := fun n => ((x.appr n : ℕ) : A)
  have hf : ∀ {m n : ℕ}, m ≤ n → f m ≡ f n [SMOD (IsLocalRing.maximalIdeal A) ^ m • (⊤ : Submodule A A)] := by
    intro m n hmn
    obtain ⟨c, hc⟩ := PadicInt.dvd_appr_sub_appr x m n hmn
    have hle : x.appr m ≤ x.appr n := PadicInt.appr_mono x hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have h1 : f m - f n = -((p : A) ^ m * (c : A)) := by
      have h2 : x.appr n = x.appr m + p ^ m * c := by omega
      simp only [f, h2]
      push_cast
      ring
    rw [h1]
    exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hpA m))
  obtain ⟨L, hL⟩ := hA.toIsPrecomplete.prec hf
  refine ⟨L, ?_⟩
  have hmap : ∀ a ∈ IsLocalRing.maximalIdeal A, φ a ∈ IsLocalRing.maximalIdeal Λ :=
    fun a ha hu => ha (isUnit_of_map_unit φ a hu)
  have key : ∀ n : ℕ, φ L - algebraMap ℤ_[p] Λ x ∈ IsLocalRing.maximalIdeal Λ ^ n := by
    intro n
    have h1 : f n - L ∈ IsLocalRing.maximalIdeal A ^ n := by
      have := hL n
      rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
    have h2 : φ (f n - L) ∈ IsLocalRing.maximalIdeal Λ ^ n := by
      have h3 : Ideal.map φ (IsLocalRing.maximalIdeal A ^ n) ≤ IsLocalRing.maximalIdeal Λ ^ n := by
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hmap) n
      exact h3 (Ideal.mem_map_of_mem φ h1)
    have h4 : x - ((x.appr n : ℕ) : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ n} := PadicInt.appr_spec n x
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp h4
    have h5 : algebraMap ℤ_[p] Λ x - φ (f n) = algebraMap ℤ_[p] Λ y * (p : Λ) ^ n := by
      have h6 : φ (f n) = algebraMap ℤ_[p] Λ ((x.appr n : ℕ) : ℤ_[p]) := by simp [f]
      rw [h6, ← map_sub, ← hy]
      simp
    have h7 : algebraMap ℤ_[p] Λ x - φ (f n) ∈ IsLocalRing.maximalIdeal Λ ^ n := by
      rw [h5]
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hpΛ n)
    have h8 : φ L - algebraMap ℤ_[p] Λ x = -(φ (f n - L)) - (algebraMap ℤ_[p] Λ x - φ (f n)) := by
      rw [map_sub]; ring
    rw [h8]
    exact Ideal.sub_mem _ (Submodule.neg_mem _ h2) h7
  have h9 := hΛ.toIsHausdorff.haus (φ L - algebraMap ℤ_[p] Λ x) (fun n => by
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact key n)
  exact sub_eq_zero.mp h9

theorem henselian_of_completeNoetherianLocal (A : Type) [CommRing A] [ArtinSoluble.CA.IsCNL A] : HenselianLocalRing A := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal A) A := ArtinSoluble.CA.IsCNL.isAdicComplete
  have h : HenselianRing A (IsLocalRing.maximalIdeal A) := IsAdicComplete.henselianRing A _
  exact
    { is_henselian := fun f hf a₀ h₁ h₂ =>
        h.is_henselian f hf a₀ h₁ (h₂.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A))) }

theorem isCompleteNoetherianLocal_padicInt (p : ℕ) [Fact p.Prime] : ArtinSoluble.CA.IsCNL ℤ_[p] :=
  @ArtinSoluble.CA.IsCNL.mk ℤ_[p] _ inferInstance inferInstance PadicInt.instIsAdicCompleteMaximalIdeal

theorem isLocalHom_of_integral {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra.IsIntegral R S]
    [IsLocalRing S] [IsLocalRing T] (f : S →+* T)
    (h : ((IsLocalRing.maximalIdeal T).comap (f.comp (algebraMap R S))).IsMaximal) : IsLocalHom f := by
  have : ((IsLocalRing.maximalIdeal T).comap f).IsPrime := Ideal.comap_isPrime f _
  have hmax : ((IsLocalRing.maximalIdeal T).comap f).IsMaximal := by
    apply CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := R)
    rw [Ideal.comap_comap]
    exact h
  have heq : (IsLocalRing.maximalIdeal T).comap f = IsLocalRing.maximalIdeal S := IsLocalRing.eq_maximalIdeal hmax
  refine ⟨fun x hx => ?_⟩
  by_contra hx'
  have hm : x ∈ IsLocalRing.maximalIdeal S := hx'
  rw [← heq, Ideal.mem_comap] at hm
  exact hm hx

end ArtinAllFieldsProofs.WeightsCommutativeAlgebra
