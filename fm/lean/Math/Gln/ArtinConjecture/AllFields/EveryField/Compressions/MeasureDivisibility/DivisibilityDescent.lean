import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
import Gln.ForMathlib.Compatibility.MemLp
namespace ArtinAllFields.EF.Rat.Mn
open ArtinSoluble ArtinSoluble.CA IsLocalRing Iwasawa Function MC Filter
open scoped TensorProduct
variable {C R Λ G : Type} [CommRing C] [CommRing R] [CommRing Λ] [CommGroup G] [TopologicalSpace G]

variable (C R Λ) in
theorem exists_linear [IsDomain Λ] [Algebra C R] [Algebra C Λ] [Module.Finite C R] [FaithfulSMul C R] : ∃ ℓ : R →ₗ[C] Λ, ℓ 1 ≠ 0 := by
  obtain ⟨ℓ, one⟩ : ∃ ℓ : R →ₗ[C] FractionRing Λ, ℓ 1 = 1 := by
    let 𝔭 : PrimeSpectrum C := ⟨_, RingHom.ker_isPrime (Algebra.ofId C (FractionRing Λ))⟩
    have := (Module.mem_support_iff_nontrivial_residueField_tensorProduct (M := R) 𝔭).1
      (Module.mem_support_iff_of_finite.2 ((Module.annihilator_eq_bot.2 ‹_›).trans_le bot_le))
    have := 𝔭.2
    obtain ⟨φ, e⟩ := Module.Projective.exists_dual_eq_one 𝔭.1.ResidueField (one_ne_zero' (𝔭.1.ResidueField ⊗[C] R))
    let ι := Ideal.ResidueField.liftₐ 𝔭.1 (Algebra.ofId C (FractionRing Λ)) le_rfl fun _ h => Ne.isUnit h
    exact ⟨ι.toLinearMap ∘ₗ φ.restrictScalars C ∘ₗ TensorProduct.mk C _ R 1, (congrArg ι e).trans (map_one ι)⟩
  obtain ⟨s, top⟩ := Module.Finite.fg_top (R := C) (M := R)
  obtain ⟨c, h⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors Λ) s ℓ
  let i := (Algebra.linearMap Λ (FractionRing Λ)).restrictScalars C
  have : ∀ r : R, ∃ a, algebraMap Λ (FractionRing Λ) a = c.1 • ℓ r := fun r => (Submodule.span_le (p := (LinearMap.range i).comap (c.1 • ℓ))).2 h (top.ge trivial)
  choose L e using this
  have inj := IsFractionRing.injective Λ (FractionRing Λ)
  refine ⟨⟨⟨L, fun _ _ => inj (by simp [e])⟩, fun a r => inj (.trans ?_ (i.map_smul a (L r)).symm)⟩, fun z : L 1 = 0 => ?_⟩
  · simp [i, e, smul_comm a]
  · simpa [z, one] using (e 1).symm

variable [IsCNL C] [IsCNL R] [IsCNL Λ]

theorem linear_cont [Algebra C R] [Algebra C Λ] [Module.Finite C R] [IsLocalHom (algebraMap C Λ)] (ℓ : R →ₗ[C] Λ) (e : ℕ) :
    ∃ N : ℕ, ∀ r ∈ maximalIdeal R ^ N, r ∈ (maximalIdeal C ^ e).map (algebraMap C R) := by
  obtain ⟨N, h⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal R) (J := (maximalIdeal C).map (algebraMap C R)) (by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun J ⟨l, q⟩ => (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := C) J ?_)).ge
    exact (maximalIdeal.isMaximal C).eq_of_le (q.comap _).ne_top (Ideal.le_comap_of_map_le l) ▸ inferInstance) (Ideal.fg_of_isNoetherianRing _)
  exact ⟨N * e, by rw [pow_mul, Ideal.map_pow]; exact Ideal.pow_right_mono h e⟩

theorem exists_laurent [Algebra C R] [Algebra C Λ] [Module.Finite C R] [IsLocalHom (algebraMap C R)] [IsLocalHom (algebraMap C Λ)] (ℓ : R →ₗ[C] Λ) :
    ∃ L : 𝕆 R →+ 𝕆 Λ, L 1 = algebraMap Λ _ (ℓ 1) ∧ ∀ a b, L (𝕆.map (algebraMap C R) a * b) = 𝕆.map (algebraMap C Λ) a * L b := by
  have sm {e : ℕ} {r} (h : r ∈ (maximalIdeal C ^ e).map (algebraMap C R)) : ℓ r ∈ maximalIdeal Λ ^ e :=
    have := Submodule.mem_comap.1 (Submodule.smul_top_le_comap_smul_top (maximalIdeal C ^ e) ℓ (x := r) (by rwa [Ideal.smul_top_eq_map]))
    Ideal.pow_right_mono (map_maximalIdeal_le (algebraMap C Λ)) e (by rwa [Ideal.smul_top_eq_map, Ideal.map_pow] at this)
  have low (x : 𝕆 R) (e : ℕ) : ∃ a, ∀ k < a, x.coeff k ∈ (maximalIdeal C ^ e).map (algebraMap C R) :=
    let ⟨N, h⟩ := linear_cont ℓ e; (BoundaryRing₂.tends x N).imp fun _ H k l => h _ (H k l)
  choose L hL using fun x : 𝕆 R => (𝕆.exists_iff (c := fun k => ℓ (x.coeff k))).2 fun e =>
    let ⟨a, h⟩ := low x e; (eventually_lt_atBot a).mono fun k l => sm (h k l)
  refine ⟨.mk' L fun _ _ => 𝕆.ext fun k => by simp only [hL, (𝕆.isLinear_coeff k).1, map_add], 𝕆.ext fun k => (hL ..).trans ?_,
    fun x y => 𝕆.ext fun k => (hL ..).trans (BoundaryRing₂.sep fun I e le => Ideal.Quotient.eq.2 (le ?_))⟩
  · rw [← (𝕆.of R).map_one, ← 𝕆.of_C, 𝕆.coeff_of, 𝕆.coeff_of]
    simp only [PowerSeries.coeff_one, PowerSeries.coeff_C, apply_ite ℓ, map_zero]
  obtain ⟨a, ha⟩ := BoundaryRing₂.tends x e
  obtain ⟨b, hb⟩ := low y e
  have h₁ := sm (𝕆.coeff_mul (x := 𝕆.map (algebraMap C R) x) (a := a) (fun k l => by rw [𝕆.coeff_map]; exact Ideal.mem_map_of_mem _ (ha k l)) hb k)
  have h₂ := 𝕆.coeff_mul (J := maximalIdeal Λ ^ e) (x := 𝕆.map (algebraMap C Λ) x) (y := L y) (a := a) (b := b) (fun k l => by
    rw [𝕆.coeff_map]; exact (Ideal.map_pow ..).trans_le (Ideal.pow_right_mono (map_maximalIdeal_le (algebraMap C Λ)) e) (Ideal.mem_map_of_mem _ (ha k l)))
    (fun k l => hL y k ▸ sm (hb k l)) k
  simpa [hL, ← Algebra.smul_def] using sub_mem h₁ h₂

theorem dvd_descend [IsDomain Λ] {f : C →+* R} [lf : IsLocalHom f] (fin : f.Finite) (inj : Injective f) (σ : C →+* Λ) [lσ : IsLocalHom σ] {x y : 𝔸 C G}
    (h : measureRingMap f x ∣ measureRingMap f y) : ∃ c ≠ (0 : Λ), measureRingMap σ x ∣ algebraMap Λ _ c * measureRingMap σ y := by
  obtain ⟨c, ne, L, one, mul⟩ : ∃ c ≠ (0 : Λ), ∃ L : 𝕆 R →+ 𝕆 Λ, L 1 = algebraMap Λ _ c ∧ ∀ a b, L (𝕆.map f a * b) = 𝕆.map σ a * L b := by
    algebraize [f, σ]
    have := (faithfulSMul_iff_algebraMap_injective C R).2 inj
    have : IsLocalHom (algebraMap C Λ) := lσ
    exact (exists_linear C R Λ).elim fun ℓ ne => ⟨_, ne, exists_laurent ℓ⟩
  have k (a b) : mapAdd G L (measureRingMap f a * b) = measureRingMap σ a * mapAdd G L b := Iwasawa.ext fun U => by
    simp only [proj_mapAdd, map_mul, measureRingMap, proj_mapCoeff]
    generalize proj U a = a, proj U b = b
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero, zero_mul]
    | add _ _ h k => simp only [map_add, add_mul, h, k]
    | single g a =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero, mul_zero]
    | add _ _ h k => simp only [map_add, mul_add, h, k]
    | single g b => simp [mul]
  obtain ⟨u, e⟩ := h
  refine ⟨c, ne, mapAdd G L u, ?_⟩
  rw [← k, ← e, ← mul_one (measureRingMap f y), k, ← (algebraMap (𝕆 R) (𝔸 R G)).map_one, mapAdd_algebraMap, one, mul_comm]; rfl

theorem assoc_descend [IsDomain Λ] {f : C →+* R} [IsLocalHom f] (fin : f.Finite) (inj : Injective f) (σ : C →+* Λ) [IsLocalHom σ] {θ Ξ : 𝔸 C G} {Θ Ξ' a} (ne : σ a ≠ 0)
    (h : Associated Θ (measureRingMap f Ξ)) (h' : Associated (measureRingMap σ Ξ) Ξ') (e : ∀ U g k, f (co θ U g k) = f a * co Θ U g k) :
    (∃ c ≠ 0, Ξ' ∣ algebraMap Λ _ c * measureRingMap σ θ) ∧ ∃ c ≠ 0, measureRingMap σ θ ∣ algebraMap Λ _ c * Ξ' := by
  have cf {R : Type} [CommRing R] [IsCNL R] (a : R) (x : 𝔸 R G) (U q k) : BoundaryRing₂.cf U q k (algebraMap R _ a * x) = a * BoundaryRing₂.cf U q k x := by
    rw [← Algebra.smul_def]; exact (𝕆.isLinear_coeff k).2 a _
  have alg {R : Type} [CommRing R] [IsCNL R] (f : C →+* R) [IsLocalHom f] : measureRingMap f (algebraMap C _ a * Ξ) = algebraMap R _ (f a) * measureRingMap f Ξ :=
    BoundaryRing₂.eq_of_forall_cf_eq fun U q k => by rw [cf, BoundaryRing₂.cf_amap_eq_map_cf, BoundaryRing₂.cf_amap_eq_map_cf, cf, f.map_mul]
  replace e : measureRingMap f θ = algebraMap R _ (f a) * Θ := BoundaryRing₂.eq_of_forall_cf_eq fun U => QuotientGroup.mk_surjective.forall.2 fun g k => by rw [cf, BoundaryRing₂.cf_amap_eq_map_cf]; exact e U g k
  obtain ⟨c, n, d⟩ := dvd_descend fin inj σ (x := Ξ) (y := θ) (by rw [e]; exact h.symm.dvd.mul_left _)
  obtain ⟨c', n', d'⟩ := dvd_descend fin inj σ (x := θ) (y := algebraMap C _ a * Ξ) (by rw [e, alg]; exact mul_dvd_mul_left _ h.dvd)
  rw [alg, ← mul_assoc, ← RingHom.map_mul] at d'
  exact ⟨⟨c, n, h'.symm.dvd.trans d⟩, _, mul_ne_zero n' ne, d'.trans (mul_dvd_mul_left _ h'.dvd)⟩

end ArtinAllFields.EF.Rat.Mn
