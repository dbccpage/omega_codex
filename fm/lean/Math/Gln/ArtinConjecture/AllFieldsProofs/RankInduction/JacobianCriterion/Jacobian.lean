import Mathlib
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.AnalyticRingDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SmoothOfDerivations
open IsLocalRing ArtinSoluble.CA MvPowerSeries ArtinAllFields.EF

theorem mk_mem_max {B : Type} [CommRing B] [IsLocalRing B] {I : Ideal B} [IsLocalRing (B ⧸ I)] {x : B}
    (hx : x ∈ maximalIdeal B) : Ideal.Quotient.mk I x ∈ maximalIdeal (B ⧸ I) := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨z, hz⟩ := hu.exists_right_inv
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hI : I ≤ maximalIdeal B := by
    refine le_maximalIdeal fun h => ?_
    have : (1 : B ⧸ I) = 0 := by
      rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem, h]; trivial
    exact one_ne_zero this
  have h1 : x * y - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hz, map_one, sub_self]
  have h2 : x * y ∈ maximalIdeal B := Ideal.mul_mem_right _ _ hx
  have h3 : (1 : B) ∈ maximalIdeal B := by
    have := (maximalIdeal B).sub_mem h2 (hI h1)
    rwa [sub_sub_cancel] at this
  exact (maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).2 h3)

theorem isUnit_of_mk {B : Type} [CommRing B] [IsLocalRing B] {I : Ideal B} [IsLocalRing (B ⧸ I)] {x : B}
    (hx : IsUnit (Ideal.Quotient.mk I x)) : IsUnit x := by
  by_contra h
  have hx' : x ∈ maximalIdeal B := by rw [mem_maximalIdeal, mem_nonunits_iff]; exact h
  have := mk_mem_max (I := I) hx'
  rw [mem_maximalIdeal, mem_nonunits_iff] at this
  exact this hx

section Cont
variable {Λ : Type} [CommRing Λ] [IsNoetherianRing Λ] {a : ℕ} {M : Type} [AddCommGroup M]
  [Module (MvPowerSeries (Fin a) Λ) M] [Module Λ M] [IsScalarTower Λ (MvPowerSeries (Fin a) Λ) M]
  [Module.Finite (MvPowerSeries (Fin a) Λ) M]

theorem der_eq_zero (E : Derivation Λ (MvPowerSeries (Fin a) Λ) M) (hE : ∀ j, E (X j) = 0) : E = 0 := by
  classical
  set J : Ideal (MvPowerSeries (Fin a) Λ) := Ideal.span (Set.range X) with hJ
  have hpoly : ∀ p : MvPolynomial (Fin a) Λ, E (p : MvPowerSeries (Fin a) Λ) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.coe_C]
      have : (C c : MvPowerSeries (Fin a) Λ) = algebraMap Λ _ c := by
        rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rw [this, E.map_algebraMap]
    | add p q hp hq => rw [MvPolynomial.coe_add, map_add, hp, hq, add_zero]
    | mul_X p j hp => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, Derivation.leibniz, hp, hE, smul_zero, smul_zero, add_zero]
  have hpow : ∀ n : ℕ, ∀ h ∈ J ^ (n + 1), E h ∈ (J ^ n • ⊤ : Submodule (MvPowerSeries (Fin a) Λ) M) := by
    intro n
    induction n with
    | zero => intro h _; simp
    | succ n ih =>
      intro h hh
      rw [pow_succ] at hh
      refine Submodule.mul_induction_on (C := fun h => E h ∈ (J ^ (n + 1) • ⊤ : Submodule (MvPowerSeries (Fin a) Λ) M))
        hh ?_ ?_
      · intro x hx y hy
        rw [Derivation.leibniz]
        refine add_mem (Submodule.smul_mem_smul hx Submodule.mem_top) ?_
        have := Submodule.smul_mem_smul hy (ih x hx)
        rwa [← Submodule.mul_smul, ← pow_succ'] at this
      · intro x y hx hy
        rw [map_add]; exact add_mem hx hy
  have hall : ∀ x, ∀ n : ℕ, E x ∈ (J ^ n • ⊤ : Submodule (MvPowerSeries (Fin a) Λ) M) := by
    intro x n
    set p := trunc' Λ (Finsupp.equivFunOnFinite.symm fun _ => n) x
    have hz : x - (p : MvPowerSeries (Fin a) Λ) ∈ J ^ (n + 1) := by
      have h1 : x - (p : MvPowerSeries (Fin a) Λ) ∈
          Ideal.span ((fun j => (X j : MvPowerSeries (Fin a) Λ) ^ (n + 1)) '' (Finset.univ : Finset (Fin a))) := by
        rw [mem_span_X_pow]
        intro d hd
        have hle : d ≤ Finsupp.equivFunOnFinite.symm (fun _ : Fin a => n) := Finsupp.le_def.2 fun j => by
          have := hd j (Finset.mem_univ j)
          show d j ≤ (Finsupp.equivFunOnFinite.symm fun _ : Fin a => n) j
          simp only [Finsupp.coe_equivFunOnFinite_symm]
          omega
        rw [map_sub, MvPolynomial.coeff_coe, coeff_trunc', if_pos hle, sub_self]
      refine (Ideal.span_le.2 ?_) h1
      rintro _ ⟨j, -, rfl⟩
      exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self j) : (X j : MvPowerSeries (Fin a) Λ) ∈ J) _
    have := hpow n _ hz
    rwa [map_sub, hpoly, sub_zero] at this
  have hJac : J ≤ Ideal.jacobson ⊥ := by
    rw [hJ, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_jacobson_bot]
    intro y
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    simp
  have hK := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson J hJac (M := M)
  ext x
  have : E x ∈ (⨅ i : ℕ, J ^ i • (⊤ : Submodule (MvPowerSeries (Fin a) Λ) M)) := Submodule.mem_iInf _ |>.2 (hall x)
  rw [hK] at this
  simpa using this

omit [IsNoetherianRing Λ] [Module.Finite (MvPowerSeries (Fin a) Λ) M] in
theorem derivation_finsetSum_apply {ι : Type} (s : Finset ι) (D : ι → Derivation Λ (MvPowerSeries (Fin a) Λ) M)
    (x : MvPowerSeries (Fin a) Λ) : (∑ j ∈ s, D j) x = ∑ j ∈ s, D j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, ih]

theorem der_eq_sum (D : Derivation Λ (MvPowerSeries (Fin a) Λ) M) (x : MvPowerSeries (Fin a) Λ) :
    D x = ∑ j, CompatibilityTheory.MvPowerSeries.pderiv Λ j x • D (X j) := by
  classical
  have h := der_eq_zero (D - ∑ j, (LinearMap.toSpanSingleton (MvPowerSeries (Fin a) Λ) M (D (X j))).compDer
    (CompatibilityTheory.MvPowerSeries.pderiv Λ j)) fun i => by
      rw [Derivation.sub_apply, derivation_finsetSum_apply, sub_eq_zero, Finset.sum_eq_single i]
      · simp [Derivation.coe_comp, pderiv_X_self]
      · intro j _ hj; simp [Derivation.coe_comp, pderiv_X_of_ne (Ne.symm hj)]
      · simp
  have := congrArg (fun E : Derivation Λ (MvPowerSeries (Fin a) Λ) M => E x) h
  simp only [Derivation.sub_apply, derivation_finsetSum_apply, Derivation.coe_comp, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.toSpanSingleton_apply, Derivation.zero_apply, Derivation.coeFn_coe] at this
  exact sub_eq_zero.1 this
end Cont

theorem nakayama_at_prime_of_fg {P : Type} [CommRing P] {K W 𝔮 : Ideal P} [h𝔮 : 𝔮.IsPrime] (hK : K.FG) (hW : W ≤ K)
    (h : ∀ k ∈ K, ∃ t ∉ 𝔮, t * k ∈ W ⊔ 𝔮 * K) : ∃ t ∉ 𝔮, ∀ k ∈ K, t * k ∈ W := by
  classical
  obtain ⟨m, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hK
  have hgK : ∀ i, g i ∈ K := fun i => hg ▸ Ideal.subset_span ⟨i, rfl⟩
  choose t ht htk using fun i => h (g i) (hgK i)
  set s := ∏ i, t i with hs_def
  have hs : s ∉ 𝔮 := by
    rw [hs_def, h𝔮.prod_mem_iff]; push Not; exact fun i _ => ht i
  have hsK : ∀ k ∈ K, s * k ∈ W ⊔ 𝔮 * K := by
    intro k hk
    rw [← hg] at hk
    induction hk using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have : s = (∏ j ∈ Finset.univ.erase i, t j) * t i := (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
      rw [this, mul_assoc]; exact Ideal.mul_mem_left _ _ (htk i)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx
  haveI : Module.Finite P K := Module.Finite.iff_fg.2 hK
  let N := K ⧸ (Submodule.comap K.subtype W)
  let F : Module.End P N := s • LinearMap.id
  have hmk : ∀ y, y ∈ 𝔮 * K → ∃ hyK : y ∈ K, (Submodule.Quotient.mk ⟨y, hyK⟩ : N) ∈ (𝔮 • ⊤ : Submodule P N) := by
    intro y hy
    refine Submodule.mul_induction_on
      (C := fun y => ∃ hyK : y ∈ K, (Submodule.Quotient.mk ⟨y, hyK⟩ : N) ∈ (𝔮 • ⊤ : Submodule P N)) hy ?_ ?_
    · intro q hq k hk
      refine ⟨Ideal.mul_mem_left _ _ hk, ?_⟩
      have : (⟨q * k, Ideal.mul_mem_left _ _ hk⟩ : K) = q • ⟨k, hk⟩ := rfl
      rw [this, Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem_smul hq Submodule.mem_top
    · intro x y hx hy
      obtain ⟨hxK, hx⟩ := hx
      obtain ⟨hyK, hy⟩ := hy
      refine ⟨add_mem hxK hyK, ?_⟩
      have : (⟨x + y, add_mem hxK hyK⟩ : K) = ⟨x, hxK⟩ + ⟨y, hyK⟩ := rfl
      rw [this, Submodule.Quotient.mk_add]
      exact add_mem hx hy
  have hF : LinearMap.range F ≤ 𝔮 • ⊤ := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨⟨k, hk⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨w, hw, y, hy, hwy⟩ := Submodule.mem_sup.1 (hsK k hk)
    obtain ⟨hyK, hy'⟩ := hmk y hy
    have : F (Submodule.Quotient.mk ⟨k, hk⟩) = Submodule.Quotient.mk (⟨y, hyK⟩ : K) := by
      simp only [F, LinearMap.smul_apply, LinearMap.id_apply]
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype]
      have : ((s • (⟨k, hk⟩ : K) - ⟨y, hyK⟩ : K) : P) = w := by
        simp only [Submodule.coe_sub, Submodule.coe_smul, smul_eq_mul]; rw [← hwy]; ring
      rw [this]; exact hw
    rw [this]; exact hy'
  obtain ⟨p, hp, -, hcoeff, hpF⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero P F 𝔮 hF
  refine ⟨p.eval s, ?_, ?_⟩
  · intro hT
    have h1 : p.eval s - s ^ p.natDegree ∈ 𝔮 := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul, add_sub_cancel_right]
      refine Ideal.sum_mem _ fun k hk => Ideal.mul_mem_right _ _ ?_
      have hk' := Finset.mem_range.1 hk
      exact Ideal.pow_le_self (by omega) (hcoeff k)
    have h2 := 𝔮.sub_mem hT h1
    rw [sub_sub_cancel] at h2
    exact hs (h𝔮.mem_of_pow_mem _ h2)
  · intro k hk
    have hFa : F = algebraMap P (Module.End P N) s :=
      LinearMap.ext fun z => by simp [F, Module.algebraMap_end_apply]
    have h1 : (Polynomial.aeval F p) (Submodule.Quotient.mk ⟨k, hk⟩) = 0 := by rw [hpF]; rfl
    rw [hFa, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, Module.algebraMap_end_apply,
      ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h1
    simpa [smul_eq_mul] using h1

theorem exists_pres {Λ R : Type} [CommRing Λ] [CommRing R] [IsCNL Λ] [IsCNL R] (ℓ : Λ →+* R)
    (hl : ∀ x ∈ maximalIdeal Λ, ℓ x ∈ maximalIdeal R) (hr : ∀ r : R, ∃ c, r - ℓ c ∈ maximalIdeal R) :
    ∃ (a : ℕ) (π : MvPowerSeries (Fin a) Λ →+* R), Function.Surjective π ∧ π.comp C = ℓ ∧
      ∀ x ∈ maximalIdeal (MvPowerSeries (Fin a) Λ), π x ∈ maximalIdeal R := by
  classical
  letI : Algebra Λ R := ℓ.toAlgebra
  obtain ⟨a, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (maximalIdeal R))
  have hgm : ∀ i, g i ∈ maximalIdeal R := fun i => hg ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨F, hF⟩ := exists_eval (R := Λ) (maximalIdeal R) g hgm
  set π : MvPowerSeries (Fin a) Λ →+* R := F.toRingHom with hπ_def
  have hπX : ∀ j, π (X j) = g j := hF
  have hFC : ∀ c, π (C c) = ℓ c := fun c => by
    have := F.commutes c
    rwa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  have hXm : ∀ j, (X j : MvPowerSeries (Fin a) Λ) ∈ maximalIdeal _ := fun j => by
    rw [maximalIdeal_mvPowerSeries, Ideal.mem_comap, constantCoeff_X]; exact zero_mem _
  have hloc : ∀ x ∈ maximalIdeal (MvPowerSeries (Fin a) Λ), π x ∈ maximalIdeal R := by
    intro x hx
    have hx0 : constantCoeff x ∈ maximalIdeal Λ := by
      rw [maximalIdeal_mvPowerSeries, Ideal.mem_comap] at hx; exact hx
    have h1 : x - C (constantCoeff x) ∈ Ideal.span (Set.range (X : Fin a → MvPowerSeries (Fin a) Λ)) := by
      have := (mem_span_X_pow (R := Λ) 1 Finset.univ (x - C (constantCoeff x))).2 fun d hd => by
        have : d = 0 := by
          ext j; have := hd j (Finset.mem_univ j); simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
        subst this; simp
      refine (Ideal.span_mono ?_) this
      rintro _ ⟨j, -, rfl⟩; exact ⟨j, by simp⟩
    have h2 : π (x - C (constantCoeff x)) ∈ maximalIdeal R := by
      have := Ideal.mem_map_of_mem π h1
      rw [Ideal.map_span] at this
      refine (Ideal.span_le.2 ?_) this
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; rw [hπX]; exact hgm j
    have := add_mem h2 (hl _ hx0)
    rwa [← hFC, map_sub, sub_add_cancel] at this
  have hmap : (maximalIdeal (MvPowerSeries (Fin a) Λ)).map π = maximalIdeal R := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 hloc) ?_
    rw [← hg, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [← hπX]; exact Ideal.mem_map_of_mem _ (hXm j)
  algebraize [π]
  have halg : algebraMap (MvPowerSeries (Fin a) Λ) R = π := rfl
  have hc : IsAdicComplete ((maximalIdeal (MvPowerSeries (Fin a) Λ)).map (algebraMap _ R)) R := by
    rw [halg, hmap]; infer_instance
  haveI hc' : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin a) Λ)) R :=
    (IsAdicComplete.map_algebraMap_iff _ _).1 hc
  have htop := eq_top_of_complete (maximalIdeal (MvPowerSeries (Fin a) Λ)) (M := R)
    (N := Submodule.span (MvPowerSeries (Fin a) Λ) {1}) (Submodule.fg_span_singleton 1) (by
      rw [Ideal.smul_top_eq_map, eq_top_iff]
      intro r _
      obtain ⟨c, hc⟩ := hr r
      have e : r = (C c : MvPowerSeries (Fin a) Λ) • (1 : R) + (r - ℓ c) := by
        rw [Algebra.smul_def, mul_one, halg, hFC]; ring
      rw [e]
      refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)) ?_
      rw [Submodule.restrictScalars_mem, halg, hmap]; exact hc)
  refine ⟨a, π, fun r => ?_, RingHom.ext hFC, hloc⟩
  have : r ∈ Submodule.span (MvPowerSeries (Fin a) Λ) {(1 : R)} := htop ▸ Submodule.mem_top
  obtain ⟨p, hp⟩ := Submodule.mem_span_singleton.1 this
  exact ⟨p, by rw [← hp, Algebra.smul_def, mul_one]; rfl⟩

set_option maxHeartbeats 1000000 in
theorem jacobian_of_der {Λ R : Type} [CommRing Λ] [CommRing R] [IsNoetherianRing Λ] {a : ℕ}
    (ℓ : Λ →+* R) (π : MvPowerSeries (Fin a) Λ →+* R) (hπ : Function.Surjective π) (hC : π.comp C = ℓ)
    (𝔮 : Ideal R) [h𝔮 : 𝔮.IsPrime] (u : MvPowerSeries (Fin a) Λ) (hu : π u ∉ 𝔮)
    (D : Derivation Λ (MvPowerSeries (Fin a) Λ)
      (RingHom.ker π ⧸ (𝔮.comap π • ⊤ : Submodule (MvPowerSeries (Fin a) Λ) (RingHom.ker π))))
    (hD : ∀ k : RingHom.ker π, D k = u • Submodule.Quotient.mk k) : Jacobian ℓ 𝔮 := by
  classical
  have hu' : u ∉ 𝔮.comap π := hu
  haveI h𝔭'I : (𝔮.comap π).IsPrime := Ideal.comap_isPrime π 𝔮
  have hK𝔭 : RingHom.ker π ≤ 𝔮.comap π := fun k hk => by
    rw [Ideal.mem_comap, (RingHom.mem_ker).1 hk]; exact zero_mem _
  have hKFG : (RingHom.ker π).FG := IsNoetherian.noetherian _
  unfold Jacobian
  refine ⟨a, ?_⟩
  generalize hKd : RingHom.ker π = K at D hD hK𝔭 hKFG ⊢
  generalize h𝔭d : 𝔮.comap π = 𝔭' at D hD hK𝔭 hu' h𝔭'I ⊢
  have hkill : ∀ p ∈ 𝔭', ∀ m : K ⧸ (𝔭' • ⊤ : Submodule (MvPowerSeries (Fin a) Λ) K), p • m = 0 := by
    intro p hp m
    induction m using Submodule.Quotient.induction_on with
    | H n =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hp Submodule.mem_top
  have hmem : ∀ k : K, (Submodule.Quotient.mk k : K ⧸ (𝔭' • ⊤ : Submodule (MvPowerSeries (Fin a) Λ) K)) = 0 →
      (k : MvPowerSeries (Fin a) Λ) ∈ 𝔭' * K := by
    intro k hk
    rw [Submodule.Quotient.mk_eq_zero] at hk
    exact Submodule.smul_induction_on (p := fun z : K => (z : MvPowerSeries (Fin a) Λ) ∈ 𝔭' * K) hk
      (fun p hp n _ => Ideal.mul_mem_mul hp n.2) (fun x y hx hy => add_mem hx hy)
  let Q := MvPowerSeries (Fin a) Λ ⧸ 𝔭'
  let κ := FractionRing Q
  let ρ : MvPowerSeries (Fin a) Λ →+* κ := (algebraMap Q κ).comp (Ideal.Quotient.mk 𝔭')
  have hρ : ∀ x, ρ x = 0 ↔ x ∈ 𝔭' := fun x => by
    simp only [ρ, RingHom.comp_apply]
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  let v : MvPowerSeries (Fin a) Λ → (Fin a → κ) := fun x j => ρ (CompatibilityTheory.MvPowerSeries.pderiv Λ j x)
  have additive_of_sum_eq_zero_on_sum_zero : ∀ x y, v (x + y) = v x + v y := fun x y => by ext j; simp [v]
  have hv_sub : ∀ x y, v (x - y) = v x - v y := fun x y => by ext j; simp [v]
  have hv_mul : ∀ x k, k ∈ 𝔭' → v (x * k) = ρ x • v k := fun x k hk => by
    ext j
    simp only [v, Derivation.leibniz, smul_eq_mul, map_add, map_mul, (hρ k).2 hk, zero_mul, add_zero, Pi.smul_apply]
  have hkey : ∀ k ∈ K, v k = 0 → u * k ∈ 𝔭' * K := by
    intro k hk hv
    have h1 := der_eq_sum D k
    have h1' : D k = u • Submodule.Quotient.mk ⟨k, hk⟩ := hD ⟨k, hk⟩
    have h2 : ∑ j, CompatibilityTheory.MvPowerSeries.pderiv Λ j k • D (X j) = 0 :=
      Finset.sum_eq_zero fun j _ => hkill _ ((hρ _).1 (congrFun hv j)) _
    rw [h2, h1', ← Submodule.Quotient.mk_smul] at h1
    exact hmem (u • ⟨k, hk⟩) h1
  obtain ⟨b, hbs, hbspan, hbli⟩ := exists_linearIndependent κ (v '' K)
  have hbfin : b.Finite := hbli.setFinite
  haveI := hbfin.fintype
  let c := Fintype.card b
  let eb : Fin c ≃ b := (Fintype.equivFin b).symm
  let w : Fin c → (Fin a → κ) := fun l => (eb l : Fin a → κ)
  have hwli : LinearIndependent κ w := hbli.comp eb eb.injective
  have hwr : Set.range w = b := by
    ext z; constructor
    · rintro ⟨l, rfl⟩; exact (eb l).2
    · intro hz; exact ⟨eb.symm ⟨z, hz⟩, by simp [w]⟩
  have hex : ∀ l, ∃ k ∈ K, v k = w l := fun l => hbs (eb l).2
  choose e he hve using hex
  let T : (Fin c → κ) →ₗ[κ] (Fin a → κ) := Fintype.linearCombination κ w
  have hT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro β hβ
    exact funext (Fintype.linearIndependent_iff.1 hwli β (by simpa [T, Fintype.linearCombination_apply] using hβ))
  obtain ⟨L, hL⟩ := T.exists_leftInverse_of_injective hT
  have hLw : ∀ k, L (w k) = Pi.single k 1 := by
    intro k
    have : w k = T (Pi.single k 1) := by
      simp [T, Fintype.linearCombination_apply, Pi.single_apply]
    rw [this, ← LinearMap.comp_apply, hL, LinearMap.id_apply]
  let Lm : Fin c → Fin a → κ := fun l j => L (fun i => if j = i then 1 else 0) l
  have hLm : ∀ y l, L y l = ∑ j, y j * Lm l j := by
    intro y l
    rw [LinearMap.pi_apply_eq_sum_univ L y, Finset.sum_apply]
    simp [Lm, smul_eq_mul]
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors Q)
    (Finset.univ : Finset (Fin c × Fin a)) (fun lj => Lm lj.1 lj.2)
  choose n hn using fun lj : Fin c × Fin a => hs lj (Finset.mem_univ _)
  choose N hN using fun lj : Fin c × Fin a => Ideal.Quotient.mk_surjective (n lj)
  have hρN : ∀ l j, ρ (N (l, j)) = (s : Q) • Lm l j := by
    intro l j
    simp only [ρ, RingHom.comp_apply, hN]
    exact hn (l, j)
  let dd : Fin c → Derivation Λ (MvPowerSeries (Fin a) Λ) (MvPowerSeries (Fin a) Λ) :=
    fun l => ∑ j, N (l, j) • CompatibilityTheory.MvPowerSeries.pderiv Λ j
  have hdd : ∀ l x, dd l x = ∑ j, N (l, j) * CompatibilityTheory.MvPowerSeries.pderiv Λ j x := by
    intro l x; simp only [dd, derivation_finsetSum_apply, Derivation.smul_apply, smul_eq_mul]
  have hs0 : algebraMap Q κ (s : Q) ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact nonZeroDivisors.coe_ne_zero s
  have hmat : ρ.mapMatrix (Matrix.of fun l k => dd l (e k)) = Matrix.diagonal fun _ => algebraMap Q κ (s : Q) := by
    ext l k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hdd, map_sum, map_mul, hρN]
    have : ∑ j, (s : Q) • Lm l j * ρ (CompatibilityTheory.MvPowerSeries.pderiv Λ j (e k)) = algebraMap Q κ (s : Q) * L (w k) l := by
      rw [hLm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hve k, Algebra.smul_def]; simp only [v]; ring
    rw [this, hLw, Matrix.diagonal_apply, Pi.single_apply]
    split_ifs <;> simp
  have hdet : (Matrix.of fun l k => dd l (e k)).det ∉ 𝔭' := by
    rw [← hρ, RingHom.map_det, hmat, Matrix.det_diagonal, Finset.prod_const]
    exact pow_ne_zero _ hs0
  let W : Ideal (MvPowerSeries (Fin a) Λ) := Ideal.span (Set.range e)
  have hWK : W ≤ K := Ideal.span_le.2 (by rintro _ ⟨l, rfl⟩; exact he l)
  have hloc : ∀ k ∈ K, ∃ t ∉ 𝔭', t * k ∈ W ⊔ 𝔭' * K := by
    intro k hk
    have hvk : v k ∈ Submodule.span κ (Set.range w) := by
      rw [hwr, hbspan]; exact Submodule.subset_span ⟨k, hk, rfl⟩
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun κ).1 hvk
    obtain ⟨s', hs'⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors Q) (Finset.univ : Finset (Fin c)) β
    choose q hq using fun l : Fin c => hs' l (Finset.mem_univ _)
    choose q' hq' using fun l : Fin c => Ideal.Quotient.mk_surjective (q l)
    obtain ⟨s₀, hs₀⟩ := Ideal.Quotient.mk_surjective (s' : Q)
    have hs₀𝔭 : s₀ ∉ 𝔭' := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, hs₀]; exact nonZeroDivisors.coe_ne_zero s'
    have hk'K : s₀ * k - ∑ l, q' l * e l ∈ K :=
      sub_mem (Ideal.mul_mem_left _ _ hk) (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (he l))
    have hvk' : v (s₀ * k - ∑ l, q' l * e l) = 0 := by
      have hsum : ∀ (t : Finset (Fin c)), v (∑ l ∈ t, q' l * e l) = ∑ l ∈ t, ρ (q' l) • w l := by
        intro t
        induction t using Finset.induction_on with
        | empty => ext j; simp [v]
        | insert l t hl ih =>
          rw [Finset.sum_insert hl, Finset.sum_insert hl, additive_of_sum_eq_zero_on_sum_zero, ih, hv_mul _ _ (hK𝔭 (he l)), hve]
      rw [hv_sub, hv_mul _ _ (hK𝔭 hk), hsum, ← hβ, Finset.smul_sum, sub_eq_zero]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_smul]
      congr 1
      have h1 : ρ (q' l) = algebraMap Q κ (q l) := by simp [ρ, hq']
      have h2 : ρ s₀ = algebraMap Q κ (s' : Q) := by simp [ρ, hs₀]
      rw [h1, h2, hq l, Algebra.smul_def]
    refine ⟨u * s₀, fun h => ?_, ?_⟩
    · rcases h𝔭'I.mem_or_mem h with h | h
      · exact hu' h
      · exact hs₀𝔭 h
    · have h1 := hkey _ hk'K hvk'
      have : u * s₀ * k = u * (s₀ * k - ∑ l, q' l * e l) + u * ∑ l, q' l * e l := by ring
      rw [this]
      have h2 : u * ∑ l, q' l * e l ∈ W :=
        Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩))
      exact add_mem (Ideal.mem_sup_right h1) (Ideal.mem_sup_left h2)
  obtain ⟨t, ht, htK⟩ := nakayama_at_prime_of_fg hKFG hWK hloc
  refine ⟨c, π, e, dd, hπ, hC, fun l => ?_, ?_, ?_⟩
  · have := he l; rw [← hKd] at this; exact (RingHom.mem_ker).1 this
  · intro k hk
    rw [hKd] at hk
    have ht' : t ∉ 𝔮.comap π := by rw [h𝔭d]; exact ht
    exact Ideal.subset_span ⟨t, ht', htK k hk⟩
  · have := hdet; rw [← h𝔭d] at this; exact this

end ArtinAllFieldsProofs.SmoothOfDerivations
