import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.AutomorphicLocus
open TensorProduct IsLocalRing
variable {R B H k N ι σ : Type} [CommRing R] [CommRing B] [CommRing H] [CommRing k] [Algebra R B] [Algebra R H] [AddCommGroup N] [Module R N]

theorem flat_rel [Module.Flat R B] [Fintype ι] [Fintype σ] (m : σ → ι → N) {c : ι → B} (h : ∀ s, ∑ l, c l ⊗ₜ[R] m s l = 0) {γ : B →+* k} {t : ι → k}
    (ne : ∑ l, γ (c l) * t l ≠ 0) : ∃ a : ι → R, (∀ s, ∑ l, a l • m s l = 0) ∧ ∑ l, γ (algebraMap R B (a l)) * t l ≠ 0 := by
  by_contra! no
  let Φ := Fintype.linearCombination R fun l s => m s l
  obtain ⟨x, e⟩ := (Module.Flat.lTensor_exact B Φ.exact_subtype_ker_map (∑ l, c l ⊗ₜ Pi.single l 1)).1 <|
    (piRight R R B fun _ : σ => N).injective (funext fun s => by simpa [Φ] using h s)
  have key (x) : ∑ l, γ (piScalarRightHom R R B ι (Φ.ker.subtype.lTensor B x) l) * t l = 0 := by
    induction x with
    | zero => simp
    | add a b u v => simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, u, v, add_zero]
    | tmul b a =>
      have := no a.1 fun s => by simpa [Φ, Fintype.linearCombination_apply, -LinearMap.map_coe_ker] using congrFun (LinearMap.mem_ker.1 a.2) s
      simp [Algebra.smul_def, mul_right_comm _ (γ b), ← Finset.sum_mul, this]
  exact ne (by simpa [e, Pi.single_apply] using key x)

theorem height_of_minimal [IsNoetherianRing R] [IsNoetherianRing B] {𝔟 : Ideal B} (h : 𝔟 ∈ ((𝔟.under R).map (algebraMap R B)).minimalPrimes) :
    𝔟.height ≤ (𝔟.under R).height := by
  have := h.1.1
  refine (Ideal.height_le_height_add_of_liesOver (𝔟.under R) 𝔟).trans ?_
  generalize (𝔟.under R).map (algebraMap R B) = I at h ⊢
  rw [Ideal.minimalPrimes_eq_comap] at h
  obtain ⟨q, m, rfl⟩ := h
  have := m.1.1
  rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective, Ideal.height_eq_zero_iff.2 m, add_zero]

theorem exists_low [IsNoetherianRing R] [IsNoetherianRing B] {K : Type} [Field K] [Algebra R K] (Q : Ideal (B ⊗[R] K)) [Q.IsPrime] :
    ∃ Q' ≤ Q, Q'.IsPrime ∧ (Q'.under B).height ≤ (RingHom.ker (algebraMap R K)).height := by
  let 𝔭 := RingHom.ker (algebraMap R K)
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  have un (Q : Ideal (B ⊗[R] K)) [Q.IsPrime] : (Q.under B).under R = 𝔭 := by
    ext r
    have := SetLike.ext_iff.1 (Ideal.eq_bot_of_prime (Q.comap Algebra.TensorProduct.includeRight)) (algebraMap R K r)
    rwa [Ideal.mem_comap, AlgHom.commutes] at this
  obtain ⟨𝔟, m, le⟩ := Ideal.exists_minimalPrimes_le (Ideal.map_le_iff_le_comap.2 (un Q).ge)
  have := m.1.1
  let i : R ⧸ 𝔭 →ₐ[R] K := Ideal.kerLiftAlg (Algebra.ofId R K)
  have inj : Function.Injective i.toRingHom := Ideal.kerLiftAlg_injective (Algebra.ofId R K)
  have fl : i.toRingHom.Flat := by
    have := (RingHom.flat_algebraMap_iff.2 (inferInstance : Module.Flat (R ⧸ 𝔭) (FractionRing (R ⧸ 𝔭)))).comp
      (RingHom.Flat.of_isField (Field.toIsField _) (IsFractionRing.lift inj))
    rwa [show (IsFractionRing.lift inj).comp _ = i.toRingHom from RingHom.ext (IsFractionRing.lift_algebraMap inj)] at this
  let j := Algebra.TensorProduct.map (.id R B) i
  let := j.toRingHom.toAlgebra
  have : Module.Flat (B ⊗[R] (R ⧸ 𝔭)) (B ⊗[R] K) := RingHom.Flat.tensorProductMap (f := .id R B) (.id B) fl
  have hj (b : B) : algebraMap (B ⊗[R] (R ⧸ 𝔭)) (B ⊗[R] K) (b ⊗ₜ 1) = algebraMap B _ b := show j _ = _ by simp [j]
  let ψ := Algebra.TensorProduct.productMap (Ideal.Quotient.mkₐ R 𝔟) (Ideal.quotientMapₐ (I := 𝔭) 𝔟 (Algebra.ofId R B) (Ideal.map_le_iff_le_comap.1 m.1.2))
  have hψ (b : B) : b ⊗ₜ 1 ∈ RingHom.ker ψ ↔ b ∈ 𝔟 := by simp [ψ, Ideal.Quotient.eq_zero_iff_mem]
  have := RingHom.ker_isPrime ψ
  obtain ⟨Q', l, pr, ⟨e⟩⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := RingHom.ker ψ) (q := Q.under _) Q fun x h => by
    obtain ⟨b, rfl⟩ := Algebra.TensorProduct.includeLeft_surjective (R := R) R B (T := R ⧸ 𝔭) Ideal.Quotient.mk_surjective x
    rw [Ideal.mem_comap, Algebra.TensorProduct.includeLeft_apply, hj]; exact le ((hψ b).1 h)
  obtain rfl : 𝔟 = Q'.under B := by ext b; rw [← hψ, e, Ideal.mem_comap, hj]; rfl
  exact ⟨Q', l, pr, (height_of_minimal (R := R) (by rwa [un])).trans (by rw [un])⟩

theorem exists_branch [IsNoetherianRing R] [IsNoetherianRing B] [Module.Flat R B] [IsDomain H] [IsDomain k] (κ : B →+* k) (χ : H →+* k)
    (comm : ∀ r, κ (algebraMap R B r) = χ (algebraMap R H r)) {𝔠 : Ideal H} [𝔠.IsPrime] (le : 𝔠 ≤ RingHom.ker χ) :
    ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsDomain Λ) (_ : IsLocalRing Λ) (γ : B →+* Λ) (η : H →+* Λ), (∀ r, γ (algebraMap R B r) = η (algebraMap R H r)) ∧
      Function.Injective η ∧ (∀ h, IsUnit (η h) ↔ h ∉ 𝔠) ∧ (RingHom.ker γ).height ≤ (RingHom.ker (algebraMap R H)).height ∧
      ∀ (ι : Type) [Fintype ι] (b : ι → B) (h : ι → H), ∑ l, κ (b l) * χ (h l) ≠ 0 → IsUnit (∑ l, γ (b l) * η (h l)) := by
  let := (χ.comp (algebraMap R H)).toAlgebra
  let Φ : H ⊗[R] B →ₐ[R] k := Algebra.TensorProduct.productMap ⟨χ, fun _ => rfl⟩ ⟨κ, comm⟩
  have := RingHom.ker_isPrime Φ
  obtain ⟨P, lP, _, ⟨eP⟩⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := 𝔠) (q := (RingHom.ker Φ).under H) (RingHom.ker Φ) fun x h => by simpa [Φ] using le h
  obtain ⟨Q, lQ, _, z, ht⟩ : ∃ Q ≤ P, Q.IsPrime ∧ (∀ h : H, h ⊗ₜ 1 ∈ Q → h = 0) ∧
      (Q.comap Algebra.TensorProduct.includeRight).height ≤ (RingHom.ker (algebraMap R H)).height := by
    obtain ⟨Q, lQ, _, ⟨eQ⟩⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := ⊥) (q := P.under H) P bot_le
    obtain ⟨K, _, _, q, hq⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra R K) (q : H ⊗[R] B →ₐ[R] K), ∀ x, q x = 0 ↔ x ∈ Q :=
      ⟨Q.ResidueField, inferInstance, inferInstance, IsScalarTower.toAlgHom _ _ _, fun _ => Ideal.algebraMap_residueField_eq_zero⟩
    have inj : Function.Injective (q.comp Algebra.TensorProduct.includeLeft) := (injective_iff_map_eq_zero _).2 fun h z => eQ.ge ((hq _).1 z)
    let Ψ := Algebra.TensorProduct.productMap (q.comp Algebra.TensorProduct.includeRight) (IsFractionRing.liftAlgHom (K := FractionRing H) inj)
    have := RingHom.ker_isPrime Ψ
    obtain ⟨Q', l, _, ht⟩ := exists_low (RingHom.ker Ψ)
    let j : H ⊗[R] B →ₐ[R] B ⊗[R] FractionRing H :=
      Algebra.TensorProduct.productMap (Algebra.TensorProduct.includeRight.comp (IsScalarTower.toAlgHom R H _)) Algebra.TensorProduct.includeLeft
    have e : Ψ.comp j = q := by ext <;> simp [Ψ, j, ← Algebra.TensorProduct.one_def]
    have l' : Q'.comap j ≤ Q := fun x m => (hq x).1 ((AlgHom.congr_fun e x).symm.trans (l m))
    refine ⟨Q'.comap j, l'.trans lQ, inferInstance, fun h m => eQ.ge (l' m), ?_⟩
    convert ht using 2 <;> ext x
    · simp [j]
    · simp [IsScalarTower.algebraMap_apply R H (FractionRing H)]
  obtain ⟨Λ, _, _, _, φ, ker, un⟩ : ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsDomain Λ) (_ : IsLocalRing Λ) (φ : H ⊗[R] B →+* Λ), (∀ x, φ x = 0 ↔ x ∈ Q) ∧ ∀ x, IsUnit (φ x) ↔ x ∉ P := by
    have := Ideal.isPrime_map_quotientMk_of_isPrime lQ
    let P' := P.map (Ideal.Quotient.mk Q)
    exact ⟨Localization.AtPrime P', inferInstance, inferInstance, inferInstance, (algebraMap _ _).comp (Ideal.Quotient.mk Q),
      fun x => (IsLocalization.to_map_eq_zero_iff _ P'.primeCompl_le_nonZeroDivisors).trans Ideal.Quotient.eq_zero_iff_mem,
      fun x => (IsLocalization.AtPrime.isUnit_to_map_iff _ P' _).trans (Ideal.mem_quotient_iff_mem lQ).not⟩
  refine ⟨Λ, _, ‹_›, ‹_›, φ.comp Algebra.TensorProduct.includeRight.toRingHom, φ.comp (algebraMap _ _), fun r => congrArg φ (AlgHom.commutes _ r),
    (injective_iff_map_eq_zero _).2 fun h e => z h ((ker _).1 e), fun h => eP ▸ un _, ht.trans' (Ideal.height_mono fun b => (ker _).1), fun ι _ b h ne => ?_⟩
  simpa [← map_mul] using (un (∑ l, h l ⊗ₜ b l)).2 fun m => ne (by simpa [Φ, mul_comm] using lP m)

theorem length_le_height [IsNoetherianRing B] {l : List B} (h : RingTheory.Sequence.IsWeaklyRegular B l) {𝔭 : Ideal B} [𝔭.IsPrime] (m : ∀ r ∈ l, r ∈ 𝔭) :
    l.length ≤ 𝔭.height := by
  have r := h.isRegular_of_isLocalization_of_mem (Localization.AtPrime 𝔭) 𝔭 m
  have e := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular _ r
  have : Nontrivial (_ ⧸ Ideal.ofList (l.map (algebraMap B (Localization.AtPrime 𝔭)))) := Ideal.Quotient.nontrivial_iff.2 fun e => r.2 (by rw [e]; simp)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔭 (Localization.AtPrime 𝔭), List.length_map] at e
  exact WithBot.coe_le_coe.1 (e ▸ le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial)

theorem exists_rank_one {K V : Type} {𝔄 : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [Module.Finite K V] [Ring 𝔄] [Algebra K 𝔄]
    (ρ : 𝔄 →ₐ[K] Module.End K V) (θ : 𝔄 →ₐ[K] K) {E} (one : θ E = 1) (h : ∀ f, LinearMap.trace K V (ρ (E * f)) = θ f) :
    ∃ (u : 𝔄) (v : V) (ℓ : V →ₗ[K] K), ρ (E * u) = ℓ.smulRight v ∧ ∀ f, ℓ (ρ f v) = θ f := by
  obtain ⟨Q, e, nd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (ρ E).charpoly_monic.ne_zero 0
  generalize (ρ E).charpoly.rootMultiplicity 0 = m at e
  simp only [map_zero, sub_zero] at e nd
  obtain ⟨a, b, co⟩ := (Polynomial.irreducible_X.coprime_iff_not_dvd.2 nd).pow_left (m := m + 1)
  have key (P : Polynomial K) : ρ (E * (E ^ m * a.aeval E) * (E * (E ^ m * P.aeval E))) = ρ (E * (E ^ m * P.aeval E)) := by
    have : .X * (.X ^ m * a) * (.X * (.X ^ m * P)) = .X * (.X ^ m * P) - b * .X * P * (ρ E).charpoly := by rw [e]; linear_combination .X * (.X ^ m * P) * co
    simpa [LinearMap.aeval_self_charpoly, ← Polynomial.aeval_algHom_apply] using congrArg (Polynomial.aeval (ρ E)) this
  have idem : IsIdempotentElem (ρ (E * (E ^ m * a.aeval E))) := (map_mul ..).symm.trans (key a)
  generalize E ^ m * a.aeval E = u at key idem
  have hu : θ u = 1 := by
    have := congrArg (LinearMap.trace K V) (key 1)
    rw [mul_assoc, h, h] at this; simpa [one] using this
  have rk := (LinearMap.IsIdempotentElem.isProj_range _ idem).trace.symm.trans ((h u).trans hu)
  let i : (ρ (E * u)).range ≃ₗ[K] K := .ofFinrankEq _ _ ((Nat.cast_eq_one.1 rk).trans (Module.finrank_self K).symm)
  obtain ⟨v, ℓ, e⟩ : ∃ (v : V) (ℓ : V →ₗ[K] K), ρ (E * u) = ℓ.smulRight v := ⟨i.symm 1, i ∘ₗ LinearMap.rangeRestrict _, LinearMap.ext fun x => by
    rw [LinearMap.smulRight_apply, ← Submodule.coe_smul, ← map_smul, smul_eq_mul, mul_one]; exact congrArg Subtype.val (i.symm_apply_apply (LinearMap.rangeRestrict _ x)).symm⟩
  refine ⟨u, v, ℓ, e, fun f => ?_⟩
  have := h (u * f)
  rw [← mul_assoc, map_mul, e, map_mul θ, hu, one_mul] at this
  exact (LinearMap.trace_smulRight (ℓ ∘ₗ ρ f) v).symm.trans this

end ArtinAllFields.EF.Sh.AutomorphicLocus
