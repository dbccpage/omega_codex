import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate.EmbeddingsAndPrimes
set_option linter.all false

section
variable {F K L : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra F K] [Algebra F L]

theorem map_emb_smul (g : Gal(L/F)) (j : K →ₐ[F] L) (a : 𝓞 K) :
    RingOfIntegers.mapRingHom (g • j).toRingHom a = g • RingOfIntegers.mapRingHom j.toRingHom a :=
  RingOfIntegers.ext rfl

theorem pullbackIdeal_smul_embedding (g : Gal(L/F)) (j : K →ₐ[F] L) (P : Ideal (𝓞 L)) :
    pb (g • j) P = pb j (g⁻¹ • P) := by
  ext a
  change RingOfIntegers.mapRingHom (g • j).toRingHom a ∈ P ↔
    RingOfIntegers.mapRingHom j.toRingHom a ∈ g⁻¹ • P
  rw [Ideal.mem_inv_pointwise_smul_iff, map_emb_smul]

theorem under_pb_eq_under (j : K →ₐ[F] L) (P : Ideal (𝓞 L)) :
    (pb j P).under (𝓞 F) = P.under (𝓞 F) := by
  ext a
  change RingOfIntegers.mapRingHom j.toRingHom (algebraMap (𝓞 F) (𝓞 K) a) ∈ P ↔
    algebraMap (𝓞 F) (𝓞 L) a ∈ P
  have : RingOfIntegers.mapRingHom j.toRingHom (algebraMap (𝓞 F) (𝓞 K) a) =
      algebraMap (𝓞 F) (𝓞 L) a := RingOfIntegers.ext (j.commutes (a : F))
  rw [this]

theorem exists_smul_emb [IsGalois F L] (j j' : K →ₐ[F] L) : ∃ g : Gal(L/F), j' = g • j := by
  let e : K ≃ₐ[F] j.fieldRange := AlgEquiv.ofInjectiveField j
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits (L := j.fieldRange) (K := L)
    (fun s => ⟨Algebra.IsIntegral.isIntegral s, Normal.splits inferInstance s⟩)
    (j'.comp e.symm.toAlgHom)
  refine ⟨AlgEquiv.ofBijective φ (φ.normal_bijective F L L), AlgHom.ext fun a => ?_⟩
  have h2 : φ (j a) = j' a :=
    (DFunLike.congr_fun hφ (e a)).trans (congrArg j' (e.symm_apply_apply a))
  exact h2.symm

theorem exists_gal_fixing_embedding_inducing_residue_aut (h : ProfiniteHilbertTheory) [IsGalois F L] (j : K →ₐ[F] L) (P : Ideal (𝓞 L)) (hP : P.IsPrime) :
    (∀ Q : Ideal (𝓞 L), Q.IsPrime → pb j P = pb j Q → ∃ τ : Gal(L/F), τ • j = j ∧ Q = τ • P) ∧
    ∀ θ : (𝓞 L ⧸ P) ≃+* (𝓞 L ⧸ P),
      (∀ a : 𝓞 K, θ (Ideal.Quotient.mk P (RingOfIntegers.mapRingHom j.toRingHom a)) =
        Ideal.Quotient.mk P (RingOfIntegers.mapRingHom j.toRingHom a)) →
      ∃ τ : Gal(L/F), τ • j = j ∧ τ • P = P ∧
        ∀ x : 𝓞 L, Ideal.Quotient.mk P (τ • x) = θ (Ideal.Quotient.mk P x) := by
  letI : Algebra K L := j.toRingHom.toAlgebra
  haveI : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  haveI : IsGalois K L := IsGalois.tower_top_of_isGalois F K L
  obtain ⟨h1, h2⟩ := h K L P hP
  have key : ∀ τ : Gal(L/K), (τ.restrictScalars F) • j = j :=
    fun τ => AlgHom.ext fun a => τ.commutes a
  have idl : ∀ (τ : Gal(L/K)) (Q : Ideal (𝓞 L)), (τ.restrictScalars F) • Q = τ • Q := fun τ Q => rfl
  refine ⟨fun Q hQ e => ?_, fun θ hθ => ?_⟩
  · obtain ⟨τ, hτ⟩ := h1 Q hQ e
    exact ⟨τ.restrictScalars F, key τ, hτ.trans (idl τ P).symm⟩
  · obtain ⟨τ, h3, h4⟩ := h2 θ hθ
    exact ⟨τ.restrictScalars F, key τ, (idl τ P).trans h3, h4⟩
end
end ArtinSatoTate.EmbeddingsAndPrimes
end
end
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate.EmbeddingsAndPrimes
set_option linter.all false

theorem dvd_of_pow_dvd {q f m : ℕ} (hq : 2 ≤ q) (hd : q ^ f - 1 ∣ q ^ m - 1) : f ∣ m := by
  have h1 := Nat.pow_sub_one_gcd_pow_sub_one q f m
  rw [Nat.gcd_eq_left hd] at h1
  have h2 : q ^ f = q ^ Nat.gcd f m := by
    have a := Nat.one_le_pow f q (by omega)
    have b := Nat.one_le_pow (Nat.gcd f m) q (by omega)
    omega
  have h3 := Nat.pow_right_injective hq h2
  exact Nat.dvd_trans (dvd_of_eq h3) (Nat.gcd_dvd_right f m)

theorem two_le {F : Type} [Field F] [NumberField F] (v : Pl F) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := Ideal.absNorm_eq_one_iff.not.2 v.isPrime.ne_top
  omega

theorem pow_mem_iff {K : Type} [Field K] [NumberField K] (w : Ideal (𝓞 K)) [w.IsMaximal]
    (hw : w ≠ ⊥) {q f : ℕ} (hq : 2 ≤ q) (hN : Ideal.absNorm w = q ^ f) (m : ℕ) :
    (∀ a : 𝓞 K, a ^ (q ^ m) - a ∈ w) ↔ f ∣ m := by
  letI := Ideal.Quotient.field w
  haveI : Finite (𝓞 K ⧸ w) := Ideal.finiteQuotientOfFreeOfNeBot _ hw
  letI := Fintype.ofFinite (𝓞 K ⧸ w)
  have hc : Fintype.card (𝓞 K ⧸ w) = q ^ f := by
    rw [← hN, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  constructor
  · intro h
    apply dvd_of_pow_dvd hq
    rw [← hc]
    refine (FiniteField.forall_pow_eq_one_iff (𝓞 K ⧸ w) _).1 fun x => ?_
    have hx : (x : 𝓞 K ⧸ w) ^ (q ^ m) = x := by
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x : 𝓞 K ⧸ w)
      have := Ideal.Quotient.eq.2 (h a)
      rw [map_pow, ha] at this
      exact this
    have h1 : 1 ≤ q ^ m := Nat.one_le_pow _ _ (by omega)
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    apply mul_right_cancel₀ x.ne_zero
    rw [← pow_succ, one_mul, Nat.sub_add_cancel h1, hx]
  · rintro ⟨c, rfl⟩ a
    apply Ideal.Quotient.eq.1
    rw [map_pow, pow_mul, ← hc]
    exact FiniteField.pow_card_pow c _

section
variable {F K L : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra F K] [Algebra F L] {v : Pl F}

theorem under_pb_frobAt_eq_asIdeal (Φ : FrobAt L v) (j : K →ₐ[F] L) : (pb j Φ.P).under (𝓞 F) = v.asIdeal :=
  (under_pb_eq_under j _).trans Φ.lies.over.symm

theorem isPrime_pb_frobAt (Φ : FrobAt L v) (j : K →ₐ[F] L) : (pb j Φ.P).IsPrime :=
  haveI := Φ.prime
  Ideal.comap_isPrime _ _

theorem pb_frobAt_ne_bot (Φ : FrobAt L v) (j : K →ₐ[F] L) : pb j Φ.P ≠ ⊥ := by
  haveI : (pb j Φ.P).LiesOver v.asIdeal := ⟨(under_pb_frobAt_eq_asIdeal Φ j).symm⟩
  exact Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot _

theorem part3 [IsGalois F L] (h : ProfiniteHilbertTheory) (Φ : FrobAt L v) (j j' : K →ₐ[F] L) :
    pb j Φ.P = pb j' Φ.P ↔ ∃ (m : ℕ) (i : Gal(L/F)), i ∈ Φ.P.inertia Gal(L/F) ∧
      j' = ((Φ.σ : Gal(L/F)) ^ m * i) • j := by
  haveI := Φ.prime
  constructor
  · intro e
    obtain ⟨g, rfl⟩ := exists_smul_emb j j'
    rw [pullbackIdeal_smul_embedding] at e
    obtain ⟨τ, h1, h2⟩ := (exists_gal_fixing_embedding_inducing_residue_aut h j Φ.P Φ.prime).1 (g⁻¹ • Φ.P) inferInstance e
    have hd : g * τ ∈ MulAction.stabilizer Gal(L/F) Φ.P := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, ← h2, smul_inv_smul]
    obtain ⟨m, i, hi, hm⟩ := exists_pow Φ hd
    refine ⟨m, i, hi, ?_⟩
    rw [← hm, mul_smul, h1]
  · rintro ⟨m, i, hi, rfl⟩
    have hs : (Φ.σ : Gal(L/F)) ^ m * i ∈ MulAction.stabilizer Gal(L/F) Φ.P :=
      mul_mem (pow_mem_stab Φ m) (Ideal.inertia_le_stabilizer _ hi)
    rw [pullbackIdeal_smul_embedding, MulAction.mem_stabilizer_iff.1 (inv_mem hs)]

theorem part4 [IsGalois F L] (h : ProfiniteHilbertTheory) (Φ : FrobAt L v) (j : K →ₐ[F] L) (f : ℕ)
    (hN : Ideal.absNorm (pb j Φ.P) = Ideal.absNorm v.asIdeal ^ f) (m : ℕ) :
    (∃ i ∈ Φ.P.inertia Gal(L/F), ((Φ.σ : Gal(L/F)) ^ m * i) • j = j) ↔ f ∣ m := by
  haveI : (pb j Φ.P).IsMaximal := (isPrime_pb_frobAt Φ j).isMaximal (pb_frobAt_ne_bot Φ j)
  haveI := smulComm (F := F) (L := L)
  haveI := Φ.lies
  rw [← pow_mem_iff (pb j Φ.P) (pb_frobAt_ne_bot Φ j) (two_le v) hN m]
  have tr : ∀ a : 𝓞 K, a ^ (Ideal.absNorm v.asIdeal ^ m) - a ∈ pb j Φ.P ↔
      Ideal.Quotient.mk Φ.P (RingOfIntegers.mapRingHom j.toRingHom a) ^ (Ideal.absNorm v.asIdeal ^ m) =
        Ideal.Quotient.mk Φ.P (RingOfIntegers.mapRingHom j.toRingHom a) := by
    intro a
    change RingOfIntegers.mapRingHom j.toRingHom _ ∈ Φ.P ↔ _
    rw [map_sub, map_pow, ← Ideal.Quotient.eq, map_pow]
  constructor
  · rintro ⟨i, hi, e⟩ a
    rw [tr]
    have h1 : ((Φ.σ : Gal(L/F)) ^ m * i) • RingOfIntegers.mapRingHom j.toRingHom a =
        RingOfIntegers.mapRingHom j.toRingHom a := by rw [← map_emb_smul, e]
    have h2 : Ideal.Quotient.mk Φ.P (i • RingOfIntegers.mapRingHom j.toRingHom a) =
        Ideal.Quotient.mk Φ.P (RingOfIntegers.mapRingHom j.toRingHom a) := Ideal.Quotient.eq.2 (hi _)
    rw [← h2, ← frob_pow_mk, ← mul_smul, h1, h2]
  · intro hall
    let θ : (𝓞 L ⧸ Φ.P) ≃+* (𝓞 L ⧸ Φ.P) :=
      (Ideal.Quotient.stabilizerHom Φ.P v.asIdeal Gal(L/F) ⟨_, pow_mem_stab Φ m⟩).toRingEquiv
    have hθ : ∀ x : 𝓞 L, θ (Ideal.Quotient.mk Φ.P x) =
        Ideal.Quotient.mk Φ.P (((Φ.σ : Gal(L/F)) ^ m) • x) := fun x =>
      Ideal.Quotient.stabilizerHom_apply Φ.P v.asIdeal Gal(L/F) ⟨_, pow_mem_stab Φ m⟩ x
    obtain ⟨τ, h1, h2, h3⟩ := (exists_gal_fixing_embedding_inducing_residue_aut h j Φ.P Φ.prime).2 θ
      (fun a => by rw [hθ, frob_pow_mk]; exact (tr a).1 (hall a))
    refine ⟨_, inv_mul_mem_inertia (pow_mem_stab Φ m) (fun x => (h3 x).trans (hθ x)), ?_⟩
    rw [mul_inv_cancel_left]
    exact h1

theorem part1 [Algebra K L] [IsScalarTower F K L] [IsGalois F L] (h : ProfiniteHilbertTheory) (Φ : FrobAt L v)
    (w : Pl K) : w.asIdeal.under (𝓞 F) = v.asIdeal ↔ ∃ j : K →ₐ[F] L, pb j Φ.P = w.asIdeal := by
  constructor
  · intro hw
    haveI : w.asIdeal.IsMaximal := w.isMaximal
    have ker : RingHom.ker (algebraMap (𝓞 K) (𝓞 L)) ≤ w.asIdeal := by
      have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) :=
        FaithfulSMul.algebraMap_injective _ _
      rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 K) (𝓞 L))).1 hinj]
      exact bot_le
    obtain ⟨Q, hQm, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) w.asIdeal ker
    let j0 : K →ₐ[F] L := IsScalarTower.toAlgHom F K L
    have hQ0 : pb j0 Q = w.asIdeal := hQ
    have hu : Φ.P.under (𝓞 F) = Q.under (𝓞 F) := by
      rw [← under_pb_eq_under j0 Q, hQ0, hw]
      exact Φ.lies.over.symm
    obtain ⟨σ, hσ⟩ := (h F L Φ.P Φ.prime).1 Q hQm.isPrime hu
    refine ⟨σ⁻¹ • j0, ?_⟩
    rw [pullbackIdeal_smul_embedding, inv_inv, ← hσ, hQ0]
  · rintro ⟨j, hj⟩
    rw [← hj]
    exact under_pb_frobAt_eq_asIdeal Φ j
end
end ArtinSatoTate.EmbeddingsAndPrimes
end
end
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate

theorem permAr (h : ProfiniteHilbertTheory) : PermutationFrobeniusArithmetic := by
  intro F K L _ _ _ _ _ _ _ _ _ _ _ v Φ
  exact ⟨fun w => EmbeddingsAndPrimes.part1 h Φ w,
    fun j => ⟨⟨pb j Φ.P, EmbeddingsAndPrimes.isPrime_pb_frobAt Φ j, EmbeddingsAndPrimes.pb_frobAt_ne_bot Φ j⟩, rfl⟩,
    fun j j' => EmbeddingsAndPrimes.part3 h Φ j j',
    fun j f hN m => EmbeddingsAndPrimes.part4 h Φ j f hN m⟩

end ArtinSatoTate
end
end
