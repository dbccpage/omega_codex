import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.EulerProductFactorisation.FrobeniusOrderStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.RayClassCompactness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
namespace ArtinAllFieldsLemmas.FrobeniusOrderModNorms
open ArtinAllFieldsProofs.Z

variable {K K₁ : Type} [Field K] [NumberField K] [Field K₁] [NumberField K₁] [Algebra K K₁]

omit [NumberField K] [NumberField K₁] in
theorem card_over (w : FinitePlaceType K) :
    Nat.card {Q : FinitePlaceType K₁ // Over K K₁ Q w} = (w.asIdeal.primesOver (𝓞 K₁)).ncard := by
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_eq_of_bijective
    (fun Q => (⟨Q.1.asIdeal, Q.1.isPrime, ⟨Q.2.symm⟩⟩ : w.asIdeal.primesOver (𝓞 K₁))) ⟨?_, ?_⟩
  · intro a b h
    exact Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h))
  · rintro ⟨P, hP, hl⟩
    have := hl
    exact ⟨⟨⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot P⟩, hl.over.symm⟩, rfl⟩

omit [NumberField K] [NumberField K₁] in
theorem ram_one {S : Set (FinitePlaceType K)} (hu : Unram K K₁ S) {w : FinitePlaceType K} (hw : w ∉ S) {Q : FinitePlaceType K₁} (hQ : Over K K₁ Q w) :
    Q.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  refine hu Q ?_
  rintro ⟨v, hv, h⟩
  have : v = w := HeightOneSpectrum.ext (h.symm.trans hQ)
  exact hw (this ▸ hv)

theorem decomp [IsGalois K K₁] {w : FinitePlaceType K} {Q : FinitePlaceType K₁} (hQ : Over K K₁ Q w)
    (he : Q.asIdeal.ramificationIdx (𝓞 K) = 1) :
    (w.asIdeal.primesOver (𝓞 K₁)).ncard * Q.asIdeal.inertiaDeg (𝓞 K) = Module.finrank K K₁ ∧
      Nat.card (MulAction.stabilizer (K₁ ≃ₐ[K] K₁) Q.asIdeal) = Q.asIdeal.inertiaDeg (𝓞 K) := by
  have : Q.asIdeal.LiesOver w.asIdeal := ⟨hQ.symm⟩
  have H := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn w.asIdeal (𝓞 K₁) (K₁ ≃ₐ[K] K₁)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx w.asIdeal Q.asIdeal (K₁ ≃ₐ[K] K₁),
    Ideal.inertiaDegIn_eq_inertiaDeg w.asIdeal Q.asIdeal (K₁ ≃ₐ[K] K₁), he, one_mul] at H
  refine ⟨H.trans (IsGalois.card_aut_eq_finrank K K₁), ?_⟩
  have h2 := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (K₁ ≃ₐ[K] K₁) Q.asIdeal)
  rw [Nat.card_prod, Algebra.IsInvariant.orbit_eq_primesOver (𝓞 K) (𝓞 K₁) (K₁ ≃ₐ[K] K₁) w.asIdeal Q.asIdeal,
    Nat.card_coe_set_eq, ← H] at h2
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at H; exact Nat.card_pos.ne' H.symm) h2

theorem orderOf_frob [IsGalois K K₁] {w : FinitePlaceType K} {Q : FinitePlaceType K₁} (hQ : Over K K₁ Q w)
    (he : Q.asIdeal.ramificationIdx (𝓞 K) = 1) (φ : K₁ ≃ₐ[K] K₁)
    (hφ : ∀ x : 𝓞 K₁, φ • x - x ^ nrm K w ∈ Q.asIdeal) :
    orderOf φ = Q.asIdeal.inertiaDeg (𝓞 K) := by
  have : Q.asIdeal.LiesOver w.asIdeal := ⟨hQ.symm⟩
  have := w.isMaximal
  have := Q.isMaximal
  set n := nrm K w with hn
  have hncard : Nat.card (𝓞 K ⧸ w.asIdeal) = n := by
    simp [hn, nrm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 K ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  have : Finite (𝓞 K₁ ⧸ Q.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ Q.ne_bot
  have hn1 : 1 < n := hncard ▸ Finite.one_lt_card
  have hit : ∀ (m : ℕ) (x : 𝓞 K₁), Ideal.Quotient.mk Q.asIdeal ((φ ^ m) • x) =
        Ideal.Quotient.mk Q.asIdeal x ^ (n ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro x
        rw [pow_succ' φ, mul_smul, Ideal.Quotient.eq.2 (hφ ((φ ^ m) • x)), map_pow, ih, ← pow_mul, ← pow_succ]
  have hstab : φ ∈ MulAction.stabilizer (K₁ ≃ₐ[K] K₁) Q.asIdeal := by
    rw [MulAction.mem_stabilizer_iff]
    have hk : ∀ k, ∀ x ∈ Q.asIdeal, (φ ^ k) • x ∈ Q.asIdeal := fun k x hx => by
      rw [← Ideal.Quotient.eq_zero_iff_mem, hit, Ideal.Quotient.eq_zero_iff_mem.2 hx,
        zero_pow (pow_ne_zero _ (by omega))]
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    refine ⟨fun hx => by simpa using hk 1 _ hx, fun hx => ?_⟩
    rw [← (inv_eq_of_mul_eq_one_right (a := φ) (b := φ ^ (orderOf φ - 1))
      (by rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos φ), pow_orderOf_eq_one])).symm]
    exact hk _ _ hx
  apply le_antisymm
  · rw [← (decomp hQ he).2, ← Subgroup.orderOf_mk φ hstab]
    exact orderOf_le_card
  · set m := orderOf φ with hm
    have hroot : ∀ a : 𝓞 K₁ ⧸ Q.asIdeal, a ^ (n ^ m) = a := by
      intro a
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [← hit, hm, pow_orderOf_eq_one, one_smul]
    let _ := Ideal.Quotient.field w.asIdeal
    let _ := Ideal.Quotient.field Q.asIdeal
    let _ := Fintype.ofFinite (𝓞 K₁ ⧸ Q.asIdeal)
    have hm0 : m ≠ 0 := (orderOf_pos φ).ne'
    have hN : 1 < n ^ m := Nat.one_lt_pow hm0 hn1
    have hle : Nat.card (𝓞 K₁ ⧸ Q.asIdeal) ≤ n ^ m := by
      rw [Nat.card_eq_fintype_card, ← FiniteField.X_pow_card_sub_X_natDegree_eq (𝓞 K₁ ⧸ Q.asIdeal) hN]
      exact Polynomial.card_le_degree_of_subset_roots (Z := Finset.univ) fun a _ =>
        (Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ hN)).2 (by simp [hroot a])
    rw [Module.natCard_eq_pow_finrank (K := 𝓞 K ⧸ w.asIdeal), hncard,
      ← Ideal.inertiaDeg_eq_of_isMaximal w.asIdeal Q.asIdeal] at hle
    exact (Nat.pow_le_pow_iff_right hn1).1 hle

end ArtinAllFieldsLemmas.FrobeniusOrderModNorms

open ArtinAllFieldsProofs.Z in
theorem ArtinAllFieldsProofs.Z.B.headFrobOrder_holds : ArtinAllFieldsProofs.Z.B.HeadFrobOrder := by
  unfold ArtinAllFieldsProofs.Z.B.HeadFrobOrder
  intro hR K _ _ K₁ _ _ _ hab hK S hS hu N hN w hw y hy Q hQ
  have : IsGalois K K₁ := hab.1
  have he := ArtinAllFieldsLemmas.FrobeniusOrderModNorms.ram_one hu hw hQ
  refine ⟨?_, by rw [ArtinAllFieldsLemmas.FrobeniusOrderModNorms.card_over]; exact (ArtinAllFieldsLemmas.FrobeniusOrderModNorms.decomp hQ he).1⟩
  obtain ⟨rec, hsurj, hker, hfrob, -⟩ := hR K K₁ hab hK S hS hu N hN
  have := ArtinAllFieldsLemmas.RayClassCompactness.compactSpace_gal (above K K₁ S)
  have := ArtinAllFieldsLemmas.RayClassCompactness.t2Space_gal (K := K) S
  have hcl : IsClosed (N.toMonoidHom.range : Set (Gal K S)) := by
    rw [MonoidHom.coe_range]
    exact (isCompact_range N.continuous).isClosed
  have hk : ∀ g, rec g = 1 ↔ g ∈ N.toMonoidHom.range := fun g => by
    rw [hker g, ← SetLike.mem_coe, Subgroup.topologicalClosure_coe, hcl.closure_eq, SetLike.mem_coe]
  have e : orderOf (QuotientGroup.mk (s := N.toMonoidHom.range) (cls K S y)) = orderOf (rec (cls K S y)) := by
    rw [orderOf_eq_orderOf_iff]
    intro n
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, ← hk, map_pow]
  rw [e, ← orderOf_inv]
  refine ArtinAllFieldsLemmas.FrobeniusOrderModNorms.orderOf_frob hQ he _ fun x => ?_
  obtain ⟨z, hz, hz'⟩ := hfrob w hw y hy Q hQ x
  convert hz' using 2
  exact RingOfIntegers.ext hz.symm
