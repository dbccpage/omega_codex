import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusPowersGenerate
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusPowers

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
section
variable {K N : Type} [Field K] [NumberField K] [Field N] [Algebra K N] [IsAlgClosure K N] (E : IntermediateField K N) [NumberField E]

theorem exists_mul_frobenius_pow_mem_fixingSubgroup {g δ : N ≃ₐ[K] N} {q : Ideal (𝓞 N)} (hq : q.IsMaximal) (hg : IsFrobeniusElementAt g q) (hi : q.inertia (N ≃ₐ[K] N) ≤ E.fixingSubgroup)
    (hδ : δ • q = q) : ∃ k : ℕ, δ * g ^ k ∈ E.fixingSubgroup := by
  have : IsAlgClosure E N := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
  have := gal_comm K N
  have := gal_comm E N
  have := gal_inv E N
  have := isProfiniteGroup_galoisGroup E N
  let _ : TopologicalSpace (𝓞 N) := ⊥
  have : DiscreteTopology (𝓞 N) := ⟨rfl⟩
  have := gal_cont E N
  have hp := frobenius_pow_smul_sub_pow_absNorm_pow_mem hg
  set v := q.comap (algebraMap (𝓞 K) (𝓞 N)) with hv
  set Q := q.comap (algebraMap (𝓞 E) (𝓞 N)) with hQ
  have : v.IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
  have : Q.IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
  have : q.LiesOver v := ⟨rfl⟩
  have : q.LiesOver Q := ⟨rfl⟩
  have : Q.LiesOver v := ⟨by ext a; exact Iff.rfl⟩
  let _ := Ideal.Quotient.field v
  let _ := Ideal.Quotient.field Q
  let _ := Ideal.Quotient.field q
  have : Finite (𝓞 K ⧸ v) := Ideal.finiteQuotientOfFreeOfNeBot v (ringOfIntegers_ne_bot_of_isMaximal ‹_›)
  have : Finite (𝓞 E ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q (ringOfIntegers_ne_bot_of_isMaximal ‹_›)
  let _ := Fintype.ofFinite (𝓞 K ⧸ v)
  have : IsScalarTower (𝓞 K ⧸ v) (𝓞 E ⧸ Q) (𝓞 N ⧸ q) := .of_algebraMap_eq fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rfl
  let σ := Ideal.Quotient.stabilizerHom q v (N ≃ₐ[K] N) (⟨δ, hδ⟩⁻¹)
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 K ⧸ v) (𝓞 N ⧸ q)
  obtain ⟨⟨k, _⟩, hk⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (𝓞 K ⧸ v) (𝓞 E ⧸ Q)).2 (σ.restrictNormal (𝓞 E ⧸ Q))
  have hF : ∀ y, (F ^ k) y = y ^ Fintype.card (𝓞 K ⧸ v) ^ k := fun y => by
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  let τ : (𝓞 N ⧸ q) ≃ₐ[𝓞 E ⧸ Q] (𝓞 N ⧸ q) := { ((F ^ k)⁻¹ * σ).toRingEquiv with
    commutes' := fun a => by
      change (F ^ k).symm (σ _) = _
      rw [AlgEquiv.symm_apply_eq, hF, ← σ.restrictNormal_commutes, ← hk, ← map_pow]
      congr 1
      simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] }
  obtain ⟨h, hh⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := N ≃ₐ[E] N) Q q τ
  refine ⟨k, (E.fixingSubgroup.mul_mem_cancel_right (range_galoisRestrictScalars E ▸ ⟨h.1, rfl⟩ : rs E h.1 ∈ E.fixingSubgroup)).1 (hi fun z => ?_)⟩
  have h1 : Ideal.Quotient.mk q (h.1 • z) = (F ^ k).symm (Ideal.Quotient.mk q (δ⁻¹ • z)) := DFunLike.congr_fun hh (Ideal.Quotient.mk q z)
  rw [AlgEquiv.eq_symm_apply, hF, ← map_pow, ← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
    ← Ideal.Quotient.eq.2 (hp k _), Ideal.Quotient.eq] at h1
  have h2 : δ • (g ^ k • h.1 • z - δ⁻¹ • z) ∈ δ • q := Ideal.smul_mem_pointwise_smul _ _ _ h1
  rw [hδ, smul_sub, smul_inv_smul] at h2
  exact h2

theorem least_frobenius_pow_is_frobenius {g : N ≃ₐ[K] N} {q : Ideal (𝓞 N)} (hq : q.IsMaximal) (hg : IsFrobeniusElementAt g q) (hi : q.inertia (N ≃ₐ[K] N) ≤ E.fixingSubgroup)
    {n : ℕ} (hn : ∀ k, g ^ k ∈ E.fixingSubgroup ↔ n ∣ k) :
    Ideal.absNorm (q.comap (algebraMap (𝓞 E) (𝓞 N))) = Ideal.absNorm (q.comap (algebraMap (𝓞 K) (𝓞 N))) ^ n ∧
      ∀ h : N ≃ₐ[E] N, rs E h = g ^ n → IsFrobeniusElementAt h q := by
  have : IsAlgClosure E N := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
  obtain ⟨f, h1, h2, h3⟩ := exists_residueDegree_actsAsFrobeniusPow E q hq
  obtain ⟨h, hh⟩ := exists_frobenius_of_isMaximal (K := E) q hq
  have a : g ^ f * (rs E h)⁻¹ ∈ q.inertia (N ≃ₐ[K] N) := fun z => by
    simpa using actsAsFrobeniusPow_mul_inv (frobenius_pow_smul_sub_pow_absNorm_pow_mem hg f) ((h2 h).1 hh) z
  have b := (E.fixingSubgroup.mul_mem_cancel_right (inv_mem (range_galoisRestrictScalars E ▸ ⟨h, rfl⟩ : rs E h ∈ E.fixingSubgroup))).1 (hi a)
  obtain rfl : n = f := Nat.dvd_antisymm ((hn f).1 b) (h3 _ ((hn n).2 dvd_rfl) n (frobenius_pow_smul_sub_pow_absNorm_pow_mem hg n))
  exact ⟨by rw [← Ideal.absNorm_relNorm (𝓞 K), h1, map_pow], fun h e => (h2 h).2 (e ▸ frobenius_pow_smul_sub_pow_absNorm_pow_mem hg n)⟩
end

theorem idealCharacter_prod_maximal {K A ι : Type} [Field K] [NumberField K] [CommGroup A] (d : Ideal (𝓞 K) → A) (P : ι → Ideal (𝓞 K)) (h : ∀ i, (P i).IsMaximal) (s : Finset ι) :
    om d (∏ i ∈ s, P i) = ∏ i ∈ s, d (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [idealExtension_top₂]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, idealExtension_mul₂ d (ringOfIntegers_ne_bot_of_isMaximal (h a)) (Finset.prod_ne_zero_iff.2 fun i _ => ringOfIntegers_ne_bot_of_isMaximal (h i)), ih, om_of_isMaximal d (h a)]

theorem transferIsIdealExtension_holds : TransferIsIdealExtension := by
  intro m K N A _ _ _ _ _ _ E _ _ ψ d hi hd g q hq hm hg
  have : IsAlgClosure E N := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
  let O := Quotient (orbitRel (Subgroup.zpowers g) ((N ≃ₐ[K] N) ⧸ E.fixingSubgroup))
  let _ : Fintype O := Fintype.ofFinite _
  let s : O → (N ≃ₐ[K] N) := fun o => o.out.out
  let n : O → ℕ := fun o => Function.minimalPeriod (g • ·) o.out
  let P : O → Ideal (𝓞 E) := fun o => ((s o)⁻¹ • q).comap (algebraMap (𝓞 E) (𝓞 N))
  have mx : ∀ t : N ≃ₐ[K] N, (t • q).IsMaximal := fun t => Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv _ _ t)
  have nm : ∀ t : N ≃ₐ[K] N, (m : 𝓞 N) ∉ t • q := fun t h => hm (by simpa using (place_smul₅ t⁻¹ ⟨mx t, h⟩).2)
  have fb : ∀ t : N ≃ₐ[K] N, IsFrobeniusElementAt (t⁻¹ * g * t) (t⁻¹ • q) := fun t => by simpa using frobenius_conj_smul hg t⁻¹
  have cp : ∀ (t : N ≃ₐ[K] N) (k : ℕ), (t⁻¹ * g * t) ^ k = t⁻¹ * g ^ k * t := fun t k => by simpa using (conj_pow (a := t⁻¹) (b := g) (i := k))
  have mv : ∀ (o o' : O) (k : ℕ), (s o)⁻¹ * g ^ k * s o' ∈ E.fixingSubgroup ↔ g ^ k • o'.out = o.out := fun o o' k => by
    rw [mul_assoc, ← QuotientGroup.eq, ← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq', QuotientGroup.out_eq', eq_comm]
  have pe := fun o => least_frobenius_pow_is_frobenius E (mx _) (fb (s o)) (hi _ (mx _) (nm _)) (n := n o) fun k => by
    rw [cp, mv, pow_smul_eq_iff_minimalPeriod_dvd]
  have Pm : ∀ o, (P o).IsMaximal := fun o => have := mx (s o)⁻¹; CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
  have inj : Function.Injective P := fun o o' e => by
    have := mx (s o)⁻¹
    have := mx (s o')⁻¹
    obtain ⟨h, hh⟩ := gal_trans E N _ _ e
    obtain ⟨k, hk⟩ := exists_mul_frobenius_pow_mem_fixingSubgroup E (δ := rs E h * (s o)⁻¹ * s o') (mx _) (fb (s o')) (hi _ (mx _) (nm _)) (by
      rw [mul_smul, smul_inv_smul, mul_smul, hh]; rfl)
    rw [cp, show rs E h * (s o)⁻¹ * s o' * ((s o')⁻¹ * g ^ k * s o') = rs E h * ((s o)⁻¹ * g ^ k * s o') by group,
      E.fixingSubgroup.mul_mem_cancel_left (range_galoisRestrictScalars E ▸ ⟨h, rfl⟩ : rs E h ∈ E.fixingSubgroup), mv] at hk
    rw [← o.out_eq, ← o'.out_eq]
    exact Quotient.sound ⟨⟨g ^ k, Subgroup.npow_mem_zpowers g k⟩, hk⟩
  set v := q.comap (algebraMap (𝓞 K) (𝓞 N)) with hv
  have vm : v.IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
  obtain ⟨J, hJ⟩ : ∏ o, P o ∣ v.map (algebraMap (𝓞 K) (𝓞 E)) := Finset.prod_dvd_of_coprime
    (fun o _ o' _ e => Ideal.isCoprime_iff_sup_eq.2 ((Pm o).coprime_of_ne (Pm o') (inj.ne e))) fun o _ => by
      rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, hv, ← comap_smul_ideal_ringOfIntegers (s o)⁻¹ q]
      exact fun a h => h
  have hN := congrArg Ideal.absNorm hJ
  have e1 : ∀ o, Ideal.absNorm (P o) = Ideal.absNorm v ^ n o := fun o => by rw [(pe o).1, comap_smul_ideal_ringOfIntegers]
  rw [Ideal.absNorm_algebraMap, map_mul, map_prod, Finset.prod_congr rfl fun o _ => e1 o, Finset.prod_pow_eq_pow_sum,
    ← Subgroup.index_eq_sum_minimalPeriod, ← IntermediateField.finrank_eq_fixingSubgroup_index, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E) E,
    left_eq_mul₀ (pow_ne_zero _ (Ideal.absNorm_eq_zero_iff.not.2 (ringOfIntegers_ne_bot_of_isMaximal vm))), Ideal.absNorm_eq_one_iff] at hN
  change om d (v.map _) = _
  rw [hJ, hN, Ideal.mul_top, idealCharacter_prod_maximal d P Pm, MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  refine Finset.prod_congr rfl fun o _ => hd _ _ (mx _) (nm _) ((pe o).2 _ ?_)
  rw [cp]; ext; rfl
end ProPGrothendieck.RestrictedRamification
