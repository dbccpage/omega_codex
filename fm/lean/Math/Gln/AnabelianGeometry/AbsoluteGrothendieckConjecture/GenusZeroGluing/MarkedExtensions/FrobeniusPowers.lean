import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.IntermediateStatements

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open NumberField IsDedekindDomain
open AbsoluteGrothendieck.DegreeOnePrimeRigidity (Thin)
open scoped Pointwise

theorem co_ord {F : Type} [Field F] [Finite F] {r f n : ℕ} (hr : 2 ≤ r) (hF : Nat.card F = r ^ f) (hn : 0 < n)
    (h : ∀ x : F, x ^ r ^ n = x) : f ≤ n := by
  cases nonempty_fintype F
  have h1 : 1 < r ^ n := Nat.one_lt_pow hn.ne' hr
  have h2 : Fintype.card F - 1 ∣ r ^ n - 1 := (FiniteField.forall_pow_eq_one_iff F _).1 fun x => by
    have h3 : x ^ r ^ n = x := Units.ext (by rw [Units.val_pow_eq_pow_val, h])
    have h4 : x ^ (r ^ n - 1) * x = 1 * x := by rw [← pow_succ, Nat.sub_add_cancel h1.le, h3, one_mul]
    exact mul_right_cancel h4
  rw [← Nat.card_eq_fintype_card, hF] at h2
  have h5 := Nat.le_of_dvd (by omega) h2
  have h6 : 0 < r ^ f := Nat.pow_pos (by omega)
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < r)).1 (by omega)

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L] [IsGalois k L]

omit [IsGalois k L] in
theorem co_bad : ∃ B : Set ℕ, B.Finite ∧ ∀ (Q : Ideal (𝓞 L)) (r : ℕ) (s : L ≃ₐ[k] L), r ∣ Ideal.absNorm Q → r ∉ B →
    (∀ a : 𝓞 L, s • a - a ∈ Q) → s = 1 := by
  have h : ∀ s : L ≃ₐ[k] L, ∃ n : ℕ, n ≠ 0 ∧ ∀ Q : Ideal (𝓞 L), (∀ a : 𝓞 L, s • a - a ∈ Q) →
      s = 1 ∨ Ideal.absNorm Q ∣ n := by
    intro s
    by_cases h : ∀ a : 𝓞 L, s • a = a
    · refine ⟨1, one_ne_zero, fun _ _ => Or.inl (AlgEquiv.ext fun z => ?_)⟩
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) z
      have e : ∀ c : 𝓞 L, s (algebraMap (𝓞 L) L c) = algebraMap (𝓞 L) L c :=
        fun c => congrArg (algebraMap (𝓞 L) L) (h c)
      rw [map_div₀, e, e]; rfl
    · obtain ⟨a, ha⟩ := not_forall.1 h
      refine ⟨Ideal.absNorm (Ideal.span {s • a - a}), ?_, fun Q hQ => Or.inr (Ideal.absNorm_dvd_absNorm_of_le ?_)⟩
      · rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot, sub_eq_zero]; exact ha
      · rw [Ideal.span_singleton_le_iff_mem]; exact hQ a
  choose n h1 h2 using h
  refine ⟨⋃ s : L ≃ₐ[k] L, {r | r ∣ n s}, Set.finite_iUnion fun s =>
    (Set.finite_Iic (n s)).subset fun r hr => Nat.le_of_dvd (Nat.pos_of_ne_zero (h1 s)) hr, fun Q r s hr hB h => ?_⟩
  exact (h2 s Q h).resolve_right fun h3 => hB (Set.mem_iUnion.2 ⟨s, hr.trans h3⟩)

theorem co_fin (h0 : AbsoluteGrothendieck.DegreeOnePrimeRigidity.ThinSetClosureProperties) (hF : AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusStatement) {S : Set ℕ} (hS : Thin S) (g : L ≃ₐ[k] L) :
    ∃ (r : ℕ) (v : HeightOneSpectrum (𝓞 k)), r.Prime ∧ r ∉ S ∧ Ideal.absNorm v.asIdeal = r ∧
      ∀ (Q' : Ideal (𝓞 L)) (φ : L ≃ₐ[k] L), Q'.IsPrime → Q'.under (𝓞 k) = v.asIdeal → IsArithFrobAt (𝓞 k) φ Q' →
        ∃ (τ : L ≃ₐ[k] L) (n : ℤ), g = τ * φ ^ n * τ⁻¹ := by
  obtain ⟨B, hB, hb⟩ := co_bad (k := k) (L := L)
  let H := Subgroup.zpowers g
  let M : IntermediateField k L := FixedPoints.intermediateField H
  have : NumberField M := NumberField.of_module_finite k M
  have hG : IsGaloisGroup H M L := inferInstance
  have : IsGalois M L := IsGaloisGroup.isGalois H M L
  have hcy : IsCyclic (L ≃ₐ[M] L) := isCyclic_of_surjective _ (IsGaloisGroup.mulEquivAlgEquiv H M L).surjective
  obtain ⟨r, Q, hr, hrS, hQ, n1, n2⟩ := hF M L hcy (S ∪ B) (h0.2.1 _ _ hS (h0.1 B hB))
  have hf : Module.finrank M L = orderOf g := by rw [← IsGaloisGroup.card_eq_finrank H M L, Nat.card_zpowers]
  have hf0 : 0 < orderOf g := orderOf_pos g
  rw [hf] at n2
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at n1
  have c2 : Nat.card (𝓞 L ⧸ Q) = r ^ orderOf g := by rw [← n2, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 L ⧸ Q) := Nat.finite_of_card_ne_zero (c2 ▸ pow_ne_zero _ hr.ne_zero)
  have e1 : (Q.under (𝓞 M)).under (𝓞 k) = Q.under (𝓞 k) := Ideal.under_under Q
  have c1 : Nat.card (𝓞 k ⧸ Q.under (𝓞 k)) = r := by
    have h1 : Nat.card (𝓞 k ⧸ (Q.under (𝓞 M)).under (𝓞 k)) ∣ Nat.card (𝓞 M ⧸ Q.under (𝓞 M)) :=
      AddSubgroup.card_dvd_of_injective (algebraMap (𝓞 k ⧸ (Q.under (𝓞 M)).under (𝓞 k))
        (𝓞 M ⧸ Q.under (𝓞 M))).toAddMonoidHom Ideal.algebraMap_quotient_injective
    rw [e1, n1] at h1
    refine ((Nat.dvd_prime hr).1 h1).resolve_left fun h4 => ?_
    exact (Ideal.IsPrime.under (𝓞 k) Q).ne_top
      (Ideal.Quotient.subsingleton_iff.1 (Nat.card_eq_one_iff_unique.1 h4).1)
  have c3 : Ideal.absNorm (Q.under (𝓞 k)) = r := by rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, c1]
  refine ⟨r, ⟨Q.under (𝓞 k), Ideal.IsPrime.under _ Q, fun h => hr.ne_zero (by rw [← c3, h, Ideal.absNorm_bot])⟩,
    hr, fun h => hrS (Or.inl h), c3, fun Q' φ q1 q2 hφ => ?_⟩
  obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 k) (𝓞 L) (L ≃ₐ[k] L) Q' Q q2
  have h1 : IsArithFrobAt (𝓞 k) (τ * φ * τ⁻¹) Q := hτ ▸ hφ.conj τ
  obtain ⟨ψ, hψ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 M) H Q
  have h2 : IsArithFrobAt (𝓞 k) (ψ : L ≃ₐ[k] L) Q := fun a => by
    have h3 := hψ a
    rw [n1] at h3
    rw [c1]; exact h3
  have h4 : τ * φ * τ⁻¹ * (ψ : L ≃ₐ[k] L)⁻¹ = 1 := hb Q r _ (n2 ▸ dvd_pow_self r hf0.ne')
    (fun h => hrS (Or.inr h)) (h1.mul_inv_mem_inertia h2)
  have h5 : ∀ (n : ℕ) (a : 𝓞 L), Ideal.Quotient.mk Q (((ψ : L ≃ₐ[k] L) ^ n) • a) = Ideal.Quotient.mk Q a ^ r ^ n := by
    intro n
    induction n with
    | zero => intro a; simp
    | succ n ih =>
      intro a
      have h6 : Ideal.Quotient.mk Q ((ψ : L ≃ₐ[k] L) • (((ψ : L ≃ₐ[k] L) ^ n) • a)) = _ := h2.mk_apply _
      rw [pow_succ', mul_smul, h6, c1, ih, ← pow_mul, ← pow_succ]
  have : Q.IsMaximal := Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (𝓞 L ⧸ Q))
  have h7 : orderOf g ≤ orderOf (ψ : L ≃ₐ[k] L) := by
    let _ := Ideal.Quotient.field Q
    refine co_ord (F := 𝓞 L ⧸ Q) hr.two_le c2 (orderOf_pos _) fun x => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← h5, pow_orderOf_eq_one, one_smul]
  have h8 : Subgroup.zpowers (ψ : L ≃ₐ[k] L) = H := Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 ψ.2)
    (by rw [Nat.card_zpowers, Nat.card_zpowers]; exact h7)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 
    (show g ∈ Subgroup.zpowers (ψ : L ≃ₐ[k] L) by rw [h8]; exact Subgroup.mem_zpowers g)
  exact ⟨τ, n, by rw [← hn, ← mul_inv_eq_one.1 h4, conj_zpow]⟩

end AbsoluteGrothendieck.GenusZeroProLGluing
