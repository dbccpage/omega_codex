import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Specialise.Lifts

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index
open Filter MvPolynomial

namespace Specialise
variable {m : ℕ} {t : Fin (m + 1) → ℂ}

theorem isAlgebraic_apply (σ : ℂ ≃+* ℂ) {c : ℂ} (h : IsAlgebraic ℚ c) : IsAlgebraic ℚ (σ c) :=
  h.algHom σ.toRingHom.toRatAlgHom

theorem exists_fixing_eqOn_algebraic (ht : AlgebraicIndependent ℚ t) (σ : ℂ ≃+* ℂ) :
    ∃ τ : ℂ ≃+* ℂ, (∀ a, τ (t a) = t a) ∧ ∀ c, IsAlgebraic ℚ c → τ c = σ c := by
  let K := algebraicClosure ℚ ℂ
  have : Countable K := Set.Countable.to_subtype (s := (K : Set ℂ)) <|
    (Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1
  have : Countable (MvPolynomial (Fin (m + 1)) K) := Cardinal.mk_le_aleph0_iff.1 <|
    cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)
  have ht' := ht.map' (f := σ.symm.toRingHom.toRatAlgHom) σ.symm.injective
  obtain ⟨τ, hτ⟩ := Forms.Prym.Embeddings.exists_conj (aeval (R := K) t).toRingHom
    (aeval (R := K) (σ.symm ∘ t)).toRingHom ht.algebraicClosure ht'.algebraicClosure
  exact ⟨σ * τ, fun a => σ.eq_symm_apply.1 (by simpa using hτ (X a)),
    fun c hc => congrArg σ (by simpa using hτ (C ⟨c, mem_algebraicClosure_iff.2 hc⟩))⟩

theorem exists_finset_conjugates (ht : AlgebraicIndependent ℚ t) {D : ℕ} {c : ℂ} (h : IsSmall t D c) :
    ∃ s : Finset ℂ, s.card ≤ D ∧ ∀ τ : ℂ ≃+* ℂ, (∀ a, τ (t a) = t a) → τ c ∈ s := by
  obtain ⟨P, h0, hD, e⟩ := h
  let Q := (optionEquivLeft ℤ _ P).map (aeval t).toRingHom
  have hQ : Q ≠ 0 := (Polynomial.map_ne_zero_iff (f := (aeval (R := ℤ) t).toRingHom)
    (ht.restrictScalars (algebraMap ℤ ℚ).injective_int)).2 (by simpa)
  refine ⟨Q.roots.toFinset, (Multiset.toFinset_card_le _).trans <| Q.card_roots'.trans <|
    Polynomial.natDegree_map_le.trans ?_, fun τ hτ => ?_⟩
  · exact (natDegree_optionEquivLeft ..).trans_le ((degreeOf_le_totalDegree ..).trans hD.1)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ, Polynomial.IsRoot, ← map_zero τ, ← e]
  simp only [Q]
  clear * - hτ
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P P' h h' => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, h, h']
  | mul_X P o h =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, h]
    cases o <;> simp [hτ]

theorem exists_pow_smul_eq {Γ Y : Type} [Group Γ] [MulAction Γ Y] (τ : Γ) (y : Y) (s : Finset Y)
    (h : ∀ k : ℕ, τ ^ k • y ∈ s) : ∃ k, 0 < k ∧ k ≤ s.card ∧ τ ^ k • y = y := by
  obtain ⟨a, ha, b, hb, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.Iic s.card) (t := s) (f := (τ ^ · • y)) (by simp) fun k _ => h k
  wlog le : a ≤ b generalizing a b
  · exact this b hb a ha ne.symm e.symm (by omega)
  obtain ⟨k, rfl⟩ := exists_add_of_le le
  exact ⟨k, by omega, by grind, by simpa [pow_add, mul_smul] using e.symm⟩

end Specialise

open Specialise in
theorem constantFieldIsSmall {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) : ConstantFieldIsSmall ι := by
  intro S Ψ G₀ h₀
  obtain ⟨G, le, hG, lift⟩ := liftsExist G₀
  replace hG := hG.trans (algebraicOver_subset h₀)
  filter_upwards [Ψ.isSpecialisation G hG, Ψ.tendsto_scale.eventually_ge_atTop 1,
    eventually_all.2 fun c : G => Ψ.isSmall c (hG c.2) G.card] with j hψ h₁ H σ
  choose D hD H using H
  choose s hs mem using fun c => exists_finset_conjugates Ψ.independent (H c)
  obtain ⟨τ, ht, hτ⟩ := exists_fixing_eqOn_algebraic Ψ.independent σ
  obtain ⟨k, pos, hk, e⟩ := exists_pow_smul_eq τ (fun c : G => Ψ.map j c) (Fintype.piFinset s) fun k =>
    Fintype.mem_piFinset.2 fun c => mem c (τ ^ k) fun a =>
      (MulAction.stabilizer (ℂ ≃+* ℂ) (Ψ.free a)).pow_mem (ht a) k
  obtain ⟨σ', fix, h⟩ := lift _ hψ (τ ^ k) fun c hc => congrFun e ⟨c, hc⟩
  refine ⟨k, pos, hk.trans ?_, σ', ⟨τ ^ k, fun c hc => fix c (le hc),
    fun c hc => h c (hull_mono (Finset.coe_subset.2 le) hc)⟩, fun c hc => ?_⟩
  · rw [Fintype.card_piFinset]
    obtain rfl | ne := G.eq_empty_or_nonempty
    · simpa
    rw [← Nat.pow_le_pow_iff_left ne.card_ne_zero, ← Finset.prod_pow]
    simpa using Finset.prod_le_pow_card .univ _ _ fun c _ => (Nat.pow_le_pow_left (hs c) _).trans (hD c)
  · rw [← hψ.1 _ (isAlgebraic_apply σ' hc), h c (mem_hull_of_isAlgebraic hc), hψ.1 c hc]
    clear * - hτ hc
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      exact (congrArg τ ih).trans (hτ _ (isAlgebraic_apply _ hc))

end MainClauses.AnabelianReciprocity.ProP.Index
