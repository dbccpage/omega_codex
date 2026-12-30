import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.LinearIndependence

noncomputable section

open Classical

namespace PadicSections.G.IntegralSpanOfMatrices

open Matrix PadicSections.G.HomRankSetup PadicSections.G.PadicNormPowBound PadicSections.G.HomMatrixIndependence

variable {l : ℕ} [Fact l.Prime] {A : Type} [AddCommGroup A] {n n' : Type} [Fintype n] [Fintype n']

set_option linter.unusedSectionVars false

theorem smul_q (c : ℤ_[l]) (a : Matrix n' n ℚ_[l]) : c • a = (c : ℚ_[l]) • a := by
  rw [← PadicInt.algebraMap_apply, algebraMap_smul]

theorem cl3 {p : ℕ} (hp : p.Prime) (hlp : l ≠ p) {Hm H : Set A}
    (hH : 0 ∈ H ∧ ∀ u ∈ H, ∀ w ∈ H, u + w ∈ H ∧ -u ∈ H) (hHHm : H ⊆ Hm)
    (hpe : ∀ u ∈ Hm, ∃ e : ℕ, p ^ e • u ∈ H)
    (mat : A → Matrix n' n ℚ_[l]) (hmadd : ∀ u w, mat (u + w) = mat u + mat w)
    (hmint : ∀ u i j, ‖mat u i j‖ ≤ 1)
    {N : ℕ} (e : Fin N ≃ n' × n) (rr : sub0 H hH →+ (Fin N → ℤ_[l]))
    (hrr : ∀ v k, (rr v k : ℚ_[l]) = mat v (e k).1 (e k).2)
    (hspan : ∀ v : Fin N → ℤ_[l], (l : ℤ_[l]) • v ∈ Submodule.span ℤ_[l] (Set.range rr) →
      v ∈ Submodule.span ℤ_[l] (Set.range rr)) :
    (Submodule.span ℤ_[l] (mat '' H) : Set (Matrix n' n ℚ_[l])) =
      {a | a ∈ Submodule.span ℚ_[l] (mat '' Hm) ∧ ∀ i j, ‖a i j‖ ≤ 1} := by
  set M := Submodule.span ℤ_[l] (mat '' H)
  ext a
  constructor
  · intro ha
    refine Submodule.span_induction
      (p := fun x _ => x ∈ Submodule.span ℚ_[l] (mat '' Hm) ∧ ∀ i j, ‖x i j‖ ≤ 1) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨Submodule.subset_span ⟨u, hHHm hu, rfl⟩, hmint u⟩
    · exact ⟨zero_mem _, fun i j => by simp⟩
    · intro x y _ _ hx hy
      exact ⟨add_mem hx.1 hy.1, fun i j => (Padic.nonarchimedean _ _).trans (max_le (hx.2 i j) (hy.2 i j))⟩
    · intro c x _ hx
      rw [smul_q]
      refine ⟨Submodule.smul_mem _ _ hx.1, fun i j => ?_⟩
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_one₀ (PadicInt.norm_le_one c) (norm_nonneg _) (hx.2 i j)
  · rintro ⟨ha, hint⟩
    have hpow : ∀ x ∈ Submodule.span ℚ_[l] (mat '' Hm), ∃ K : ℕ, ((l : ℤ_[l]) ^ K) • x ∈ M := by
      intro x hx
      refine Submodule.span_induction (p := fun x _ => ∃ K : ℕ, ((l : ℤ_[l]) ^ K) • x ∈ M) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨u, hu, rfl⟩
        obtain ⟨e0, he0⟩ := hpe u hu
        refine ⟨0, ?_⟩
        rw [pow_zero, one_smul]
        have hP : ‖((p ^ e0 : ℕ) : ℚ_[l])‖ = 1 := by
          rw [Padic.norm_natCast_eq_one_iff]
          exact Nat.Coprime.pow_right _ ((Nat.coprime_primes (Fact.out : l.Prime) hp).2 hlp)
        have hP0 : ((p ^ e0 : ℕ) : ℚ_[l]) ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hP; exact zero_ne_one hP
        let c : ℤ_[l] := ⟨((p ^ e0 : ℕ) : ℚ_[l])⁻¹, by rw [norm_inv, hP, inv_one]⟩
        have hm : mat u = c • mat (p ^ e0 • u) := by
          rw [mat_nsmul mat hmadd, smul_q, smul_smul]
          show mat u = (((p ^ e0 : ℕ) : ℚ_[l])⁻¹ * ((p ^ e0 : ℕ) : ℚ_[l])) • mat u
          rw [inv_mul_cancel₀ hP0, one_smul]
        rw [hm]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, he0, rfl⟩)
      · exact ⟨0, by rw [smul_zero]; exact zero_mem _⟩
      · rintro x y _ _ ⟨K1, h1⟩ ⟨K2, h2⟩
        refine ⟨K1 + K2, ?_⟩
        rw [smul_add, pow_add]
        refine add_mem ?_ ?_
        · rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ _ h1
        · rw [mul_smul]; exact Submodule.smul_mem _ _ h2
      · rintro c x _ ⟨K, hK⟩
        obtain ⟨K', hK'⟩ := exists_pow_mul (l := l) c
        let c' : ℤ_[l] := ⟨(l : ℚ_[l]) ^ K' * c, hK'⟩
        refine ⟨K + K', ?_⟩
        have : ((l : ℤ_[l]) ^ (K + K')) • (c • x) = c' • (((l : ℤ_[l]) ^ K) • x) := by
          rw [smul_q, smul_q, smul_q, smul_smul, smul_smul]
          congr 1
          simp only [c', pow_add, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast]
          ring
        rw [this]
        exact Submodule.smul_mem _ _ hK
    obtain ⟨K, hK⟩ := hpow a ha
    let ℰ : (Fin N → ℤ_[l]) →ₗ[ℤ_[l]] Matrix n' n ℚ_[l] :=
      { toFun := fun w i j => (w (e.symm (i, j)) : ℚ_[l])
        map_add' := fun w w' => by ext i j; exact PadicInt.coe_add _ _
        map_smul' := fun c w => by
          ext i j
          show ((c * w (e.symm (i, j)) : ℤ_[l]) : ℚ_[l]) = c • ((w (e.symm (i, j)) : ℚ_[l]))
          rw [PadicInt.coe_mul, Algebra.smul_def, PadicInt.algebraMap_apply] }
    have hℰinj : Function.Injective ℰ := by
      intro w w' h
      funext k
      have := congrFun (congrFun h (e k).1) (e k).2
      change ((w (e.symm ((e k).1, (e k).2)) : ℚ_[l])) = (w' (e.symm ((e k).1, (e k).2)) : ℚ_[l]) at this
      rw [Prod.mk.eta, Equiv.symm_apply_apply] at this
      exact Subtype.ext this
    have hℰrr : ∀ v, ℰ (rr v) = mat v := by
      intro v; ext i j
      change ((rr v (e.symm (i, j)) : ℚ_[l])) = _
      rw [hrr, Equiv.apply_symm_apply]
    have hMmap : M = (Submodule.span ℤ_[l] (Set.range rr)).map ℰ := by
      have hset : ℰ '' Set.range rr = mat '' H := by
        ext x
        constructor
        · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
          exact ⟨v, v.2, (hℰrr v).symm⟩
        · rintro ⟨u, hu, rfl⟩
          exact ⟨rr ⟨u, hu⟩, ⟨⟨u, hu⟩, rfl⟩, hℰrr _⟩
      rw [Submodule.map_span, hset]
    let w : Fin N → ℤ_[l] := fun k => ⟨a (e k).1 (e k).2, hint _ _⟩
    have hw : ℰ w = a := by
      ext i j
      change (a (e (e.symm (i, j))).1 (e (e.symm (i, j))).2) = a i j
      rw [Equiv.apply_symm_apply]
    have hKw : ((l : ℤ_[l]) ^ K) • w ∈ Submodule.span ℤ_[l] (Set.range rr) := by
      rw [← hw, ← map_smul, hMmap] at hK
      obtain ⟨w', hw', he⟩ := hK
      rwa [hℰinj he] at hw'
    have hsat : ∀ K : ℕ, ((l : ℤ_[l]) ^ K) • w ∈ Submodule.span ℤ_[l] (Set.range rr) →
        w ∈ Submodule.span ℤ_[l] (Set.range rr) := by
      intro K
      induction K with
      | zero => intro h; rwa [pow_zero, one_smul] at h
      | succ K ih =>
        intro h
        apply ih
        apply hspan
        rwa [smul_smul, ← pow_succ']
    have := hsat K hKw
    show a ∈ M
    rw [hMmap, ← hw]
    exact Submodule.mem_map_of_mem this

end PadicSections.G.IntegralSpanOfMatrices
