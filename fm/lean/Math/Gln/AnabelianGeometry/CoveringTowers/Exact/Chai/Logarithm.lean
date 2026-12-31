import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.FreeModule

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.ChaiPart1

open Filter Function IsLocalRing

variable {A : Type*} [CommRing A]

theorem isPrecomplete_of_finite (I : Ideal A) [IsPrecomplete I A] (M : Type*) [AddCommGroup M] [Module A M]
    [Module.Finite A M] : IsPrecomplete I M := by
  refine AdicCompletion.of_surjective_iff.1 fun x => LinearMap.mem_range.1 ?_
  obtain ⟨x, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I M x
  induction x with
  | tmul r m =>
    obtain ⟨r, rfl⟩ := AdicCompletion.of_surjective I A r
    exact ⟨r • m, rfl⟩
  | add x y hx hy => simpa only [map_add] using add_mem hx hy

theorem exists_logarithm_one_add (p : ℕ) [IsAdicComplete (Ideal.span {(p : A)}) A] (Y : A) :
    ∃ X, X ∣ Y ∧ ∀ k, ∃ W, (1 + p ^ 2 * Y) ^ p ^ k = 1 + p ^ (k + 2) * (X + p ^ k * W) := by
  have step (k : ℕ) (U : A) :
      ∃ W, (1 + p ^ (k + 2) * (Y * U)) ^ p = 1 + p ^ (k + 1 + 2) * (Y * (U + p ^ k * (p * W))) := by
    obtain ⟨w, hw⟩ := sq_dvd_add_pow_sub_sub (p ^ (k + 2) * (Y * U)) 1 p
    exact ⟨Y * U ^ 2 * w, by linear_combination hw⟩
  choose W hW using step
  obtain ⟨U, h₀, hU⟩ : ∃ U : ℕ → A, U 0 = 1 ∧ ∀ k, U (k + 1) = U k + p ^ k * (p * W k (U k)) :=
    ⟨Nat.rec 1 fun k U => U + p ^ k * (p * W k U), rfl, fun _ => rfl⟩
  have hpow (k : ℕ) : (1 + p ^ 2 * Y) ^ p ^ k = 1 + p ^ (k + 2) * (Y * U k) := by
    induction k with
    | zero => simp [h₀]
    | succ k ih => rw [pow_succ p, pow_mul, ih, hW, hU]
  have hmod (k : ℕ) (x y : A) :
      x ≡ y [SMOD Ideal.span {(p : A)} ^ k • (⊤ : Submodule A A)] ↔ (p : A) ^ k ∣ x - y := by
    simp [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {(p : A)}) U
    ((AdicCompletion.isAdicCauchy_iff _ _ U).2 fun k => (hmod ..).2 (by simp [hU]))
  choose w hw using fun k => (hmod ..).1 (hL k)
  have hu : IsUnit L := Ideal.isUnit_of_sub_one_mem_jacobson_bot _ <|
    IsAdicComplete.le_jacobson_bot (Ideal.span {(p : A)}) <|
      Ideal.mem_span_singleton.2 ⟨W 0 (U 0) - w 1, by linear_combination hU 0 + h₀ - hw 1⟩
  exact ⟨Y * L, hu.mul_right_dvd.2 dvd_rfl, fun k =>
    ⟨Y * w k, by linear_combination hpow k + p ^ (k + 2) * Y * hw k⟩⟩

variable (p : ℕ) [Fact p.Prime]

theorem exists_logarithm_of_isUnit [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A] {E : A} (hE : IsUnit E) :
    ∃ X, (∃ m > 0, X ∣ E ^ m - 1) ∧
      ∀ l : ℕ, ∀ᶠ k : ℕ in atTop, ∃ (j : ℕ) (W : A), E ^ j = 1 + p ^ k • (X + p ^ l • W) := by
  have hm : (maximalIdeal ℤ_[p]).map (algebraMap _ A) = .span {(p : A)} := by
    simp [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span]
  have := isPrecomplete_of_finite (maximalIdeal ℤ_[p]) A
  have : IsAdicComplete (Ideal.span {(p : A)}) A := hm ▸ (IsAdicComplete.map_algebraMap_iff ..).2 ⟨⟩
  have : Finite (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) := .of_equiv _ PadicInt.residueField.symm.toEquiv
  have : Finite (A ⧸ Ideal.span {(p : A)}) := by
    rw [← hm]
    have := Module.Finite.of_restrictScalars_finite ℤ_[p] (ℤ_[p] ⧸ maximalIdeal ℤ_[p])
      (A ⧸ (maximalIdeal ℤ_[p]).map (algebraMap _ A))
    exact Module.finite_of_finite (ℤ_[p] ⧸ maximalIdeal ℤ_[p])
  have := Ideal.finite_quotient_pow (I := Ideal.span {(p : A)}) (Submodule.fg_span_singleton _) 2
  obtain ⟨m, hm, h⟩ := (hE.map (Ideal.Quotient.mk (.span {(p : A)} ^ 2))).isOfFinOrder.exists_pow_eq_one
  rw [← map_pow, Ideal.Quotient.mk_eq_one_iff_sub_mem, Ideal.span_singleton_pow] at h
  obtain ⟨Y, hY⟩ := Ideal.mem_span_singleton.1 h
  obtain ⟨X, hX, h⟩ := exists_logarithm_one_add p Y
  refine ⟨X, ⟨m, hm, hY ▸ hX.mul_left _⟩, fun l => eventually_atTop.2 ⟨l + 2, fun k hk => ?_⟩⟩
  obtain ⟨d, rfl⟩ := exists_add_of_le hk
  obtain ⟨W, hW⟩ := h (l + d)
  refine ⟨m * p ^ (l + d), p ^ d * W, ?_⟩
  rw [pow_mul, sub_eq_iff_eq_add'.1 hY, hW]
  simp only [nsmul_eq_mul, Nat.cast_pow]
  ring

variable {T : Type} [CommGroup T] [TopologicalSpace T] [IsFree p T]

open PadicModule in
theorem exists_logarithm {e : T →ₜ* T} (he : Surjective e) (hper : ∀ j > 0, ∀ x, e^[j] x = x → x = 1) :
    ∃ X : T →ₜ* T,
      (∀ l : ℕ, ∀ᶠ k : ℕ in atTop, ∃ j, ∀ t, ∃ u, e^[j] t = t * (X t * u ^ p ^ l) ^ p ^ k) ∧
      ∃ c : ℤ_[p], c ≠ 0 ∧ ∀ K : Subgroup T, IsClosed (K : Set T) → (∀ t ∈ K, e t ∈ K) →
        ∀ t, X t ∈ K → IsFree.powerMap c t ∈ K := by
  let A := Algebra.adjoin ℤ_[p] {PadicModule.map p e}
  let E : A := ⟨PadicModule.map p e, Algebra.self_mem_adjoin_singleton ℤ_[p] _⟩
  have hpow (j : ℕ) (t : T) : (E ^ j).1 (of p t) = of p (e^[j] t) := Module.End.pow_apply E.1 j _
  have : Module.Finite ℤ_[p] A := .of_injective A.val.toLinearMap Subtype.val_injective
  have hE : IsUnit E := by
    have := Module.Finite.of_restrictScalars_finite ℤ_[p] A (PadicModule p T)
    obtain ⟨r, hr, h⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (.span {E})
      (⊤ : Submodule A (PadicModule p T)) Module.Finite.fg_top fun v _ => by
        obtain ⟨w, rfl⟩ : ∃ w, E • w = v := he v
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self E) trivial
    obtain rfl : r = 0 := Subtype.ext (LinearMap.ext fun v => h v trivial)
    exact isUnit_of_dvd_one (by simpa using Ideal.mem_span_singleton.1 hr)
  obtain ⟨X, ⟨m, hm, hX⟩, h⟩ := exists_logarithm_of_isUnit p hE
  obtain ⟨c, hc, hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ_[p]) (E ^ m - 1)).exists_nonzero_dvd <|
    mem_nonZeroDivisors_iff_left.2 fun a ha => Subtype.ext <| LinearMap.ext fun v =>
      hper m hm ((of p).symm (a.1 v)) <| (hpow m _).symm.trans <|
        sub_eq_zero.1 (congrArg (fun a : A => a.1 v) ha)
  refine ⟨⟨.mk' (fun t => (of p).symm (X.1 (of p t))) X.1.map_add,
    IsModuleTopology.continuous_of_linearMap X.1⟩, fun l => (h l).mono ?_, c, hc, fun K hK heK t ht => ?_⟩
  · rintro k ⟨j, W, hW⟩
    exact ⟨j, fun t => ⟨(of p).symm (W.1 (of p t)), (hpow j t).symm.trans (congrArg (·.1 (of p t)) hW)⟩⟩
  have key (a) (ha : a ∈ A) : ∀ v, (of p).symm v ∈ K → (of p).symm (a v) ∈ K := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact ha ▸ heK
    | algebraMap r => exact fun v => IsFree.powerMap_mem hK r
    | add a b _ _ ha hb => exact fun v hv => K.mul_mem (ha v hv) (hb v hv)
    | mul a b _ _ ha hb => exact fun v hv => ha _ (hb v hv)
  obtain ⟨a, ha⟩ := exists_eq_mul_left_of_dvd (hX.trans hd)
  change (of p).symm ((algebraMap _ A c).1 (of p t)) ∈ K
  rw [ha]
  exact key a a.2 _ ht

end MainClauses.AnabelianReciprocity.Tower.Exact.ChaiPart1
