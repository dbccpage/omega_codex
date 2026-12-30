import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.SurfaceProPGroup.PencilConstantsStatement

open Matrix

namespace PadicSections
namespace B

private theorem quadratic_one_eq_zero_of_three_roots {R : Type*} [CommRing R] [IsDomain R]
    (a b c d a' b' c' d' t₁ t₂ t₃ : R) (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃)
    (q : R → R) (hq : ∀ t, q t = (a + t * b) * (c + t * d) - (a' + t * b') * (c' + t * d'))
    (h1 : q t₁ = 0) (h2 : q t₂ = 0) (h3 : q t₃ = 0) : q 1 = 0 := by
  rw [hq] at h1 h2 h3 ⊢
  have e12 : (t₁ - t₂) * ((a * d + b * c - a' * d' - b' * c') + (b * d - b' * d') * (t₁ + t₂))
      = 0 := by linear_combination h1 - h2
  have e13 : (t₁ - t₃) * ((a * d + b * c - a' * d' - b' * c') + (b * d - b' * d') * (t₁ + t₃))
      = 0 := by linear_combination h1 - h3
  have f12 := (mul_eq_zero.mp e12).resolve_left (sub_ne_zero.mpr h12)
  have f13 := (mul_eq_zero.mp e13).resolve_left (sub_ne_zero.mpr h13)
  have g : (t₂ - t₃) * (b * d - b' * d') = 0 := by linear_combination f12 - f13
  have hC := (mul_eq_zero.mp g).resolve_left (sub_ne_zero.mpr h23)
  have hB : a * d + b * c - a' * d' - b' * c' = 0 := by linear_combination f12 - (t₁ + t₂) * hC
  linear_combination h1 + (1 - t₁) * hB + (1 - t₁ ^ 2) * hC

private theorem exists_minor_ne_zero_of_linearIndependent₅ {ι R : Type*} [CommRing R] [IsDomain R] (x y : ι → R)
    (h : LinearIndependent R ![x, y]) : ∃ b b', x b * y b' - x b' * y b ≠ 0 := by
  by_contra hne
  push Not at hne
  rw [LinearIndependent.pair_iff] at h
  by_cases hx : x = 0
  · have := h 1 0 (by simp [hx])
    exact one_ne_zero this.1
  · obtain ⟨b, hb⟩ : ∃ b, x b ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hx (funext hc)
    have := h (y b) (- x b) (by
      funext b'
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination -(hne b b'))
    exact hb (neg_eq_zero.mp this.2)

private theorem padicInt_not_pow_dvd_of_lt_norm {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {n : ℕ}
    (h : (p : ℝ) ^ (-(n : ℤ)) < ‖x‖) {m : ℕ} (hm : n ≤ m) : ¬ (p : ℤ_[p]) ^ m ∣ x := by
  intro hd
  have := (PadicInt.norm_le_pow_iff_mem_span_pow x n).mpr
    (Ideal.mem_span_singleton.mpr ((pow_dvd_pow _ hm).trans hd))
  exact absurd this (not_le.mpr h)

theorem padicPencilConstants_holds : PadicPencilConstants := by
  intro p _ ι _ e A hind hinj ⟨u, hu, hlin⟩
  obtain ⟨b, b', hbb⟩ := exists_minor_ne_zero_of_linearIndependent₅ _ _ hlin
  have hp : p.Prime := Fact.out
  set V := Submodule.span ℤ_[p] (Set.range e) with hV
  have heV : ∀ k, e k ∈ V := fun k => Submodule.subset_span ⟨k, rfl⟩
  let W : (ι → ℤ_[p]) → ℤ_[p] := fun v =>
    (A 0 *ᵥ v) b * (A 1 *ᵥ v) b' - (A 0 *ᵥ v) b' * (A 1 *ᵥ v) b
  let t : ℕ → ℤ_[p] := fun j => ((p ^ j : ℕ) : ℤ_[p])
  have htne : ∀ i j : ℕ, i ≠ j → t i ≠ t j := fun i j hij =>
    (Nat.cast_injective (R := ℤ_[p])).ne ((Nat.pow_right_injective hp.two_le).ne hij)
  have key : ∀ k, ∃ j ∈ ({1, 2, 3} : Finset ℕ), W (e k + t j • (u - e k)) ≠ 0 := by
    intro k
    by_contra hc
    push Not at hc
    apply hbb
    have hq : ∀ s : ℤ_[p], W (e k + s • (u - e k)) =
        ((A 0 *ᵥ e k) b + s * (A 0 *ᵥ (u - e k)) b) *
          ((A 1 *ᵥ e k) b' + s * (A 1 *ᵥ (u - e k)) b') -
        ((A 0 *ᵥ e k) b' + s * (A 0 *ᵥ (u - e k)) b') *
          ((A 1 *ᵥ e k) b + s * (A 1 *ᵥ (u - e k)) b) := by
      intro s
      simp only [W, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
    have h1 := quadratic_one_eq_zero_of_three_roots _ _ _ _ _ _ _ _ (t 1) (t 2) (t 3) (htne 1 2 (by decide))
      (htne 1 3 (by decide)) (htne 2 3 (by decide)) (fun s => W (e k + s • (u - e k))) hq
      (hc 1 (by simp)) (hc 2 (by simp)) (hc 3 (by simp))
    have hu1 : e k + (1 : ℤ_[p]) • (u - e k) = u := by rw [one_smul]; abel
    simp only [hu1] at h1
    exact h1
  choose j hj hW using key
  have ht0 : ∀ k, PadicInt.toZMod (t (j k)) = 0 := by
    intro k
    have hjk := hj k
    simp only [Finset.mem_insert, Finset.mem_singleton] at hjk
    simp only [t, Nat.cast_pow, map_pow, map_natCast, ZMod.natCast_self]
    exact zero_pow (by omega)
  let e' : Fin 3 → (ι → ℤ_[p]) := fun k => e k + t (j k) • (u - e k)
  have he'mod : ∀ k i, PadicInt.toZMod (e' k i) = PadicInt.toZMod (e k i) := by
    intro k i
    simp only [e', Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, ht0, zero_mul,
      add_zero]
  have he'V : ∀ k, e' k ∈ V := fun k =>
    V.add_mem (heV k) (V.smul_mem _ (V.sub_mem hu (heV k)))
  have hprim : ∀ c : Fin 3 → ℤ_[p], (∃ k, IsUnit (c k)) → A 0 *ᵥ ∑ k, c k • e' k ≠ 0 := by
    rintro c ⟨k0, hk0⟩ h0
    have hmem : ∑ k, c k • e' k ∈ V := Submodule.sum_mem _ (fun k _ => V.smul_mem _ (he'V k))
    have hz := hinj _ hmem h0
    have hz' : ∑ k, PadicInt.toZMod (c k) • (fun i => PadicInt.toZMod (e k i)) = 0 := by
      funext i
      have hi := congrArg PadicInt.toZMod (congrFun hz i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Pi.zero_apply,
        map_zero, he'mod] at hi ⊢
      exact hi
    have := Fintype.linearIndependent_iff.mp hind _ hz' k0
    exact (hk0.map PadicInt.toZMod).ne_zero this
  refine ⟨e', fun k i => he'mod k i, he'V, ?_, ?_⟩
  · let F : (Fin 3 → ℤ_[p]) → (ι → ℤ_[p]) := fun c => A 0 *ᵥ ∑ k, c k • e' k
    have hF : Continuous F :=
      Continuous.matrix_mulVec continuous_const
        (continuous_finsetSum _ (fun k _ => (continuous_apply k).smul continuous_const))
    let S : Set (Fin 3 → ℤ_[p]) := ⋃ k, {c | ‖c k‖ = 1}
    have hSc : IsClosed S :=
      isClosed_iUnion_of_finite (fun k => isClosed_eq (continuous_apply k).norm continuous_const)
    have hne : S.Nonempty := ⟨fun _ => 1, Set.mem_iUnion.mpr ⟨0, by simp⟩⟩
    obtain ⟨c0, hc0, hmin⟩ :=
      hSc.isCompact.exists_isMinOn hne (continuous_norm.comp hF).continuousOn
    obtain ⟨k0, hk0⟩ := Set.mem_iUnion.mp hc0
    have hpos : 0 < ‖F c0‖ := norm_pos_iff.mpr (hprim c0 ⟨k0, PadicInt.isUnit_iff.mpr hk0⟩)
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hpos
    refine ⟨n, fun c hc => ?_⟩
    by_contra hall
    push Not at hall
    obtain ⟨k1, hk1⟩ := hc
    have hcS : c ∈ S := Set.mem_iUnion.mpr ⟨k1, PadicInt.isUnit_iff.mp hk1⟩
    have hle : ‖F c‖ ≤ (p : ℝ) ^ (-(n : ℤ)) :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun b =>
        (PadicInt.norm_le_pow_iff_mem_span_pow _ n).mpr
          (Ideal.mem_span_singleton.mpr ((pow_dvd_pow _ (Nat.le_succ n)).trans (hall b))))
    have := isMinOn_iff.mp hmin c hcS
    simp only [Function.comp] at this
    linarith
  · have hex : ∀ k, ∃ n : ℕ, (p : ℝ) ^ (-(n : ℤ)) < ‖W (e' k)‖ := fun k =>
      PadicInt.exists_pow_neg_lt p (norm_pos_iff.mpr (hW k))
    choose n hn using hex
    refine ⟨Finset.univ.sup n, fun k => ⟨b, b', ?_⟩⟩
    exact padicInt_not_pow_dvd_of_lt_norm (hn k) ((Finset.le_sup (Finset.mem_univ k)).trans (Nat.le_succ _))

end B
end PadicSections
