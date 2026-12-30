import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Local
import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Lattice

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Reduction
open Matrix

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
def fractionalParts : AddSubgroup (ℚ_[p] × ℚ) where
  carrier := {z | (∃ (k : ℕ) (m : ℤ), z.2 = m / p ^ k) ∧ ‖z.1 - z.2‖ ≤ 1}
  zero_mem' := ⟨⟨0, 0, by simp⟩, by simp⟩
  neg_mem' := fun ⟨⟨k, m, hm⟩, h⟩ =>
    ⟨⟨k, -m, by simp [hm, neg_div]⟩, by
      rwa [Prod.fst_neg, Prod.snd_neg, Rat.cast_neg, neg_sub_neg, norm_sub_rev]⟩
  add_mem' := by
    rintro z z' ⟨⟨k, m, hm⟩, h⟩ ⟨⟨k', m', hm'⟩, h'⟩
    have := hp.out.pos
    refine ⟨⟨k + k', m * p ^ k' + p ^ k * m', ?_⟩, ?_⟩
    · rw [Prod.snd_add, hm, hm', div_add_div _ _ (by positivity) (by positivity)]
      simp [pow_add]
    · rw [Prod.fst_add, Prod.snd_add, Rat.cast_add, add_sub_add_comm]
      exact (Padic.nonarchimedean _ _).trans (max_le h h')

theorem div_pow_mem_fractionalParts {k : ℕ} {z : ℤ_[p]} {m : ℤ}
    (h : (m : ZMod (p ^ k)) = z.toZModPow k) :
    ((z / p ^ k : ℚ_[p]), (m / p ^ k : ℚ)) ∈ fractionalParts p := by
  obtain ⟨t, ht⟩ : (p : ℤ_[p]) ^ k ∣ z - m := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff, map_intCast, h]
  refine ⟨⟨k, m, rfl⟩, ?_⟩
  simpa [sub_eq_iff_eq_add.1 ht, add_div, hp.out.ne_zero] using t.norm_le_one

theorem exists_mem_fractionalParts (c : ℚ_[p]) : ∃ x, (c, x) ∈ fractionalParts p := by
  obtain ⟨k, z, hz⟩ := exists_padicInt_div_pow fun _ : Unit => c
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective ((z ()).toZModPow k)
  rw [congr_fun hz ()]
  exact ⟨_, div_pow_mem_fractionalParts hm⟩

theorem exists_eq_add_of_mem_fractionalParts {c : ℚ_[p]} {x y : ℚ}
    (hx : (c, x) ∈ fractionalParts p) (hy : (c, y) ∈ fractionalParts p) : ∃ n : ℤ, x = y + n := by
  obtain ⟨⟨k, m, hm⟩, h⟩ := sub_mem hx hy
  have := hp.out.pos
  rw [hm, Prod.fst_sub, sub_self, zero_sub, norm_neg] at h
  push_cast at h
  rw [norm_div, Padic.norm_p_pow, div_le_one (by positivity), Padic.norm_int_le_pow_iff_dvd] at h
  obtain ⟨n, rfl⟩ := h
  exact ⟨n, sub_eq_iff_eq_add'.1 (hm.trans (by simp [hp.out.ne_zero]))⟩

noncomputable def fractionalPart (c : ℚ_[p]) : ℚ := (exists_mem_fractionalParts c).choose

theorem fractionalPart_mem (c : ℚ_[p]) : (c, fractionalPart c) ∈ fractionalParts p :=
  (exists_mem_fractionalParts c).choose_spec

variable {d : ℕ} {μ : (Fin d → ℚ) → ℝ}

variable (p μ) in
noncomputable def padicExtension (v : Fin d → ℚ_[p]) : ℝ := μ (fractionalPart ∘ v)

namespace IsFlat
variable (h : IsFlat μ)
include h

theorem padicExtension_eq {v : Fin d → ℚ_[p]} (x : Fin d → ℚ)
    (hx : ∀ i, (v i, x i) ∈ fractionalParts p) : padicExtension p μ v = μ x := by
  choose n hn using fun i => exists_eq_add_of_mem_fractionalParts (fractionalPart_mem _) (hx i)
  exact (congrArg μ (funext hn)).trans (h.periodic x n)

theorem padicExtension_ne_zero (hμ : IsDivisible μ p) (h₀ : μ ≠ 0) : padicExtension p μ ≠ 0 := by
  obtain ⟨k, m, hm⟩ := h.exists_div_pow_ne_zero hp.out.one_lt hμ h₀
  refine Function.ne_iff.2 ⟨fun i => m i / p ^ k, ?_⟩
  rwa [h.padicExtension_eq (fun i => m i / p ^ k) fun i => ⟨⟨k, m i, rfl⟩, by simp⟩]

theorem isPadicFlat (hμ : IsDivisible μ p) : IsPadicFlat p (padicExtension p μ) where
  nonneg _ := h.nonneg _
  eq_of_norm_sub_le v w hvw := h.padicExtension_eq _ fun i => by
    have : (v i - w i, 0) ∈ fractionalParts p :=
      ⟨⟨0, 0, by simp⟩, by simpa using (norm_le_pi_norm _ i).trans hvw⟩
    simpa using add_mem this (fractionalPart_mem (w i))
  add_le v w := (h.padicExtension_eq (fractionalPart ∘ v + fractionalPart ∘ w) fun i =>
    add_mem (fractionalPart_mem (v i)) (fractionalPart_mem (w i))).trans_le (h.add_le _ _)
  zsmul_le n v := (h.padicExtension_eq (n • fractionalPart ∘ v) fun i =>
    zsmul_mem (fractionalPart_mem (v i)) n).trans_le (h.zsmul_le _ _)
  exists_forall_nsmul_eq := by
    obtain ⟨δ, hδ, H⟩ := h.exists_forall_nsmul_eq
    exact ⟨δ, hδ, fun n v hv => (h.padicExtension_eq (n • fractionalPart ∘ v) fun i =>
      nsmul_mem (fractionalPart_mem (v i)) n).trans (H _ _ hv)⟩
  exists_partialHeight_eq v k := by
    obtain ⟨n, hn⟩ := h.exists_nearest_pow_part hp.out.ne_zero hμ (fractionalPart ∘ v) k
    set x := fractionalPart ∘ v + Int.cast ∘ n with hx
    have mem (i : Fin d) : (v i, x i) ∈ fractionalParts p := by
      have : (0, (n i : ℚ)) ∈ fractionalParts p :=
        ⟨⟨0, n i, by simp⟩, by simpa using Padic.norm_int_le_one (n i)⟩
      simpa [hx] using add_mem (fractionalPart_mem (v i)) this
    refine ⟨fun i => x i, ?_, Eq.trans ?_ hn⟩
    · rw [norm_sub_rev]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (mem i).2
    · rw [partialHeight, h.padicExtension_eq (((p : ℚ) ^ k)⁻¹ • x) fun i => ?_]
      obtain ⟨j, m, hm : x i = _⟩ := (mem i).1
      exact ⟨⟨j + k, m, by simp [hm, inv_mul_eq_div, div_div, pow_add]⟩, by simp⟩

theorem exists_padicExtension_mulVec_le {φ : Matrix (Fin d) (Fin d) ℤ} (hφ : IsLipschitz μ μ φ) :
    ∃ C ≥ 0, ∀ v, padicExtension p μ (φ.map Int.cast *ᵥ v) ≤ C * padicExtension p μ v := by
  obtain ⟨C, hC⟩ := hφ
  refine ⟨|C|, abs_nonneg C, fun v => ?_⟩
  rw [h.padicExtension_eq (φ.map Int.cast *ᵥ fractionalPart ∘ v) fun i => ?_]
  · exact (hC _).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (h.nonneg _))
  · simp only [mulVec, dotProduct, map_apply, ← zsmul_eq_mul, prod_mk_sum]
    exact sum_mem fun j _ => zsmul_mem (fractionalPart_mem (v j)) _

theorem padicExtension_mulVec {γ : Matrix (Fin d) (Fin d) ℤ_[p]} (hγ : IsIsometry μ γ)
    (v : Fin d → ℚ_[p]) :
    padicExtension p μ (γ.map (algebraMap ℤ_[p] ℚ_[p]) *ᵥ v) = padicExtension p μ v := by
  obtain ⟨k, z, rfl⟩ := exists_padicInt_div_pow v
  choose m hm using fun z : ℤ_[p] => ZMod.intCast_surjective (z.toZModPow k)
  have eq (z : Fin d → ℤ_[p]) :=
    h.padicExtension_eq (p := p) (v := fun i => (z i : ℚ_[p]) / p ^ k) (fun i => m (z i) / p ^ k)
      fun i => div_pow_mem_fractionalParts (hm _)
  rw [eq, ← hγ k _ (fun i => m ((γ *ᵥ z) i)) (by ext i; simp [hm, mulVec, dotProduct]), ← eq]
  congr 1
  ext i
  simp only [mulVec, dotProduct, PadicInt.coe_sum, PadicInt.coe_mul, Finset.sum_div, mul_div_assoc]
  rfl

end IsFlat
end MainClauses.AnabelianReciprocity.ProP.Reduction
