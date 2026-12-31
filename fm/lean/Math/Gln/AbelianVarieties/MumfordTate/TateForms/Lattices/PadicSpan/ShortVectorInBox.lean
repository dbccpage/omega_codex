import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

theorem box_coords {J : Type} [Fintype J] (W : Submodule ℚ (J → ℚ)) :
    ∃ (κ : Type) (_ : Fintype κ) (a : κ → J), Fintype.card κ ≤ Module.finrank ℚ W ∧
      ∀ x ∈ W, (∀ k, x (a k) = 0) → x = 0 := by
  obtain ⟨κ, a, inj, sp, li⟩ := exists_linearIndependent' ℚ
    (fun j : J => ((LinearMap.proj j).comp W.subtype : Module.Dual ℚ W))
  haveI : Finite κ := Finite.of_injective a inj
  haveI := Fintype.ofFinite κ
  refine ⟨κ, inferInstance, a, ?_, fun x hx h => ?_⟩
  · rw [← Subspace.dual_finrank_eq]
    exact li.fintype_card_le_finrank
  · funext j
    have hj : ((LinearMap.proj j).comp W.subtype : Module.Dual ℚ W) ∈
        LinearMap.ker (Module.Dual.eval ℚ W ⟨x, hx⟩) := by
      refine SetLike.mem_of_subset (SetLike.coe_subset_coe.2 ?_) (sp ▸ Submodule.subset_span ⟨j, rfl⟩ :
        _ ∈ Submodule.span ℚ (Set.range
          ((fun j : J => ((LinearMap.proj j).comp W.subtype : Module.Dual ℚ W)) ∘ a)))
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact h k
    exact hj

theorem box_prim {J κ : Type} [Fintype J] [Fintype κ] (l : ℕ) [Fact l.Prime]
    (S : Submodule ℚ_[l] (J → ℚ_[l])) (a : κ → J) (h : Fintype.card κ < Module.finrank ℚ_[l] S) :
    ∃ (s : J → ℤ_[l]) (j : J), (fun i => (s i : ℚ_[l])) ∈ S ∧ s j = 1 ∧ ∀ k, s (a k) = 0 := by
  have hk := LinearMap.ker_ne_bot_of_finrank_lt
    (f := (LinearMap.funLeft ℚ_[l] ℚ_[l] a).comp S.subtype) (by simpa using h)
  obtain ⟨y, hy, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have ne' : y.1 ≠ 0 := fun e => ne (Subtype.ext e)
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 ne'
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖y.1 i‖) ⟨j₀, by simp⟩
  have pos : 0 < ‖y.1 j‖ := (norm_pos_iff.2 hj₀).trans_le (hj j₀ (by simp))
  refine ⟨fun i => ⟨(y.1 j)⁻¹ * y.1 i, ?_⟩, j, S.smul_mem (y.1 j)⁻¹ y.2, ?_, fun k => ?_⟩
  · rw [norm_mul, norm_inv, inv_mul_le_iff₀ pos, mul_one]
    exact hj i (by simp)
  · exact Subtype.ext (inv_mul_cancel₀ (norm_pos_iff.1 pos))
  · have : y.1 (a k) = 0 := congrFun hy k
    exact Subtype.ext (by simp [this])

theorem box_cell {B a b : ℕ} (hB : 0 < B) (h : a / B = b / B) : |(a : ℤ) - b| ≤ B := by
  have h1 := Nat.div_add_mod a B
  have h2 := Nat.div_add_mod b B
  have h3 := Nat.mod_lt a hB
  have h4 := Nat.mod_lt b hB
  rw [h] at h1
  generalize B * (b / B) = c at h1 h2
  rw [abs_le]
  omega

theorem exists_short {J : Type} [Fintype J] (l : ℕ) [Fact l.Prime] (S : Submodule ℚ_[l] (J → ℚ_[l]))
    (W : Submodule ℚ (J → ℚ)) (h : Module.finrank ℚ W < Module.finrank ℚ_[l] S) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ν₀ : ℕ, ∀ ν ≥ ν₀, ∃ x : J → ℤ, (fun i => (x i : ℚ)) ∉ W ∧
      (∀ i, |(x i : ℝ)| ≤ ((l ^ ν : ℕ) : ℝ) ^ (1 - δ)) ∧
      ∃ s : J → ℤ_[l], (fun i => (s i : ℚ_[l])) ∈ S ∧
        ∀ i, PadicInt.toZModPow ν (s i) = (x i : ZMod (l ^ ν)) := by
  classical
  obtain ⟨κ, _, a, hc, hW⟩ := box_coords W
  obtain ⟨s, j, hs, hj, ha⟩ := box_prim l S a (hc.trans_lt h)
  have hρ : 0 < Fintype.card J := Fintype.card_pos_iff.2 ⟨j⟩
  have hl : 1 < l := (Fact.out : l.Prime).one_lt
  refine ⟨1 / (2 * Fintype.card J), by positivity, 2 * Fintype.card J, fun ν hν => ?_⟩
  obtain ⟨μ, h1, h2⟩ : ∃ μ, μ * Fintype.card J < ν ∧ ν ≤ 2 * (μ * Fintype.card J) := by
    refine ⟨(ν - 1) / Fintype.card J, ?_⟩
    have e1 := Nat.div_add_mod' (ν - 1) (Fintype.card J)
    have e2 := Nat.mod_lt (ν - 1) hρ
    omega
  obtain ⟨τ, rfl⟩ : ∃ τ, ν = μ + τ :=
    Nat.exists_eq_add_of_le ((Nat.le_mul_of_pos_right μ hρ).trans h1.le)
  haveI : NeZero (l ^ (μ + τ)) := ⟨by positivity⟩
  have hB : 0 < l ^ τ := by positivity
  let f : ZMod (l ^ (μ + τ)) → J → Fin (l ^ μ) := fun t i =>
    ⟨(t * PadicInt.toZModPow (μ + τ) (s i)).val / l ^ τ, by
      rw [Nat.div_lt_iff_lt_mul hB, ← pow_add]; exact ZMod.val_lt _⟩
  obtain ⟨t, t', ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
    exact Nat.pow_lt_pow_right hl h1)
  refine ⟨fun i => ((t * PadicInt.toZModPow (μ + τ) (s i)).val : ℤ)
    - (t' * PadicInt.toZModPow (μ + τ) (s i)).val, fun hx => ne ?_, fun i => ?_,
    fun i => ((t.val : ℤ_[l]) - t'.val) * s i, ?_, fun i => ?_⟩
  · have := congrFun (hW _ hx fun k => by simp [ha]) j
    simp only [hj, map_one, mul_one, Pi.zero_apply, Int.cast_eq_zero, sub_eq_zero,
      Nat.cast_inj] at this
    exact ZMod.val_injective _ this
  · have h3 := box_cell hB (congrArg Fin.val (congrFun e i))
    rw [← Int.cast_abs]
    refine (Int.cast_le.2 h3).trans ?_
    have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl.le
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le hl'
    have h4 : ((μ + τ : ℕ) : ℝ) * (1 / (2 * Fintype.card J)) ≤ μ := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      have : ((μ + τ : ℕ) : ℝ) ≤ 2 * (μ * Fintype.card J) := by exact_mod_cast h2
      linarith
    rw [mul_sub]
    push_cast at h4 ⊢
    linarith
  · have := S.smul_mem ((((t.val : ℤ_[l]) - t'.val : ℤ_[l])) : ℚ_[l]) hs
    exact this
  · rw [map_mul, map_sub, map_natCast, map_natCast, Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast]
    simp only [ZMod.natCast_zmod_val]
    ring

theorem finrank_padicSpan {J : Type} [Fintype J] (l : ℕ) [Fact l.Prime] (W : Submodule ℚ (J → ℚ)) :
    Module.finrank ℚ_[l] (padicSpan W l) = Module.finrank ℚ W := by
  let b := Module.finBasis ℚ W
  have li : LinearIndependent ℚ_[l] fun i => algebraMap ℚ ℚ_[l] ∘ (b i : J → ℚ) :=
    linearIndependent_algebraMap_comp_iff.2 (b.linearIndependent.map' W.subtype W.ker_subtype)
  have e : padicSpan W l
      = Submodule.span ℚ_[l] (Set.range fun i => algebraMap ℚ ℚ_[l] ∘ (b i : J → ℚ)) := by
    apply le_antisymm
    · rw [padicSpan, Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      refine (Submodule.mem_span_range_iff_exists_fun _).2
        ⟨fun i => (b.repr ⟨w, hw⟩ i : ℚ_[l]), funext fun j => ?_⟩
      have := congrFun (congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)) j
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul] at this
      have h2 := congrArg (fun q : ℚ => (q : ℚ_[l])) this
      simpa [Finset.sum_apply] using h2
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨b i, (b i).2, rfl⟩
  rw [e, finrank_span_eq_card li, Fintype.card_fin]

end MumfordTateTateForms
