import Gln.GaussianModel.AllRanks.Heights.ShortVectors.ShortDirection
import Gln.GaussianModel.AllRanks.Heights.ShortVectors.ShortVectorHyperplanesNumberField

namespace Grand.Pencil
open Finset Matrix NumberField Module

theorem exists_short_mem_over (F : Type) [Field F] [NumberField F] (m : ℕ) : ∃ C : ℝ, ∀ {K : Type} [Field K] (e : F →+* K) {G : ℕ → (Fin (m + 1) → K) → Prop} {ν : ℝ},
    1 ≤ ν → (∀ j, Spreads ν (G j) (G (j + 1))) → (∀ j a, ∀ c ≠ (0 : K), G j a → G j (c • a)) → ∀ a, G 0 a →
      ∃ α : Fin (m + 1) → 𝓞 F, (G m fun i => e (α i)) ∧ ∀ i, house (α i : F) ≤ C * ν ^ (m / ((m + 1) * finrank ℚ F) : ℝ) := by
  have d : 0 < finrank ℚ F := finrank_pos
  induction m with
  | zero =>
    refine ⟨1, fun _ _ _ _ _ s a g => ?_⟩
    by_cases z : a 0 = 0
    · exact ⟨0, by convert g with i; simp [Fin.eq_zero i, z], by simp [house_le_iff]⟩
    · exact ⟨1, by convert s 0 a _ (inv_ne_zero z) g with i; simp [Fin.eq_zero i, z], by simp [house_le_iff]⟩
  | succ m ih =>
    obtain ⟨C, ih⟩ := ih
    obtain ⟨B, planes⟩ := exists_planes_over F m.succ_pos
    refine ⟨(m + 1) * C * B, fun {K _} e {G ν} one h s a g => ?_⟩
    classical
    have : CharZero K := e.charZero_iff e.injective |>.1 inferInstance
    obtain ⟨Y, l, sp⟩ := planes (ν ^ (((m + 1 + 1) * finrank ℚ F * (m + 1) : ℕ) : ℝ)⁻¹) (Real.one_le_rpow one (by positivity))
    rw [Real.rpow_inv_natCast_pow (by positivity) (by positivity), ← card_image_of_injective Y e.injective.comp_left] at l
    obtain ⟨_, mem, v, g⟩ := (h 0).exists_plane g l
    obtain ⟨y, n, rfl⟩ := mem_image.1 mem
    obtain ⟨A, b, d, la, lb, eq⟩ := sp y n
    let f := e.comp (algebraMap (𝓞 F) F)
    have eq : A.map f *ᵥ (e ∘ y) = f ∘ b := funext fun i => (e.map_mulVec (A.map (algebraMap _ F)) y i).symm.trans (by rw [eq]; rfl)
    obtain ⟨z, rfl⟩ := (vecMul_surjective_iff_isUnit (A := f.mapMatrix A)).2
      ((isUnit_iff_isUnit_det _).2 (f.map_det A ▸ .mk0 _ (by simpa [f]))) v
    let E : Matrix (Fin (m + 1)) (Fin (m + 2)) (𝓞 F) := of fun i => vecCons (b i) (A i)
    obtain ⟨α, g, l⟩ := ih e (G := fun j z => G (j + 1) (z ᵥ* E.map f)) one
      (fun j a g b s n => h _ _ g (b ᵥ* E.map f) s (by simpa only [add_vecMul, smul_vecMul] using n))
      (fun j a c n g => by simpa only [smul_vecMul] using s _ _ c n g) z (by
        convert g using 1
        rw [← dotProduct_mulVec, f.mapMatrix_apply, eq]
        exact funext (Fin.cases rfl fun _ => rfl))
    refine ⟨α ᵥ* E, by convert g; simp [vecMul, dotProduct, f], fun j => ?_⟩
    have le (i) : house (E i j : F) ≤ _ := Fin.cases (lb i) (la i) j
    simp only [vecMul, dotProduct, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
    refine (house_sum_le_sum_house ..).trans <| (sum_le_card_nsmul _ _ _ fun i _ =>
      (house_mul_le ..).trans (mul_le_mul (l i) (le i) (house_nonneg _) ((house_nonneg _).trans (l i)))).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.rpow_add (by positivity), card_fin, nsmul_eq_mul]
    push_cast
    rw [show (m / ((m + 1) * finrank ℚ F) + ((m + 1 + 1) * finrank ℚ F * (m + 1) : ℝ)⁻¹ : ℝ) = (m + 1) / ((m + 1 + 1) * finrank ℚ F) by field_simp; ring]; ring

theorem exists_short_over (F : Type) [Field F] [NumberField F] (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {K : Type} [Field K] (e : F →+* K) {f : (Fin k → K) → ℝ} {ν ε : ℝ},
    1 ≤ ν → Steady ν ε f → ∀ (a : Fin k → K) (T : Finset (Fin k → F)), #T ≤ ν → (∀ t ∈ T, (a ⬝ᵥ fun i => e (t i)) ≠ 0) →
      ∃ α : Fin k → 𝓞 F, (f fun i => e (α i)) ≤ f a + k * ε ∧ (∀ t ∈ T, (fun i => (α i : F)) ⬝ᵥ t ≠ 0) ∧
        ∀ i, house (α i : F) ^ (k * finrank ℚ F) ≤ C * ν ^ (k - 1) := by
  obtain _ | m := k
  · exact ⟨1, le_rfl, fun _ _ _ _ _ _ a T _ z => ⟨0, by simp [Subsingleton.elim _ a], fun t m => absurd (by simp) (z t m), nofun⟩⟩
  obtain ⟨C, h⟩ := exists_short_mem_over F m
  refine ⟨max 1 (C ^ ((m + 1) * finrank ℚ F) * 2 ^ m), le_sup_left, fun {K _} e {f ν ε} one st a T card z => ?_⟩
  classical
  have : CharZero K := e.charZero_iff e.injective |>.1 inferInstance
  have d : 0 < finrank ℚ F := finrank_pos
  let G (j : ℕ) (v) := f v ≤ f a + j * ε ∧ ∀ t ∈ T, v ⬝ᵥ e ∘ t ≠ 0
  have sp (j) : Spreads (2 * ν) (G j) (G (j + 1)) := fun v g b s bad => by
    have : s ⊆ {c ∈ s | f v + ε < f (v + c • b)} ∪ T.image fun t => -(v ⬝ᵥ e ∘ t) / b ⬝ᵥ e ∘ t := fun c m => by
      have := bad c m
      simp only [G, not_and_or] at this
      push Not at this
      obtain l | ⟨t, n, e⟩ := this
      · exact mem_union_left _ (mem_filter.2 ⟨m, by push_cast at l; linarith [g.1]⟩)
      · have := g.2 t n
        rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at e
        exact mem_union_right _ (mem_image.2 ⟨t, n, by grind⟩)
    grw [card_le_card this, card_union_le, card_image_le, Nat.cast_add, card, st.card_le v b fun _ m => (mem_filter.1 m).2, two_mul]
  obtain ⟨α, g, l⟩ := h e (by linarith) sp (fun j v c n g => by simpa [G, st.smul v n, n] using g) a ⟨by simp, z⟩
  refine ⟨α, ((sp m).imp g).1, fun t n z => g.2 t n (by simpa [dotProduct] using congrArg e z), fun i => (pow_le_pow_left₀ (house_nonneg _) (l i) _).trans ?_⟩
  grw [← le_max_right, mul_pow, ← Real.rpow_mul_natCast (by positivity), Nat.cast_mul, Nat.cast_succ, div_mul_cancel₀ _ (by positivity)]
  simp [mul_pow, mul_assoc]

end Grand.Pencil
