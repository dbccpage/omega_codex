import Mathlib

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lr
noncomputable section
open Classical

variable {F : Type} [Field F] {n : ℕ} {ι : Type}

def lr_S (s : Finset ι) (m : ι → F) (E : ι → Fin n → Fin n → F) (w : ι → Fin n → F)
    (v : Fin n → F) (j k : Fin n) : F :=
  ∑ i ∈ s, if E i ≠ 0 ∧ ∃ c : F, w i = c • v then m i * E i j k else 0

theorem lr_prop_smul (u v : Fin n → F) {c : F} (hc : c ≠ 0) : (∃ a : F, u = a • c • v) ↔ ∃ a : F, u = a • v :=
  ⟨fun ⟨a, h⟩ => ⟨a * c, by rw [h, mul_smul]⟩, fun ⟨a, h⟩ => ⟨a * c⁻¹, by
    rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]⟩⟩

theorem lr_S_smul (s : Finset ι) (m : ι → F) (E : ι → Fin n → Fin n → F) (w : ι → Fin n → F)
    (v : Fin n → F) (c : F) (hc : c ≠ 0) : lr_S s m E w (c • v) = lr_S s m E w v := by
  funext j k
  simp only [lr_S, lr_prop_smul _ v hc]

theorem proportionalSum_ne_zero_iff_exists_smul {δ : ℕ} (s : Finset ι) (m : ι → F) (E : ι → Fin n → Fin n → F) (w : ι → Fin n → F)
    (U : Fin δ → Fin n → F) (MU : Fin δ → F) (hMU : ∀ a, MU a ≠ 0) (hU0 : ∀ a, U a ≠ 0)
    (h1 : ∀ a j k, lr_S s m E w (U a) j k = MU a * U a j * U a k)
    (h2 : ∀ v, v ≠ 0 → (∀ a (c : F), v ≠ c • U a) → lr_S s m E w v = 0) (v : Fin n → F) (hv : v ≠ 0) :
    lr_S s m E w v ≠ 0 ↔ ∃ a, ∃ c : F, v = c • U a := by
  refine ⟨fun h => by_contra fun hn => h (h2 v hv fun a c e => hn ⟨a, c, e⟩), ?_⟩
  rintro ⟨a, c, rfl⟩ h
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (hU0 a)
  rw [lr_S_smul _ _ _ _ _ _ (by rintro rfl; exact hv (zero_smul _ _))] at h
  exact mul_ne_zero (mul_ne_zero (hMU a) hj) hj ((h1 a j j).symm.trans (congrFun (congrFun h j) j))

theorem lr_abs_card {δ : ℕ} (s : Finset ι) (m : ι → F) (E : ι → Fin n → Fin n → F) (w : ι → Fin n → F)
    (hw : ∀ i ∈ s, E i ≠ 0 → w i ≠ 0)
    (U : Fin δ → Fin n → F) (MU : Fin δ → F) (hMU : ∀ a, MU a ≠ 0) (hU0 : ∀ a, U a ≠ 0)
    (h1 : ∀ a j k, lr_S s m E w (U a) j k = MU a * U a j * U a k)
    (hdist : ∀ a a' (c : F), U a = c • U a' → a = a') : δ ≤ s.card := by
  have h : ∀ a, ∃ i ∈ s, E i ≠ 0 ∧ ∃ c : F, w i = c • U a := fun a => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (hU0 a)
    have h2 : lr_S s m E w (U a) j j ≠ 0 := h1 a j j ▸ mul_ne_zero (mul_ne_zero (hMU a) hj) hj
    obtain ⟨i, hi, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    exact ⟨i, hi, by_contra fun hn => h3 (if_neg hn)⟩
  choose f hf hE c hc using h
  have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := s) f (fun a _ => hf a) fun a _ a' _ e => by
    have h0 : c a ≠ 0 := fun h => hw _ (hf a) (hE a) (by rw [hc a, h, zero_smul])
    refine hdist a a' ((c a)⁻¹ * c a') ?_
    rw [mul_smul, ← hc a', ← e, hc a, smul_smul, inv_mul_cancel₀ h0, one_smul]
  simpa using this

theorem lr_abs_total (s : Finset ι) (m : ι → F) (E : ι → Fin n → Fin n → F) (w : ι → Fin n → F)
    (hw : ∀ i ∈ s, E i ≠ 0 → w i ≠ 0) (hz : ∀ v, v ≠ 0 → lr_S s m E w v = 0) (j k : Fin n) :
    ∑ i ∈ s, m i * E i j k = 0 := by
  have e1 : ∑ i ∈ s, m i * E i j k = ∑ i ∈ s.filter (fun i => E i ≠ 0), m i * E i j k := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by split_ifs with h; exacts [rfl, by simp [not_not.1 h]]
  rw [e1, ← Finset.sum_fiberwise_of_maps_to (g := fun i => Submodule.span F {w i})
    (t := (s.filter fun i => E i ≠ 0).image fun i => Submodule.span F {w i})
    fun i hi => Finset.mem_image_of_mem _ hi]
  refine Finset.sum_eq_zero fun S hS => ?_
  obtain ⟨i0, h0, rfl⟩ := Finset.mem_image.1 hS
  have h0' := Finset.mem_filter.1 h0
  rw [← show lr_S s m E w (w i0) j k = 0 from congrFun (congrFun (hz _ (hw _ h0'.1 h0'.2)) j) k, lr_S,
    Finset.filter_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => if_congr (and_congr_right fun hE => ⟨fun h => ?_, fun ⟨c, hc⟩ => ?_⟩) rfl rfl
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h ▸ Submodule.mem_span_singleton_self (w i))
    exact ⟨c, hc.symm⟩
  · have hc0 : c ≠ 0 := fun h => hw i hi hE (by rw [hc, h, zero_smul])
    rw [hc]
    exact Submodule.span_singleton_smul_eq hc0.isUnit _

theorem lr_abs_at (ρ : F) (hρ : ρ ≠ 0) (w : Fin n → F) (hw : w ≠ 0) (y : Fin n → F) :
    (∀ k, ∃ la : F, ∀ j, ρ * w j * w k = la * y j) ↔ ∃ c : F, w = c • y := by
  refine ⟨fun h => ?_, fun ⟨c, hc⟩ k => ⟨ρ * c * w k, fun j => by rw [congrFun hc j]; simp; ring⟩⟩
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hw
  obtain ⟨la, hl⟩ := h k
  have hk' : w k ≠ 0 := hk
  exact ⟨la / (ρ * w k), funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← hl]; field_simp⟩

def lr_T (s : Finset ι) (m : ι → F) (E : ι → Fin n → Fin n → F) (w : ι → Fin n → F)
    (A : Matrix (Fin n) (Fin n) F) (v : Fin n → F) (j k : Fin n) : F :=
  ∑ i ∈ s, if E i ≠ 0 ∧ ∃ c : F, A.mulVec (w i) = c • v then
    m i * ∑ j', ∑ k', A j j' * A k k' * E i j' k' else 0

theorem lr_abs_T (s : Finset ι) (m : ι → F) (E : ι → Fin n → Fin n → F) (w : ι → Fin n → F)
    (A B : Matrix (Fin n) (Fin n) F) (hBA : B * A = 1) (hAB : A * B = 1) (v : Fin n → F) (j k : Fin n) :
    lr_T s m E w A v j k = ∑ j', ∑ k', A j j' * A k k' * lr_S s m E w (B.mulVec v) j' k' := by
  simp only [lr_T, lr_S, Finset.mul_sum]
  conv_rhs => enter [2, j']; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (∃ c : F, A.mulVec (w i) = c • v) ↔ ∃ c : F, w i = c • B.mulVec v := exists_congr fun c =>
    ⟨fun h => by rw [← Matrix.mulVec_smul, ← h, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec],
      fun h => by rw [h, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]⟩
  rw [e]
  split_ifs
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · simp

theorem abs_unmat (A B : Matrix (Fin n) (Fin n) F) (hBA : B * A = 1) (S T : Fin n → Fin n → F)
    (h : ∀ j k, ∑ j', ∑ k', A j j' * A k k' * S j' k' = T j k) (j k : Fin n) :
    S j k = ∑ j', ∑ k', B j j' * B k k' * T j' k' := by
  have f : ∀ (C : Matrix (Fin n) (Fin n) F) (Z : Fin n → Fin n → F) (j k : Fin n),
      ∑ j', ∑ k', C j j' * C k k' * Z j' k' = (C * (Matrix.of Z * C.transpose)) j k := fun C Z j k => by
    simp only [Matrix.mul_apply, Finset.mul_sum, Matrix.transpose_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e : Matrix.of T = A * (Matrix.of S * A.transpose) := Matrix.ext fun j k => (h j k).symm.trans (f A S j k)
  rw [f, e, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.transpose_mul, hBA, ← Matrix.mul_assoc, hBA]
  simp

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Lr
