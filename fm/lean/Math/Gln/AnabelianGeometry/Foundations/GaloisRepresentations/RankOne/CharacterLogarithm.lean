import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.CyclotomicCharacter
import Gln.AnabelianGeometry.Foundations.PadicGroups.CentralElement.TangentSpace
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.NrmA
open PushforwardCyclotomicCharacter
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (φ : G →* PadicAlgCl l)
omit [IsTopologicalGroup G] in
theorem nm (hc : Continuous φ) (g : G) : ‖φ g‖ = 1 := by
  obtain ⟨C, hC⟩ := (isCompact_range hc.norm).bddAbove
  have : ∀ g, ‖φ g‖ ≤ 1 := fun g => not_lt.1 fun h => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h
    exact hn.not_ge (hC ⟨g ^ n, by simp⟩)
  have h : ‖φ g‖ * ‖φ g⁻¹‖ = 1 := by rw [← norm_mul, ← map_mul]; simp
  nlinarith [this g, this g⁻¹, norm_nonneg (φ g)]
theorem pw (hc : Continuous φ) {ε : ℝ} (h : 0 < ε) : ∃ (V : Subgroup G) (_ : V.Normal) (m : ℕ), 1 ≤ m ∧ IsOpen (V : Set G) ∧ (∀ g ∈ V, ‖φ g - 1‖ < ε) ∧ ∀ g, g ^ m ∈ V := by
  let V : Subgroup G :=
    { carrier := {g | ‖φ g - 1‖ < ε}
      mul_mem' := fun {a b} (ha : _ < _) (hb : _ < _) => by
        have : φ (a * b) - 1 = (φ a - 1) + φ a * (φ b - 1) := by rw [map_mul]; ring
        exact (this ▸ IsUltrametricDist.norm_add_le_max _ _ : ‖φ (a * b) - 1‖ ≤ _).trans_lt (max_lt ha (by rwa [norm_mul, nm φ hc, one_mul]))
      one_mem' := by simpa using h
      inv_mem' := fun {a} (ha : _ < _) => by
        have : φ a⁻¹ - 1 = -(φ a⁻¹ * (φ a - 1)) := by rw [mul_sub, ← map_mul]; simp
        show ‖φ a⁻¹ - 1‖ < ε
        rwa [this, norm_neg, norm_mul, nm φ hc, one_mul] }
  have : V.Normal := ⟨fun a (ha : _ < _) g => by
    show ‖φ _ - 1‖ < ε
    rwa [map_mul, mul_comm, ← map_mul, inv_mul_cancel_left]⟩
  have ho : IsOpen (V : Set G) := isOpen_lt (hc.sub continuous_const).norm continuous_const
  have := V.quotient_finite_of_isOpen ho
  exact ⟨V, inferInstance, V.index, Nat.card_pos, ho, fun _ => id, V.pow_index_mem⟩
def NormOneUnits₂ (E : IntermediateField ℚ_[l] (PadicAlgCl l)) : Subgroup (PadicAlgCl l)ˣ where
  carrier := {t | t.val ∈ E ∧ ‖t.val‖ = 1}
  mul_mem' := fun a b => ⟨mul_mem a.1 b.1, by simp [a.2, b.2]⟩
  one_mem' := by simp
  inv_mem' := fun a => by simpa using a
theorem cpt (E : IntermediateField ℚ_[l] (PadicAlgCl l)) [h : FiniteDimensional ℚ_[l] E] : CompactSpace (NormOneUnits₂ E) := by
  have : FiniteDimensional ℚ_[l] E.toSubalgebra.toSubmodule := h
  have : ProperSpace E.toSubalgebra.toSubmodule := FiniteDimensional.proper ℚ_[l] _
  refine isCompact_iff_compactSpace.1 (Units.isEmbedding_val₀.isCompact_iff.2 ?_)
  convert (isCompact_sphere (0 : E.toSubalgebra.toSubmodule) 1).image continuous_subtype_val
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨⟨_, ht.1⟩, mem_sphere_zero_iff_norm.2 ht.2, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    have : ‖t.1‖ = 1 := mem_sphere_zero_iff_norm.1 ht
    exact ⟨Units.mk0 t.1 (norm_pos_iff.1 (by simp [this])), ⟨t.2, this⟩, rfl⟩
def LogarithmApproximant (t : PadicAlgCl l) (m : ℕ) : PadicAlgCl l := ((l : ℚ_[l]) ^ m)⁻¹ • (t ^ l ^ m - 1)
theorem Lm_eq (t : PadicAlgCl l) (m : ℕ) : t ^ l ^ m = 1 + (l : ℚ_[l]) ^ m • LogarithmApproximant t m := by
  rw [LogarithmApproximant, smul_inv_smul₀ (padic_prime_pow_ne_zero₃ m)]; ring
theorem Lm_le {t : PadicAlgCl l} (h : ‖t - 1‖ ≤ 1 / 4) (m : ℕ) : ‖LogarithmApproximant t m - (t - 1)‖ ≤ 8 * ‖t - 1‖ ^ 2 := by
  have := norm_one_add_pow_sub_linear_le (r := l) _ h (l ^ m)
  rw [add_sub_cancel, Lm_eq, Nat.cast_pow, add_sub_cancel_left, ← smul_sub, norm_smul] at this
  exact le_of_mul_le_mul_left this (norm_pos_iff.2 (padic_prime_pow_ne_zero₃ m))
theorem Lm_cau {t : PadicAlgCl l} (h : ‖t - 1‖ ≤ 1 / 16) : CauchySeq (LogarithmApproximant t) := by
  refine cauchySeq_of_le_tendsto_0' (fun m => ‖(l : ℚ_[l]) ^ m‖) (fun m n hn => ?_) (by simpa using (tendsto_padic_prime_pow_zero (r := l)).norm)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h0 := norm_nonneg (t - 1)
  have h1 : ‖LogarithmApproximant t m‖ ≤ 1 / 4 := by
    have := norm_sub_norm_le (LogarithmApproximant t m) (t - 1)
    have := Lm_le (t := t) (by linarith) m
    nlinarith
  have h2 : ‖(l : ℚ_[l]) ^ m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le
  have h3 := norm_pos_iff.2 (padic_prime_pow_ne_zero₃ (r := l) m)
  have e : t ^ l ^ m - 1 = (l : ℚ_[l]) ^ m • LogarithmApproximant t m := by rw [Lm_eq]; ring
  have h4 := norm_nonneg (LogarithmApproximant t m)
  have := Lm_le (t := t ^ l ^ m) (by rw [e, norm_smul]; nlinarith) k
  have e2 : LogarithmApproximant (t ^ l ^ m) k = (l : ℚ_[l]) ^ m • LogarithmApproximant t (m + k) := by
    rw [LogarithmApproximant, LogarithmApproximant, smul_smul, pow_add, pow_add, pow_mul, mul_inv, mul_inv_cancel_left₀ (padic_prime_pow_ne_zero₃ m)]
  rw [e, e2, ← smul_sub, norm_smul, norm_smul] at this
  rw [dist_comm, dist_eq_norm]
  refine le_of_mul_le_mul_left (this.trans ?_) h3
  have : 8 * ‖LogarithmApproximant t m‖ ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_pos h3 h3]
theorem lg (h : ⇑φ ∈ Gd l G) : ∃ (la : G → PadicAlgCl l) (m : ℕ), la ∈ Gd l G ∧ 1 ≤ m ∧ (∀ a b, la (a * b) = la a + la b) ∧ ∀ g, la g = 0 ↔ φ g ^ m = 1 := by
  obtain ⟨hc, E, hE, h⟩ := h
  obtain ⟨V, -, m, m1, -, m2, m3⟩ := pw φ hc (ε := 1 / 16) (by norm_num)
  have m4 : ∀ g, ‖φ g ^ m - 1‖ ≤ 1 / 16 := fun g => by simpa using (m2 _ (m3 g)).le
  have : FiniteDimensional ℚ_[l] E.toSubalgebra.toSubmodule := hE
  choose la l1 l2 using fun g => cauchySeq_tendsto_of_isComplete (Submodule.complete_of_finiteDimensional E.toSubalgebra.toSubmodule) (u := LogarithmApproximant (φ g ^ m))
    (fun n => Submodule.smul_mem _ _ (sub_mem (pow_mem (pow_mem (h g) m) _) (one_mem E))) (Lm_cau (m4 g))
  have h1 : ∀ a b, la (a * b) = la a + la b := fun a b => by
    have := ((l2 a).add (l2 b)).add ((tendsto_padic_prime_pow_zero (r := l)).smul ((l2 a).mul (l2 b)))
    rw [zero_smul, add_zero] at this
    refine tendsto_nhds_unique (l2 _) (this.congr fun n => smul_right_injective _ (padic_prime_pow_ne_zero₃ (r := l) n) (add_left_cancel (a := 1) ?_))
    simp only [← one_add_smul_mul_one_add_smul, ← Lm_eq]
    rw [map_mul, mul_pow, mul_pow]
  have h2 : ∀ g, ‖la g - (φ g ^ m - 1)‖ ≤ ‖φ g ^ m - 1‖ / 2 := fun g => le_of_tendsto' ((l2 g).sub_const _).norm fun n => by
    have := m4 g
    have := norm_nonneg (φ g ^ m - 1)
    exact (Lm_le (by linarith) n).trans (by nlinarith)
  have h3 : ∀ g, la g = 0 ↔ φ g ^ m = 1 := fun g => ⟨fun e => by
    have := h2 g
    rw [e, zero_sub, norm_neg] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith)), fun e => by simpa [e] using h2 g⟩
  refine ⟨la, m, ⟨?_, E, hE, l1⟩, m1, h1, h3⟩
  refine continuous_of_continuousAt_one (MonoidHom.mk' (G := Multiplicative (PadicAlgCl l)) la h1) ?_
  show Tendsto la _ (𝓝 (la 1))
  rw [(h3 1).2 (by simp)]
  refine squeeze_zero_norm (a := fun g => 2 * ‖φ g ^ m - 1‖) (fun g => ?_) (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have := norm_sub_norm_le (la g) (φ g ^ m - 1)
  have := h2 g
  have := norm_nonneg (φ g ^ m - 1)
  linarith
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.NrmA
