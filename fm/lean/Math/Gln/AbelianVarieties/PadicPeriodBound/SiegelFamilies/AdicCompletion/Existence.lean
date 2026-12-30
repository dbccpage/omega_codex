import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rows

open TensorProduct
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.M
variable (q : ℕ) [Fact q.Prime] (R : Type) [CommRing R] [Algebra ℤ_[q] R]

def Lat : Type := ℚ_[q] ⊗[ℤ_[q]] R
instance : CommRing (Lat q R) := inferInstanceAs (CommRing (ℚ_[q] ⊗[ℤ_[q]] R))
instance : Algebra ℚ_[q] (Lat q R) := inferInstanceAs (Algebra ℚ_[q] (ℚ_[q] ⊗[ℤ_[q]] R))
def inc : R →+* Lat q R :=
  (Algebra.TensorProduct.includeRight : R →ₐ[ℤ_[q]] ℚ_[q] ⊗[ℤ_[q]] R).toRingHom
variable {q R}

theorem inc_smul (c : ℤ_[q]) (x : R) : inc q R (c • x) = (c : ℚ_[q]) • inc q R x := by
  change (1 : ℚ_[q]) ⊗ₜ[ℤ_[q]] (c • x) = (c : ℚ_[q]) • ((1 : ℚ_[q]) ⊗ₜ[ℤ_[q]] x)
  rw [tmul_smul, smul_tmul', smul_tmul', smul_eq_mul, Algebra.smul_def]
  rfl

theorem smul_le {c c' : ℚ_[q]} (h : ‖c‖ ≤ ‖c'‖) (x : R) : ∃ y, c • inc q R x = c' • inc q R y := by
  by_cases h0 : c' = 0
  · subst h0
    rw [norm_zero, norm_le_zero_iff] at h
    exact ⟨x, by rw [h]⟩
  · have h1 : ‖c / c'‖ ≤ 1 := by
      rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
    let d : ℤ_[q] := ⟨c / c', h1⟩
    refine ⟨d • x, ?_⟩
    rw [inc_smul, smul_smul]
    congr 1
    change c = c' * (c / c')
    field_simp

def gs (s : Lat q R) : Set ℝ := {r | ∃ (c : ℚ_[q]) (x : R), s = c • inc q R x ∧ ‖c‖ = r}

theorem max_mem_gaugeSet_add {s t : Lat q R} {a b : ℝ} (ha : a ∈ gs s) (hb : b ∈ gs t) : max a b ∈ gs (s + t) := by
  obtain ⟨c, x, rfl, rfl⟩ := ha
  obtain ⟨c', y, rfl, rfl⟩ := hb
  rcases le_total ‖c‖ ‖c'‖ with h | h
  · obtain ⟨z, hz⟩ := smul_le h x
    exact ⟨c', z + y, by rw [hz, map_add, smul_add], (max_eq_right h).symm⟩
  · obtain ⟨z, hz⟩ := smul_le h y
    exact ⟨c, x + z, by rw [hz, map_add, smul_add], (max_eq_left h).symm⟩

theorem zero_mem_gaugeSet_zero : (0 : ℝ) ∈ gs (0 : Lat q R) := ⟨0, 0, (zero_smul _ _).symm, norm_zero⟩

theorem gaugeSet_nonempty (s : Lat q R) : (gs s).Nonempty := by
  induction s using TensorProduct.induction_on with
  | zero => exact ⟨_, zero_mem_gaugeSet_zero⟩
  | tmul c x =>
    refine ⟨_, c, x, ?_, rfl⟩
    change c ⊗ₜ[ℤ_[q]] x = c • ((1 : ℚ_[q]) ⊗ₜ[ℤ_[q]] x)
    rw [smul_tmul', smul_eq_mul, mul_one]
  | add s t hs ht =>
    obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := ht
    exact ⟨_, max_mem_gaugeSet_add ha hb⟩

theorem nonneg_of_mem_gaugeSet {s : Lat q R} {a : ℝ} (ha : a ∈ gs s) : 0 ≤ a := by
  obtain ⟨c, x, -, rfl⟩ := ha
  exact norm_nonneg _

def nm (s : Lat q R) : ℝ := sInf (gs s)
theorem gaugeNorm_le_of_mem {s : Lat q R} {a : ℝ} (ha : a ∈ gs s) : nm s ≤ a := csInf_le ⟨0, fun _ h => nonneg_of_mem_gaugeSet h⟩ ha
theorem gaugeNorm_nonneg (s : Lat q R) : 0 ≤ nm s := le_csInf (gaugeSet_nonempty s) fun _ h => nonneg_of_mem_gaugeSet h
theorem exists_mem_gaugeSet_lt {s : Lat q R} {r : ℝ} (h : nm s < r) : ∃ a ∈ gs s, a < r := exists_lt_of_csInf_lt (gaugeSet_nonempty s) h

theorem le_mul_gaugeNorm {r k : ℝ} (hk : 0 ≤ k) (s : Lat q R) (h : ∀ a ∈ gs s, r ≤ k * a) : r ≤ k * nm s := by
  rcases hk.eq_or_lt with h0 | h0
  · obtain ⟨a, ha⟩ := gaugeSet_nonempty s
    have := h a ha
    rw [← h0, zero_mul] at this ⊢
    exact this
  · rw [← div_le_iff₀' h0]
    exact le_csInf (gaugeSet_nonempty s) fun a ha => (div_le_iff₀' h0).2 (h a ha)

theorem nm_add (s t : Lat q R) : nm (s + t) ≤ max (nm s) (nm t) := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  obtain ⟨a, ha, h1⟩ := exists_mem_gaugeSet_lt ((le_max_left _ _).trans_lt hr)
  obtain ⟨b, hb, h2⟩ := exists_mem_gaugeSet_lt ((le_max_right _ _).trans_lt hr)
  exact (gaugeNorm_le_of_mem (max_mem_gaugeSet_add ha hb)).trans (max_le h1.le h2.le)

theorem gaugeNorm_mul_le (s t : Lat q R) : nm (s * t) ≤ nm s * nm t := by
  refine le_mul_gaugeNorm (gaugeNorm_nonneg s) t fun b hb => ?_
  rw [mul_comm (nm s)]
  refine le_mul_gaugeNorm (nonneg_of_mem_gaugeSet hb) s fun a ha => gaugeNorm_le_of_mem ?_
  obtain ⟨c, x, rfl, rfl⟩ := ha
  obtain ⟨c', y, rfl, rfl⟩ := hb
  exact ⟨c * c', x * y, by rw [map_mul, smul_mul_smul_comm], by rw [norm_mul, mul_comm]⟩

theorem nm_smul (c : ℚ_[q]) (s : Lat q R) : nm (c • s) ≤ ‖c‖ * nm s := by
  refine le_mul_gaugeNorm (norm_nonneg _) s fun a ha => gaugeNorm_le_of_mem ?_
  obtain ⟨c', x, rfl, rfl⟩ := ha
  exact ⟨c * c', x, smul_smul _ _ _, norm_mul _ _⟩

theorem nm_neg (s : Lat q R) : nm (-s) ≤ nm s := by
  simpa using nm_smul (-1) s

def rs : RingSeminorm (Lat q R) where
  toFun := nm
  map_zero' := le_antisymm (gaugeNorm_le_of_mem zero_mem_gaugeSet_zero) (gaugeNorm_nonneg _)
  add_le' s t := (nm_add s t).trans (max_le_add_of_nonneg (gaugeNorm_nonneg _) (gaugeNorm_nonneg _))
  neg' s := le_antisymm (nm_neg s) (by simpa using nm_neg (-s))
  mul_le' := gaugeNorm_mul_le

instance : SeminormedCommRing (Lat q R) :=
  { (rs (q := q) (R := R)).toAddGroupSeminorm.toSeminormedAddCommGroup, (inferInstance : CommRing (Lat q R)) with
    norm_mul_le := gaugeNorm_mul_le }
instance : NormedAlgebra ℚ_[q] (Lat q R) :=
  { (inferInstance : Algebra ℚ_[q] (Lat q R)) with norm_smul_le := nm_smul }

theorem inc_inj (h : ∀ x : R, q * x = 0 → x = 0) : Function.Injective (inc q R) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  haveI : IsLocalizedModule (nonZeroDivisors ℤ_[q]) (TensorProduct.mk ℤ_[q] ℚ_[q] R 1) :=
    (isLocalizedModule_iff_isBaseChange _ ℚ_[q] _).2 (TensorProduct.isBaseChange _ _ _)
  obtain ⟨⟨c, hc⟩, h1⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ_[q]) (TensorProduct.mk ℤ_[q] ℚ_[q] R 1) (m := x)).1 hx
  have h2 : ∀ (m : ℕ) (y : R), (q : R) ^ m * y = 0 → y = 0 := by
    intro m
    induction m with
    | zero => intro y hy; simpa using hy
    | succ m ih => intro y hy; exact ih y (h _ (by rw [← hy]; ring))
  have h0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  change c • x = 0 at h1
  rw [PadicInt.unitCoeff_spec h0, mul_smul, ← Units.smul_def, smul_eq_zero_iff_eq, Algebra.smul_def, map_pow, map_natCast] at h1
  exact h2 _ _ h1

structure Cmp (q : ℕ) {R E : Type} [CommRing R] [NormedCommRing E] (ι : R →+* E) : Prop where
  tf : ∀ x : R, q * x = 0 → x = 0
  le : ∀ x, ‖ι x‖ ≤ 1
  lt : ∀ x, ‖ι x‖ < 1 → (q : R) ∣ x
  den : ∀ y : E, ‖y‖ ≤ 1 → ∀ ε > (0 : ℝ), ∃ x, ‖y - ι x‖ < ε

open UniformSpace in
theorem exists_cmp (h : ∀ x : R, q * x = 0 → x = 0) : ∃ (E : Type) (_ : NormedCommRing E) (_ : NormedAlgebra ℚ_[q] E)
    (_ : CompleteSpace E) (_ : IsUltrametricDist E) (ι : R →+* E), Cmp q ι := by
  letI : NormedCommRing (Completion (Lat q R)) :=
    { (inferInstance : NormedRing (Completion (Lat q R))) with mul_comm := mul_comm }
  have hq : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have um : ∀ x y : Completion (Lat q R), ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
    intro x y
    refine Completion.induction_on₂ x y (isClosed_le (by fun_prop) (by fun_prop)) fun a b => ?_
    rw [← Completion.coe_add, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe]
    exact nm_add a b
  have hn : ∀ x, ‖(Completion.coeRingHom.comp (inc q R)) x‖ = nm (inc q R x) := fun x => Completion.norm_coe _
  refine ⟨Completion (Lat q R), inferInstance, inferInstance, inferInstance,
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm um, Completion.coeRingHom.comp (inc q R), h, ?_, ?_, ?_⟩
  · intro x
    rw [hn]
    exact gaugeNorm_le_of_mem ⟨1, x, (one_smul _ _).symm, norm_one⟩
  · intro x hx
    rw [hn] at hx
    obtain ⟨_, ⟨c, y, h1, rfl⟩, h2⟩ := exists_mem_gaugeSet_lt hx
    let c' : ℤ_[q] := ⟨c, h2.le⟩
    obtain ⟨d, hd⟩ := (PadicInt.norm_lt_one_iff_dvd c').1 h2
    have h3 := inc_smul c' y
    have h4 := inc_inj h (h1.trans h3.symm)
    rw [h4, hd, mul_smul, Algebra.smul_def, map_natCast]
    exact dvd_mul_right _ _
  · intro y hy ε hε
    obtain ⟨s, hs⟩ := (Completion.denseRange_coe (α := Lat q R)).exists_dist_lt y (lt_min hε one_pos)
    rw [dist_eq_norm] at hs
    have h1 : nm s < q := by
      have := um (-(y - s)) y
      rw [norm_neg, show -(y - s) + y = s by ring, Completion.norm_coe] at this
      exact lt_of_le_of_lt this (max_lt ((hs.trans_le (min_le_right _ _)).trans hq) (hy.trans_lt hq))
    obtain ⟨_, ⟨c, x, rfl, rfl⟩, h2⟩ := exists_mem_gaugeSet_lt h1
    have h3 : ‖c‖ ≤ ‖(1 : ℚ_[q])‖ := by
      have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one c 0).2 (by simpa using h2)
      simpa using this
    obtain ⟨z, hz⟩ := smul_le h3 x
    rw [hz, one_smul] at hs
    exact ⟨z, hs.trans_le (min_le_left _ _)⟩

end MumfordTateTateForms.LG.LevelRing.M
