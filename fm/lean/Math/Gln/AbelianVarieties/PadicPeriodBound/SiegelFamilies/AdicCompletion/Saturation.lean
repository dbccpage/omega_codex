import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.AdicCompletion.Extension

open Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.M
variable {q : ℕ} [Fact q.Prime]

theorem nsq {W : Type} [NormedAddCommGroup W] [NormedSpace ℚ_[q] W] (m : ℕ) (x : W) : ‖q ^ m • x‖ = (q : ℝ)⁻¹ ^ m * ‖x‖ := by
  rw [← Nat.cast_smul_eq_nsmul ℚ_[q], norm_smul, Nat.cast_pow, norm_pow, Padic.norm_p]

theorem approx {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℚ_[q] W] [NormedAddCommGroup W'] [NormedSpace ℚ_[q] W']
    [CompleteSpace W'] (U : AddSubgroup W') (hU : IsClosed (U : Set W')) (hb : ∀ u ∈ U, ‖u‖ ≤ 1) (ψ : W' →+ W) (hψ : Continuous ψ)
    (S : Set W) (hS : ∀ x ∈ S, ‖x‖ ≤ 1) (st : ∀ x ∈ S, ∃ u ∈ U, ∃ y ∈ S, x = ψ u + q • y) (x : W) (hx : x ∈ S) : ∃ u ∈ U, x = ψ u := by
  choose! uu h1 nx h2 h3 using st
  have h4 : ∀ m, nx^[m] x ∈ S := fun m => by
    induction m with
    | zero => exact hx
    | succ m ih => rw [Function.iterate_succ_apply']; exact h2 _ ih
  have h5 : ∀ m, x = ψ (∑ k ∈ Finset.range m, q ^ k • uu (nx^[k] x)) + q ^ m • nx^[m] x := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, map_add, map_nsmul, Function.iterate_succ_apply', pow_succ, mul_smul, add_assoc, ← smul_add, ← h3 _ (h4 m)]
      exact ih
  have h6 : Summable fun k => q ^ k • uu (nx^[k] x) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (qi0 (q := q)).le qi1) fun k => by
      rw [nsq]; exact mul_le_of_le_one_right (pow_nonneg qi0.le _) (hb _ (h1 _ (h4 k)))
  have h7 := h6.hasSum.tendsto_sum_nat
  refine ⟨_, hU.mem_of_tendsto h7 (Eventually.of_forall fun m => U.sum_mem fun k _ => U.nsmul_mem (h1 _ (h4 k)) _), ?_⟩
  have h8 : Tendsto (fun m => q ^ m • nx^[m] x) atTop (𝓝 0) :=
    squeeze_zero_norm (fun m => by rw [nsq]; exact mul_le_of_le_one_right (pow_nonneg qi0.le _) (hS _ (h4 m)))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (qi0 (q := q)).le qi1)
  have h9 := ((hψ.tendsto _).comp h7).add h8
  rw [add_zero] at h9
  exact tendsto_nhds_unique (tendsto_const_nhds.congr h5) h9

theorem approx0 {W : Type} [NormedAddCommGroup W] [NormedSpace ℚ_[q] W] [CompleteSpace W]
    (S : Set W) (hS : ∀ x ∈ S, ‖x‖ ≤ 1) (st : ∀ x ∈ S, ∃ y ∈ S, x = q • y) (x : W) (hx : x ∈ S) : x = 0 := by
  obtain ⟨u, -, hu⟩ := approx (q := q) (W' := W) ⊥ (by simp) (by simp) 0 continuous_const S hS
    (fun x hx => ⟨0, by simp, by simpa using st x hx⟩) x hx
  exact hu

variable {E : Type} [NormedCommRing E] [NormedAlgebra ℚ_[q] E]
def Sat (q : ℕ) (S : Subring E) : Prop := IsClosed (S : Set E) ∧ (∀ x ∈ S, ‖x‖ ≤ 1) ∧ ∀ x : E, ‖x‖ ≤ 1 → q * x ∈ S → x ∈ S
def AdicSubringCondition (q : ℕ) (S : Subring E) : Prop := (∀ x ∈ S, ‖x‖ ≤ 1) ∧ ∀ x ∈ S, ‖x‖ < 1 → ∃ y ∈ S, x = q * y

theorem Sat.div {S : Subring E} (h : Sat q S) (hd : Dis q E) {x : E} (hx : x ∈ S) (h1 : ‖x‖ < 1) : ∃ y ∈ S, x = q * y := by
  obtain ⟨y, hy, rfl⟩ := hd.div h1
  exact ⟨y, h.2.2 y hy hx, rfl⟩

theorem Sat.divp {S : Subring E} (h : Sat q S) (hd : Dis q E) (m : ℕ) (x : S) (h1 : ‖(x : E)‖ ≤ (q : ℝ)⁻¹ ^ m) : (q : S) ^ m ∣ x :=
  dvd_pow_of S.subtype (fun y hy => by
    obtain ⟨z, hz, h2⟩ := h.div hd y.2 hy
    exact ⟨⟨z, hz⟩, Subtype.ext (by simpa using h2)⟩) m x h1

omit [NormedAlgebra ℚ_[q] E] in
theorem near_of_cl {S : Subring E} {x : E} (hx : x ∈ S.topologicalClosure) {ε : ℝ} (hε : 0 < ε) : ∃ y ∈ S, ‖x - y‖ < ε := by
  obtain ⟨y, hy, h⟩ := Metric.mem_closure_iff.1 hx ε hε
  exact ⟨y, hy, by rwa [dist_eq_norm] at h⟩
omit [NormedAlgebra ℚ_[q] E] in
theorem cl_of_near {S : Subring E} {x : E} (h : ∀ ε > (0 : ℝ), ∃ y ∈ S, ‖x - y‖ < ε) : x ∈ S.topologicalClosure :=
  Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨y, hy, h⟩ := h ε hε
    exact ⟨y, hy, by rwa [dist_eq_norm]⟩

theorem smod_iff {T : Type} [CommRing T] (a x y : T) (n : ℕ) :
    x ≡ y [SMOD (Ideal.span {a} ^ n • ⊤ : Submodule T T)] ↔ a ^ n ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem le_of_dvd {T : Type} [CommRing T] (τ : T →+* E) (h1 : ∀ x, ‖τ x‖ ≤ 1) {m : ℕ} {x : T} (hx : (q : T) ^ m ∣ x) : ‖τ x‖ ≤ (q : ℝ)⁻¹ ^ m := by
  obtain ⟨z, rfl⟩ := hx
  rw [map_mul, map_pow, map_natCast, norm_natCast_pow_mul₂]
  exact mul_le_of_le_one_right (pow_nonneg qi0.le _) (h1 z)

theorem injective_of_isAdicComplete {T : Type} [CommRing T] (τ : T →+* E) (h : ∀ x, ‖τ x‖ < 1 → (q : T) ∣ x)
    [IsAdicComplete (Ideal.span {(q : T)}) T] : Function.Injective τ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine IsHausdorff.haus' (I := Ideal.span {(q : T)}) x fun n => (smod_iff _ _ _ _).2 ?_
  rw [sub_zero]
  exact dvd_pow_of τ h n x (by rw [hx, norm_zero]; exact pow_nonneg qi0.le _)

theorem eq_of_le_pow {x y : E} (h : ∀ m : ℕ, ‖x - y‖ ≤ (q : ℝ)⁻¹ ^ m) : x = y := by
  by_contra h1
  obtain ⟨m, hm⟩ := pow_small q (norm_pos_iff.2 (sub_ne_zero.2 h1))
  exact absurd (h m) (not_le.2 hm)

variable [IsUltrametricDist E]
omit [NormedAlgebra ℚ_[q] E] in
theorem ultrametric_norm_sub_le₉ {x y : E} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]; exact ultrametric_norm_add_le₁₀ hx (by rwa [norm_neg])
omit [NormedAlgebra ℚ_[q] E] in
theorem ultrametric_norm_sub_lt₇ {x y : E} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x - y‖ < r := by
  rw [sub_eq_add_neg]; exact ultrametric_norm_add_lt₉ hx (by rwa [norm_neg])

theorem AdicSubringCondition.sat {S : Subring E} (h : AdicSubringCondition q S) : Sat q S.topologicalClosure := by
  refine ⟨S.isClosed_topologicalClosure, fun x hx => ?_, fun x hx h1 => cl_of_near fun ε hε => ?_⟩
  · obtain ⟨y, hy, h2⟩ := near_of_cl hx one_pos
    simpa using ultrametric_norm_add_le₁₀ h2.le (h.1 y hy)
  · obtain ⟨y, hy, h2⟩ := near_of_cl h1 (lt_min one_pos (mul_pos (qi0 (q := q)) hε))
    obtain ⟨z, hz, rfl⟩ := h.2 y hy (by simpa using ultrametric_norm_sub_lt₇ (norm_prime_mul_lt_one (q := q) hx) (h2.trans_le (min_le_left _ _)))
    rw [← mul_sub, nq] at h2
    exact ⟨z, hz, lt_of_mul_lt_mul_left (h2.trans_le (min_le_right _ _)) qi0.le⟩

theorem range_closed_of_isAdicComplete {T : Type} [CommRing T] (τ : T →+* E) (h1 : ∀ x, ‖τ x‖ ≤ 1) (h : ∀ x, ‖τ x‖ < 1 → (q : T) ∣ x)
    [IsAdicComplete (Ideal.span {(q : T)}) T] : τ.range.topologicalClosure = τ.range := by
  refine le_antisymm (fun x hx => ?_) (Subring.le_topologicalClosure _)
  have h2 : ∀ m : ℕ, ∃ t, ‖x - τ t‖ ≤ (q : ℝ)⁻¹ ^ m := fun m => by
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := near_of_cl hx (pow_pos (qi0 (q := q)) m)
    exact ⟨t, ht.le⟩
  choose t ht using h2
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {(q : T)}) t fun {m n} hmn => (smod_iff _ _ _ _).2 (dvd_pow_of τ h m _ (by
    have := ultrametric_norm_sub_le₉ ((ht n).trans (pow_le_pow_of_le_one qi0.le qi1.le hmn)) (ht m)
    rwa [sub_sub_sub_cancel_left, ← map_sub] at this))
  refine ⟨L, (eq_of_le_pow (q := q) fun m => ?_).symm⟩
  have := ultrametric_norm_add_le₁₀ (ht m) (le_of_dvd τ h1 ((smod_iff _ _ _ _).1 (hL m)))
  rwa [map_sub, sub_add_sub_cancel] at this

omit [IsUltrametricDist E] in
theorem Sat.isAdicComplete_of_saturated [CompleteSpace E] {S : Subring E} (h : Sat q S) (hd : Dis q E) : IsAdicComplete (Ideal.span {(q : S)}) S := by
  have h1 : ∀ x : S, ‖S.subtype x‖ ≤ 1 := fun x => h.2.1 x x.2
  refine { haus' := fun x hx => Subtype.ext (eq_of_le_pow (q := q) fun m => ?_), prec' := fun f hf => ?_ }
  · exact le_of_dvd S.subtype h1 ((smod_iff _ _ _ _).1 (hx m))
  · have h2 : ∀ m n, m ≤ n → ‖(f m : E) - f n‖ ≤ (q : ℝ)⁻¹ ^ m := fun m n hmn => le_of_dvd S.subtype h1 ((smod_iff _ _ _ _).1 (hf hmn))
    have h3 : CauchySeq fun m => (f m : E) :=
      cauchySeq_of_le_geometric (q : ℝ)⁻¹ 1 qi1 fun m => by rw [dist_eq_norm, one_mul]; exact h2 _ _ m.le_succ
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete h3
    refine ⟨⟨L, h.1.mem_of_tendsto hL (Eventually.of_forall fun m => (f m).2)⟩, fun m => (smod_iff _ _ _ _).2 (h.divp hd m _ ?_)⟩
    exact le_of_tendsto ((hL.const_sub (f m : E)).norm) (eventually_atTop.2 ⟨m, fun n hn => h2 m n hn⟩)

def ball (h : ‖(1 : E)‖ ≤ 1) : Subring E where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := h
  neg_mem' := by simp
  add_mem' := ultrametric_norm_add_le₁₀
  mul_mem' hx hy := (norm_mul_le _ _).trans (mul_le_one₀ hx (norm_nonneg _) hy)
def cb (E : Type) [NormedCommRing E] [IsUltrametricDist E] (r : ℝ) (h : 0 ≤ r) : AddSubgroup E where
  carrier := {x | ‖x‖ ≤ r}
  zero_mem' := by simpa using h
  neg_mem' := by simp
  add_mem' := ultrametric_norm_add_le₁₀
def ob (E : Type) [NormedCommRing E] [IsUltrametricDist E] : AddSubgroup E where
  carrier := {x | ‖x‖ < 1}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' := ultrametric_norm_add_lt₉

omit [NormedAlgebra ℚ_[q] E] [IsUltrametricDist E] in
theorem mul_lt1 {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ < 1 :=
  (norm_mul_le _ _).trans_lt (lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hy) hx)
omit [NormedAlgebra ℚ_[q] E] [IsUltrametricDist E] in
theorem mul_le1 {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 :=
  (norm_mul_le _ _).trans (mul_le_one₀ hx (norm_nonneg _) hy)

omit [NormedAlgebra ℚ_[q] E] in
theorem unit_near [CompleteSpace E] (h1 : ‖(1 : E)‖ ≤ 1) {x y v : E} (hv : ‖v‖ ≤ 1) (h : v * y = 1) (hx : ‖x - y‖ < 1) :
    ∃ w, ‖w‖ ≤ 1 ∧ w * x = 1 := by
  have h2 : ‖-((x - y) * v)‖ < 1 := by rw [norm_neg]; exact mul_lt1 hx hv
  obtain ⟨w, hw⟩ := (Units.oneSub _ h2).isUnit.exists_left_inv
  rw [Units.val_oneSub] at hw
  have h3 : ‖w‖ ≤ 1 := by
    by_contra h4
    rw [not_le] at h4
    have h5 : w = 1 + w * -((x - y) * v) := by linear_combination hw
    have h6 : ‖w * -((x - y) * v)‖ < ‖w‖ := (norm_mul_le _ _).trans_lt (mul_lt_of_lt_one_right (one_pos.trans h4) h2)
    have := ultrametric_norm_add_lt₉ (h1.trans_lt h4) h6
    rw [← h5] at this
    exact lt_irrefl _ this
  exact ⟨w * v, mul_le1 h3 hv, by linear_combination hw + w * h⟩

theorem nonempty_padicInt_ringHom₂ (Λ : Type) [CommRing Λ] [IsAdicComplete (Ideal.span {(q : Λ)}) Λ] : Nonempty (ℤ_[q] →+* Λ) := by
  have h : ∀ n, Nonempty (ZMod (q ^ n) →+* Λ ⧸ Ideal.span {(q : Λ)} ^ n) := fun n => by
    refine ⟨ZMod.castHom (m := ringChar (Λ ⧸ Ideal.span {(q : Λ)} ^ n)) (ringChar.dvd ?_) _⟩
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow]
    exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n
  refine ⟨IsAdicComplete.liftRingHom (Ideal.span {(q : Λ)}) (fun n => (h n).some.comp (PadicInt.toZModPow n)) fun {m n} hle => ?_⟩
  rw [← PadicInt.zmod_cast_comp_toZModPow m n hle, ← RingHom.comp_assoc, ← RingHom.comp_assoc]
  congr 1
  exact RingHom.ext_zmod _ _

end MumfordTateTateForms.LG.LevelRing.M
