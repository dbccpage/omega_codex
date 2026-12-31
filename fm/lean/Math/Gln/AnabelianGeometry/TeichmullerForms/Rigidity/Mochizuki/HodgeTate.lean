import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.KummerClasses

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open Filter Topology Module Submodule

variable {p : ℕ} [hp : Fact p.Prime] {k C Ω B L : Type} [NormedField k] [IsUltrametricDist k] [IsAlgClosed k]
  [CharZero k] [NontriviallyNormedField C] [NormedAlgebra k C] [NormedAlgebra ℚ_[p] C] [Field Ω] [Algebra k Ω]
  [IsAlgClosed Ω] [NormedCommRing B] [CompleteSpace B] [IsUltrametricDist B] [NormOneClass B] [NormedAlgebra C B]
  [Algebra Ω B] [Algebra k B] [IsScalarTower k C B] [IsScalarTower k Ω B] [Field L] [Algebra k L]
  [IsFunctionField k L] [Algebra L Ω] [IsScalarTower k L Ω] [IsGalois L Ω] [Algebra L B] [IsScalarTower L Ω B]
  [MulSemiringAction Gal(Ω/L) B] [SMulDistribClass Gal(Ω/L) Ω B] [IsIsometricSMul Gal(Ω/L) B]
  (R : RootSystem p k)

structure RootSystem.Represents (f : ℕ → L) (β : Gal(Ω/L) → ℤ_[p]) : Prop where
  dvd_ord (n : ℕ) (v : Place k L) : (p : ℤ) ^ n ∣ v.ord (f n)
  norm_sub_le (n : ℕ) (γ : Gal(Ω/L)) : ‖R.kummer (algebraMap L Ω (f n)) γ - β γ‖ ≤ (p : ℝ)⁻¹ ^ n

variable {R} {f : ℕ → L} {β : Gal(Ω/L) → ℤ_[p]} {U : Subalgebra C B} {w : B}

theorem RootSystem.Represents.norm_cochain_sub_le (hf : R.Represents f β) (n : ℕ) (γ : Gal(Ω/L)) :
    ‖R.cochain C Ω B (f n) γ - padic C (β γ) • 1‖ ≤ (p : ℝ)⁻¹ ^ n := by
  rw [RootSystem.cochain, ← sub_smul, ← map_sub, norm_smul, norm_padic, norm_one, mul_one]
  exact hf.2 n γ

theorem RootSystem.Represents.isAlmostCoboundary (hf : R.Represents f β) {η : Gal(Ω/L) → B} {A K : ℝ}
    (hη : ∀ γ, ‖η γ‖ ≤ A) {a : ℕ → L} (ha : Tendsto (fun n => algebraMap L B (a n)) atTop (𝓝 w))
    {c : ℕ → Gal(Ω/L) → B} (hc : ∀ n γ, ‖c n γ‖ ≤ (p : ℝ)⁻¹ ^ n * K)
    (h : ∀ n, IsAlmostCoboundary U (R.cochain C Ω B (f n) - c n - a n • η)) :
    IsAlmostCoboundary U fun γ => padic C (β γ) • 1 - w * η γ := by
  have lim := ((tendsto_inv_prime_pow (p := p)).add ((tendsto_inv_prime_pow (p := p)).mul_const K)).add
    ((tendsto_iff_norm_sub_tendsto_zero.1 ha).mul_const A)
  simp only [zero_mul, add_zero] at lim
  refine .of_tendsto h lim fun n γ => le_of_eq_of_le (congrArg _ ?_) <| _root_.norm_sub_le_of_le
    (_root_.norm_sub_le_of_le (hf.norm_cochain_sub_le (C := C) n γ) (hc n γ)) (norm_mul_le_of_le le_rfl (hη γ))
  simp only [Pi.sub_apply, Pi.smul_apply]
  rw [Algebra.smul_def (a n)]
  ring

theorem span_image_le (Z : Submodule k L) [IsScalarTower k L B] {ι : Type} {z : ι → L} (h : Z ≤ span k (Set.range z)) :
    span C (algebraMap L B '' Z) ≤ span C (Set.range fun i => algebraMap L B (z i)) := by
  refine span_le.2 (Set.image_subset_iff.2 fun x hx => span_le_restrictScalars k C _ ?_)
  simpa [← Set.range_comp'] using apply_mem_span_image_of_mem_span (IsScalarTower.toAlgHom k L B).toLinearMap (h hx)

theorem finite_span_polar [IsScalarTower k L B] {t r : L} [IsParameter k t] (pencil : IsCanonicalPencil k t r) :
    FiniteDimensional C (span C (algebraMap L B '' polar k t)) ∧
      finrank C (span C (algebraMap L B '' polar k t)) ≤ genus k L := by
  have : FiniteDimensional k (polar k t) := by rw [polar_eq_sections]; infer_instance
  obtain ⟨z, -, hz, -⟩ := @exists_fun_fin_finrank_span_eq k L _ _ _ (polar k t) (by rwa [span_eq])
  have le := span_image_le (C := C) (B := B) (polar k t) (hz.trans (span_eq _)).ge
  have := FiniteDimensional.span_of_finite C (Set.finite_range fun i => algebraMap L B (z i))
  exact ⟨finiteDimensional_of_le le, (finrank_mono le).trans
    ((finrank_range_le_card _).trans (by rw [Fintype.card_fin, span_eq, pencil.finrank_polar]))⟩

namespace IsCompletion
variable {t r : L} [IsParameter k t] (h : IsCompletion k (algebraMap L Ω t) B) (pencil : IsCanonicalPencil k t r)
include h pencil

variable (C) in
theorem exists_tendsto_dlog (hf : R.Represents f β) :
    ∃ w, Tendsto (fun n => algebraMap L B (dlog k t r (f n))) atTop (𝓝 w) ∧ ∃ x : B, ∀ γ, γ • x - x =
      padic C (β γ) • 1 - padic C (R.kummer (algebraMap L Ω t) γ) • (algebraMap L B (t / r) * w) := by
  obtain ⟨K, -, tate⟩ := h.tate C R
  have kummer n := h.isAlmostCoboundary_kummer (C := C) R pencil (f n)
  have lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)
  have pos : 0 < (p : ℝ)⁻¹ := by simp [hp.out.pos]
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric _ K lt
    (f := fun n => algebraMap L B (t / r * dlog k t r (f n))) fun n => by
      rw [dist_eq_norm, ← map_sub]
      refine (((kummer (n + 1)).add ((kummer n).mul (w := -1) trivial (by simp))).exists_norm_le (pow_pos pos n)
        fun γ => ?_).elim fun x hx => tate _ x _ (pow_pos pos n) (conj_level · _) hx.2
      convert norm_sub_le_of_le ((hf.norm_cochain_sub_le (C := C) (B := B) (n + 1) γ).trans
        (pow_le_pow_of_le_one pos.le lt.le n.le_succ)) (hf.norm_cochain_sub_le (C := C) n γ) using 2
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, RootSystem.cochain, map_sub]
      simp only [Algebra.smul_def]
      ring
  have ne := div_ne_zero (IsParameter.ne_zero k t) pencil.ne_zero
  refine ⟨_, (hw.const_mul (algebraMap L B (t / r)⁻¹)).congr fun n => by rw [← map_mul, inv_mul_cancel_left₀ ne], ?_⟩
  obtain ⟨K, -, ax⟩ := h.exists_level_near (norm_prime_lt_one p k C)
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ne]
  simpa [RootSystem.cochain] using (hf.isAlmostCoboundary (η := R.cochain C Ω B t) (A := 1) (K := 0) (c := 0)
    (by simp [RootSystem.cochain, norm_smul, PadicInt.norm_le_one]) hw (by simp) (by simpa using kummer)).exists_eq
    fun x δ hδ hx => (ax x δ hδ hx).elim fun y hy => ⟨_, (conj_level · y), hy⟩

variable (R) in
theorem exists_inside (hU : ∀ x ∈ inside k (algebraMap L Ω t), algebraMap Ω B x ∈ U) :
    ∃ η : Gal(Ω/L) → B, ∀ f β w, R.Represents f β → Tendsto (fun n => algebraMap L B (dlog k t r (f n))) atTop (𝓝 w) →
      IsAlmostCoboundary U (fun γ => padic C (β γ) • 1 - w * η γ) ∧
      ∃ a : ℕ → L, (∀ n, a n ∈ inside k t) ∧ Tendsto (fun n => algebraMap L B (a n)) atTop (𝓝 w) := by
  obtain ⟨η, A, K, hη, near⟩ := h.exists_regular_near R pencil hU
  refine ⟨η, fun f β w hf hw => ?_⟩
  choose a mem ha c hc small using fun n => near n _ (hf.1 n)
  have lim : Tendsto (fun n => algebraMap L B (a n)) atTop (𝓝 w) := by
    simpa using hw.sub (squeeze_zero_norm ha (zero_mul K ▸ tendsto_inv_prime_pow.mul_const K))
  exact ⟨hf.isAlmostCoboundary hη lim small hc, a, mem, lim⟩

variable [CompleteSpace C] (hC : DenseRange (algebraMap k C))

variable (R) in
theorem exists_sides : ∃ η η' : Gal(Ω/L) → B, ∀ f β w, R.Represents f β →
    Tendsto (fun n => algebraMap L B (dlog k t r (f n))) atTop (𝓝 w) → w ∈ span C (algebraMap L B '' polar k t) ∧
      IsAlmostCoboundary (completed B hC (inside k (algebraMap L Ω t))) (fun γ => padic C (β γ) • 1 - w * η γ) ∧
      IsAlmostCoboundary (completed B hC (outside k (algebraMap L Ω t))) fun γ => padic C (β γ) • 1 - w * η' γ := by
  have := IsScalarTower.to₁₂₄ k L Ω B
  have t0 := IsParameter.ne_zero k t
  obtain ⟨η, h₁⟩ := h.exists_inside R pencil (U := completed B hC _) fun _ => algebraMap_mem_completed
  obtain ⟨η', h₂⟩ := exists_inside R (Ω := Ω) (by simpa using h.inv) pencil.inv
    (U := completed B hC (outside k (algebraMap L Ω t))) fun x hx =>
      algebraMap_mem_completed (regular_antitone Metric.ball_subset_closedBall (by simpa using hx))
  refine ⟨η, (algebraMap L B t⁻¹ * η' ·), fun f β w hf hw => ?_⟩
  obtain ⟨h₁, a, ha, galoisLimitsAndTwists_holds⟩ := h₁ f β w hf hw
  obtain ⟨h₂, b, hb, limb⟩ := h₂ f β _ hf <| (hw.mul_const (algebraMap L B t⁻¹)).congr fun n => by
    rw [← map_mul, dlog, dlog, ← derivative_mul_derivative pencil.inv.transcendental t, Derivation.leibniz_inv,
      derivative_parameter, smul_eq_mul]
    congr 1
    ring
  refine ⟨?_, h₁, by simpa only [mul_assoc] using h₂⟩
  obtain ⟨K, -, near⟩ := exists_polar_near k t
  choose y hy near using fun n => near _ (ha n) _ (regular_antitone Metric.ball_subset_closedBall (hb n))
  simp only [← h.norm_level, map_sub, map_mul] at near
  have := (finite_span_polar (C := C) (B := B) pencil).1
  refine (closed_of_finiteDimensional _).mem_of_tendsto (b := atTop) ?_ (.of_forall fun n => subset_span ⟨_, hy n, rfl⟩)
  have lim := (galoisLimitsAndTwists_holds.sub (limb.const_mul (algebraMap L B t))).norm.const_mul K
  rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ t0] at lim
  simpa using galoisLimitsAndTwists_holds.sub (squeeze_zero_norm near (by simpa using lim))

theorem hodgeTate [SMulCommClass Gal(Ω/L) C B] {β : Fin (2 * genus k L) → Gal(Ω/L) → ℤ_[p]}
    (independent : LinearIndependent C fun i γ => padic C (β i γ)) {f : _ → ℕ → L} {w : _ → B}
    (hf : ∀ i, R.Represents (f i) (β i))
    (hw : ∀ i, Tendsto (fun n => algebraMap L B (dlog k t r (f i n))) atTop (𝓝 (w i))) :
    letI S := splittings Gal(Ω/L) (completed B hC (inside k (algebraMap L Ω t)))
      (completed B hC (outside k (algebraMap L Ω t)))
    span C (Set.range w) = span C (algebraMap L B '' polar k t) ∧ 
      (∀ φ, ∃ c : _ → C, (algebraMap L B φ, ∑ i, c i • fun γ => padic C (β i γ)) ∈ S) ∧
      ∀ c : _ → C, ∑ i, c i • w i = 0 →
        c ∈ span C {c : _ → C | ∃ φ, (algebraMap L B φ, ∑ i, c i • fun γ => padic C (β i γ)) ∈ S} := by
  have := IsScalarTower.to₁₂₄ k L Ω B
  obtain ⟨η, η', sides⟩ := h.exists_sides R pencil hC
  choose hol h₁ h₂ using fun i => sides _ _ _ (hf i) (hw i)
  obtain ⟨_, rank⟩ := finite_span_polar (C := C) (B := B) pencil
  let χ := Fintype.linearCombination C fun i γ => padic C (β i γ)
  let T := Fintype.linearCombination C w
  have inj : Function.Injective χ := independent.fintypeLinearCombination_injective
  have le : span C (Set.range w) ≤ span C (algebraMap L B '' polar k t) := span_le.2 (Set.range_subset_iff.2 hol)
  have total : finrank C (span C (Set.range w)) + finrank C (T.ker.map χ) = 2 * genus k L := by
    rw [← (T.ker.equivMapOfInjective χ inj).finrank_eq, ← Fintype.range_linearCombination,
      T.finrank_range_add_finrank_ker, finrank_fin_fun]
  obtain ⟨z, hz⟩ := exists_complement k t
  let Z := span C (Set.range fun i => algebraMap L B (z i))
  have : FiniteDimensional C Z := .span_of_finite C (Set.finite_range _)
  have rankZ : finrank C Z ≤ genus k L := (finrank_range_le_card _).trans (by simp)
  have up {t x : L} [IsParameter k t] {S} (hx : x ∈ regular k t S) :
      algebraMap L B x ∈ completed B hC (regular k (algebraMap L Ω t) S) :=
    IsScalarTower.algebraMap_apply L Ω B x ▸ algebraMap_mem_completed ((map_mem_regular_iff (algebraMap L Ω) (.refl k)
      (fun c => (IsScalarTower.algebraMap_apply ..).symm) fun _ => .rfl).2 hx)
  have decompose (φ : L) : ∃ u ∈ completed B hC (inside k (algebraMap L Ω t)),
      ∃ v ∈ completed B hC (outside k (algebraMap L Ω t)), ∃ z ∈ Z,
        (∀ γ : Gal(Ω/L), γ • u = u) ∧ algebraMap L B φ = u + v + z := by
    obtain ⟨_, hx, y, hy, rfl⟩ := mem_sup.1 (hz.ge (mem_top (x := φ)))
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.1 hx
    exact ⟨_, up hu, algebraMap L B v, by simpa using up hv, _, span_image_le _ le_rfl (subset_span ⟨y, hy, rfl⟩),
      (conj_level · u), by simp⟩
  have kernel {U : Subalgebra C B} {η : Gal(Ω/L) → B}
      (h : ∀ i, IsAlmostCoboundary U fun γ => padic C (β i γ) • 1 - w i * η γ) (c) (hc : ∑ i, c i • w i = 0) :
      IsAlmostCoboundary U (χ c · • 1) := by
    refine (Finset.univ.sum_induction _ _ (fun _ _ => IsAlmostCoboundary.add) .zero fun i _ => (h i).smul (c i)).congr
      fun γ => ?_
    simpa [χ, Fintype.linearCombination_apply, smul_sub, Finset.sum_smul, mul_smul, Finset.sum_mul] using
      congrArg (· * η γ) hc
  obtain ⟨K, -, ax⟩ := h.exists_level_near (norm_prime_lt_one p k C)
  obtain ⟨ι, range, split⟩ := (h.isConnectedPair hC (norm_prime_lt_one p k C)).exists_splitting
    (Z := Z) (F := T.ker.map χ) (K := K) (fun _ _ => smul_mem_completed (by simp))
    (fun _ _ => smul_mem_completed (by simp))
    (fun γ x hx => by
      obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun C).1 hx
      simp [Finset.smul_sum, smul_comm γ (_ : C), conj_level])
    (fun x δ hδ hx => by
      obtain ⟨φ, hφ⟩ := ax x δ hδ hx
      obtain ⟨u, hu, v, hv, z, hz, inv, e⟩ := decompose φ
      exact ⟨u, hu, v, hv, z, hz, inv, e ▸ hφ⟩)
    (by rintro _ ⟨c, hc, rfl⟩; exact ⟨kernel h₁ c hc, kernel h₂ c hc⟩) (by have := finrank_mono le; omega)
  refine ⟨eq_of_le_of_finrank_le le (by have := range ▸ ι.finrank_range_le; omega), fun φ => ?_, fun c hc => ?_⟩
  · obtain ⟨u, hu, v, hv, z, hz, inv, e⟩ := decompose φ
    obtain ⟨c, -, hc⟩ := range.le ⟨⟨z, hz⟩, rfl⟩
    have := (Submodule.add_mem_iff_left (x := (u + v, 0)) _ (split ⟨z, hz⟩)).2 ⟨u, hu, by simpa, by simp [inv]⟩
    exact ⟨c, by rwa [Prod.mk_add_mk, zero_add, ← e, ← hc] at this⟩
  rw [← comap_map_eq_of_injective inj (span C _), Submodule.mem_comap]
  refine SetLike.le_def.1 ?_ (range.ge ⟨c, hc, rfl⟩)
  rw [LinearMap.range_eq_map, ← span_span_coe_preimage, map_span_le]
  rintro y ⟨i, hi⟩
  obtain ⟨c, -, e⟩ := range.le ⟨y, rfl⟩
  exact ⟨c, subset_span ⟨z i, by have := split y; rwa [← e, ← hi] at this⟩, e⟩

end IsCompletion

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
