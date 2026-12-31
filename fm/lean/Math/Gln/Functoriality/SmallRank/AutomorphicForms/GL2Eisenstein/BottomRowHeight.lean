import Mathlib
section
open Matrix Complex
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BottomRowHeight
def q2 (A : GL (Fin 2) ℂ) : ℝ := normSq (A.val 1 0) + normSq (A.val 1 1)
def lc (A : GL (Fin 2) ℂ) : ℝ := Real.log (normSq A.val.det) / 2 - Real.log (q2 A)
theorem q2_pos (A : GL (Fin 2) ℂ) : 0 < q2 A := by
  by_contra h
  have n1 := normSq_nonneg (A.val 1 0)
  have n2 := normSq_nonneg (A.val 1 1)
  have h1 : normSq (A.val 1 0) = 0 := by unfold q2 at h; linarith
  have h2 : normSq (A.val 1 1) = 0 := by unfold q2 at h; linarith
  have e1 := normSq_eq_zero.1 h1
  have e2 := normSq_eq_zero.1 h2
  exact det_ne A (by rw [Matrix.det_fin_two, e1, e2]; simp)
where det_ne (A : GL (Fin 2) ℂ) : A.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero
theorem normSq_det_ne_zero₂ (A : GL (Fin 2) ℂ) : normSq A.val.det ≠ 0 :=
  (normSq_pos.2 ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero).ne'
theorem lc_up (B A : GL (Fin 2) ℂ) (h : B.val 1 0 = 0) :
    lc (B * A) = Real.log (normSq (B.val 0 0)) / 2 - Real.log (normSq (B.val 1 1)) / 2 + lc A := by
  have dB := normSq_det_ne_zero₂ B
  rw [Matrix.det_fin_two, h, mul_zero, sub_zero, map_mul] at dB
  have n0 := left_ne_zero_of_mul dB
  have n1 := right_ne_zero_of_mul dB
  have r : ∀ j, (B * A).val 1 j = B.val 1 1 * A.val 1 j := fun j => by
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h]
  have e : q2 (B * A) = normSq (B.val 1 1) * q2 A := by
    simp only [q2, r, map_mul]; ring
  have d : (B * A).val.det = B.val 0 0 * B.val 1 1 * A.val.det := by
    rw [Units.val_mul, Matrix.det_mul, Matrix.det_fin_two B.val, h]; simp
  simp only [lc, e, d, map_mul]
  rw [Real.log_mul (mul_ne_zero n0 n1) (normSq_det_ne_zero₂ A), Real.log_mul n0 n1, Real.log_mul n1 (q2_pos A).ne']
  ring
theorem lc_eq (B A : GL (Fin 2) ℂ) (h : B.val 1 0 = 0) (h' : B.val 0 0 = B.val 1 1) : lc (B * A) = lc A := by
  rw [lc_up B A h, h']; ring
theorem lc_k (A k : GL (Fin 2) ℂ) (hk : k.valᴴ * k.val = 1) : lc (A * k) = lc A := by
  have hk' : k.val * k.valᴴ = 1 := mul_eq_one_comm.1 hk
  have dk : normSq k.val.det = 1 := by
    have := congrArg Matrix.det hk
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at this
    have e : ((normSq k.val.det : ℝ) : ℂ) = 1 := by
      rw [normSq_eq_conj_mul_self]; exact this
    exact_mod_cast e
  have c := fun i j => congrFun (congrFun hk' i) j
  have h00 := c 0 0
  have h01 := c 0 1
  have h10 := c 1 0
  have h11 := c 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply_eq, star_def] at h00 h01 h10 h11
  simp only [Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by simp), Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by simp)] at h01 h10
  have e : q2 (A * k) = q2 A := by
    have r : ∀ j, (A * k).val 1 j = A.val 1 0 * k.val 0 j + A.val 1 1 * k.val 1 j := fun j => by
      simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have : ((q2 (A * k) : ℝ) : ℂ) = ((q2 A : ℝ) : ℂ) := by
      simp only [q2, r, ofReal_add, normSq_eq_conj_mul_self, map_add, map_mul]
      linear_combination (A.val 1 0 * conj (A.val 1 0)) * h00 + (A.val 1 1 * conj (A.val 1 1)) * h11 +
        (conj (A.val 1 0) * A.val 1 1) * h10 + (A.val 1 0 * conj (A.val 1 1)) * h01
    exact_mod_cast this
  simp only [lc, e, Units.val_mul, Matrix.det_mul, map_mul, dk, mul_one]
end BottomRowHeight
end LocallySymmetricDeRham
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BottomRowHeight
variable {F : Type} [NormedField F]
def rw2 (A : GL (Fin 2) F) : ℝ := max ‖A.val 1 0‖ ‖A.val 1 1‖
def lv (A : GL (Fin 2) F) : ℝ := Real.log ‖A.val.det‖ - 2 * Real.log (rw2 A)
theorem det_ne (A : GL (Fin 2) F) : A.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero
theorem bottomRowNorm_pos (A : GL (Fin 2) F) : 0 < rw2 A := by
  by_contra h
  have h1 : ‖A.val 1 0‖ ≤ 0 := (le_max_left _ _).trans (not_lt.1 h)
  have h2 : ‖A.val 1 1‖ ≤ 0 := (le_max_right _ _).trans (not_lt.1 h)
  have e1 : A.val 1 0 = 0 := norm_le_zero_iff.1 h1
  have e2 : A.val 1 1 = 0 := norm_le_zero_iff.1 h2
  exact det_ne A (by rw [Matrix.det_fin_two, e1, e2]; simp)
theorem mul_bottomRow_of_upperTriangular (B A : GL (Fin 2) F) (h : B.val 1 0 = 0) (j) : (B * A).val 1 j = B.val 1 1 * A.val 1 j := by
  simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h]
theorem b11 (B : GL (Fin 2) F) (h : B.val 1 0 = 0) : B.val 1 1 ≠ 0 := fun e =>
  det_ne B (by rw [Matrix.det_fin_two, h, e]; simp)
theorem b00 (B : GL (Fin 2) F) (h : B.val 1 0 = 0) : B.val 0 0 ≠ 0 := fun e =>
  det_ne B (by rw [Matrix.det_fin_two, h, e]; simp)
theorem logHeight_upperTriangular_mul (B A : GL (Fin 2) F) (h : B.val 1 0 = 0) :
    lv (B * A) = Real.log ‖B.val 0 0‖ - Real.log ‖B.val 1 1‖ + lv A := by
  have n1 : ‖B.val 1 1‖ ≠ 0 := norm_ne_zero_iff.2 (b11 B h)
  have n0 : ‖B.val 0 0‖ ≠ 0 := norm_ne_zero_iff.2 (b00 B h)
  have e : rw2 (B * A) = ‖B.val 1 1‖ * rw2 A := by
    simp only [rw2, mul_bottomRow_of_upperTriangular B A h, norm_mul]
    rw [mul_max_of_nonneg _ _ (norm_nonneg _)]
  have d : (B * A).val.det = B.val 0 0 * B.val 1 1 * A.val.det := by
    rw [Units.val_mul, Matrix.det_mul, Matrix.det_fin_two B.val, h]; simp
  simp only [lv, e, d, norm_mul]
  rw [Real.log_mul (mul_ne_zero n0 n1) (norm_ne_zero_iff.2 (det_ne A)), Real.log_mul n0 n1,
    Real.log_mul n1 (bottomRowNorm_pos A).ne']
  ring
theorem logHeight_mul_of_diag_eq (B A : GL (Fin 2) F) (h : B.val 1 0 = 0) (h' : B.val 0 0 = B.val 1 1) : lv (B * A) = lv A := by
  rw [logHeight_upperTriangular_mul B A h, h']; ring
theorem lv_mul_scalar (A C : GL (Fin 2) F) (s : F) (h : C.val = Matrix.scalar (Fin 2) s) : lv (A * C) = lv A := by
  have : A * C = C * A := Units.ext (by
    simp only [Units.val_mul, h]
    exact ((Matrix.scalar_commute s (fun _ => mul_comm _ _) A.val)).symm)
  rw [this]
  exact logHeight_mul_of_diag_eq C A (by simp [h]) (by simp [h])
section um
variable [IsUltrametricDist F]
theorem bottomRowNorm_mul_le (A k : GL (Fin 2) F) (hk : ∀ i j, ‖k.val i j‖ ≤ 1) : rw2 (A * k) ≤ rw2 A := by
  have key : ∀ j, ‖(A * k).val 1 j‖ ≤ rw2 A := fun j => by
    have : (A * k).val 1 j = A.val 1 0 * k.val 0 j + A.val 1 1 * k.val 1 j := by
      simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hk _ _)).trans (le_max_left _ _)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hk _ _)).trans (le_max_right _ _)
  exact max_le (key 0) (key 1)
theorem det_le (k : GL (Fin 2) F) (hk : ∀ i j, ‖k.val i j‖ ≤ 1) : ‖k.val.det‖ ≤ 1 := by
  rw [Matrix.det_fin_two]
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact mul_le_one₀ (hk _ _) (norm_nonneg _) (hk _ _)
  · rw [norm_neg, norm_mul]; exact mul_le_one₀ (hk _ _) (norm_nonneg _) (hk _ _)
theorem logHeight_mul_integral (A k : GL (Fin 2) F) (hk : ∀ i j, ‖k.val i j‖ ≤ 1) (hk' : ∀ i j, ‖(k⁻¹).val i j‖ ≤ 1) :
    lv (A * k) = lv A := by
  have d1 := det_le k hk
  have d2 := det_le _ hk'
  have dm : ‖k.val.det‖ * ‖(k⁻¹).val.det‖ = 1 := by
    rw [← norm_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]; simp
  have d3 : ‖k.val.det‖ = 1 := by
    refine le_antisymm d1 ?_
    nlinarith [norm_nonneg k.val.det, norm_nonneg (k⁻¹).val.det]
  have r1 := bottomRowNorm_mul_le A k hk
  have r2 := bottomRowNorm_mul_le (A * k) _ hk'
  rw [mul_inv_cancel_right] at r2
  have e : rw2 (A * k) = rw2 A := le_antisymm r1 r2
  simp only [lv, e, Units.val_mul, Matrix.det_mul, norm_mul, d3, mul_one]
def BottomRowRightStabilizer : Subgroup (GL (Fin 2) F) where
  carrier := {k | ∀ A, lv (A * k) = lv A}
  one_mem' A := by simp
  mul_mem' ha hb A := by rw [← mul_assoc, hb, ha]
  inv_mem' {k} h A := by simpa using (h (A * k⁻¹)).symm
end um
end BottomRowHeight
end LocallySymmetricDeRham
end
end
section
open Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace InvariantBumpFunction
variable {X Y Γ₀ : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X] [TopologicalSpace Y] [T2Space Y] [Group Γ₀]
structure Act (Γ : Subgroup X) (π : Γ →* Γ₀) (Φ : X → Y) (T : Set X) : Prop where
  cont : Continuous Φ
  fib : ∀ a a', Φ a = Φ a' ↔ a⁻¹ * a' ∈ T
  πs : Function.Surjective π
  ker : ∀ (δ : Γ) a, π δ = 1 → Φ ((δ : X) * a) = Φ a
  fin : ∀ B : Set X, IsCompact B → {γ₀ | ∃ γ : Γ, π γ = γ₀ ∧ ∃ b ∈ B, ∃ b' ∈ B, Φ ((γ : X) * b) = Φ b'}.Finite
def sat (Γ : Subgroup X) (Φ : X → Y) (A : Set X) : Set X := {a | ∃ γ : Γ, ∃ b ∈ A, Φ ((γ : X) * b) = Φ a}
variable {Γ : Subgroup X} {π : Γ →* Γ₀} {Φ : X → Y} {T : Set X}
theorem Act.left (h : Act Γ π Φ T) (g : X) {a a' : X} (e : Φ a = Φ a') : Φ (g * a) = Φ (g * a') := by
  rw [h.fib] at e ⊢; simpa [mul_assoc] using e
theorem Act.lift (h : Act Γ π Φ T) {γ γ' : Γ} (e : π γ = π γ') (b : X) : Φ ((γ : X) * b) = Φ ((γ' : X) * b) := by
  have := h.left (γ' : X) (h.ker (γ'⁻¹ * γ) b (by simp [e]))
  simpa [mul_assoc] using this
theorem sat_mono {A B : Set X} (s : A ⊆ B) : sat Γ Φ A ⊆ sat Γ Φ B := fun _ ⟨γ, b, hb, e⟩ => ⟨γ, b, s hb, e⟩
theorem subset_sat {A : Set X} : A ⊆ sat Γ Φ A := fun a ha => ⟨1, a, ha, by simp⟩
theorem Act.sat_left (h : Act Γ π Φ T) {A : Set X} {a : X} (ha : a ∈ sat Γ Φ A) {g : X} (hg : g ∈ Γ) :
    g * a ∈ sat Γ Φ A := by
  obtain ⟨γ, b, hb, e⟩ := ha
  exact ⟨⟨g, hg⟩ * γ, b, hb, by simpa [mul_assoc] using h.left g e⟩
theorem sat_fib {A : Set X} {a a' : X} (ha : a ∈ sat Γ Φ A) (e : Φ a = Φ a') : a' ∈ sat Γ Φ A := by
  obtain ⟨γ, b, hb, e'⟩ := ha
  exact ⟨γ, b, hb, e'.trans e⟩
theorem Act.sat_open (h : Act Γ π Φ T) {A : Set X} (hA : IsOpen A) : IsOpen (sat Γ Φ A) := by
  rw [isOpen_iff_mem_nhds]
  rintro a ⟨γ, b, hb, e⟩
  have ht := (h.fib _ _).1 e
  set t := ((γ : X) * b)⁻¹ * a with htd
  have c : Continuous fun a' : X => (γ : X)⁻¹ * a' * t⁻¹ := by fun_prop
  have v : (γ : X)⁻¹ * a * t⁻¹ = b := by simp [htd, mul_assoc]
  have : ∀ᶠ a' in 𝓝 a, (γ : X)⁻¹ * a' * t⁻¹ ∈ A :=
    c.continuousAt.eventually (by beta_reduce; rw [v]; exact hA.mem_nhds hb)
  filter_upwards [this] with a' ha'
  refine ⟨γ, _, ha', ?_⟩
  rw [h.fib]; simpa [mul_assoc] using ht
theorem Act.sat_closed (h : Act Γ π Φ T) {A : Set X} (hA : IsCompact A) : IsClosed (sat Γ Φ A) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro a ha
  obtain ⟨N, hNc, hN⟩ := exists_compact_mem_nhds a
  have hF := h.fin (N ∪ A) (hNc.union hA)
  choose σ hσ using h.πs
  set F := {γ₀ | ∃ γ : Γ, π γ = γ₀ ∧ ∃ b ∈ N ∪ A, ∃ b' ∈ N ∪ A, Φ ((γ : X) * b) = Φ b'}
  let Z : Set X := ⋃ γ₀ ∈ F, Φ ⁻¹' (Φ '' ((fun b => (σ γ₀ : X) * b) '' A))
  have hZ : IsClosed Z := hF.isClosed_biUnion fun γ₀ _ =>
    (((hA.image (continuous_const.mul continuous_id)).image h.cont).isClosed).preimage h.cont
  have aZ : a ∉ Z := fun m => by
    obtain ⟨γ₀, -, c, ⟨b, hb, rfl⟩, e⟩ := mem_iUnion₂.1 m
    exact ha ⟨σ γ₀, b, hb, e⟩
  filter_upwards [hN, hZ.isOpen_compl.mem_nhds aZ] with c hc hc' ⟨γ, b, hb, e⟩
  refine hc' (mem_iUnion₂.2 ⟨π γ, ⟨γ, rfl, b, Or.inr hb, c, Or.inl hc, e⟩, ?_⟩)
  exact ⟨_, ⟨b, hb, rfl⟩, (h.lift (hσ _) b).trans e⟩
theorem good_sum {I : Type} {good : (X → ℝ) → Prop} (g0 : good 0) (gadd : ∀ b b', good b → good b' → good (b + b'))
    (t : Finset I) (b : I → X → ℝ) (hb : ∀ i ∈ t, good (b i)) : good (∑ i ∈ t, b i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using g0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact gadd _ _ (hb i (by simp)) (ih fun j hj => hb j (by simp [hj]))
theorem exhaust (h : Act Γ π Φ T) (good : (X → ℝ) → Prop) (g0 : good 0) (gadd : ∀ b b', good b → good b' → good (b + b'))
    (gnn : ∀ b, good b → ∀ a, 0 ≤ b a) (ginv : ∀ b, good b → ∀ a a', Φ a = Φ a' → b a = b a')
    (bump : ∀ a (O : Set X), IsOpen O → (∀ c c', Φ c = Φ c' → c ∈ O → c' ∈ O) → a ∈ O →
      ∃ b, good b ∧ (∀ c, b c ≠ 0 → c ∈ O) ∧ ∃ V ∈ 𝓝 a, ∀ c ∈ V, 0 < b c) :
    ∃ (f : X → ℝ) (F : ℕ → X → ℝ) (W : ℕ → Set X), (∀ m, good (F m)) ∧ (∀ m, IsOpen (W m)) ∧
      (∀ m, ∀ g ∈ Γ, ∀ a ∈ W m, g * a ∈ W m) ∧ (∀ a, ∃ m, a ∈ W m) ∧ (∀ m, ∀ a ∈ W m, f a = F m a) ∧
      (∀ a, 0 ≤ f a) ∧ (∀ a a', Φ a = Φ a' → f a = f a') ∧ ∀ a, ∃ g ∈ Γ, 0 < f (g * a) := by
  classical
  let E := (CompactExhaustion.choice X).shiftr.shiftr
  have E0 : E 0 = ∅ := rfl
  have E1 : E 1 = ∅ := rfl
  have step : ∀ n, ∃ g, good g ∧ (∀ c ∈ sat Γ Φ (E n), g c = 0) ∧
      ∀ c ∈ E (n + 2) \ sat Γ Φ (interior (E (n + 1))), 0 < g c := fun n => by
    set D := E (n + 2) \ sat Γ Φ (interior (E (n + 1))) with hD
    have Dc : IsCompact D := (E.isCompact _).diff (h.sat_open isOpen_interior)
    have DO : ∀ a ∈ D, ∃ b, good b ∧ (∀ c, b c ≠ 0 → c ∈ (sat Γ Φ (E n))ᶜ) ∧ ∃ V ∈ 𝓝 a, ∀ c ∈ V, 0 < b c := fun a ha =>
      bump a _ (h.sat_closed (E.isCompact n)).isOpen_compl
        (fun c c' e hc hc' => hc (sat_fib hc' e.symm))
        fun m => ha.2 (sat_mono (E.subset_interior_succ n) m)
    choose! b hb hb0 V hV hVp using DO
    obtain ⟨t, ht, cov⟩ := Dc.elim_nhds_subcover V hV
    refine ⟨∑ a ∈ t, b a, good_sum g0 gadd t b fun a ha => hb a (ht a ha), fun c hc => ?_, fun c hc => ?_⟩
    · rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun a ha => ?_
      by_contra n0
      exact hb0 a (ht a ha) c n0 hc
    · obtain ⟨a, ha, hcV⟩ := mem_iUnion₂.1 (cov hc)
      rw [Finset.sum_apply]
      exact Finset.sum_pos' (fun i hi => gnn _ (hb i (ht i hi)) c) ⟨a, ha, hVp a (ht a ha) c hcV⟩
  choose G Gg G0 Gp using step
  have Wsub : ∀ m n a, m + 1 ≤ n → a ∈ sat Γ Φ (interior (E (m + 1))) → G n a = 0 := fun m n a hn ha =>
    G0 n a (sat_mono (interior_subset.trans (E.subset hn)) ha)
  have fe : ∀ m, ∀ a ∈ sat Γ Φ (interior (E (m + 1))), ∑ᶠ n, G n a = (∑ n ∈ Finset.range (m + 1), G n) a := fun m a ha => by
    rw [Finset.sum_apply]
    refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
    by_contra hm
    exact hn (Wsub m n a (by simpa using hm) ha)
  have fpos : ∀ n b, 0 < G n b → ∀ m, b ∈ sat Γ Φ (interior (E (m + 1))) → 0 < ∑ᶠ n, G n b := fun n b hb m hm => by
    have nm : n ∈ Finset.range (m + 1) := by
      by_contra hn
      exact hb.ne' (Wsub m n b (by simpa using hn) hm)
    rw [fe m b hm, Finset.sum_apply]
    exact Finset.sum_pos' (fun i _ => gnn _ (Gg i) b) ⟨n, nm, hb⟩
  have cov : ∀ a, ∃ m, a ∈ sat Γ Φ (interior (E (m + 1))) := fun a => by
    obtain ⟨k, hk⟩ := E.exists_mem a
    exact ⟨k, subset_sat (E.subset_interior_succ k hk)⟩
  refine ⟨fun a => ∑ᶠ n, G n a, fun m => ∑ n ∈ Finset.range (m + 1), G n, fun m => sat Γ Φ (interior (E (m + 1))),
    fun m => good_sum g0 gadd _ _ fun i _ => Gg i, fun m => h.sat_open isOpen_interior, fun m g hg a ha => h.sat_left ha hg,
    cov, fe, fun a => finsum_nonneg fun n => gnn _ (Gg n) a,
    fun a a' e => finsum_congr fun n => ginv _ (Gg n) a a' e, fun a => ?_⟩
  have ex : ∃ k, a ∈ sat Γ Φ (E k) := by
    obtain ⟨k, hk⟩ := E.exists_mem a
    exact ⟨k, subset_sat hk⟩
  have k2 : 2 ≤ Nat.find ex := by
    by_contra hk
    have := Nat.find_spec ex
    obtain ⟨γ, b, hb, -⟩ := this
    interval_cases hf : Nat.find ex
    · exact (E0 ▸ hb : b ∈ (∅ : Set X))
    · exact (E1 ▸ hb : b ∈ (∅ : Set X))
  obtain ⟨n, hn⟩ : ∃ n, Nat.find ex = n + 2 := ⟨Nat.find ex - 2, by omega⟩
  obtain ⟨γ, b, hb, e⟩ := hn ▸ Nat.find_spec ex
  have nb : b ∉ sat Γ Φ (interior (E (n + 1))) := fun m => by
    have m1 : a ∈ sat Γ Φ (E (n + 1)) := sat_mono interior_subset (sat_fib (h.sat_left m γ.2) e)
    exact Nat.find_min ex (by omega : n + 1 < Nat.find ex) m1
  have gb := Gp n b ⟨hb, nb⟩
  obtain ⟨m, hm⟩ := cov b
  refine ⟨(γ : X)⁻¹, inv_mem γ.2, ?_⟩
  have e2 : Φ b = Φ ((γ : X)⁻¹ * a) := by simpa using h.left (γ : X)⁻¹ e
  have := fpos n b gb m hm
  rwa [finsum_congr fun n => ginv _ (Gg n) b _ e2] at this
def tot (σ : Γ₀ → Γ) (f : X → ℝ) (a : X) : ℝ := ∑ᶠ γ₀, f ((σ γ₀ : X)⁻¹ * a)
section
variable {f : X → ℝ}
theorem Act.term (h : Act Γ π Φ T) (finv : ∀ a a', Φ a = Φ a' → f a = f a') {γ γ' : Γ} (e : π γ = π γ') (a : X) :
    f ((γ : X)⁻¹ * a) = f ((γ' : X)⁻¹ * a) :=
  finv _ _ (by simpa using h.lift (γ := γ⁻¹) (γ' := γ'⁻¹) (by simp [e]) a)
theorem Act.tot_indep (h : Act Γ π Φ T) (finv : ∀ a a', Φ a = Φ a' → f a = f a') {σ σ' : Γ₀ → Γ}
    (hσ : ∀ c, π (σ c) = c) (hσ' : ∀ c, π (σ' c) = c) (a : X) : tot σ f a = tot σ' f a :=
  finsum_congr fun c => h.term finv (by rw [hσ, hσ']) a
theorem Act.tot_left (h : Act Γ π Φ T) (finv : ∀ a a', Φ a = Φ a' → f a = f a') {σ : Γ₀ → Γ}
    (hσ : ∀ c, π (σ c) = c) (g : Γ) (a : X) : tot σ f ((g : X) * a) = tot σ f a := by
  unfold tot
  rw [← finsum_comp_equiv (Equiv.mulLeft (π g))]
  refine finsum_congr fun c => ?_
  have := h.term finv (γ := g⁻¹ * σ (π g * c)) (γ' := σ c) (by simp [hσ]) a
  simpa [mul_assoc] using this
theorem Act.tot_pos (h : Act Γ π Φ T) (finv : ∀ a a', Φ a = Φ a' → f a = f a') (nn : ∀ a, 0 ≤ f a) {σ : Γ₀ → Γ}
    (hσ : ∀ c, π (σ c) = c) {a : X} (fin : (Function.support fun c => f ((σ c : X)⁻¹ * a)).Finite)
    (pos : ∃ g ∈ Γ, 0 < f (g * a)) : 0 < tot σ f a := by
  obtain ⟨g, hg, e⟩ := pos
  have t := h.term finv (γ := (⟨g, hg⟩ : Γ)⁻¹) (γ' := σ (π (⟨g, hg⟩ : Γ)⁻¹)) (by simp [hσ]) a
  have e' : 0 < f ((σ (π (⟨g, hg⟩ : Γ)⁻¹) : X)⁻¹ * a) := by
    rw [← t]; simpa using e
  rw [tot, finsum_eq_sum_of_support_subset _ (s := fin.toFinset) (by simp)]
  exact Finset.sum_pos' (fun _ _ => nn _) ⟨_, by simpa using e'.ne', e'⟩
theorem Act.norm_sum (h : Act Γ π Φ T) (finv : ∀ a a', Φ a = Φ a' → f a = f a') {σ₀ σ : Γ₀ → Γ}
    (hσ₀ : ∀ c, π (σ₀ c) = c) (hσ : ∀ c, π (σ c) = c) {a : X} (fin : (Function.support fun c => f ((σ c : X)⁻¹ * a)).Finite)
    (pos : 0 < tot σ₀ f a) : ∑ᶠ c, f ((σ c : X)⁻¹ * a) / tot σ₀ f ((σ c : X)⁻¹ * a) = 1 := by
  have e : ∀ c, tot σ₀ f ((σ c : X)⁻¹ * a) = tot σ₀ f a := fun c => by
    simpa using h.tot_left finv hσ₀ (σ c)⁻¹ a
  simp only [e, div_eq_mul_inv]
  rw [← finsum_mul]
  change tot σ f a * _ = 1
  rw [h.tot_indep finv hσ hσ₀, mul_inv_cancel₀ pos.ne']
end
end InvariantBumpFunction
end LocallySymmetricDeRham
end
end
section
open Topology Set
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BottomRowHeight
open InvariantBumpFunction
variable {ι Λ : Type} [Fintype ι] [Group Λ] [TopologicalSpace Λ] [DiscreteTopology Λ] [Countable Λ]
abbrev XX (ι Λ : Type) : Type := Multiplicative (ι → ℝ) × Λ
instance instWeaklyLocallyCompactSpaceMultiplicativeForallReal : WeaklyLocallyCompactSpace (Multiplicative (ι → ℝ)) := inferInstanceAs (WeaklyLocallyCompactSpace (ι → ℝ))
instance instSigmaCompactSpaceMultiplicativeForallReal : SigmaCompactSpace (Multiplicative (ι → ℝ)) := inferInstanceAs (SigmaCompactSpace (ι → ℝ))
def EuclideanCoordinate (a : XX ι Λ) : ι → ℝ := Multiplicative.toAdd a.1
def pt (p : ι → ℝ) : XX ι Λ := (Multiplicative.ofAdd p, 1)
variable (ℓ : Λ → ι → ℝ) (hm : ∀ a b, ℓ (a * b) = ℓ a + ℓ b)
def gr : Λ →* XX ι Λ := MonoidHom.mk' (fun u => (Multiplicative.ofAdd (ℓ u), u)) fun a b => by
  refine Prod.ext ?_ rfl
  simp [hm a b, ofAdd_add]
def pi₀ : (gr ℓ hm).range →* Λ := (MonoidHom.snd _ _).comp (gr ℓ hm).range.subtype
def sc (u : Λ) : (gr ℓ hm).range := ⟨gr ℓ hm u, ⟨u, rfl⟩⟩
theorem logMap_mul₂ (a b : XX ι Λ) : EuclideanCoordinate (a * b) = EuclideanCoordinate a + EuclideanCoordinate b := rfl
theorem Ph_gr_eq (u : Λ) : EuclideanCoordinate (gr ℓ hm u) = ℓ u := rfl
theorem logMap_inv (a : XX ι Λ) : EuclideanCoordinate a⁻¹ = - EuclideanCoordinate a := rfl
theorem Ph_pt_eq_self (p : ι → ℝ) : EuclideanCoordinate (pt p : XX ι Λ) = p := rfl
theorem continuous_logMap : Continuous (EuclideanCoordinate : XX ι Λ → ι → ℝ) := continuous_toAdd.comp continuous_fst
theorem cont_pt : Continuous (pt : (ι → ℝ) → XX ι Λ) := continuous_ofAdd.prodMk continuous_const
theorem act (prop : ∀ B : Set (ι → ℝ), IsCompact B → {u | ∃ b ∈ B, ℓ u + b ∈ B}.Finite) :
    Act (gr ℓ hm).range (pi₀ ℓ hm) EuclideanCoordinate {a | a.1 = 1} where
  cont := continuous_logMap
  fib a a' := by
    constructor
    · intro e
      have : a.1 = a'.1 := e
      simp [this]
    · intro e
      have : a.1⁻¹ * a'.1 = 1 := e
      have := inv_mul_eq_one.1 this
      exact congrArg Multiplicative.toAdd this
  πs u := ⟨sc ℓ hm u, rfl⟩
  ker := by
    rintro ⟨_, u, rfl⟩ a h
    have h1 : u = 1 := h
    subst h1
    simp
  fin B hB := by
    refine (prop _ (hB.image continuous_logMap)).subset ?_
    rintro _ ⟨⟨_, u, rfl⟩, rfl, b, hb, b', hb', e⟩
    exact ⟨EuclideanCoordinate b, ⟨b, hb, rfl⟩, by
      refine ⟨b', hb', ?_⟩
      rw [← e]; rfl⟩
structure Gd (b : XX ι Λ → ℝ) : Prop where
  nn : ∀ a, 0 ≤ b a
  inv : ∀ a a', EuclideanCoordinate a = EuclideanCoordinate a' → b a = b a'
  sm : ContDiff ℝ ∞ fun p => b (pt p)
  cp : ∃ P : Set (ι → ℝ), IsCompact P ∧ ∀ a, b a ≠ 0 → EuclideanCoordinate a ∈ P
theorem isSmoothNonnegBump_zero : Gd (0 : XX ι Λ → ℝ) := ⟨fun _ => le_rfl, fun _ _ _ => rfl, contDiff_const, ∅, isCompact_empty, fun a h => (h rfl).elim⟩
theorem isSmoothNonnegBump_add {b b' : XX ι Λ → ℝ} (h : Gd b) (h' : Gd b') : Gd (b + b') := by
  obtain ⟨P, Pc, hP⟩ := h.cp
  obtain ⟨P', Pc', hP'⟩ := h'.cp
  refine ⟨fun a => add_nonneg (h.nn a) (h'.nn a), fun a a' e => by simp [h.inv a a' e, h'.inv a a' e],
    h.sm.add h'.sm, P ∪ P', Pc.union Pc', fun a ha => ?_⟩
  by_cases h0 : b a = 0
  · exact Or.inr (hP' a fun n => ha (by simp [h0, n]))
  · exact Or.inl (hP a h0)
theorem exists_bump_of_isOpen_saturated (a : XX ι Λ) (O : Set (XX ι Λ)) (hO : IsOpen O)
    (hs : ∀ c c', EuclideanCoordinate c = EuclideanCoordinate c' → c ∈ O → c' ∈ O) (ha : a ∈ O) :
    ∃ b, Gd b ∧ (∀ c, b c ≠ 0 → c ∈ O) ∧ ∃ V ∈ 𝓝 a, ∀ c ∈ V, 0 < b c := by
  have o1 : IsOpen ((pt : (ι → ℝ) → XX ι Λ) ⁻¹' O) := hO.preimage cont_pt
  have m1 : EuclideanCoordinate a ∈ ((pt : (ι → ℝ) → XX ι Λ) ⁻¹' O) := hs a _ rfl ha
  obtain ⟨ε, e0, hε⟩ := Metric.isOpen_iff.1 o1 _ m1
  let u : ContDiffBump (EuclideanCoordinate a) := ⟨ε / 2, ε, by positivity, by linarith⟩
  have hu : ∀ c : XX ι Λ, u (EuclideanCoordinate c) ≠ 0 → dist (EuclideanCoordinate c) (EuclideanCoordinate a) < ε := fun c hc => by
    have : EuclideanCoordinate c ∈ Function.support u := hc
    rwa [u.support_eq] at this
  refine ⟨fun c => u (EuclideanCoordinate c), ⟨fun c => u.nonneg, fun c c' e => by simp only [e], ?_, Metric.closedBall (EuclideanCoordinate a) ε, isCompact_closedBall _ _,
    fun c hc => (hu c hc).le⟩, fun c hc => ?_, ?_⟩
  · exact u.contDiff
  · exact hs (pt (EuclideanCoordinate c)) c rfl (hε (hu c hc))
  · refine ⟨EuclideanCoordinate ⁻¹' Metric.ball (EuclideanCoordinate a) ε, (Metric.isOpen_ball.preimage continuous_logMap).mem_nhds (by simpa using e0), fun c hc => ?_⟩
    have : EuclideanCoordinate c ∈ Function.support u := by rw [u.support_eq]; exact hc
    exact lt_of_le_of_ne u.nonneg (Ne.symm this)
end BottomRowHeight
end LocallySymmetricDeRham
end
end
section
open Topology Set
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BottomRowHeight
open InvariantBumpFunction
variable {ι Λ : Type} [Fintype ι] [Group Λ] [TopologicalSpace Λ] [DiscreteTopology Λ] [Countable Λ]
theorem exists_smooth_translate_partition_of_unity (ℓ : Λ → ι → ℝ) (hm : ∀ a b, ℓ (a * b) = ℓ a + ℓ b)
    (prop : ∀ B : Set (ι → ℝ), IsCompact B → {u | ∃ b ∈ B, ℓ u + b ∈ B}.Finite) :
    ∃ h : (ι → ℝ) → ℝ, ContDiff ℝ ∞ h ∧ (∀ p, ∃ W ∈ 𝓝 p, {u | ∃ w ∈ W, h (w - ℓ u) ≠ 0}.Finite) ∧
      ∀ p, ∑ᶠ u, h (p - ℓ u) = 1 := by
  have hA := act ℓ hm prop
  obtain ⟨f₀, F, W, Fg, Wo, Wl, Wc, fe, fnn, finv, fpos⟩ := exhaust hA (Gd (ι := ι) (Λ := Λ)) isSmoothNonnegBump_zero
    (fun _ _ => isSmoothNonnegBump_add) (fun b h => h.nn) (fun b h => h.inv) exists_bump_of_isOpen_saturated
  have l1 : ℓ 1 = 0 := by simpa using hm 1 1
  have linv : ∀ u, ℓ u⁻¹ = - ℓ u := fun u => by
    have := hm u u⁻¹
    rw [mul_inv_cancel, l1] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have Pinv : ∀ (c : Λ) (a : XX ι Λ), EuclideanCoordinate (((sc ℓ hm c : (gr ℓ hm).range) : XX ι Λ)⁻¹ * a) = EuclideanCoordinate a - ℓ c := fun c a => by
    rw [logMap_mul₂, logMap_inv]
    change - ℓ c + EuclideanCoordinate a = _
    abel
  have LF : ∀ p, ∃ N ∈ 𝓝 p, {u | ∃ w ∈ N, f₀ (pt (w - ℓ u)) ≠ 0}.Finite := fun p => by
    obtain ⟨m, hm'⟩ := Wc (pt p)
    obtain ⟨N, hN, sN, cN⟩ := local_compact_nhds (((Wo m).preimage cont_pt).mem_nhds hm')
    obtain ⟨P, Pc, hP⟩ := (Fg m).cp
    refine ⟨N, hN, ?_⟩
    have fin := hA.fin ((pt '' N) ∪ (pt '' P)) ((cN.image cont_pt).union (Pc.image cont_pt))
    refine (fin.preimage (inv_injective.injOn)).subset ?_
    rintro u ⟨w, hw, e⟩
    have mem : ((sc ℓ hm u⁻¹ : (gr ℓ hm).range) : XX ι Λ) * pt w ∈ W m := Wl m _ (sc ℓ hm u⁻¹).2 _ (sN hw)
    have e1 : EuclideanCoordinate (((sc ℓ hm u⁻¹ : (gr ℓ hm).range) : XX ι Λ) * pt w) = w - ℓ u := by
      rw [logMap_mul₂, Ph_pt_eq_self]
      change ℓ u⁻¹ + w = _
      rw [linv]; abel
    have e' : F m (((sc ℓ hm u⁻¹ : (gr ℓ hm).range) : XX ι Λ) * pt w) ≠ 0 := by
      rw [← fe m _ mem, finv _ (pt (w - ℓ u)) e1]; exact e
    have hq := hP _ e'
    refine ⟨sc ℓ hm u⁻¹, rfl, pt w, Or.inl ⟨w, hw, rfl⟩, pt (EuclideanCoordinate (((sc ℓ hm u⁻¹ : (gr ℓ hm).range) : XX ι Λ) * pt w)),
      Or.inr ⟨_, hq, rfl⟩, rfl⟩
  have smf : ContDiff ℝ ∞ fun p => f₀ (pt p) := contDiff_iff_contDiffAt.2 fun p => by
    obtain ⟨m, hm'⟩ := Wc (pt p)
    refine (Fg m).sm.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [((Wo m).preimage cont_pt).mem_nhds hm'] with w hw using fe m _ hw
  let σ₀ : Λ → (gr ℓ hm).range := sc ℓ hm
  have hσ₀ : ∀ c, pi₀ ℓ hm (σ₀ c) = c := fun c => rfl
  have tt : ∀ (c : Λ) (a : XX ι Λ), f₀ ((σ₀ c : XX ι Λ)⁻¹ * a) = f₀ (pt (EuclideanCoordinate a - ℓ c)) := fun c a =>
    finv _ _ (Pinv c a)
  have supp : ∀ a : XX ι Λ, (Function.support fun c => f₀ ((σ₀ c : XX ι Λ)⁻¹ * a)).Finite := fun a => by
    obtain ⟨N, hN, fN⟩ := LF (EuclideanCoordinate a)
    refine fN.subset fun c hc => ⟨EuclideanCoordinate a, mem_of_mem_nhds hN, ?_⟩
    rw [← tt]; exact hc
  have gpos : ∀ a, 0 < tot σ₀ f₀ a := fun a => hA.tot_pos finv fnn hσ₀ (supp a) (fpos a)
  have ginv : ∀ a a', EuclideanCoordinate a = EuclideanCoordinate a' → tot σ₀ f₀ a = tot σ₀ f₀ a' := fun a a' e =>
    finsum_congr fun c => finv _ _ (hA.left _ e)
  have gsm : ContDiff ℝ ∞ fun p => tot σ₀ f₀ (pt p) := contDiff_iff_contDiffAt.2 fun p => by
    obtain ⟨N, hN, fN⟩ := LF p
    have : ContDiffAt ℝ ∞ (fun w => ∑ c ∈ fN.toFinset, f₀ (pt (w - ℓ c))) p :=
      (ContDiff.sum fun c _ => smf.comp (contDiff_id.sub contDiff_const)).contDiffAt
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [hN] with w hw
    simp only [tot, tt, Ph_pt_eq_self]
    refine finsum_eq_sum_of_support_subset _ fun c hc => ?_
    simpa using (⟨w, hw, hc⟩ : c ∈ {u | ∃ w ∈ N, f₀ (pt (w - ℓ u)) ≠ 0})
  refine ⟨fun p => f₀ (pt p) / tot σ₀ f₀ (pt p), smf.div gsm fun p => (gpos _).ne', fun p => ?_, fun p => ?_⟩
  · obtain ⟨N, hN, fN⟩ := LF p
    refine ⟨N, hN, fN.subset ?_⟩
    rintro u ⟨w, hw, e⟩
    exact ⟨w, hw, left_ne_zero_of_mul (by simpa [div_eq_mul_inv] using e)⟩
  · have := hA.norm_sum finv hσ₀ hσ₀ (a := pt p) (supp _) (gpos _)
    rw [← this]
    refine finsum_congr fun c => ?_
    rw [tt, ginv _ (pt (EuclideanCoordinate (pt p : XX ι Λ) - ℓ c)) (Pinv c _), Ph_pt_eq_self]
theorem pu {ι Λ : Type} [Fintype ι] [Group Λ] [Countable Λ] (ℓ : Λ → ι → ℝ) (hm : ∀ a b, ℓ (a * b) = ℓ a + ℓ b)
    (prop : ∀ B : Set (ι → ℝ), IsCompact B → {u | ∃ b ∈ B, ℓ u + b ∈ B}.Finite) :
    ∃ h : (ι → ℝ) → ℝ, ContDiff ℝ ∞ h ∧ (∀ p, ∃ W ∈ 𝓝 p, {u | ∃ w ∈ W, h (w - ℓ u) ≠ 0}.Finite) ∧
      ∀ p, ∑ᶠ u, h (p - ℓ u) = 1 := by
  let _ : TopologicalSpace Λ := ⊥
  have : DiscreteTopology Λ := ⟨rfl⟩
  exact exists_smooth_translate_partition_of_unity ℓ hm prop
end BottomRowHeight
end LocallySymmetricDeRham
end
end
section
open Topology Set
open scoped ContDiff Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BottomRowHeight
theorem fs {T U : Type} (G : T → ℝ) (e : U → T) (he : Function.Injective e) (hs : Function.support G ⊆ range e) :
    ∑ᶠ t, G t = ∑ᶠ u, G (e u) := by
  rw [← finsum_mem_range he, ← finsum_mem_univ]
  refine finsum_mem_inter_support_eq _ _ _ ?_
  ext t
  simp only [mem_inter_iff, mem_univ, true_and]
  exact ⟨fun h => ⟨hs h, h⟩, fun h => h.2⟩
variable {ι T D : Type} [Fintype ι] [CommGroup T] [Countable T] [AddCommGroup D]
theorem core (lt : T → ι → ℝ) (ord : T → D) (hl : ∀ a b, lt (a * b) = lt a + lt b) (ho : ∀ a b, ord (a * b) = ord a + ord b)
    (prop : ∀ B : Set (ι → ℝ), IsCompact B → {t | ord t = 0 ∧ ∃ b ∈ B, b - lt t ∈ B}.Finite) :
    ∃ (h : (ι → ℝ) → ℝ) (C : Set D), ContDiff ℝ ∞ h ∧
      (∀ p d, ∃ W ∈ 𝓝 p, {t | d + ord t ∈ C ∧ ∃ w ∈ W, h (w + lt t) ≠ 0}.Finite) ∧
      ∀ p d, ∑ᶠ t, (if d + ord t ∈ C then h (p + lt t) else 0) = 1 := by
  have o1 : ord 1 = 0 := by simpa using ho 1 1
  have oinv : ∀ t, ord t⁻¹ = - ord t := fun t => by
    have := ho t t⁻¹
    rw [mul_inv_cancel, o1] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have l1 : lt 1 = 0 := by simpa using hl 1 1
  have linv : ∀ t, lt t⁻¹ = - lt t := fun t => by
    have := hl t t⁻¹
    rw [mul_inv_cancel, l1] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  let U : Subgroup T :=
    { carrier := {t | ord t = 0}
      one_mem' := o1
      mul_mem' := fun {a b} ha hb => by
        have ha' : ord a = 0 := ha
        have hb' : ord b = 0 := hb
        change ord (a * b) = 0
        rw [ho, ha', hb', add_zero]
      inv_mem' := fun {a} ha => by
        have ha' : ord a = 0 := ha
        change ord a⁻¹ = 0
        rw [oinv, ha', neg_zero] }
  obtain ⟨h, hc, hf, hs⟩ := pu (Λ := U) (fun u => - lt u.1) (fun a b => by simp [hl, add_comm])
    (fun B hB => by
      have fin := prop B hB
      refine (fin.preimage (Subtype.val_injective.injOn)).subset ?_
      rintro u ⟨b, hb, e⟩
      exact ⟨u.2, ⟨b, hb, by simpa [sub_eq_add_neg, add_comm] using e⟩⟩)
  let R : Setoid D :=
    { r := fun d d' => ∃ t, d' = d + ord t
      iseqv := ⟨fun d => ⟨1, by simp [o1]⟩, fun {a b} ⟨t, e⟩ => ⟨t⁻¹, by rw [oinv]; exact eq_add_neg_of_add_eq e.symm⟩,
        fun {a b c} ⟨t, e⟩ ⟨t', e'⟩ => ⟨t * t', by simp [e, e', ho, add_assoc]⟩⟩ }
  let rp : D → D := fun d => (Quotient.mk R d).out
  have rs : ∀ d, ∃ s, rp d = d + ord s := fun d => by
    have : R (rp d) d := Quotient.exact (Quotient.out_eq (Quotient.mk R d))
    obtain ⟨t, e⟩ := this
    exact ⟨t⁻¹, by rw [oinv]; exact eq_add_neg_of_add_eq e.symm⟩
  have rq : ∀ d t, rp (d + ord t) = rp d := fun d t => by
    have : Quotient.mk R (d + ord t) = Quotient.mk R d := Quotient.sound (R.symm ⟨t, rfl⟩)
    simp only [rp, this]
  let C : Set D := {d | rp d = d}
  have key : ∀ d s t, rp d = d + ord s → (d + ord t ∈ C ↔ ord (s⁻¹ * t) = 0) := fun d s t e => by
    have e1 : ord (s⁻¹ * t) = ord t - ord s := by rw [ho, oinv]; abel
    rw [e1, sub_eq_zero]
    constructor
    · intro m
      have m' : rp (d + ord t) = d + ord t := m
      rw [rq, e] at m'
      exact (add_left_cancel m').symm
    · intro m
      change rp (d + ord t) = d + ord t
      rw [rq, e, m]
  refine ⟨h, C, hc, fun p d => ?_, fun p d => ?_⟩
  · obtain ⟨s, es⟩ := rs d
    obtain ⟨N, hN, fN⟩ := hf (p + lt s)
    have c : Continuous fun w : ι → ℝ => w + lt s := by fun_prop
    refine ⟨_, c.continuousAt.preimage_mem_nhds hN, (fN.image fun u : U => s * u.1).subset ?_⟩
    rintro t ⟨mC, w, hw, e⟩
    have mU : s⁻¹ * t ∈ U := (key d s t es).1 mC
    refine ⟨⟨_, mU⟩, ⟨_, hw, ?_⟩, by simp⟩
    have : w + lt s - - lt (s⁻¹ * t) = w + lt t := by rw [hl, linv]; abel
    simpa only [this] using e
  · obtain ⟨s, es⟩ := rs d
    rw [fs _ (fun u : U => s * u.1) (fun a b e => Subtype.ext (mul_left_cancel e)) (fun t ht => ?_)]
    · rw [← hs (p + lt s)]
      refine finsum_congr fun u => ?_
      have : d + ord (s * u.1) ∈ C := (key d s _ es).2 (by rw [inv_mul_cancel_left]; exact u.2)
      rw [if_pos this, hl]
      congr 1
      abel
    · have mC : d + ord t ∈ C := by
        by_contra n
        exact ht (if_neg n)
      exact ⟨⟨_, (key d s t es).1 mC⟩, by simp⟩
end BottomRowHeight
end LocallySymmetricDeRham
end
end
