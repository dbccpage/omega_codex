import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.DiscFrameStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part05

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix Multiplicative Finset AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck.CharacterVariety ProPGrothendieck.MonodromyTensorLemmas ProPGrothendieck.MonodromyTensorLemmas.D ProPGrothendieck.MonodromyTensorLemmas.M
open ProPGrothendieck.MonodromyTensorLemmas.K (IsSlotTensor WedgePureTensorSpan pu tn wg)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Kronecker Classical

theorem mixed_tensor_slot_relation {R n : Type} [CommRing R] [IsDomain R] [Fintype n] [DecidableEq n] {m : ℕ} {a b : Fin m → n → R} {δ : (Fin m → n × n) → R} (o : ∃ q ≠ (0 : R), q • δ ∈ WedgePureTensorSpan a b) (j : Fin m) (z : Fin m → n × n) {I : Type} [Fintype I] {κ : I → R} {s : I → n × n} (H : ∀ w, b j ⬝ᵥ w = 0 → ∑ i, κ i * wg (a j) w (s i) = 0) : ∑ i, κ i * δ (Function.update z j (s i)) = 0 := by
  obtain ⟨q, q0, hm⟩ := o
  have := (Submodule.span_le (p := LinearMap.ker (∑ i, κ i • LinearMap.proj (Function.update z j (s i)) : _ →ₗ[R] R))).2 (by
    rintro _ ⟨w, hw, rfl⟩
    simp [pu, ← mul_prod_erase univ _ (mem_univ j), ← mul_assoc, prod_congr rfl fun k hk => congrArg (wg (a k) (w k)) (Function.update_of_ne (ne_of_mem_erase hk) _ z), ← sum_mul, H _ (hw j)]) hm
  simpa [q0, mul_left_comm _ q, ← mul_sum] using this

theorem comp_vecMul_symplectic_matrix {R S : Type} [CommRing R] [CommRing S] {g : ℕ} (f : R → S) (hf : ∀ r, f (-r) = -f r) (u : Fin g ⊕ Fin g → R) : f ∘ (u ᵥ* Matrix.J (Fin g) R) = (f ∘ u) ᵥ* Matrix.J (Fin g) S := funext fun i => by
  rcases i with i | i <;> simp [Matrix.J, Matrix.vecMul_fromBlocks, Matrix.vecMul_neg, hf]

section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {W : GermWeightData p G}
theorem tensor_mem_weight_sum_of_slots {k : ℕ} (ev : Pt p k) {S : Type} [Fintype S] {m : ℕ} {A : G → Matrix (Fin m → S) (Fin m → S) (padicIntMvPowerSeries p k)} (M : Fin m → G → Matrix S S (padicIntMvPowerSeries p k)) (q : ∀ e s t, A e s t = ∏ j, M j e (s j) (t j)) {v : ℤ} (w : Fin m → ℤ) (r : v = ∑ j, w j) {f : (Fin m → S) → padicIntMvPowerSeries p k} (T : Fin m → Set (S → ℂ_[p]))
    (H : ∀ j, (∀ v ∈ T j, ∀ s, (fun e => ∑ t, ev (M j e s t) * v t) ∈ W.C (w j)) ∧ ∀ y, (fun s => ev (f (Function.update y j s))) ∈ T j) (y : Fin m → S) : (fun e => ∑ z, ev (A e y z * f z)) ∈ W.C v := by
  simpa only [q, r, map_mul, map_prod] using! tensor_sum_mem_weight_sum m (fun j e => (M j e).map ev) w (ev ∘ f) (.span _ <| T ·) (fun j => ⟨fun v m s => (Submodule.span_le (p := (W.C (w j)).comap (.pi fun e => .proj s ∘ₗ ((M j e).map ev).mulVecLin))).2 (fun v m => (H j).1 v m s) m,
    fun y => Submodule.subset_span ((H j).2 y)⟩) y
end

section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {W : GermWeightData p G} {X : Fd p W}
theorem torsion_level_comp_split_map {k : ℕ} {g : G →* (Fin k → ℤ_[p]) ≃ₗ[ℤ_[p]] Fin k → ℤ_[p]} {σ : G →* RingAut (padicIntMvPowerSeries p k)} {π : Bool → padicIntMvPowerSeries p X.h →+* padicIntMvPowerSeries p k} (pd : IsSecondDiscWithSplitMaps X g σ π) (b : Bool) {ev : Pt p k} {n : ℕ} (l : IsPointOfLevel ev n) : IsPointOfLevel (ev.comp (π b)) n := by
  obtain ⟨c, -, -, L, L', -, hL⟩ := pd.2 b
  exact ⟨l.1.comp c, fun a => by simpa [hL] using l.2 (L a)⟩

theorem slot_weight_at_torsion_point (n : X.LayerChainCondition) {ev : Pt p X.h} (t : Tq ev) (b : Bool) {v : (Fin X.U.g ⊕ Fin X.U.g) × (Fin X.U.g ⊕ Fin X.U.g) → ℂ_[p]} (hv : ¬ IsPointOfLevel ev 0 → v ∈ wg (ev ∘ bif b then X.ρ else X.d) '' {w | (ev ∘ bif b then X.d else X.ρ) ⬝ᵥ w = 0}) (s : (Fin X.U.g ⊕ Fin X.U.g) × (Fin X.U.g ⊕ Fin X.U.g)) :
    (fun e => ∑ t', ev ((bif b then 1 else X.u e) * ((bif b then (X.J e).1 else (X.J e)⁻¹.1ᵀ) s.1 t'.1 * (bif b then (X.J e).1 else (X.J e)⁻¹.1ᵀ) s.2 t'.2)) * v t') ∈ W.C ((bif b then -1 else 1) - if IsPointOfLevel ev 0 then 1 else 0) := by
  split_ifs with r
  · refine GermWeightData.sum fun t' => ?_
    simp only [mul_comm _ (v t'), map_mul]
    cases b
    exacts [GermWeightData.sm _ (GermWeightData.mul (X.u1 n r) (GermWeightData.mul (X.en r ..).2 (X.en r ..).2)), GermWeightData.sm _ (GermWeightData.sm (ev 1) (GermWeightData.mul (X.en r ..).1 (X.en r ..).1))]
  obtain ⟨w, a, rfl⟩ := hv r
  rw [sub_zero]
  simp only [map_mul]
  refine GermWeightData.cg (f := fun e => wedgeCovector (ev ∘ bif b then X.ρ else X.d) s ⬝ᵥ (bif b then (X.J e).1 else (X.J e)⁻¹.1ᵀ).map ev *ᵥ w) ?_ ((X.ad.nr t).mono fun e q => .symm ((sl_k _ ((bif b then (X.J e).1 else (X.J e)⁻¹.1ᵀ).map ev) ..).trans (.trans (congrArg (wg · _ s) (funext fun i => ?_)) (wedgeCovector_dotProduct ..).symm)))
  · revert a; cases b <;> intro a
    exacts [by simpa only [cond_false, Matrix.transpose_map, Matrix.mulVec_transpose, dotProduct_comm (wedgeCovector _ s), ← Matrix.dotProduct_mulVec] using (X.co t a (dotProduct_wedgeCovector s)).2, (X.co t (dotProduct_wedgeCovector s) a).1]
  simpa [-ite_mul, RingHom.map_mulVec, ← Function.comp_assoc, show ev ∘ X.σ e = ev from congrArg DFunLike.coe q] using congrArg (ev <| · i) (sl_e (N := fun b e => bif b then (X.J e).1 else (X.J e)⁻¹.1ᵀ) (fun _ _ => rfl) b e)
end

theorem lowest_terms_mem_slot {p : ℕ} [Fact p.Prime] {k : ℕ} {ev : Pt p k} {D : CharacterVariety.DerivationFamily p k} {n : Type} [Fintype n] [DecidableEq n] {m : ℕ} {a b : Fin m → n → padicIntMvPowerSeries p k} {δ : (Fin m → n × n) → padicIntMvPowerSeries p k} (o : ∃ q ≠ (0 : padicIntMvPowerSeries p k), q • δ ∈ WedgePureTensorSpan a b) (j : Fin m) (dr : b j ⬝ᵥ a j = 0) {B : Submodule ℤ_[p] (Fin k → ℤ_[p])} {l : List _} (ol : ∀ x ∈ l, B ≤ LinearMap.ker x) (jo : HasOrderAlong δ D B ev l.length) (u : ev ∘ a j ≠ 0) (z : Fin m → n × n) : (fun s => ev (l.foldr (D ·) (δ (Function.update z j s)))) ∈ wg (ev ∘ a j) '' {w | (ev ∘ b j) ⬝ᵥ w = 0} := by
  obtain ⟨i, u⟩ := Function.ne_iff.1 u
  have h1 := jo.r ol le_rfl (mixed_tensor_slot_relation o j z (κ := b j) (s := (i, ·)) fun w q => by
    simp only [wg, mul_sub, sum_sub_distrib]
    rw [show ∑ r, b j r * (a j i * w r) = a j i * (b j ⬝ᵥ w) by rw [dotProduct, mul_sum]; exact sum_congr rfl fun r _ => by ring, show ∑ r, b j r * (w i * a j r) = w i * (b j ⬝ᵥ a j) by rw [dotProduct, mul_sum]; exact sum_congr rfl fun r _ => by ring, q, dr, mul_zero, mul_zero, sub_zero])
  have h2 s := jo.r ol le_rfl (mixed_tensor_slot_relation o j z (κ := ![a j i, a j s.2, -a j s.1]) (s := ![s, (i, s.1), (i, s.2)]) fun w _ => by simp [Fin.sum_univ_three, wg]; ring)
  exact ⟨(ev (a j i))⁻¹ • _, (dotProduct_smul ..).trans (smul_eq_zero_of_right _ h1), funext fun s => by have := h2 s; simp [Fin.sum_univ_three, wg] at this u ⊢; field_simp; linear_combination -this⟩

section
variable {K : Type} [Field K]
theorem sum_linear_combination_mul_comm {ι κ : Type} [Fintype ι] [Fintype κ] (c : ι → K) (u : ι → κ → K) (w : κ → K) : ∑ r, (∑ i, c i * u i r) * w r = ∑ i, c i * ∑ r, u i r * w r := by
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun r _ => by ring
theorem eq_zero_of_left_inverse_of_contraction_zero {ι κ Y : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {c : κ → ι → K} {β : ι → κ → K} (hc : ∀ m r, ∑ i, c m i * β i r = (Pi.single m (1 : K) : κ → K) r) {V : Y → κ → K} (R : ∀ i s, ∑ r, β i r * V s r = 0) (s : Y) (m : κ) : V s m = 0 := by
  have h := sum_linear_combination_mul_comm (c m) β (V s)
  simp only [hc, R, mul_zero, sum_const_zero] at h
  simpa [Pi.single_apply] using h
theorem antisymm_of_left_inverse_of_contraction_antisymm {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (c : κ → ι → K) (β : ι → κ → K) (V : ι → κ → K) (hc : ∀ m r, ∑ i, c m i * β i r = (Pi.single m (1 : K) : κ → K) r) (R : ∀ i j, ∑ r, β i r * V j r + ∑ r, β j r * V i r = 0) (m m' : κ) : ∑ j, c m' j * V j m + ∑ i, c m i * V i m' = 0 := by
  have h1 : ∀ m'' j, V j m'' = ∑ i, c m'' i * ∑ r, β i r * V j r := fun m'' j => by
    rw [← sum_linear_combination_mul_comm]; simp [hc, Pi.single_apply]
  have e1 : ∑ j, c m' j * V j m = ∑ j, ∑ i, c m' j * c m i * ∑ r, β i r * V j r := sum_congr rfl fun j _ => by
    rw [h1 m j, mul_sum]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, c m i * V i m' = ∑ j, ∑ i, c m' j * c m i * ∑ r, β j r * V i r := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => by rw [h1 m' i, mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [e1, e2, ← sum_add_distrib]
  refine sum_eq_zero fun j _ => ?_
  rw [← sum_add_distrib]
  exact sum_eq_zero fun i _ => by linear_combination (c m' j * c m i) * R i j
theorem two_mul_quadratic_relation_of_polarized {ι : Type} [Fintype ι] (c a1 a2 a3 v1 v2 v3 : ι → K) (R : ∀ i j, a1 j * v1 i + a1 i * v1 j + (a2 j * v2 i + a2 i * v2 j) - (a3 j * v3 i + a3 i * v3 j) = 0) : 2 * ((∑ i, c i * a1 i) * (∑ j, c j * v1 j) + (∑ i, c i * a2 i) * (∑ j, c j * v2 j) - (∑ i, c i * a3 i) * (∑ j, c j * v3 j)) = 0 := by
  have hE : (∑ i, c i * a1 i) * (∑ j, c j * v1 j) + (∑ i, c i * a2 i) * (∑ j, c j * v2 j) - (∑ i, c i * a3 i) * (∑ j, c j * v3 j) = ∑ i, ∑ j, c i * c j * (a1 i * v1 j + a2 i * v2 j - a3 i * v3 j) := by
    simp only [sum_mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hS : ∑ i, ∑ j, c i * c j * (a1 i * v1 j + a2 i * v2 j - a3 i * v3 j) = ∑ i, ∑ j, c i * c j * (a1 j * v1 i + a2 j * v2 i - a3 j * v3 i) := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [two_mul, hE]
  nth_rewrite 2 [hS]
  rw [← sum_add_distrib]
  refine sum_eq_zero fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_eq_zero fun j _ => by linear_combination (c i * c j) * R i j
theorem symplectic_matrix_eq_zero_of_ne_swap {g : ℕ} (m t : Fin g ⊕ Fin g) (h : t ≠ m.swap) : Matrix.J (Fin g) K m t = 0 := by
  rcases m with a | a <;> rcases t with b | b <;> simp [Matrix.J, Matrix.one_apply] <;> intro e <;> subst e <;> simp at h
theorem symplectic_matrix_swap_ne_zero {g : ℕ} (m : Fin g ⊕ Fin g) : Matrix.J (Fin g) K m m.swap ≠ 0 := by
  rcases m with a | a <;> simp [Matrix.J]
end

section
variable {K : Type} [Field K] [CharZero K]
theorem eq_zero_of_contraction_and_wedge_zero {ι Dr : Type} [Fintype ι] {g : ℕ} (ε : K) (ε0 : ε ≠ 0) (e : ι → Dr) (β α : Dr → Fin g ⊕ Fin g → K) (V : Dr → (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) → K)
    (hα : ∀ x t, α x t = ε * ∑ r, β x r * Matrix.J (Fin g) K r t) (hc0 : ∀ m, ∃ c : ι → K, ∀ r, ∑ i, c i * β (e i) r = (Pi.single m (1 : K) : Fin g ⊕ Fin g → K) r)
    (an : ∀ x s1 s2, V x (s1, s2) + V x (s2, s1) = 0) (R2 : ∀ x y s, ∑ r, (β y r * V x (s, r) + β x r * V y (s, r)) = 0)
    (R1 : ∀ x y t s1 s2, α y t * V x (s1, s2) + α x t * V y (s1, s2) + (α y s2 * V x (t, s1) + α x s2 * V y (t, s1)) - (α y s1 * V x (t, s2) + α x s1 * V y (t, s2)) = 0) (y : Dr) : V y = 0 := by
  choose c hc using hc0
  have hα' : ∀ m t, ∑ i, c m i * α (e i) t = ε * Matrix.J (Fin g) K m t := fun m t => by
    rw [show ∑ i, c m i * α (e i) t = ε * ∑ i, c m i * ∑ r, β (e i) r * Matrix.J (Fin g) K r t by rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [hα]; ring, ← sum_linear_combination_mul_comm]
    simp [hc, Pi.single_apply]
  have p1 : ∀ m s r, ∑ j, c m j * V (e j) (s, r) + ∑ j, c m j * V (e j) (r, s) = 0 := fun m s r => by
    rw [← sum_add_distrib]; exact sum_eq_zero fun j _ => by linear_combination c m j * an (e j) s r
  have p2 : ∀ s m m', ∑ j, c m' j * V (e j) (s, m) + ∑ j, c m j * V (e j) (s, m') = 0 := fun s m m' =>
    antisymm_of_left_inverse_of_contraction_antisymm c (fun i r => β (e i) r) (fun j r => V (e j) (s, r)) hc (fun i j => by rw [← sum_add_distrib]; exact R2 (e j) (e i) s) m m'
  have p3 : ∀ m s1 s2, s1 ≠ m.swap → s2 ≠ m.swap → ∑ j, c m j * V (e j) (s1, s2) = 0 := fun m s1 s2 h1 h2 => by
    have q := two_mul_quadratic_relation_of_polarized (c m) (fun i => α (e i) m.swap) (fun i => α (e i) s2) (fun i => α (e i) s1) (fun i => V (e i) (s1, s2)) (fun i => V (e i) (m.swap, s1)) (fun i => V (e i) (m.swap, s2)) (fun i j => R1 (e i) (e j) m.swap s1 s2)
    simp only [hα', symplectic_matrix_eq_zero_of_ne_swap m s2 h2, symplectic_matrix_eq_zero_of_ne_swap m s1 h1, mul_zero, zero_mul, add_zero, sub_zero] at q
    have := symplectic_matrix_swap_ne_zero (K := K) m
    simpa [ε0, this] using q
  have hr : ∀ m r, r ≠ m.swap → ∑ j, c m j * V (e j) (m.swap, r) = 0 := fun m r hr => by
    by_cases hm : r = m
    · rw [hm]; linear_combination (p2 m.swap m m) / 2
    · have := p2 m.swap r m
      rw [p3 r m.swap m (fun h => hm (by have := congrArg Sum.swap h; simpa using this.symm)) (fun h => hr (by rw [h, Sum.swap_swap])), add_zero] at this
      exact this
  have p4 : ∀ m s r, ∑ j, c m j * V (e j) (s, r) = 0 := fun m s r => by
    by_cases hs : s = m.swap
    · by_cases hr' : r = m.swap
      · subst hs; subst hr'; linear_combination (p1 m m.swap m.swap) / 2
      · subst hs; exact hr m r hr'
    · by_cases hr' : r = m.swap
      · subst hr'; linear_combination p1 m s m.swap - hr m s hs
      · exact p3 m s r hs hr'
  funext q
  obtain ⟨s, m⟩ := q
  have h := sum_linear_combination_mul_comm (c m) (fun i r => β (e i) r) (fun r => V y (s, r))
  have h2 : ∑ i, c m i * ∑ r, β (e i) r * V y (s, r) = 0 := by
    have e1 : ∀ i, ∑ r, β (e i) r * V y (s, r) = -∑ r, β y r * V (e i) (s, r) := fun i => by
      have := R2 (e i) y s; rw [sum_add_distrib] at this; linear_combination this
    have e2 : ∑ i, c m i * ∑ r, β y r * V (e i) (s, r) = ∑ r, β y r * ∑ i, c m i * V (e i) (s, r) := by
      simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun r _ => sum_congr rfl fun i _ => by ring
    simp only [e1, mul_neg, sum_neg_distrib, e2, p4, mul_zero, sum_const_zero, neg_zero]
  rw [← h] at h2
  simpa [hc, Pi.single_apply] using h2
end

section
variable {p : ℕ} [Fact p.Prime] {k : ℕ} {ev : Pt p k} {D : CharacterVariety.DerivationFamily p k}
theorem first_derivative_of_linear_relation {I : Type} [Fintype I] {κ F : I → padicIntMvPowerSeries p k} (H : ∑ i, κ i * F i = 0) (z : ∀ i, ev (κ i) = 0) (x : Module.Dual ℤ_[p] (Fin k → ℤ_[p])) : ∑ i, ev (D x (κ i)) * ev (F i) = 0 := by
  have := congrArg (fun f => ev (D x f)) H
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, z, zero_mul, zero_add, map_zero] at this
  exact (sum_congr rfl fun i _ => by ring).trans this
theorem second_derivative_of_linear_relation {I : Type} [Fintype I] {κ F : I → padicIntMvPowerSeries p k} (H : ∑ i, κ i * F i = 0) (z : ∀ i, ev (κ i) = 0) (z' : ∀ i, ev (F i) = 0) (x y : Module.Dual ℤ_[p] (Fin k → ℤ_[p])) : ∑ i, (ev (D y (κ i)) * ev (D x (F i)) + ev (D x (κ i)) * ev (D y (F i))) = 0 := by
  have := congrArg (fun f => ev (D x (D y f))) H
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, z, z', zero_mul, zero_add, add_zero, map_zero] at this
  exact (sum_congr rfl fun i _ => by ring).trans this
theorem mixed_tensor_order_two {g m : ℕ} {a b : Fin m → Fin g ⊕ Fin g → padicIntMvPowerSeries p k} {δ : (Fin m → (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g)) → padicIntMvPowerSeries p k} (o : ∃ q ≠ (0 : padicIntMvPowerSeries p k), q • δ ∈ WedgePureTensorSpan a b) (j : Fin m) (dr : b j ⬝ᵥ a j = 0) (za : ∀ r, ev (a j r) = 0) (zb : ∀ r, ev (b j r) = 0) {ι : Type} [Fintype ι] (e : ι → Module.Dual ℤ_[p] (Fin k → ℤ_[p])) (ε : ℂ_[p]) (ε0 : ε ≠ 0)
    (hα : ∀ x t, ev (D x (a j t)) = ε * ∑ r, ev (D x (b j r)) * Matrix.J (Fin g) ℂ_[p] r t) (hc0 : ∀ t, ∃ c : ι → ℂ_[p], ∀ r, ∑ i, c i * ev (D (e i) (b j r)) = (Pi.single t (1 : ℂ_[p]) : Fin g ⊕ Fin g → ℂ_[p]) r) : HasOrderAlong δ D ⊥ ev 2 := by
  have an : ∀ z s1 s2, δ (Function.update z j (s1, s2)) + δ (Function.update z j (s2, s1)) = 0 := fun z s1 s2 => by
    simpa [Fin.sum_univ_two] using mixed_tensor_slot_relation o j z (κ := ![1, 1]) (s := ![(s1, s2), (s2, s1)]) fun w _ => by simp [Fin.sum_univ_two, wg]; ring
  have R2 : ∀ z i, ∑ r, b j r * δ (Function.update z j (i, r)) = 0 := fun z i => mixed_tensor_slot_relation o j z (κ := b j) (s := (i, ·)) fun w q => by
    simp only [wg, mul_sub, sum_sub_distrib]
    rw [show ∑ r, b j r * (a j i * w r) = a j i * (b j ⬝ᵥ w) by rw [dotProduct, mul_sum]; exact sum_congr rfl fun r _ => by ring, show ∑ r, b j r * (w i * a j r) = w i * (b j ⬝ᵥ a j) by rw [dotProduct, mul_sum]; exact sum_congr rfl fun r _ => by ring, q, dr, mul_zero, mul_zero, sub_zero]
  have z0 : ∀ z s r, ev (δ (Function.update z j (s, r))) = 0 := by
    choose c hc using hc0
    exact fun z s r => eq_zero_of_left_inverse_of_contraction_zero (V := fun s r => ev (δ (Function.update z j (s, r)))) hc (fun i s => first_derivative_of_linear_relation (R2 z s) zb (e i)) s r
  have z1 : ∀ z x s, ev (D x (δ (Function.update z j s))) = 0 := fun z x s => by
    have := eq_zero_of_contraction_and_wedge_zero ε ε0 e (fun x r => ev (D x (b j r))) (fun x t => ev (D x (a j t))) (fun x s => ev (D x (δ (Function.update z j s)))) hα hc0
      (fun x s1 s2 => by simpa [map_add] using congrArg (fun f => ev (D x f)) (an z s1 s2))
      (fun x y s => second_derivative_of_linear_relation (R2 z s) zb (fun r => z0 z s r) x y)
      (fun x y t s1 s2 => by
        have := second_derivative_of_linear_relation (ev := ev) (D := D) (mixed_tensor_slot_relation o j z (κ := ![a j t, a j s2, -a j s1]) (s := ![(s1, s2), (t, s1), (t, s2)]) fun w _ => by simp [Fin.sum_univ_three, wg]; ring) (fun u => by fin_cases u <;> simp [za]) (fun u => by fin_cases u <;> simp [z0]) x y
        simp [Fin.sum_univ_three] at this
        linear_combination this) x
    simpa using congrFun this s
  intro l y _ hl
  rcases l with _ | ⟨x, _ | ⟨x', l⟩⟩
  · simpa using z0 y (y j).1 (y j).2
  · simpa using z1 y x (y j)
  · simp at hl
end

section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {W : GermWeightData p G} {X : Fd p W}
theorem exists_tangent_vectors_on_second_disc {k : ℕ} {g : G →* (Fin k → ℤ_[p]) ≃ₗ[ℤ_[p]] Fin k → ℤ_[p]} {σ : G →* RingAut (padicIntMvPowerSeries p k)} {π : Bool → padicIntMvPowerSeries p X.h →+* padicIntMvPowerSeries p k} (pd : IsSecondDiscWithSplitMaps X g σ π) (b : Bool) {ev : Pt p k} (ct : Continuous ev) (l : IsPointOfLevel (ev.comp (π b)) 0) {D : CharacterVariety.DerivationFamily p k} (dr : CharacterVariety.IsInvariantDerivation D) : ∃ y : Fin X.h → Module.Dual ℤ_[p] (Fin k → ℤ_[p]), ∀ i r, ev (D (y i) (π b (X.ρ r))) = X.a i r := by
  obtain ⟨-, -, -, L, L', hLL, hL⟩ := pd.2 b
  refine ⟨fun i => LinearMap.proj i ∘ₗ L', fun i r => ?_⟩
  have h1 : ∀ a, ev (th p (L a)) = 1 := fun a => by simpa [hL] using l.2 a
  have h2 : ∀ a, L' (L a) = a := fun a => by simpa using LinearMap.congr_fun hLL a
  rw [X.hr]
  simp [X.k, hL, (dr (LinearMap.proj i ∘ₗ L')).2, continuous_eval_smul ct, h1, h2, Fd.a]
theorem disc_tangent_vectors_span (n : X.LayerChainCondition) (hh : X.h = 2 * X.U.g) (v : Fin X.U.g ⊕ Fin X.U.g → ℂ_[p]) : ∃ c : Fin X.h → ℂ_[p], ∀ r, ∑ i, c i * X.a i r = v r := by
  have li : LinearIndependent ℂ_[p] X.a := X.ak (T := fun k _ _ _ _ _ _ _ _ _ _ _ a _ _ => LinearIndependent k a) (by unfold ProPGrothendieck.MonodromyTensorLemmas.K.ForAllNonisotropicChains; intros; assumption) n
  have sp := li.span_eq_top_of_card_eq_finrank' (by simp [Module.finrank_fintype_fun_eq_card]; omega)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 (sp ▸ Submodule.mem_top : v ∈ Submodule.span ℂ_[p] (Set.range X.a))
  exact ⟨c, fun r => by simpa using congrFun hc r⟩
end

theorem weightsAndOrdersOfMixedSlots_holds : WeightsAndOrdersOfMixedSlots := by
  intro p _ G _ _ _ W X k g σ π hh pd δ D ev dr hq t
  rcases Nat.eq_zero_or_pos X.U.g with g0 | g0
  · have : IsEmpty (Fin X.U.g ⊕ Fin X.U.g) := by rw [g0]; infer_instance
    exact ⟨fun _ _ y => isEmptyElim (y 0).1, fun _ _ y => isEmptyElim (y 0).1⟩
  have n : X.LayerChainCondition := by first | exact ni_of_genus_lt X (by omega) | exact ni_of_genus_lt X coneFrameCocycles_holds (by omega)
  have tb : ∀ b, Tq (ev.comp (π b)) := fun b => t.elim fun m l => ⟨m, torsion_level_comp_split_map pd b l⟩
  have hρd : X.ρ ⬝ᵥ X.d = 0 := by simp [dotProduct_comm X.ρ, X.hd, vecMul_J_dotProduct_eq_neg_mu, SurfaceGroupOuterActions.mu, mul_comm]
  have dr0 : (π false ∘ X.ρ) ⬝ᵥ (π false ∘ X.d) = 0 := by rw [← RingHom.map_dotProduct, hρd, map_zero]
  have dr1 : (π true ∘ X.d) ⬝ᵥ (π true ∘ X.ρ) = 0 := by rw [← RingHom.map_dotProduct, dotProduct_comm, hρd, map_zero]
  have ct : Continuous ev := t.choose_spec.1
  refine ⟨fun B l y ol jo => ?_, fun hb => ?_⟩
  · refine tensor_mem_weight_sum_of_slots ev (fun j e => ![π false (X.u e) • ((X.J e)⁻¹.1ᵀ ⊗ₖ (X.J e)⁻¹.1ᵀ).map (π false), ((X.J e).1 ⊗ₖ (X.J e).1).map (π true)] j) (fun e s t => by simp [tn, Fin.prod_univ_two, mul_assoc]) (fun j => (bif ![false, true] j then -1 else 1) - if IsPointOfLevel (ev.comp (π (![false, true] j))) 0 then 1 else 0) ?_ (fun j => {v | ¬ IsPointOfLevel (ev.comp (π (![false, true] j))) 0 → v ∈ wg (ev.comp (π (![false, true] j)) ∘ bif ![false, true] j then X.ρ else X.d) '' {w | (ev.comp (π (![false, true] j)) ∘ bif ![false, true] j then X.d else X.ρ) ⬝ᵥ w = 0}}) (fun j => ?_) y
    · rw [Fintype.sum_bool, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, cond_true, cond_false]
      by_cases h0 : IsPointOfLevel (ev.comp (π false)) 0 <;> by_cases h1 : IsPointOfLevel (ev.comp (π true)) 0 <;> simp [h0, h1] <;> norm_num
    fin_cases j
    · refine ⟨fun v hv s => GermWeightData.cg (slot_weight_at_torsion_point n (tb false) false hv s) (.of_forall fun e => sum_congr rfl fun t' _ => ?_), fun z => by intro hr; exact lowest_terms_mem_slot hq 0 dr0 ol jo (Fd.d0 (tb false) fun h => hr ((Fd.l0 (tb false)).2 h)) z⟩
      simp [Matrix.kroneckerMap_apply, Matrix.kronecker_apply, map_mul]
      try ring
    · refine ⟨fun v hv s => GermWeightData.cg (slot_weight_at_torsion_point n (tb true) true hv s) (.of_forall fun e => sum_congr rfl fun t' _ => ?_), fun z => by intro hr; exact lowest_terms_mem_slot hq 1 dr1 ol jo (fun h => hr ((Fd.l0 (tb true)).2 h)) z⟩
      simp [Matrix.kroneckerMap_apply, Matrix.kronecker_apply, map_mul]
      try ring
  · obtain ⟨b, lb⟩ := hb
    obtain ⟨y, hy⟩ := exists_tangent_vectors_on_second_disc pd b ct lb dr
    have zρ : (ev.comp (π b)) ∘ X.ρ = 0 := (Fd.l0 (tb b)).1 lb
    have zd : (ev.comp (π b)) ∘ X.d = 0 := by rw [X.hd, map_comp_vecMul_J, zρ, Matrix.zero_vecMul]
    have hj : ∀ x, (fun r => ev (D x (π b (X.d r)))) = (fun r => ev (D x (π b (X.ρ r)))) ᵥ* Matrix.J (Fin X.U.g) ℂ_[p] := fun x => by
      have h := comp_vecMul_symplectic_matrix (fun r => ev (D x r)) (fun r => by simp) (π b ∘ X.ρ)
      rw [← map_comp_vecMul_J, ← X.hd] at h
      exact h
    cases b
    · refine mixed_tensor_order_two hq 0 dr0 (fun r => congrFun zd r) (fun r => congrFun zρ r) y 1 one_ne_zero (fun x t => ?_) (fun t => (disc_tangent_vectors_span n hh (Pi.single t 1)).imp fun c hc r => by simpa [hy] using hc r)
      simpa [Matrix.vecMul, dotProduct] using congrFun (hj x) t
    · refine mixed_tensor_order_two hq 1 dr1 (fun r => congrFun zρ r) (fun r => congrFun zd r) y (-1) (by norm_num) (fun x t => ?_) (fun t => ?_)
      · have h2 := congrFun (congrArg (· ᵥ* Matrix.J (Fin X.U.g) ℂ_[p]) (hj x)) t
        simp only [Matrix.vecMul_vecMul, Matrix.J_squared, Matrix.vecMul_neg, Matrix.vecMul_one] at h2
        simp [Matrix.vecMul, dotProduct] at h2 ⊢
        linear_combination h2
      · obtain ⟨c, hc⟩ := disc_tangent_vectors_span n hh (-(Pi.single t 1 ᵥ* Matrix.J (Fin X.U.g) ℂ_[p]))
        refine ⟨c, fun r => ?_⟩
        have e1 : ∀ i, ev (D (y i) (π true (X.d r))) = ∑ s, X.a i s * Matrix.J (Fin X.U.g) ℂ_[p] s r := fun i => by
          simpa [Matrix.vecMul, dotProduct, hy] using congrFun (hj (y i)) r
        simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, Matrix.cons_val_fin_one, Function.comp_apply, e1]
        rw [← sum_linear_combination_mul_comm]
        simp only [hc]
        have h3 := congrFun (show (-(Pi.single t (1 : ℂ_[p]) ᵥ* Matrix.J (Fin X.U.g) ℂ_[p])) ᵥ* Matrix.J (Fin X.U.g) ℂ_[p] = Pi.single t 1 by rw [Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.J_squared, Matrix.vecMul_neg, Matrix.vecMul_one, neg_neg]) r
        exact h3
end ProPGrothendieck.BigImage₂
