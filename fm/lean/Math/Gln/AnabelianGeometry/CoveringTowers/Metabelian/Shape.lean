import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Laurent
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.LeadingPole
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Weights

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian.Bundle

open MvPowerSeries

variable {p n j : ℕ} [Fact p.Prime] {μ : Matrix (Index n) (Index n) (Transverse p n)}
  {δ : Matrix (Index n) (Index n) (Ambient p n)}

variable (μ δ) in
structure Relations (A : Matrix (Index n) (Index n) ℤ_[p]) where
  s : Index n → Transverse p n
  P : ℤ → ℤ → Matrix (Index n) (Index n) (Transverse p n)
  Q : ℤ → ℤ → Matrix (Index n) (Index n) (Transverse p n)
  ε : ℤ → ℤ → Matrix (Index n) (Index n) (Transverse p n)
  linear : HasLinearPart s A
  const_P : (P 0 0).map constantCoeff = A
  const_Q : (Q 0 0).map constantCoeff = A
  P_eq_zero : ∀ a b, b < 0 → P a b = 0
  Q_eq_zero : ∀ a b, a < 0 → Q a b = 0
  eq : ∀ a b, P a b + μ * P (a + 1) (b + 1) + ε a b = Q a b + Q (a + 1) (b + 1) * μ.map (subst s)
  vanishes : ∀ {j}, Vanishes j δ → ∀ a b, Vanishes j (ε a b)
  leading : ∀ {j}, Vanishes j δ → ∀ a b, (∀ a' b', a' + b' < a + b → Vanishes (j + 1) (part a' b' δ)) →
    Vanishes (j + 1) (ε a b - (part a b δ * P 0 0 - Q 0 0 * (part a b δ).map (subst s)))

theorem IsSymmetric.nonempty_relations (h : IsSymmetric (1 + pole μ + δ)) (hδ : δ ∈ overlap p n) {A}
    (hA : A ∈ Matrix.symplecticGroup (Fin n) ℤ_[p]) : Nonempty (Relations μ δ A) := by
  obtain ⟨s, u, g, hs, hu, hg, e⟩ := h.transverse A hA
  have s0 := fun i => (hs i).1
  have m (k) := (hg k).mem_overlap
  have hδ' := substitute_mem s0 hδ
  have v {j} (h : Vanishes j δ) : Vanishes j (substitute s δ) := h.subst (by simp [s0])
  rw [← substitute, substitute_one_add_pole_add μ s0] at e
  simp only [add_mul, mul_add, one_mul, mul_one] at e
  refine ⟨s, (part · · (g 0)), (part · · (g 1)),
    fun a b => part a b (δ * g 0) - part a b (g 1 * substitute s δ), hs,
    (hg 0).constantCoeff_part.trans hu, (hg 1).constantCoeff_part.trans hu, fun _ _ => (hg 0).part_zero,
    fun _ _ => (hg 1).part_one, fun a b => ?_,
    fun h a b => ((h.mul_right _).part a b).sub (((v h).mul_left _).part a b), fun h a b low => ?_⟩
  · have e := congrArg (part a b) e
    have l := mul_mem (pole_mem μ) (m 0)
    have r := mul_mem (m 1) (pole_mem (μ.map (subst s)))
    rw [part_add (add_mem (m 0) l) (mul_mem hδ (m 0)), part_add (m 0) l, part_pole_mul _ (m 0),
      part_add (add_mem (m 1) r) (mul_mem (m 1) hδ'), part_add (m 1) r, part_mul_pole _ (m 1)] at e
    rw [← add_sub_assoc, e, add_sub_cancel_right]
  · refine (((hg 0).part_mul hδ h low).1.sub ((hg 1).part_mul (a := a) (b := b) hδ' (v h) fun a' b' lt =>
      ((low a' b' lt).subst s0).of_eq (part_substitute s0 hδ)).2).of_eq ?_
    rw [part_substitute s0 hδ]
    abel

namespace Relations

variable {A : Matrix (Index n) (Index n) ℤ_[p]} (r : Relations μ δ A)

theorem constantCoeff_s (i) : constantCoeff (r.s i) = 0 := (r.linear i).1

theorem map_sq : (μ * μ).map (subst r.s) = μ.map (subst r.s) * μ.map (subst r.s) := by
  rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero r.constantCoeff_s)]
  exact map_mul (AlgHom.mapMatrix _) μ μ

theorem residue : μ * r.P 0 0 + r.ε (-1) (-1) = r.Q 0 0 * μ.map (subst r.s) := by
  simpa [r.P_eq_zero, r.Q_eq_zero] using r.eq (-1) (-1)

theorem vanishes_residue (h : Vanishes j δ) : Vanishes j (μ * r.P 0 0 - r.Q 0 0 * μ.map (subst r.s)) :=
  (r.vanishes h (-1) (-1)).neg.of_eq (by rw [← r.residue]; abel)

theorem vanishes_sq (h1 : Vanishes 1 μ) (h : Vanishes j δ) (sq : Vanishes j (μ * μ)) :
    Vanishes (j + 1) (μ * μ * r.P 0 0 - r.Q 0 0 * (μ * μ).map (subst r.s)) := by
  have h1' := h1.subst r.constantCoeff_s
  have sq' := sq.subst r.constantCoeff_s
  have e := r.eq 0 0
  rw [zero_add] at e
  refine (((((sq.mul_right (r.P 1 1)).add ((r.vanishes h 0 0).mul_left μ)).sub
    (r.vanishes h (-1) (-1))).mul h1').sub
      (h1.mul' ((sq'.mul_left (r.Q 1 1)).add (r.vanishes h (-1) (-1))))).of_eq ?_
  rw [r.map_sq]
  linear_combination (norm := noncomm_ring) μ * r.residue + r.residue * μ.map (subst r.s) -
    μ * e * μ.map (subst r.s)

theorem vanishes_ε (h1 : Vanishes 1 μ) (h : Vanishes j δ) (sq : Vanishes (j + 1) (μ * μ)) {a b : ℤ}
    (ha : a < 0) (hb : b < 0) (hab : a + b ≤ -4) : Vanishes (j + 1) (r.ε a b) := by
  have e := r.eq (a + 1) (b + 1)
  have v := r.vanishes h (a + 1) (b + 1)
  have left : Vanishes (j + 1) (μ * r.P (a + 1) (b + 1)) := by
    by_cases lt : b + 1 < 0
    · rw [r.P_eq_zero _ _ lt, mul_zero]; exact .zero
    rw [r.Q_eq_zero _ _ (by omega), r.Q_eq_zero _ _ (by omega)] at e
    exact ((sq.mul_right (r.P (a + 1 + 1) (b + 1 + 1))).add (h1.mul' v)).neg.of_eq
      (by linear_combination (norm := noncomm_ring) μ * e)
  have right : Vanishes (j + 1) (r.Q (a + 1) (b + 1) * μ.map (subst r.s)) := by
    by_cases lt : a + 1 < 0
    · rw [r.Q_eq_zero _ _ lt, zero_mul]; exact .zero
    rw [r.P_eq_zero _ _ (by omega), r.P_eq_zero _ _ (by omega)] at e
    refine ((v.mul (h1.subst r.constantCoeff_s)).sub
      ((sq.subst r.constantCoeff_s).mul_left (r.Q (a + 1 + 1) (b + 1 + 1)))).of_eq ?_
    rw [r.map_sq]
    linear_combination (norm := noncomm_ring) e.symm * μ.map (subst r.s)
  have e := r.eq a b
  rw [r.P_eq_zero _ _ hb, r.Q_eq_zero _ _ ha, zero_add, zero_add] at e
  exact (right.sub left).of_eq (by rw [← e]; abel)

end Relations

theorem IsSymmetric.exists_eq_pole {Θ : Matrix (Index n) (Index n) (Ambient p n)} (h : IsSymmetric Θ)
    (hΘ : IsPolar Θ) (hp : p ≠ 2) : ∃ μ, Θ = 1 + pole μ ∧ Vanishes 2 μ ∧ μ * μ = 0 ∧ IsCovariant μ := by
  have θ1 := h.isGauge.vanishes_sub_one
  have θeq (i k d) (hd : d ≠ 0) : coeff d ((Θ - 1) i k) = coeff d (Θ i k) := by
    simp [Matrix.one_apply, apply_ite (coeff d), coeff_one, hd]
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = part (-1) (-1) (Θ - 1) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Θ - 1 - pole μ := ⟨_, rfl⟩
  have split : Θ = 1 + pole μ + δ := by rw [hδ]; abel
  have δeq (i k d) : coeff d (δ i k) = coeff d ((Θ - 1) i k) - simplePole (coeff d (μ i k)) := by
    rw [hδ]; rfl
  have δpolar (i k d) : coeff d (δ i k) ∈ polar p := by
    refine δeq i k d ▸ sub_mem ?_ (simplePole_mem_polar _)
    rcases eq_or_ne d 0 with rfl | hd
    · exact vanishes_iff.1 θ1 i k 0 (by simp) ▸ zero_mem _
    · exact θeq i k d hd ▸ hΘ i k d hd
  have δmem : δ ∈ overlap p n := fun i k d => (mem_evenAway_of_mem_polar (δpolar i k d)).1
  have δres : part (-1) (-1) δ = 0 := by
    rwa [eq_sub_iff_add_eq.1 hδ |>.symm, part_add δmem (pole_mem μ), part_pole, right_eq_add] at hμ
  have vpole {j} (h : Vanishes j μ) : Vanishes j (pole μ) := vanishes_iff.2 fun i k d hd => by
    rw [coeff_pole, vanishes_iff.1 h i k d hd, simplePole, zero_smul]
  have μ1 : Vanishes 1 μ := (θ1.part _ _).of_eq hμ
  have rel {A} (hA : A ∈ Matrix.symplecticGroup (Fin n) ℤ_[p]) := (split ▸ h).nonempty_relations δmem hA
  have equi {j D} (h : ∀ A (r : Relations μ δ A),
      Vanishes (j + 1) (D * r.P 0 0 - r.Q 0 0 * D.map (subst r.s))) : IsEquivariant id j D :=
    fun A hA => (rel hA).elim fun r => ⟨r.s, _, _, r.linear, r.const_P, r.const_Q, h A r⟩
  have step {j} (hj : j = 1 ∨ 3 ≤ j) (v : Vanishes j δ) (sq : Vanishes (j + 1) (μ * μ)) :
      Vanishes (j + 1) δ := vanishes_of_parts δmem fun a b low => by
    by_cases hab : a < 0 ∧ b < 0 ∧ (a + b) % 2 = 0
    swap
    · exact vanishes_iff.2 fun i k d _ => laurent_of_mem_polar (δpolar i k d) hab
    obtain ⟨rfl, rfl⟩ | le : (a = -1 ∧ b = -1) ∨ a + b ≤ -4 := by omega
    · exact Vanishes.zero.of_eq δres
    exact (equi fun A r => ((r.vanishes_ε μ1 v sq hab.1 hab.2.1 le).sub (r.leading v a b low)).of_eq
      (sub_sub_cancel _ _).symm).vanishes hp (v.part a b) hj
  have δ2 : Vanishes 2 δ := step (.inl rfl) ((θ1.sub (vpole μ1)).of_eq hδ) (μ1.mul μ1)
  have μ2 : Vanishes 2 μ := (equi fun A r => r.vanishes_residue δ2).vanishes hp μ1 (.inl rfl)
  have θ2 : Vanishes 2 (Θ - 1) := (δ2.add (vpole μ2)).of_eq (eq_sub_iff_add_eq.1 hδ).symm
  have δ3 : Vanishes 3 δ := vanishes_iff.2 fun i k d lt => by
    rcases eq_or_ne d 0 with rfl | hd
    · exact vanishes_iff.1 δ2 i k 0 (by simp)
    obtain ⟨c, hc⟩ := h.exists_coeff_eq hΘ hd
      (fun i k e he lt' => θeq i k e he ▸ vanishes_iff.1 θ2 i k e (by omega)) i k
    rw [δeq, hμ, coeff_part, θeq i k d hd, hc, ← simplePole, laurent_simplePole, sub_self]
  have all (j) : Vanishes (3 + j) δ ∧ Vanishes (3 + j) (μ * μ) := by
    induction j with
    | zero => exact ⟨δ3, μ2.mul μ1⟩
    | succ j ih =>
      have sq := (equi fun A r => r.vanishes_sq μ1 ih.1 ih.2).vanishes hp ih.2 (by omega)
      exact ⟨step (j := 3 + j) (by omega) ih.1 sq, sq⟩
  refine ⟨μ, by rw [split, eq_zero_of_vanishes 3 fun j => (all j).1, add_zero], μ2,
    eq_zero_of_vanishes 3 fun j => (all j).2, fun A hA => (rel hA).elim fun r => ?_⟩
  exact ⟨r.s, _, _, r.linear, r.const_P, r.const_Q,
    sub_eq_zero.1 (eq_zero_of_vanishes 3 fun j => r.vanishes_residue (all j).1)⟩

theorem transition_eq (a b : Index n → Transverse p n) : transition a b = 1 + pole (Matrix.vecMulVec a b) := by
  rw [transition, add_right_inj]
  ext i k d
  rw [coeff_pole, Matrix.smul_apply, smul_eq_mul, coeff_C_mul, Matrix.map_apply, coeff_map, simplePole,
    Algebra.smul_def, mul_comm]

end MainClauses.AnabelianReciprocity.Tower.Metabelian.Bundle
