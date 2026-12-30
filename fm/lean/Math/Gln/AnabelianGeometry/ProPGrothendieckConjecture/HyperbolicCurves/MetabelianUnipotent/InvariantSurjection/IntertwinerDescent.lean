import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.IsolatedRows
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Intertwining.Commutators

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter
open scoped Matrix
section
variable {K G : Type} [Field K] [Group G] {a r : ℕ} {ρ : G →* Matrix (Fin a) (Fin a) K} {τ : G →* Matrix (Fin r) (Fin r) K}
theorem exists_intertwinesOnCommutators_of_baseChange {L : Type} [Field L] [Algebra K L] {B : Matrix (Fin a) (Fin r) L} {p q} (e : B p q ≠ 0)
    (h : ∀ g, ∃ c : L, (ρ g).map (algebraMap K L) * B = c • B * (τ g).map (algebraMap K L)) : ∃ X, IntertwinesOnCommutators ρ τ X ∧ X p q ≠ 0 := by
  have n : B ≠ 0 := fun z => e (by rw [z]; rfl)
  choose c h using h
  have m : ∀ g k d d', (ρ g).map (algebraMap K L) * B = d • B * (τ g).map (algebraMap K L) → (ρ k).map (algebraMap K L) * B = d' • B * (τ k).map (algebraMap K L) →
      (ρ (g * k)).map (algebraMap K L) * B = (d * d' : L) • B * (τ (g * k)).map (algebraMap K L) := fun g k d d' p q => by
    rw [map_mul, map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, q, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, p]
    simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_comm d]
  have i : ∀ g, c g * c g⁻¹ = 1 := fun g => by
    have := m _ _ _ _ (h g) (h g⁻¹)
    simp only [mul_inv_cancel, map_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.mul_one] at this
    exact smul_left_injective L n (this.symm.trans (one_smul _ _).symm)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual K L, f (B p q) ≠ 0 := by
    by_contra! s
    exact e ((Module.forall_dual_apply_eq_zero_iff K _).1 s)
  refine ⟨B.map f, fun g k => Matrix.ext fun x y => ?_, hf⟩
  have := m _ _ _ _ (m _ _ _ _ (m _ _ _ _ (h g) (h k)) (h g⁻¹)) (h k⁻¹)
  rw [show c g * c k * c g⁻¹ * c k⁻¹ = 1 by linear_combination c k * c k⁻¹ * i g + i k, one_smul] at this
  have := congrArg f (congrFun (congrFun this x) y)
  simp only [Matrix.mul_apply, Matrix.map_apply, mul_comm (B _ _), ← Algebra.smul_def, map_sum, map_smul, smul_eq_mul] at this
  simpa only [Matrix.mul_apply, Matrix.map_apply, mul_comm (f _)] using this
theorem intertwinesOnCommutators_sub_smul {X Y : Matrix (Fin a) (Fin r) K} (x : IntertwinesOnCommutators ρ τ X) (y : IntertwinesOnCommutators ρ τ Y) (c : K) : IntertwinesOnCommutators ρ τ (X - c • Y) := fun g g' => by
  rw [Matrix.mul_sub, Matrix.sub_mul, x, Matrix.mul_smul, y, Matrix.smul_mul]
theorem exists_twist_intertwinesOnCommutators (σ : K ≃+* K) (v : Matrix (Fin a) (Fin a) K) (w : Fin r → Kˣ) (k : MulAut G)
    (hk : ∀ g, ρ (k g) * v = v * (ρ g).map σ ∧ ∀ i j, τ (k g) i j * w j = w i * σ (τ g i j)) {X : Matrix (Fin a) (Fin r) K} (p : IntertwinesOnCommutators ρ τ X) :
    ∃ Y, IntertwinesOnCommutators ρ τ Y ∧ ∀ i j, (∀ n ≠ i, v i n = 0 ∨ X n j = 0) → Y i j * w j = v i i * σ (X i j) := by
  let D : Matrix (Fin r) (Fin r) K := Matrix.diagonal fun j => ((w j)⁻¹ : Kˣ)
  refine ⟨v * X.map σ * D, fun g g' => ?_, fun i j s => ?_⟩
  · obtain ⟨g, rfl⟩ := k.surjective g
    obtain ⟨g', rfl⟩ := k.surjective g'
    simp only [← map_inv, ← map_mul k]
    have d : ∀ g, (τ g).map σ * D = D * τ (k g) := fun g => Matrix.ext fun i j => by
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, Units.mul_inv_eq_iff_eq_mul, mul_assoc, (hk g).2, Units.inv_mul_cancel_left]
    have := congrArg (·.map σ) (p g g')
    simp only [Matrix.map_mul] at this
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (hk _).1, Matrix.mul_assoc v, this, Matrix.mul_assoc _ D, ← d]
    simp only [Matrix.mul_assoc]
  · simp only [D]
    rw [Matrix.mul_diagonal, mul_assoc, Units.inv_mul, mul_one, Matrix.mul_apply, Finset.sum_eq_single i (fun i' _ d => ?_) (by simp), Matrix.map_apply]
    rcases s i' d with l | l <;> simp [l]
end
theorem y7_holds : Y7 := by
  intro K L G E _ _ _ _ _ a r ρ τ B 𝓔 σ v w hr b h ev R hR iso i₀ j₀ n
  by_contra nr
  have fst : ∀ X ≠ 0, IntertwinesOnCommutators ρ τ X → ∀ j, ∃ i, X i j ≠ 0 ∧ ∀ i' < i, X i' j = 0 := fun X x p j => by
    obtain ⟨i, i1, i2⟩ := wellFounded_lt.has_min {i | X i j ≠ 0} (by
      by_contra s
      exact x (intertwinesOnCommutators_eq_zero_of_col_eq_zero hr b p j fun i => by_contra fun o => s ⟨i, o⟩))
    exact ⟨i, i1, fun i' l => by_contra fun o => i2 i' o l⟩
  obtain ⟨i, ⟨j, X₀, p₀, x₀, nj⟩, mn⟩ := wellFounded_lt.has_min {i | ∃ j X, IntertwinesOnCommutators ρ τ X ∧ X i j ≠ 0 ∧ ¬ R i j} (by
    obtain ⟨X, p, x⟩ := exists_intertwinesOnCommutators_of_baseChange n h
    exact ⟨i₀, j₀, X, p, x, nr⟩)
  have nz : ∀ X : Matrix (Fin a) (Fin r) K, X i j = 1 → X ≠ 0 := fun X x z => by simp [z] at x
  have key : ∀ l, ∃ (z : Fin a) (f : Kˣ), (l = j → z = i) ∧ ∀ᶠ e in 𝓔, v e z z * σ e f * w e j = v e i i * f * w e l := fun l => by
    by_cases lj : l = j
    · exact ⟨i, 1, fun _ => rfl, .of_forall fun e => by simp [lj]⟩
    obtain ⟨z, ⟨X, p, x, x1, x2⟩, mx⟩ := wellFounded_gt.has_min {z | ∃ X, IntertwinesOnCommutators ρ τ X ∧ X i j = 1 ∧ X z l ≠ 0 ∧ ∀ i' < z, X i' l = 0} (by
      have p := intertwinesOnCommutators_sub_smul p₀ p₀ (1 - (X₀ i j)⁻¹)
      have x : (X₀ - (1 - (X₀ i j)⁻¹) • X₀) i j = 1 := by
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp
        ring
      obtain ⟨z, m⟩ := fst _ (nz _ x) p l
      exact ⟨z, _, p, x, m⟩)
    refine ⟨z, Units.mk0 _ x1, fun o => absurd o lj, (ev.and iso).mono fun e ⟨⟨t, k, hk⟩, u⟩ => ?_⟩
    obtain ⟨Y, y, y1⟩ := exists_twist_intertwinesOnCommutators (σ e) (v e) (w e) k hk p
    have a1 := y1 i j fun n d => by
      rcases d.lt_or_gt with o | o
      · by_cases s : R n j
        · exact .inl (u n j i s d.symm).2
        · exact .inr (by_contra fun q => mn n ⟨j, X, p, q, s⟩ o)
      · exact .inl ((t i n).2 o)
    have a2 : ∀ m ≤ z, Y m l * w e l = v e m m * σ e (X m l) := fun m o => y1 m l fun n d => by
      rcases d.lt_or_gt with q | q
      · exact .inr (x2 n (q.trans_le o))
      · exact .inl ((t m n).2 q)
    have a3 : Y z l - Y i j * X z l = 0 := by
      by_contra s
      have q := intertwinesOnCommutators_sub_smul p (intertwinesOnCommutators_sub_smul y p (Y i j)) (X z l / (Y z l - Y i j * X z l))
      have q1 : (X - (X z l / (Y z l - Y i j * X z l)) • (Y - Y i j • X)) i j = 1 := by simp [x]
      obtain ⟨z', c1, c2⟩ := fst _ (nz _ q1) q l
      refine mx z' ⟨_, q, q1, c1, c2⟩ (lt_of_not_ge fun o => c1 ?_)
      rcases o.eq_or_lt with rfl | o
      · simp [s]
      · have := a2 z' o.le
        rw [x2 z' o, map_zero, mul_zero, Units.mul_left_eq_zero] at this
        simp [this, x2 z' o]
    rw [x, map_one, mul_one] at a1
    simp only [Units.val_mk0]
    linear_combination (X z l * w e l) * a1 - w e j * a2 z le_rfl + (w e j * w e l) * a3
  choose z f zj k using key
  refine nj (zj j rfl ▸ hR z f ((eventually_all.2 k).mono fun e q m l => ?_) j)
  refine mul_right_cancel₀ (w e j).ne_zero ?_
  linear_combination (w e l * f l) * q m - (w e m * f m) * q l
end ProPGrothendieck.HyperbolicCurves
