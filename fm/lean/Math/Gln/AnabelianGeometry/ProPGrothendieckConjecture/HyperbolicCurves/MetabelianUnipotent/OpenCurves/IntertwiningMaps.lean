import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CohomologyCoordinates

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter
open scoped Matrix
section
variable {K G : Type} [Field K] [Group G] {a r : ℕ} {ρ : G →* Matrix (Fin a) (Fin a) K} {τ : G →* Matrix (Fin r) (Fin r) K}
variable (ρ τ) in
def IsIntertwiningMatrix (X : Matrix (Fin a) (Fin r) K) : Prop := ∀ g : G, ρ g * X = X * τ g
theorem isIntertwiningMatrix_eq_zero_of_col_eq_zero (b : Submodule.span K (Set.range τ) = ⊤) {X : Matrix (Fin a) (Fin r) K} (h : IsIntertwiningMatrix ρ τ X) (j : Fin r) (z : ∀ i, X i j = 0) : X = 0 := by
  have key : ∀ Y ∈ Submodule.span K (Set.range τ), ∀ i, (X * Y) i j = 0 := fun Y m i => by
    induction m using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      rw [← h g]; simp [Matrix.mul_apply, z]
    | zero => simp
    | add _ _ _ _ p q => simp [Matrix.mul_add, p, q]
    | smul t _ _ p => simp [p]
  ext i l
  simpa using key (Matrix.single l j 1) (by rw [b]; trivial) i
theorem exists_isIntertwiningMatrix_entry_ne_zero_of_map {L : Type} [Field L] [Algebra K L] {B : Matrix (Fin a) (Fin r) L} {p q} (e : B p q ≠ 0)
    (h : ∀ g, (ρ g).map (algebraMap K L) * B = B * (τ g).map (algebraMap K L)) : ∃ X, IsIntertwiningMatrix ρ τ X ∧ X p q ≠ 0 := by
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual K L, f (B p q) ≠ 0 := by
    by_contra! s
    exact e ((Module.forall_dual_apply_eq_zero_iff K _).1 s)
  refine ⟨B.map f, fun g => Matrix.ext fun x y => ?_, hf⟩
  have := congrArg f (congrFun (congrFun (h g) x) y)
  simp only [Matrix.mul_apply, Matrix.map_apply, mul_comm (B _ _), ← Algebra.smul_def, map_sum, map_smul, smul_eq_mul] at this
  simpa only [Matrix.mul_apply, Matrix.map_apply, mul_comm (f _)] using this
theorem isIntertwiningMatrix_sub_smul {X Y : Matrix (Fin a) (Fin r) K} (x : IsIntertwiningMatrix ρ τ X) (y : IsIntertwiningMatrix ρ τ Y) (c : K) : IsIntertwiningMatrix ρ τ (X - c • Y) := fun g => by
  rw [Matrix.mul_sub, Matrix.sub_mul, x, Matrix.mul_smul, y, Matrix.smul_mul]
theorem exists_isIntertwiningMatrix_twist (σ : K ≃+* K) (v : Matrix (Fin a) (Fin a) K) (w : Fin r → Kˣ) (k : MulAut G)
    (hk : ∀ g, ρ (k g) * v = v * (ρ g).map σ ∧ ∀ i j, τ (k g) i j * w j = w i * σ (τ g i j)) {X : Matrix (Fin a) (Fin r) K} (p : IsIntertwiningMatrix ρ τ X) :
    ∃ Y, IsIntertwiningMatrix ρ τ Y ∧ ∀ i j, (∀ n ≠ i, v i n = 0 ∨ X n j = 0) → Y i j * w j = v i i * σ (X i j) := by
  let D : Matrix (Fin r) (Fin r) K := Matrix.diagonal fun j => ((w j)⁻¹ : Kˣ)
  refine ⟨v * X.map σ * D, fun g => ?_, fun i j s => ?_⟩
  · obtain ⟨g, rfl⟩ := k.surjective g
    have d : ∀ g, (τ g).map σ * D = D * τ (k g) := fun g => Matrix.ext fun i j => by
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, Units.mul_inv_eq_iff_eq_mul, mul_assoc, (hk g).2, Units.inv_mul_cancel_left]
    have := congrArg (·.map σ) (p g)
    simp only [Matrix.map_mul] at this
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (hk _).1, Matrix.mul_assoc v, this, Matrix.mul_assoc _ D, ← d]
    simp only [Matrix.mul_assoc]
  · simp only [D]
    rw [Matrix.mul_diagonal, mul_assoc, Units.inv_mul, mul_one, Matrix.mul_apply, Finset.sum_eq_single i (fun i' _ d => ?_) (by simp), Matrix.map_apply]
    rcases s i' d with l | l <;> simp [l]
end
theorem y8_holds : Y8 := by
  intro K L G E _ _ _ _ a r ρ τ B 𝓔 σ v w b h ev Z hZ
  refine (fun H => ⟨fun n => by_contra fun s => n (Matrix.ext fun i j => by_contra fun o =>
    H (fun _ _ => False) (fun z t _ => s ⟨z, t⟩) (.of_forall fun _ _ _ _ t => t.elim) i j o), H⟩ : (∀ R : Fin a → Fin r → Prop, (∀ z, Z z → ∀ j, R (z j) j) →
      (∀ᶠ e in 𝓔, ∀ i j n, R i j → n ≠ i → v e i n = 0 ∧ v e n i = 0) → ∀ i j, B i j ≠ 0 → R i j) → _) fun R hR iso i₀ j₀ n => ?_
  by_contra nr
  have fst : ∀ X ≠ 0, IsIntertwiningMatrix ρ τ X → ∀ j, ∃ i, X i j ≠ 0 ∧ ∀ i' < i, X i' j = 0 := fun X x p j => by
    obtain ⟨i, i1, i2⟩ := wellFounded_lt.has_min {i | X i j ≠ 0} (by
      by_contra s
      exact x (isIntertwiningMatrix_eq_zero_of_col_eq_zero b p j fun i => by_contra fun o => s ⟨i, o⟩))
    exact ⟨i, i1, fun i' l => by_contra fun o => i2 i' o l⟩
  obtain ⟨i, ⟨j, X₀, p₀, x₀, nj⟩, mn⟩ := wellFounded_lt.has_min {i | ∃ j X, IsIntertwiningMatrix ρ τ X ∧ X i j ≠ 0 ∧ ¬ R i j} (by
    obtain ⟨X, p, x⟩ := exists_isIntertwiningMatrix_entry_ne_zero_of_map n h
    exact ⟨i₀, j₀, X, p, x, nr⟩)
  have nz : ∀ X : Matrix (Fin a) (Fin r) K, X i j = 1 → X ≠ 0 := fun X x z => by simp [z] at x
  have key : ∀ l, ∃ (z : Fin a) (f : Kˣ), (l = j → z = i) ∧ ∀ᶠ e in 𝓔, v e z z * σ e f * w e j = v e i i * f * w e l := fun l => by
    by_cases lj : l = j
    · exact ⟨i, 1, fun _ => rfl, .of_forall fun e => by simp [lj]⟩
    obtain ⟨z, ⟨X, p, x, x1, x2⟩, mx⟩ := wellFounded_gt.has_min {z | ∃ X, IsIntertwiningMatrix ρ τ X ∧ X i j = 1 ∧ X z l ≠ 0 ∧ ∀ i' < z, X i' l = 0} (by
      have p := isIntertwiningMatrix_sub_smul p₀ p₀ (1 - (X₀ i j)⁻¹)
      have x : (X₀ - (1 - (X₀ i j)⁻¹) • X₀) i j = 1 := by
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp
        ring
      obtain ⟨z, m⟩ := fst _ (nz _ x) p l
      exact ⟨z, _, p, x, m⟩)
    refine ⟨z, Units.mk0 _ x1, fun o => absurd o lj, (ev.and iso).mono fun e ⟨⟨t, k, hk⟩, u⟩ => ?_⟩
    obtain ⟨Y, y, y1⟩ := exists_isIntertwiningMatrix_twist (σ e) (v e) (w e) k hk p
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
      have q := isIntertwiningMatrix_sub_smul p (isIntertwiningMatrix_sub_smul y p (Y i j)) (X z l / (Y z l - Y i j * X z l))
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
  refine nj (zj j rfl ▸ hR z ((hZ z).2 ⟨f, (eventually_all.2 k).mono fun e q m l => ?_⟩) j)
  refine mul_right_cancel₀ (w e j).ne_zero ?_
  linear_combination (w e l * f l) * q m - (w e m * f m) * q l
end ProPGrothendieck.HyperbolicCurves
