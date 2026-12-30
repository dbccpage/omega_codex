import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.KirillovFiniteCongruence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.KirillovFinitePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.Proofs₂.NearIdentityTestVectors

variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] {m n l : ℕ}
theorem g1 {H : Type} [CommGroup H] (M D N : H) (e : ℕ) : M * D * N * (N * M ^ (e + 1))⁻¹ = D * (M ^ e)⁻¹ := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, pow_succ]
  abel
theorem g2 {H : Type} [CommGroup H] (M D : H) (e : ℕ) : M ^ (e + 1) * (D * (M ^ (2 * e + 1))⁻¹) = D * (M ^ e)⁻¹ := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, two_mul, pow_add]
  abel
theorem col_one {R R' : Type} [CommRing R] [CommRing R'] (F : R →+* R') (x : Fin l → R) (h : ∀ i, F (x i) = 0) :
    GeneralLinearGroup.map F (RankinSelbergDefinitions.col l x : GL (Fin n) R) = 1 :=
  Units.ext (Matrix.ext fun x y => by simp [RankinSelbergDefinitions.col, uni, blk, apply_dite F, apply_ite F, h, Matrix.one_apply])
theorem col_sub_one_entries_bounded {w : Pl k} {x : Fin l → Ad k} {r : ℝ} (r0 : 0 ≤ r) (h : ∀ i, ‖pv w (x i)‖ ≤ r) :
    mb ((gv w (RankinSelbergDefinitions.col l x : G k n)).val - 1) r := fun a b => by
  simp only [gv, RankinSelbergDefinitions.col, uni, Matrix.sub_apply, GeneralLinearGroup.map_apply, Matrix.add_apply, map_add, Matrix.one_apply, apply_ite (pv w), map_one, map_zero, add_sub_cancel_left, blk,
    Matrix.of_apply]
  split_ifs
  exacts [h _, by simpa using r0, by simpa using r0]
theorem keys [AdeleTopologyProperties k] [AdeleTopologyProperties k'] (hc : St_cmp) (hp : St_psi) (hm : St_mat) (h1 : St_co1) (h2 : St_co2) (X : Dat k k') (h : m ≤ n)
    (lm : l + 1 ≤ m) (ln : l + 1 < n) {W : AdelicBoundedContinuous k' n →L[ℂ] AdelicBoundedContinuous k' n} (hW : ∀ φ, ⇑(W φ) = co X.c 0 φ) :
    (∀ (F : AdelicBoundedContinuous k' n) (y : G k' n) g, IsInvariantRationalUnipotentFromRow n F → Uni y → W F (y * g) = psi (algebraMap k' _ X.c * sup 0 y) * W F g) ∧
    (∀ (F : AdelicBoundedContinuous k' n) y g, W (RightTranslationOperator₂ y F) g = W F (g * y)) ∧ (∀ {y : G k m}, Uni y → Uni (X.j h y)) ∧
    ∀ (F : AdelicBoundedContinuous k' n) z a x (u : Fin (l + 1) → Ad k), IsInvariantRationalUnipotentFromRow n F → Uni z →
      x * RankinSelbergDefinitions.col (l + 1) (fun i => algebraMap k' _ X.θ * X.ι (u i)) = RankinSelbergDefinitions.col (l + 1) (fun i => algebraMap k' _ X.θ * X.ι (u i)) * x →
      W ((conj (psi (lastEntry u)) • RightTranslationOperator₂ (RankinSelbergDefinitions.col (l + 1) fun i => algebraMap k' _ X.θ * X.ι (u i))) F) (X.j h (z * up lm a) * x) =
      psi ((lastRow₄ a - lastRow₄ 1) ⬝ᵥ u) * W F (X.j h (z * up lm a) * x) := by
  have Q := hm (Ad k') n
  obtain ⟨ψ1, ψ2, -⟩ := hp k
  have eqv : ∀ (F : AdelicBoundedContinuous k' n) (y : G k' n) g, IsInvariantRationalUnipotentFromRow n F → Uni y → W F (y * g) = psi (algebraMap k' _ X.c * sup 0 y) * W F g :=
    fun F y g a b => hW F ▸ (h2 k' n X.c F a 0).2.1 y g ((Q.z0 y).2.2.1.1 b)
  have rt' : ∀ (F : AdelicBoundedContinuous k' n) y g, W (RightTranslationOperator₂ y F) g = W F (g * y) := fun F y g => by rw [hW, hW]; exact (h1 k' n X.c).rt 0 F y g
  have ju : ∀ {y : G k m}, Uni y → Uni (X.j h y) := fun {y} a =>
    ((Q.up m h _).2.2.1 0 ((((hm _ m).map _ X.ι).2.2.2 y).2.2.2 0 (((hm _ m).z0 y).2.1.1 a))).1
  refine ⟨eqv, rt', ju, fun F z a x u iF hz hx => ?_⟩
  · obtain ⟨d1, d2⟩ := Q.cj (l + 1) ln.le (GeneralLinearGroup.map X.ι a) fun i => algebraMap k' _ X.θ * X.ι (u i)
    have d3 := ψ1 ((lastRow₄ a - lastRow₄ 1) ⬝ᵥ u) (lastEntry u)
    rw [show lastEntry u = lastRow₄ 1 ⬝ᵥ u by simpa using ((hm _ m).cj _ lm 1 u).2, ← add_dotProduct, sub_add_cancel,
      ← show lastEntry u = lastRow₄ 1 ⬝ᵥ u by simpa using ((hm _ m).cj _ lm 1 u).2] at d3
    rw [ContinuousLinearMap.smul_apply, map_smul, BoundedContinuousFunction.smul_apply, rt', mul_assoc, hx,
      map_mul (X.j h), show X.j h (up lm a) = up ln.le (GeneralLinearGroup.map X.ι a) from (congrArg (up h)
        (((hm _ m).map _ _).2.1 _ _ a)).trans ((Q.reductionTheoryField1.2 _ _ _ h).1 _), mul_assoc, mul_assoc, eqv F _ _ iF (ju hz),
      eqv F _ _ iF (ju hz), ← mul_assoc (up _ _), d1, mul_assoc, eqv F _ _ iF (Q.col _ _ 0).1.1, (Q.col _ _ 0).2.2,
      if_pos ⟨l.succ_pos, ln⟩, d2, (((hm _ _).map _ _).2.2.2 a).1, show algebraMap k' _ X.c * (_ ⬝ᵥ _) =
        algebraMap k' _ (X.c * X.θ) * X.ι (lastRow₄ a ⬝ᵥ u) by
          simp only [dotProduct, map_sum, map_mul, Finset.mul_sum, Function.comp, mul_assoc, mul_left_comm], X.hψ, d3, smul_eq_mul]
    have : conj (psi (lastEntry u)) * psi (lastEntry u) = 1 := by rw [conj_mul', ψ2]; simp
    linear_combination (psi (algebraMap k' _ X.c * sup 0 (X.j h z)) * psi ((lastRow₄ a - lastRow₄ 1) ⬝ᵥ u) *
      W F (up ln.le (GeneralLinearGroup.map X.ι a) * x)) * this
theorem mean_step (Q : MatApi (Ad k') n) {X : Ext k k'} {S : Set (Pl k)} {M : (Ad k)ˣ} {e : ℕ} {T} (ρ0 : ∀ w, 0 < ‖pv w (X.ι M.val)‖)
    (ρ1 : IsIntegralAdele₂ (X.ι M.val)) (mT : Mean X S (M ^ e) T) {I : Type} [Fintype I] [Nonempty I] {b : I → ℂ} {c : I → G k' n}
    (b1 : ∀ j, ‖b j‖ = 1) (h : ∀ j, glInfiniteComponent (c j) = 1 ∧ IsTrivialOff (placesOver₉ k' S) (c j) ∧ Uni (c j) ∧
      ∀ w, mb (gv w (c j)⁻¹).val (‖pv w (X.ι M.val)‖ ^ (e + 1))⁻¹) :
    Mean X S (M ^ (3 * e + 2)) (((Fintype.card I : ℂ)⁻¹ • ∑ j, b j • RightTranslationOperator₂ (c j)) * T) := by
  obtain ⟨J, _, y, a, rfl, a1, a2⟩ := mT
  refine ⟨I × J, inferInstance, fun j => c j.1 * y j.2, fun j => (Fintype.card I : ℂ)⁻¹ * b j.1 * a j.2, ?_, ?_, fun j =>
    ⟨by rw [map_mul, (a2 _).1, (h _).1, mul_one], fun w d => by rw [map_mul, (h _).2.1 w d, (a2 _).2.1 w d, mul_one],
      ((Q.zs 0).2.1 _ _ ((Q.z0 _).2.1.1 (h _).2.2.1) ((Q.z0 _).2.1.1 (a2 _).2.2.1)).1, fun x z w => ?_⟩⟩
  · simp only [Finset.smul_sum, Finset.sum_mul_sum, Fintype.sum_prod_type, smul_smul, smul_mul_smul_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => congrArg _ (RtH.map_mul _ _).symm
  · simpa [Fintype.sum_prod_type, b1, ← Finset.mul_sum] using a1
  · simp only [IsIntegralAdele₂, Units.val_pow_eq_pow_val, map_mul, map_pow, norm_mul, norm_pow] at a2 ⊢
    have := mb.mul (A := (gv w (y j.2)⁻¹).val) (fun a b => (le_inv_mul_iff₀ (pow_pos (ρ0 w) e)).2 ((a2 j.2).2.2.2 a b w))
      ((h j.1).2.2.2 w) x z
    rw [← Units.val_mul, ← map_mul, ← _root_.mul_inv_rev, mul_one, ← mul_inv, ← pow_add] at this
    exact (mul_le_mul (pow_le_pow_of_le_one (ρ0 w).le (ρ1 w) (by omega)) this (norm_nonneg _) (pow_pos (ρ0 w) _).le).trans
      mul_inv_le_one
theorem lev_step {S : Set (Pl k)} {N N' : (Ad k)ˣ} {w : AdelicBoundedContinuous k n} (h : Lev S N w) {I : Type} [Fintype I] {r : ℂ} {b : I → ℂ}
    {c : I → G k n} (a : ∀ j y, Near S 0 N' y → Near S 0 N ((c j)⁻¹ * y * c j)) : Lev S N' ((r • ∑ j, b j • RightTranslationOperator₂ (c j)) w) := by
  intro y x hy
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, BoundedContinuousFunction.smul_apply,
    BoundedContinuousFunction.sum_apply]
  exact congrArg (r • ·) (Finset.sum_congr rfl fun j _ => congrArg (b j • ·)
    ((congrArg w (show x * y * c j = _ by group)).trans (h _ (x * c j) (a j y hy))))
theorem cong (A : AdeleComponentProperties k) {D N : (Ad k)ˣ} (hD : IsDif D) {S : Finset (Pl k)} {d : Fin l → Ad k} (h : ∀ o : Fin l → Ad k,
    (∀ i, o i ∈ box 0 ∧ ∀ v ∉ S, pv v (o i) = 0) → psi (d ⬝ᵥ (D * N⁻¹).val • o) = 1) {v} (b : v ∈ S) (j) :
    ‖pv v (d j)‖ ≤ ‖pv v N.val‖ := by
  have := (hD.2.2 v (pv v (N⁻¹.val * d j))).1 fun t t1 => Eq.trans (congrArg psi (A.ext _ _ (by simp [(A.ev v _).1]) fun v' => by
    by_cases o : v' = v
    · subst o; simp [(A.ev v' _).2.1, mul_assoc]
    · simp [(A.ev v _).2.2 v' o])) (h (Pi.single j (ev v t)) fun i => ⟨by
      rw [Pi.single_apply]; split_ifs
      exacts [⟨by simp [(A.ev v t).1], fun v' => by
        by_cases o : v' = v
        · subst o; rwa [(A.ev v' _).2.1]
        · simp [(A.ev v t).2.2 v' o]⟩, by simp [box, IsIntegralAdele₂]], fun v' o => by
      simp [Pi.single_apply, apply_ite (pv v'), (A.ev v t).2.2 v' fun x : v' = v => o (x ▸ b)]⟩)
  rwa [map_mul, map_units_inv, norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 (N.isUnit.map _).ne_zero)] at this

end GeneralLinearForms.Proofs₂.KirillovFinitePlaces
