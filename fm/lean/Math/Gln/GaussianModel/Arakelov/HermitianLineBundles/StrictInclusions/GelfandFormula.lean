import Gln.GaussianModel.Arakelov.HermitianLineBundles.StrictInclusions.PolynomialNorms
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Normed.Module.Completion

noncomputable section
namespace Arakelov.Analysis
open MvPolynomial Filter Finset UniformSpace
variable {σ B M : Type} [CommRing B] [Algebra ℂ B] [AddCommGroup M] [Module ℂ M] [Module B M] {p q : Seminorm ℂ M} {a b : B} {r C C' : ℝ}

def Bd (p : Seminorm ℂ M) (b : B) (C : ℝ) : Prop := ∀ m, p (b • m) ≤ C * p m

theorem Bd.mono (h : Bd p b C) (l : C ≤ C') : Bd p b C' := fun m => by grw [h m, l]

theorem Bd.mul (h : Bd p a C) (k : Bd p b C') (l : 0 ≤ C) : Bd p (a * b) (C * C') := fun m => by grw [mul_smul, h _, k m, mul_assoc]

theorem Bd.add (h : Bd p b C) (k : Bd q b C) : Bd (p + q) b C := fun m => by simpa [mul_add] using add_le_add (h m) (k m)

theorem Bd.sum {κ : Type} {p : κ → Seminorm ℂ M} (h : ∀ k, Bd (p k) b C) (s) : Bd (∑ k ∈ s, p k) b C :=
  sum_induction _ (Bd · b C) (fun _ _ => .add) (by simp [Bd]) fun k _ => h k

theorem Bd.comp [IsScalarTower ℂ B M] {N : Type} [AddCommGroup N] [Module ℂ N] [Module B N] [IsScalarTower ℂ B N] (h : Bd p b C) (f : N →ₗ[B] M) :
    Bd (p.comp (f.restrictScalars ℂ)) b C := fun m => by simpa using h (f m)

@[simp] theorem seminorm_sum_apply {κ : Type} (p : κ → Seminorm ℂ M) (s m) : (∑ k ∈ s, p k) m = ∑ k ∈ s, p k m := by
  induction s using Finset.cons_induction <;> simp [*]

theorem bd_total [Module (MvPolynomial σ ℂ) M] [IsScalarTower ℂ (MvPolynomial σ ℂ) M] (pos : 0 ≤ r) (h : ∀ i, Bd p (X i : MvPolynomial σ ℂ) r)
    (b : MvPolynomial σ ℂ) : Bd p b (total r b) := fun m => by
  suffices ∀ α : σ →₀ ℕ, Bd p (monomial α (1 : ℂ)) (r ^ α.degree) from
    (le_total pos (p.comp ((LinearMap.toSpanSingleton _ M m).restrictScalars ℂ)) (fun α => (this α m).trans_eq (mul_comm ..)) b).trans_eq (mul_comm ..)
  intro α
  induction α using Finsupp.induction_linear with
  | zero => simp [Bd]
  | add _ _ h k => simpa [pow_add] using h.mul k (by positivity)
  | single i n =>
    rw [← X_pow_eq_monomial, Finsupp.degree_single]
    induction n with
    | zero => simp [Bd]
    | succ n k => simpa [pow_succ] using k.mul (h i) (by positivity)

theorem total_bd (pos : 0 ≤ r) (i) : Bd (total (σ := σ) r) (X i : MvPolynomial σ ℂ) r :=
  le_total pos ((total r).comp (.mulLeft ℂ (X i))) (by simp [X, total_monomial pos, pow_add])

theorem exists_pow_le {A : Type} [SeminormedCommRing A] [NormedAlgebra ℂ A] (one : ‖(1 : A)‖ ≤ 1) {a : A} (pos : 0 < r)
    (h : ∀ φ : A →ₐ[ℂ] ℂ, (∀ b, ‖φ b‖ ≤ ‖b‖) → ‖φ a‖ < r) : BddAbove (.range fun n => ‖a ^ n‖ / r ^ n) := by
  let i : A →ₐ[ℂ] Completion A := ⟨Completion.coeRingHom, fun _ => rfl⟩
  have norm b : ‖i b‖ = ‖b‖ := Completion.norm_coe b
  refine (isBoundedUnder_of_eventually_le (f := atTop) (a := 1) ?_).bddAbove_range
  obtain _ | _ := subsingleton_or_nontrivial (Completion A)
  · exact .of_forall fun n => by simp [← norm, Subsingleton.elim (i a ^ n) 0]
  have := spectrum.spectralRadius_lt_of_forall_lt (i a) (r := r.toNNReal) fun z m => by
    obtain ⟨φ, rfl⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.1 m
    exact Real.lt_toNNReal_iff_coe_lt.2 (h ((WeakDual.CharacterSpace.toAlgHom φ).comp i) fun b =>
      (AlgHom.norm_apply_le_self_mul_norm_one φ (i b)).trans (by grw [← map_one i, norm, norm, one, mul_one]))
  filter_upwards [(spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (i a)).eventually_lt_const this, eventually_gt_atTop 0] with n l p
  have l := (ENNReal.ofReal_le_ofReal_iff pos.le).1 l.le
  rw [one_div, Real.rpow_inv_le_iff_of_pos (norm_nonneg _) pos.le (by simpa), ← map_pow, norm] at l
  exact div_le_one_of_le₀ (by simpa using l) (by positivity)

theorem exists_renorm [IsScalarTower ℂ B M] (bd : ∀ b : B, ∃ C ≥ 0, Bd p b C) (pos : 0 < r) (s : Finset B)
    (h : ∀ a ∈ s, ∀ φ : B →ₐ[ℂ] ℂ, (∀ b, ∀ C ≥ 0, Bd p b C → ‖φ b‖ ≤ C) → ‖φ a‖ < r) :
    ∃ q ≥ p, (∀ b : B, ∀ C ≥ 0, Bd p b C → Bd q b C) ∧ ∀ a ∈ s, Bd q a r := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨p, le_rfl, by tauto, by simp⟩
  | cons a s _ ih =>
    rw [forall_mem_cons] at h
    obtain ⟨q, le, keep, old⟩ := ih h.2
    let := q.toAddGroupSeminorm.toSeminormedAddCommGroup
    let : NormedSpace ℂ M := ⟨fun c m => (map_smul_eq_mul q c m).le⟩
    let T : B →ₐ[ℂ] M →L[ℂ] M :=
      { toFun b := (Algebra.lsmul ℂ ℂ M b).mkContinuousOfExistsBound ((bd b).imp fun C h => keep b C h.1 h.2)
        map_one' := by ext; simp
        map_mul' _ _ := by ext; simp
        map_zero' := by ext; simp
        map_add' _ _ := by ext; simp
        commutes' _ := by ext; simp }
    let := SeminormedCommRing.induced B _ T
    let : NormedAlgebra ℂ B := .induced ℂ B _ T
    obtain ⟨K, hK⟩ := exists_pow_le (A := B) (a := a) (show ‖T 1‖ ≤ 1 by rw [map_one]; exact ContinuousLinearMap.norm_id_le) pos fun φ l =>
      h.1 φ fun b C z k => (l b).trans ((T b).opNorm_le_bound z (keep b C z k))
    let u (n : ℕ) := q.comp (((r ^ n)⁻¹ : ℂ) • Algebra.lsmul ℂ ℂ M (a ^ n))
    have hu n m : u n m = q (a ^ n • m) / r ^ n := by simp [-map_pow, u, map_smul_eq_mul, abs_of_pos pos, inv_mul_eq_div]
    have bdd m : BddAbove (.range (u · m)) := ⟨K * q m, Set.forall_mem_range.2 fun n => by
      grw [← hK ⟨n, rfl⟩, hu, div_mul_eq_mul_div]; gcongr; exact (T (a ^ n)).le_opNorm m⟩
    have e m := Seminorm.iSup_apply (Seminorm.bddAbove_range_iff.2 bdd) (x := m)
    have new (b : B) C (z : 0 ≤ C) (k : Bd q b C) : Bd (⨆ n, u n) b C := fun m => by
      rw [e, e]; exact ciSup_le fun n => by grw [← le_ciSup (bdd m) n, hu, hu, smul_comm, k _, mul_div_assoc]
    refine ⟨⨆ n, u n, le.trans fun m => ?_, fun b C z k => new b C z (keep b C z k), (forall_mem_cons ..).2 ⟨fun m => ?_, fun b m => new b r pos.le (old b m)⟩⟩
    · simpa [e, hu] using le_ciSup (bdd m) 0
    · rw [e, e]; exact ciSup_le fun n => by grw [← le_ciSup (bdd m) (n + 1), hu, hu, pow_succ, pow_succ, mul_smul]; field_simp; rfl

end Arakelov.Analysis
