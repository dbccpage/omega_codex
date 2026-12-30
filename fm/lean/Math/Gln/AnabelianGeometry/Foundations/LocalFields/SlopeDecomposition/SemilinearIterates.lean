import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.Part03
import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.LinearForms
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
variable {K : Type} [NontriviallyNormedField K] {si : K ≃+* K} {ι κ : Type} [Fintype ι] [Fintype κ]

def semilinearMulVec (si : K ≃+* K) (M : Matrix ι κ K) : (κ → K) →+ (ι → K) :=
  AddMonoidHom.mk' (fun v => M *ᵥ fun i => si (v i)) fun x y => by
    rw [← Matrix.mulVec_add]; congr 1; funext i; simp

omit [Fintype ι] in
theorem semilinearMulVec_eq (M : Matrix ι κ K) (v : κ → K) : semilinearMulVec si M v = M *ᵥ fun i => si (v i) := rfl

omit [Fintype ι] in
theorem semilinearMulVec_smul₂ (M : Matrix ι κ K) (c : K) (v : κ → K) :
    semilinearMulVec si M (c • v) = si c • semilinearMulVec si M v := by
  rw [semilinearMulVec_eq, semilinearMulVec_eq, ← Matrix.mulVec_smul]; congr 1; funext i; simp

omit [Fintype ι] in
theorem map_mulVec_eq_map_mulVec_map₂ (si : K ≃+* K) (Q : Matrix ι κ K) (v : κ → K) :
    (fun i => si ((Q *ᵥ v) i)) = Q.map si *ᵥ fun i => si (v i) := by
  funext i; simp [Matrix.mulVec, dotProduct, map_sum]

theorem semilinearMulVec_iterate_mulVec {G : Matrix ι ι K} {M : Matrix κ κ K} {Q : Matrix ι κ K} (h : G * Q.map si = Q * M)
    (n : ℕ) (v : κ → K) : (semilinearMulVec si G)^[n] (Q *ᵥ v) = Q *ᵥ (semilinearMulVec si M)^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, semilinearMulVec_eq, semilinearMulVec_eq, map_mulVec_eq_map_mulVec_map₂,
      Matrix.mulVec_mulVec, h, Matrix.mulVec_mulVec]

theorem semilinearMulVec_bijective_of_isUnit [DecidableEq ι] {G : Matrix ι ι K} (h : IsUnit G) : Function.Bijective (semilinearMulVec si G) :=
  Function.Bijective.comp (g := G.mulVec) (f := fun v => si ∘ v) ⟨Matrix.mulVec_injective_iff_isUnit.2 h, Matrix.mulVec_surjective_iff_isUnit.2 h⟩
    (Function.Bijective.comp_left si.bijective)

theorem pi_norm_map_eq (hs : ∀ x, ‖si x‖ = ‖x‖) (v : ι → K) : ‖fun i => si (v i)‖ = ‖v‖ := by
  simp only [Pi.norm_def]
  congr 2; funext i; exact NNReal.eq (hs _)

variable [IsUltrametricDist K] [CompleteSpace K]

omit [IsUltrametricDist K] in
theorem exists_norm_mulVec_le (Q : Matrix ι κ K) : ∃ c, 0 ≤ c ∧ ∀ v, ‖Q *ᵥ v‖ ≤ c * ‖v‖ :=
  ⟨_, norm_nonneg _, (LinearMap.toContinuousLinearMap Q.mulVecLin).le_opNorm⟩

theorem exists_norm_le_tendsto_semilinearMulVec_iterate_sub (hs : ∀ x, ‖si x‖ = ‖x‖) {h : ℕ} {M : Matrix (Fin h) (Fin h) K} (hM : IsUnit M) :
    ∃ C, 0 ≤ C ∧ ∀ j y, ∃ w, ‖w‖ ≤ C * ‖(semilinearMulVec si M)^[j] y‖ ∧
      Tendsto (fun n => (semilinearMulVec si M)^[n] (y - w)) atTop (nhds 0) := by
  obtain ⟨R, _, co, T⟩ := s1_holds K si hs
  choose X hX using fun (n : ℕ) (c : K) => (T.2.1 _).2 (isNullSequence_single n c)
  let S : Matrix (Fin h) (Fin h) R := 1 - Matrix.of fun u w => X 1 (M u w)
  obtain ⟨N, C, H⟩ := s3_holds K si hs R co h S T (fun i j => by
    simp only [S, Matrix.sub_apply, Matrix.of_apply, map_sub, Pi.sub_apply, hX, Matrix.one_apply]
    split_ifs <;> simp [T.2.2.1])
  set φ := semilinearMulVec si M with hφ
  let e := AddEquiv.ofBijective φ (semilinearMulVec_bijective_of_isUnit hM)
  let ψ : (Fin h → K) →+ (Fin h → K) := e.symm
  have l : Function.LeftInverse ψ φ := e.symm_apply_apply
  have r : Function.LeftInverse φ ψ := e.apply_symm_apply
  obtain ⟨c, c0, hc⟩ := exists_norm_mulVec_le M⁻¹
  have b1 : ∀ v, ‖ψ v‖ ≤ c * ‖v‖ := fun v => by
    have := hc (φ (ψ v))
    rwa [hφ, semilinearMulVec_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hM),
      Matrix.one_mulVec, pi_norm_map_eq hs, ← semilinearMulVec_eq, ← hφ, r] at this
  have b2 : ∀ n v, ‖ψ^[n] v‖ ≤ c ^ n * ‖v‖ := fun n v => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (b1 _).trans (by gcongr)
  refine ⟨∑ i ∈ Finset.range N, c ^ i * |C|, by positivity, fun j y => ?_⟩
  obtain ⟨q, r', E, hr, hb⟩ := H fun u => X j (φ^[j] y u)
  have E' : ∀ u n, co (q u) n = (Pi.single j (φ^[j] y u) : ℕ → K) n - co (r' u) n +
      ∑ w, ∑ i ∈ Finset.range (n + 1), (Pi.single 1 (M u w) : ℕ → K) i * si^[i] (co (q w) (n - i)) := fun u n => by
    have : X j (φ^[j] y u) = _ := congrFun E u
    rw [← hX j, this]
    simp only [S, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply, map_add, map_sub]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, Finset.sum_apply, T.2.2.2, hX]
    ring
  let Q : ℕ → Fin h → K := fun n u => co (q u) n
  let r : ℕ → Fin h → K := fun n u => co (r' u) n
  let f : ℕ → Fin h → K := fun n => if n = j then φ^[j] y else 0
  have q0 : Q 0 = f 0 - r 0 := by
    funext u; simp only [Q, E' u 0]; simp [f, r, Pi.single_apply, ite_apply]
  have q1 : ∀ n, Q (n + 1) = φ (Q n) + (f (n + 1) - r (n + 1)) := fun n => by
    funext u
    change co (q u) (n + 1) = _
    rw [E' u, add_comm]
    simp [f, r, Q, Pi.single_apply, ite_apply, hφ, semilinearMulVec_eq, Matrix.mulVec, dotProduct]
  have q2 : ∀ n, ψ^[n] (Q n) = ∑ i ∈ Finset.range (n + 1), ψ^[i] (f i) - ∑ i ∈ Finset.range (n + 1), ψ^[i] (r i) := by
    intro n
    induction n with
    | zero => simp [q0]
    | succ n ih =>
      rw [q1, iterate_map_add, Function.iterate_succ_apply ψ n (φ _), l, ih, iterate_map_sub,
        Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ (n + 1)]
      abel
  refine ⟨∑ i ∈ Finset.range N, ψ^[i] (r i), ?_, ?_⟩
  · rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => (b2 _ _).trans ?_
    rw [mul_assoc]
    gcongr
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun u => ((hb _ (fun a n => ?_) u i).2).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
    rw [hX, Pi.single_apply]
    split_ifs
    exacts [norm_le_pi_norm _ _, by simp]
  · refine (tendsto_pi_nhds.2 fun u => Nul_coeff_of_isSkewTateAlgebra T (q u) : Tendsto Q atTop (nhds 0)).congr' ?_
    filter_upwards [eventually_ge_atTop (j + N)] with n hn
    rw [← Function.LeftInverse.iterate ‹Function.LeftInverse φ ψ› n (Q n), q2]
    congr 2
    · rw [Finset.sum_eq_single j (fun b _ hb => by simp [f, hb, iterate_map_zero]) (by simp; omega)]
      simp only [f, if_true]; exact l.iterate j y
    · refine (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_).symm
      have : r i = 0 := funext fun u => hr u i (by simpa using hi)
      rw [this, iterate_map_zero]

end PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
