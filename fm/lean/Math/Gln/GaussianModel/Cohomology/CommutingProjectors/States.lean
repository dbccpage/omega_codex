import Gln.GaussianModel.Cohomology.CommutingProjectors.ProjectorCovariance
import Gln.GaussianModel.Cohomology.CommutingProjectors.RemovingLines
noncomputable section
namespace GaussianCohomology.Spin
open RamanujanBound.Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace TensorProduct Function MeasureTheory
variable {k R B ι : Type} [Field k] [OpField R] [Algebra k R] [Ring B] [Algebra k B] [Module.Finite k B] {X : RamanujanBound.Variety k} [X.Projective] [X.IsSmooth]
  {W : Window X B} {e G : CorrespondenceSpace X X R} {ε η : ℝ} {ρ ρ' : ι → B →ₐ[k] R}

variable (W) in
def marginal (ρ : ι → B →ₐ[k] R) (p : ι × ι) : CorrespondenceSpace X X R := pairCl W W (ρ p.1) (ρ p.2) 1

variable (W) in
theorem exists_squaresLE : ∃ C : ℝ, ∀ {n} {ρ : Fin n → B →ₐ[k] R}, IsState W ρ → SquaresLE (-∑ p ∈ .offDiag .univ, marginal W ρ p) (C * n) := by
  obtain ⟨r, pos, H⟩ := W.exists_trial
  refine ⟨(4 * r ^ 2)⁻¹, fun {n ρ} h L _ _ φ w l => ?_⟩
  obtain ⟨T, t⟩ := exists_trials (H L (r • w) (by simpa [norm_smul, abs_of_pos pos, pos])).choose_spec
  let σ (i) := φ.alg.comp (ρ i)
  obtain ⟨a, p, q⟩ := Frame.exists_family (Fin n) σ
  replace q i j : T (a i) ⫫ σ j := (Frame.apart_pi.1 (q i) j).hom T
  replace p : Pairwise fun i j => T (a i) ⫫ T (a j) := fun _ _ n => ((p n.symm).hom T).symm.hom T
  have reg i : W.Regular (σ i) 1 := by simpa using (Window.regular_map φ.alg).2 (h.regular i)
  have com : Pairwise (Com on σ) := fun _ _ n => (h.com n).map _
  obtain ⟨_, _, P, A, s, -⟩ := splittable_trials (fun i => t (a i)) reg com p q 1 (by simp) (by simp)
  have two : ∀ p ∈ Finset.univ.offDiag, ∫ ω, sg (ω ∈ A p.1) * sg (ω ∈ A p.2) ∂P.law = 4 * r ^ 2 * map φ.alg (marginal W ρ p) ⬝ (w ⊠ w) := fun (i, j) m => by
    have n : i ≠ j := by simpa using m
    have := (s.correlation_eq_integral_prod_sign (l := [i, j]) (by simpa)).symm.trans (correlation_two_eq_intersection_number (t _) (t _) (com n) (reg i) (reg j) (p n) (by simp [q]))
    rw [marginal, pairCl, ← (regular_both (h.regular i) (h.regular j)).cl_map, Com.map_both (h.com n), map_one, dot_box]
    simp at this; linear_combination this
  have := Finset.sum_union (Finset.disjoint_diag_offDiag (.univ : Finset (Fin n))) (f := fun p => ∫ ω, sg (ω ∈ A p.1) * sg (ω ∈ A p.2) ∂P.law)
  rw [Finset.diag_union_offDiag, ← integral_finsetSum _ fun p _ => by simpa using s.integrable [p.1, p.2], Finset.sum_congr rfl two, ← Finset.mul_sum] at this
  replace this := (integral_nonneg fun ω => by simp only [Finset.sum_product, ← Finset.sum_mul_sum]; exact mul_self_nonneg _).trans_eq this
  rw [le_inv_mul_iff₀ (by positivity)]
  simp at this ⊢; linarith

theorem IsState.mean [Finite ι] (h : IsState W ρ) (h' : IsState W ρ') {t : ℝ} (p : 0 ≤ t) (l : t ≤ 1) :
    ∃ σ, IsState W σ ∧ ∀ p : ι × ι, p.1 ≠ p.2 → marginal W σ p = t • marginal W ρ p + (1 - t) • marginal W ρ' p := by
  obtain ⟨u, i, rfl, a⟩ : ∃ u : R, u * u = u ∧ ‖u‖ = t ∧ u ⫫ (ρ, ρ') := by
    obtain ⟨u, i, r⟩ := GaussianFoundations.Laurent.exists_idempotent R p l
    obtain ⟨g, a⟩ := exists_apart_copy u (ρ, ρ')
    exact ⟨_, by rw [← smul_mul', i], by simpa, a⟩
  have b i x : u ⫫ ρ' i x := a.symm.of (fun _ e => congr(($e).2 i x)) |>.symm
  replace a i x : u ⫫ ρ i x := a.symm.of (fun _ e => congr(($e).1 i x)) |>.symm
  have mul j x (y z : R) : (u * ρ j x + (1 - u) * ρ' j x) * (u * y + (1 - u) * z) = u * (ρ j x * y) + (1 - u) * (ρ' j x * z) := by
    have i y : u * (u * y) = u * y := by rw [← mul_assoc, i]
    simp [add_mul, mul_add, sub_mul, mul_sub, mul_assoc, (a j x).commute.symm.left_comm, (b j x).commute.symm.left_comm, i]
  let σ (j) : B →ₐ[k] R := .ofLinearMap (LinearMap.mulLeft k u ∘ₗ (ρ j).toLinearMap + LinearMap.mulLeft k (1 - u) ∘ₗ (ρ' j).toLinearMap) (by simp) (by simp [mul])
  have e j x : σ j x = u * ρ j x + (1 - u) * ρ' j x := rfl
  have c : Pairwise (Com on σ) := fun _ _ n x y => by simp only [commute_iff_eq, e, mul, (h.com n x y).eq, (h'.com n x y).eq]
  have o := CompleteOrthogonalIdempotents.of_isIdempotentElem i
  refine ⟨σ, ⟨fun j => (Window.regular_mean o (ρ := ![ρ j, ρ' j]) ?_ (by simp [h.regular, h'.regular]) (by simp [e])).1, c⟩, fun p n => ?_⟩
  · exact Fin.forall_fin_two.2 ⟨a j, fun x => Apart.one.sub (b j x)⟩
  have ap {ρ : ι → B →ₐ[k] R} (h : IsState W ρ) (a : ∀ i x, u ⫫ ρ i x) x : u ⫫ both (ρ p.1) (ρ p.2) x := by
    induction x with
    | tmul x y => rw [Com.tmul (h.com n)]; exact ((a ..).symm.mul (a ..).symm).symm
    | add _ _ _ _ => rw [map_add]; apart
  refine (Window.regular_mean o (ρ := ![both (ρ p.1) (ρ p.2), both (ρ' p.1) (ρ' p.2)]) (Fin.forall_fin_two.2 ⟨ap h a, fun x => Apart.one.sub (ap h' b x)⟩)
    (by simp [regular_both, h.regular, h'.regular]) fun x => ?_).2.trans (by simp [marginal, GaussianFoundations.Laurent.rank_one_sub i])
  induction x with
  | tmul x y => simp [Com.tmul (h.com n), Com.tmul (h'.com n), Com.tmul (c n), e, mul]
  | add _ _ a b => simp only [map_add, a, b, mul_add, Finset.sum_add_distrib]

variable (W) in
def Imitates (e : CorrespondenceSpace X X R) (η : ℝ) : Prop := ∀ (L : Type) [OpField L] [Algebra k L] (φ : R →ₒ[k] L) (w : ClassSpace X L), ‖w‖ ≤ 1 → ∀ n (s : Finset (CorrespondenceSpace X X R)),
  ∃ ρ : Fin n → B →ₐ[k] R, IsState W ρ ∧ ∀ G ∈ s, e ⊚ G ⊚ e = G → ∀ p ∈ Finset.univ.offDiag, G ⬝ marginal W ρ p = η * map φ.alg G ⬝ (w ⊠ w)

namespace Imitates
variable (H : Imitates W e η) (pos : 0 < η) (h : Signed ε e)
include H pos h

theorem wild_sign : SquaresLE (-(ε • e)) 0 := fun L _ _ φ w l => by
  obtain ⟨C, -, c⟩ := h.cov
  obtain ⟨D, d⟩ := exists_squaresLE (R := R) W
  by_contra! q
  obtain ⟨n, big⟩ := exists_lt_nsmul (mul_pos pos q) (C * D)
  obtain ⟨ρ, s, m⟩ := H L φ w l (n + 1) {ε • e}
  have := c _ _ (d s)
  rw [map_neg, map_sum, Finset.sum_congr rfl (m _ (by simp) (by simp [h.idem]))] at this
  simp [Nat.mul_add] at this big
  nlinarith [n.cast_add_one_pos (α := ℝ)]

theorem nonneg (m : e ⊚ G ⊚ e = G) : 0 ≤ G ⬝ G := by
  have := h.cov.dot_nonneg (G := ε • Gᵀ ⊚ e ⊚ G) fun L _ _ φ w => by
    simpa [dot_box, app_dot (map φ.alg G)ᵀ] using (H.wild_sign pos h).le φ (app (map φ.alg G) w)
  simpa [← mul_assoc, h.sign, dot_eq_trace, h.symm, trace_comm _ e, m] using this

variable [Infinite k] [RamanujanBound.IsHard (lin R)]

theorem definite : ∃ C ≥ (0 : ℝ), ∀ G, e ⊚ G ⊚ e = G → ‖G‖ ^ 2 ≤ C * G ⬝ G := by
  simpa [h.symm] using exists_definite (h.tensor h.toIsProj) (mul_one 1) fun G => by simpa [h.symm] using H.nonneg pos h

theorem exists_near : ∃ μ > (0 : ℝ), ∀ n, ∀ δ > (0 : ℝ), ∃ ρ : Fin n → B →ₐ[k] R, IsState W ρ ∧ Pairwise fun i j => ‖e ⊚ marginal W ρ (i, j) ⊚ e - (μ * ε) • e‖ ≤ δ := by
  classical
  obtain ⟨C, c, cov⟩ := h.cov
  obtain ⟨μ, pμ, rfl⟩ : ∃ μ > 0, μ * (C + 1) = η := ⟨η / (C + 1), by positivity, by field_simp⟩
  refine ⟨μ, pμ, fun n δ pδ => ?_⟩
  let f (M : CorrespondenceSpace X X R) := e ⊚ M ⊚ e - (μ * ε) • e
  have mem M : e ⊚ f M ⊚ e = f M := by simp [f, h.idem, h.idem']
  let Q (ρ σ : Fin n → B →ₐ[k] R) := ∑ p ∈ .offDiag .univ, f (marginal W ρ p) ⬝ f (marginal W σ p)
  have next (ρ : Fin n → B →ₐ[k] R) {δ : ℝ} (pδ : 0 < δ) : ∃ σ, IsState W σ ∧ Q ρ σ ≤ δ := by
    by_contra! big
    let G : CorrespondenceSpace X X R := ∑ p ∈ .offDiag .univ, f (marginal W ρ p)
    have s : SquaresLE (-G) (-(δ + μ * (ε • e) ⬝ G) / (μ * (C + 1))) := fun L _ _ φ w l => by
      obtain ⟨σ, s, m⟩ := H L φ w l n (.image (f ∘ marginal W ρ) .univ)
      have : Q ρ σ = μ * (C + 1) * map φ.alg G ⬝ (w ⊠ w) - μ * (ε • e) ⬝ G := by
        rw [dot_comm _ (w ⊠ w)]
        simp only [Q, G, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro p i
        have k {G} (m : e ⊚ G ⊚ e = G) M : G ⬝ f M = G ⬝ M - μ * (ε • e) ⬝ G := by
          have : e ⊚ M ⊚ e ⬝ G = M ⬝ G := by rw [comp_dot, comp_dot', h.symm, CorrespondenceSpace.comp_assoc, m]
          simp [f, dot_comm G, this, mul_assoc]
        rw [dot_comm (w ⊠ w), k (mem _), m _ (by simp only [Finset.mem_image]; exact ⟨p, by simp⟩) (mem _) p i]
      rw [le_div_iff₀ pos, map_neg, dot.map_neg₂]; linarith [big σ s]
    have := (cov _ _ s).trans (mul_le_mul_of_nonneg_right (lt_add_one C).le s.nonneg)
    rw [map_neg, ← mul_div_assoc, le_div_iff₀ pos] at this
    nlinarith
  obtain ⟨M, bound⟩ : ∃ M : ℝ, ∀ ρ, IsState W ρ → Q ρ ρ ≤ M := by
    obtain ⟨A, _, a⟩ := (W.prod W).exists_norm_cl_le
    obtain ⟨D, _, d⟩ := exists_abs_dot_le (X.prod X)
    refine ⟨∑ _ ∈ .offDiag (.univ : Finset (Fin n)), D * (‖app (e ⊛ e)‖ * A + ‖(μ * ε) • e‖) ^ 2, fun ρ s => Finset.sum_le_sum fun p _ => ?_⟩
    have : ‖marginal W ρ p‖ ≤ A := by simpa using! a _ _ _ (regular_both (s.regular p.1) (s.regular p.2))
    grw [le_abs_self (_ ⬝ _), d, mul_assoc, ← sq, ← this, ← ContinuousLinearMap.le_opNorm, ← norm_sub_le, app_tensor, h.symm]
  have means (m : ℕ) : ∃ ρ, IsState W ρ ∧ (m + 1) * Q ρ ρ ≤ M + 2 := by
    induction m with
    | zero => obtain ⟨ρ, s, -⟩ := H R (.id k R) 0 (by simp) n ∅; exact ⟨ρ, s, by simp; linarith [bound ρ s]⟩
    | succ m ih =>
      obtain ⟨ρ, r, l⟩ := ih
      obtain ⟨σ, s, l'⟩ := next ρ (δ := (m + 1)⁻¹) (by positivity)
      obtain ⟨τ, t, eq⟩ := s.mean r (t := (m + 2)⁻¹) (by positivity) (inv_le_one_of_one_le₀ (by linarith [m.cast_nonneg (α := ℝ)]))
      have : Q τ τ = (Q σ σ + 2 * (m + 1) * Q ρ σ + (m + 1) * ((m + 1) * Q ρ ρ)) / (m + 2) ^ 2 := by
        simp only [Q, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun p i => ?_
        have lin (t : ℝ) x y : f (t • x + (1 - t) • y) = t • f x + (1 - t) • f y := by simp [f]; module
        rw [eq p (by simpa using i), lin]
        simp [dot_comm (f (marginal W σ p)) (f (marginal W ρ p))]; field_simp; ring
      refine ⟨τ, t, ?_⟩
      grw [this, l, l', bound σ s]; apply le_of_eq; push_cast; field_simp; ring
  obtain ⟨D, _, d⟩ := H.definite pos h
  obtain ⟨m, big⟩ := Archimedean.arch (D * (M + 2)) (sq_pos_of_pos pδ)
  obtain ⟨ρ, s, l⟩ := means m
  refine ⟨ρ, s, fun i j k => le_of_sq_le_sq ((d _ (mem _)).trans (le_of_mul_le_mul_left ?_ m.cast_add_one_pos)) pδ.le⟩
  have : _ ≤ Q ρ ρ := Finset.single_le_sum (a := (i, j)) (fun p _ => H.nonneg pos h (mem (marginal W ρ p))) (by simpa)
  grw [this, mul_left_comm, l, big]; simp [add_mul, sq_nonneg]

end Imitates
end GaussianCohomology.Spin
