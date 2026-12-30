import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.ChernClass.MonadMetricIndependence

noncomputable section
namespace FormsAsCovers.Summit.Height
open scoped PowerSeries Ring TensorProduct
open PowerSeries (X coeff)
open Finset
open Matrix
variable {C A ι : Type} [CommRing C] [CommRing A] [Algebra ℂ C] [Algebra ℂ A] [Fintype ι] [StarRing C] {G : GreenClassMap C A} {m : Monad C ι} {ξ η : A} {M N : Matrix (Option ι) (Option ι) C}

omit [StarRing C] in
theorem GreenClassMap.IsRay.entry {M : Matrix ι ι C} (h : G.IsRay M ξ) (i j) : G.flat (M i j) ξ ∈ G.null ∧ ∀ k, G.flat (M i j + M i k) ξ ∈ G.null ∧ G.flat (M i j + M k j) ξ ∈ G.null := by
  classical
  have val (s t : ι → ℂ) {r} (e : ∑ i, s i • ∑ j, t j • M i j = r) : G.flat r ξ ∈ G.null := by simpa only [← e, Finset.smul_sum, mul_smul] using h.flat s t
  refine ⟨val (Pi.single i 1) (Pi.single j 1) ?_, fun k => ⟨val (Pi.single i 1) (Pi.single j 1 + Pi.single k 1) ?_, val (Pi.single i 1 + Pi.single k 1) (Pi.single j 1) ?_⟩⟩ <;>
    simp only [Pi.add_apply, add_smul, sum_add_distrib, Fintype.sum_single_smul, one_smul]

theorem Monad.Holds.row (h : m.Holds G ξ η 0) (dec : G.Decides {m.a}) {r} (x : G.flat r ξ ∈ G.null) (y : G.flat (r + m.a) ξ ∈ G.null) (small : ∀ σ : G.Stalk, m.a ∈ σ.K → r ∈ σ.K) :
    2 * (G.a r ⊗ₜ 1 - G.bracket m.l r + ξ ⊗ₜ r) + 1 ⊗ₜ r * G.bracket m.l m.l ∈ G.null := dec _ fun σ cases => mem_of_local fun R _ _ _ π kills e _ => by
  obtain ⟨U, _, _, B, J, jet⟩ := G.exists_isJet π fun _ k => kills _ (σ.null k)
  simp only [map_add, map_sub, map_mul, jet.bracket, jet.tmul, jet.D, map_one, map_ofNat, Jet.one_v]
  obtain k | k := cases _ rfl
  · simp [jet.zero kills (small σ k)]
  refine mul_eq_zero_of_right _ ((Jet.isUnit_v (jet.unit kills k)).mul_right_eq_zero.1 ?_)
  have slope f := jet.null (h.slope f); have z := jet.flat h.flat_a; replace x := jet.flat x; replace y := jet.flat y
  simp only [map_sub, map_mul, jet.bracket, jet.tmul, map_one] at slope
  simp only [Jet.Flat, sub_zero, map_add, Jet.add_v, Jet.add_d, Jet.add_D, LinearMap.add_apply, jet.symm (J r).d (J m.a).d] at x y z
  have log : 2 * ((J m.a).D + (J m.a).v * (π (algebraMap A _ ξ) - B (J m.l).d (J m.l).d)) = 0 := (Jet.isUnit_v (jet.unit kills k)).mul_right_eq_zero.1 <| by
    linear_combination 2 * z + slope m.a + (J m.a).v * (slope m.l + 2 * jet.symm (J m.l).d (J m.a).d)
  linear_combination 2 * (y - x - z) + 2 * slope r - (J r).v * log

set_option maxHeartbeats 800000 in
theorem Monad.Holds.chern_flat (h : m.Holds G ξ η 0) (flag : G.IsFlag M N ξ η) (hM : M.IsHermitian) (eA : m.A = M.submatrix some some) (eB : m.B = N.submatrix some some)
    (dec : G.Decides {m.a}) : m.chern G.a ξ η 0 = Height.chern (G.a 1) ξ η (mixed G.a M N) := by
  classical
  have : IsAddTorsionFree A := .of_isTorsionFree ℂ A
  suffices main : m.green G.a ξ 0 1 1 = mixed G.a M N by
    have val F : lift G.a 0 F = .C (G.a F.constantCoeff) := by ext (_ | _) <;> simp [lift]
    have log (x : C) : (logLin x).constantCoeff = 0 := by simp [logLin]
    rw [← main]; simp [chern, Height.chern, denominator, val, log, green, mixed, map_inverse]
  have ea : M none none = m.a := by rw [a, ← flag.trace.1, eA]; simp [Matrix.trace]
  have eb : N none none = m.b := by rw [b, ← flag.trace.2, eB]; simp [Matrix.trace]
  have star i j : star (M i j) = M j i := congr($hM j i)
  have val {ω} (h : ω ∈ G.null) k : G.eval (k * ω) = 0 := h k
  have entry i j (flat : G.flat (M i j + M none none) ξ ∈ G.null) small := val (h.row dec (flag.left.entry i j).1 (by rwa [← ea]) small)
  have row i := entry none i ((flag.left.entry ..).2 _).1 (fun σ k => σ.real (f := M none) (sum_mem fun j _ => by rw [star, flag.left.rank, ea]; exact σ.K.mul_mem_right _ k) i) (1 ⊗ₜ N i none)
  have col i := entry i none ((flag.left.entry ..).2 _).2 (fun σ k => σ.real (f := (M · none)) (sum_mem fun j _ => by rw [star, flag.left.rank, ea]; exact σ.K.mul_mem_left _ k) i) (1 ⊗ₜ N none i)
  have last := row none
  rw [ea, eb] at last
  have zero (k : C) : ∑ i, G.a (N i none * (M none i * k)) = 0 ∧ ∑ i, G.a (N none i * (M i none * k)) = 0 := by
    simp only [← map_sum, ← mul_assoc, ← sum_mul]; simp only [mul_comm (N _ none) (M none _), ← mul_apply, flag.mul]; simp
  have one := zero 1; have log := zero m.l
  replace row := Fintype.sum_eq_zero _ row; replace col := Fintype.sum_eq_zero _ col
  have whole := G.mixed_smul (by rw [flag.left.sq, flag.trace.1, one_smul]) flag.mul.1 flag.mul.2 m.l
  have slope := h.slope m.l (1 ⊗ₜ m.b)
  simp only [mul_one] at one
  simp only [GreenClassMap.bracket, two_mul, mul_add, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, map_add, map_sub, GreenClassMap.eval, LinearMap.liftBaseChange_tmul, smul_eq_mul, one_mul, mul_one,
    sum_add_distrib, sum_sub_distrib, ← mul_sum, one, log] at row col last slope
  simp [green, mixed, eA, eB, ea, eb, sum_add_distrib, mul_comm (N _ _) m.l] at row col whole ⊢
  exact (smul_right_inj (two_ne_zero' ℕ)).1 (by linear_combination (norm := ring_nf) 2 * last - row - col - 2 * whole + 2 * slope)

end FormsAsCovers.Summit.Height
