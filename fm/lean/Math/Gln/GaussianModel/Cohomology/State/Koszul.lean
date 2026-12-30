import Gln.GaussianModel.Cohomology.GenericBundles.KoszulPieces
import Gln.GaussianModel.Cohomology.Window.Main

noncomputable section

namespace GaussianCohomology.State
open RamanujanBound Variety Angles Window Finset Matrix
open RamanujanBound.Koszul (sign)
variable {σ A N ι κ μ : Type} [Fintype σ] [LinearOrder σ] [Ring A] [Ring N] [Norm N] [Neumann N] [Fintype ι] [Fintype κ] [Fintype μ] (j : ℕ)

def koszul (i : σ) : Matrix (Finset σ) (Finset σ) ℤ := of fun T U => if i ∈ U ∧ U.erase i = T then sign i U else 0

theorem exists_clifford : ∃ B, IsClifford (koszul (σ := σ)) B := by
  have a (i : σ) (c) : c ᵥ* koszul i = Koszul.d (Pi.single i (1 : ℤ)) c := by ext; simp [vecMul, dotProduct, koszul, Koszul.d_apply, ite_and, Pi.single_apply, mul_comm]
  have add (s t : σ → ℤ) (c : _ → ℤ) : Koszul.d (s + t) c = Koszul.d s c + Koszul.d t c := by ext; simp [Koszul.d_apply, add_mul, mul_add, sum_add_distrib]
  obtain ⟨B, b⟩ : ∃ B : σ → Matrix (Finset σ) (Finset σ) ℤ, ∀ i c, c ᵥ* B i = Koszul.contract i c :=
    ⟨fun i => of fun U => Koszul.contract i (Pi.single U 1), fun i c => by ext; simp [vecMul, dotProduct, Koszul.contract, Pi.single_apply, mul_comm]⟩
  refine ⟨B, fun i => ?_, fun i j => ?_, fun i j => ?_⟩ <;> refine ext_iff_vecMul.2 fun c => ?_ <;> simp only [vecMul_add, ← vecMul_vecMul, a, b, vecMul_zero, Koszul.d_d]
  · rw [← Koszul.d_d (Pi.single i 1 + Pi.single j 1 : σ → ℤ) c, add, add]; simp [add_comm]
  · ext T; rw [Pi.add_apply, add_comm, Koszul.d_contract]; split_ifs with e <;> simp [e]

abbrev Wedge (σ : Type) (j : ℕ) := {T : Finset σ // #T = j}

def into (i : σ) : Matrix (Finset σ) (Wedge σ j) ℤ := (koszul i).submatrix id (↑)
def outOf (i : σ) : Matrix (Wedge σ j) (Wedge σ (j + 1)) ℤ := (koszul i).submatrix (↑) (↑)

omit [Fintype σ] in
theorem koszul_eq_zero (i : σ) {T U : Finset σ} (h : #U ≠ #T + 1) : koszul i T U = 0 := by
  simp only [koszul, of_apply, ite_eq_right_iff]; grind

omit [LinearOrder σ] in
theorem sum_wedge (f : Finset σ → A) (h : ∀ T, #T ≠ j → f T = 0) : ∑ T : Wedge σ j, f T = ∑ T, f T :=
  Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun T n => h T (by simpa using n)) fun _ => rfl

theorem isPiece : IsPiece (into (σ := σ) j) (outOf j) := by
  obtain ⟨B, h⟩ := exists_clifford (σ := σ)
  refine ⟨Finset σ, inferInstance, inferInstance, _, B, submatrix 1 Subtype.val id, submatrix 1 id Subtype.val, 1, submatrix 1 Subtype.val id, h, ?_, fun i => ?_, fun i => ?_⟩ <;> ext T U
  · simp [mul_apply, one_apply, Subtype.val_inj]
  · simp [mul_apply, one_apply, into]
  · exact .trans (by simp [mul_apply, one_apply])
      (sum_wedge (j + 1) (fun M => koszul i T M * (1 : Matrix _ _ ℤ) M U) fun M n => by rw [koszul_eq_zero i (by rwa [T.2]), zero_mul]).symm

theorem vecMul_koszul (c : Finset σ → A) (x : σ → A) (U) : (c ᵥ* linear koszul x) U = ∑ i ∈ U, sign i U • (c (U.erase i) * x i) := by
  simp only [vecMul, dotProduct, linear, koszul, of_apply, Finset.mul_sum, mul_smul_comm]
  rw [sum_comm]; simp [ite_and]

theorem vecMul_outOf (c : Finset σ → A) (x : σ → A) (U) : ((fun T : Wedge σ j => c T) ᵥ* linear (outOf j) x) U = (c ᵥ* linear koszul x) U :=
  sum_wedge j (fun T => c T * linear koszul x T U) fun T n => by simp [linear, fun i => koszul_eq_zero i (T := T) (U := U) (by grind)]

structure Step (e : A) (x y : σ → A) : Prop where
  idem : e * e = e
  left (i) : x i * e = x i
  right (i) : e * y i = y i
  comm (i l) : x i * y l = x l * y i

omit [Fintype σ] [LinearOrder σ] in
theorem Step.of {d e : A} {x : σ → A} (i : e * e = e) (h : ∀ s, d * x s = x s * e) (c : ∀ s t, Commute (x s) (x t)) : Step e (d * x ·) (e * x ·) :=
  have l (s) : d * x s * e = d * x s := by rw [h, mul_assoc, i]
  ⟨i, l, fun _ => by rw [← mul_assoc, i], fun s t => by rw [← mul_assoc, ← mul_assoc, l, l, mul_assoc, mul_assoc, (c s t).eq]⟩

theorem Step.sq {e : A} {x y : σ → A} (h : Step e x y) : linear (into j) x * linear (outOf j) y = 0 := by
  obtain ⟨B, c⟩ := exists_clifford (σ := σ)
  ext T U
  calc _ = (linear koszul x T ᵥ* linear koszul y) U := vecMul_outOf j _ y U
    _ = ∑ p : σ × σ, (koszul p.1 * koszul p.2) T U • (x p.1 * y p.2) := by
      simp only [vecMul, dotProduct, linear, of_apply, mul_apply, sum_smul, sum_mul_sum, smul_mul_smul_comm]
      rw [sum_comm (γ := σ × σ)]; simp only [Fintype.sum_prod_type]
    _ = 0 := sum_ninvolution Prod.swap (fun p => by rw [Prod.fst_swap, Prod.snd_swap, h.comm, ← add_smul, ← Matrix.add_apply, c.anti]; simp)
      (fun ⟨a, b⟩ n e => n (by obtain rfl : b = a := congr($e.1); simp [c.sq])) (by simp) (by simp)

variable {e c : N} {x y x' y' : σ → N}

def defect (e : N) (x y : σ → N) : ℝ := Fintype.card (Wedge σ j) * ‖e‖ - mrank (linear (into j) x) - mrank (linear (outOf j) y)

omit [LinearOrder σ] [Fintype ι] in
theorem linear_mul [DecidableEq κ] (φ : σ → Matrix ι κ ℤ) (x : σ → A) (e : A) : linear φ x * diagonal (fun _ : κ => e) = linear φ (x · * e) := by
  ext; simp [linear, Finset.sum_mul, mul_assoc]

omit [LinearOrder σ] [Fintype κ] in
theorem mul_linear [DecidableEq ι] (φ : σ → Matrix ι κ ℤ) (x : σ → A) (e : A) : diagonal (fun _ : ι => e) * linear φ x = linear φ (e * x ·) := by
  ext; simp only [linear, diagonal_mul, of_apply, Finset.mul_sum, mul_smul_comm]

omit [LinearOrder σ] [Fintype ι] [Fintype κ] [Norm N] [Neumann N] in
theorem linear_map {F : Type} [FunLike F A N] [AddMonoidHomClass F A N] (ω : F) (φ : σ → Matrix ι κ ℤ) (x : σ → A) : (linear φ x).map ω = linear φ fun s => ω (x s) := by
  ext; simp only [linear, map_apply, of_apply, map_sum, map_zsmul]

theorem defect_map (ω : N →+* N) : defect j (ω e) (fun s => ω (x s)) (fun s => ω (y s)) = defect j e x y := by
  simp only [defect, ← linear_map ω, mrank_map, Neumann.norm_map]

theorem Step.nonneg (h : Step e x y) : 0 ≤ defect j e x y := by
  have := mrank_frobenius (linear (into j) x) (diagonal fun _ => e) (linear (outOf j) y)
  simp only [linear_mul, mul_linear, h.left, h.right, h.sq, mrank_zero, mrank_diagonal, sum_const, card_univ, nsmul_eq_mul] at this
  unfold defect; linarith

theorem Step.defect_mul_le (h : Step e x y) (i : c * c = c) (ce : Commute c e) (cy : ∀ s, Commute c (y s)) :
    defect j (e * c) (x · * c) (y · * c) ≤ defect j e x y := by
  have i' := (IsIdempotentElem.one_sub i).eq
  have de := (Commute.one_left e).sub_left ce
  have dy (s) := (Commute.one_left _).sub_left (cy s)
  have s : Step (e * (1 - c)) (x · * (1 - c)) (y · * (1 - c)) := by
    refine ⟨?_, fun _ => ?_, fun _ => ?_, fun _ _ => ?_⟩ <;> simp only [de.mul_mul_mul_comm, (dy _).mul_mul_mul_comm, i', h.idem, h.left, h.right]
    rw [h.comm]
  have split {ι κ : Type} [Fintype ι] [Fintype κ] (φ : σ → Matrix ι κ ℤ) (x : σ → N) :
      mrank (linear φ x) ≤ mrank (linear φ (x · * c)) + mrank (linear φ (x · * (1 - c))) :=
    le_of_eq_of_le (congrArg mrank (by ext; simp [linear, mul_sub])) (mrank_add_le ..)
  have := Neumann.add (e := e * c) (by rw [ce.mul_mul_mul_comm, i, h.idem]) s.idem (by rw [ce.mul_mul_mul_comm]; simp [mul_sub, i])
    (by rw [de.mul_mul_mul_comm]; simp [sub_mul, i])
  rw [← mul_add, add_sub_cancel, mul_one] at this
  have p := s.nonneg j
  unfold defect at *
  rw [this]; linarith [split (into j) x, split (outOf j) y]

theorem defect_congr (a : 0 < j → x = x') (b : j < Fintype.card σ → y = y') : defect j e x y = defect j e x' y' := by
  unfold defect
  congr 2
  · obtain rfl | p := j.eq_zero_or_pos
    · exact congrArg mrank (by ext T U; simp [linear, into, fun i => koszul_eq_zero i (T := T) (U := U) (by grind)])
    · rw [a p]
  · ext T U; rw [b (U.2 ▸ card_le_univ U.1 : j + 1 ≤ _)]

theorem le_mrank_last (h : Fintype.card σ = j + 1) (w y : σ → N) : ‖∑ s, w s * y s‖ ≤ mrank (linear (outOf j) y) := by
  let c (T : Finset σ) := ∑ s ∈ Tᶜ, sign s univ • w s
  refine le_of_eq_of_le (congrArg _ (.symm ?_)) ((norm_le_mrank _ () ⟨univ, h⟩).trans (mrank_mul_le_right (of fun (_ : Unit) (T : Wedge σ j) => c T) _))
  refine (vecMul_outOf j c y _).trans ((vecMul_koszul ..).trans (sum_congr rfl fun s _ => ?_))
  simp [c, -zsmul_eq_mul, smul_mul_assoc, smul_smul, Koszul.sign_mul_self]

theorem Step.exact (h : Step e x y) (d : defect j e x y ≤ 0) {c : Wedge σ j → N} (m : ∀ T, c T * e = c T) (z : c ᵥ* linear (outOf j) y = 0) :
    ∃ w, w ᵥ* linear (into j) x = c := by
  have := mrank_mul_le_right (fromRows (diagonal fun _ : Wedge σ j => e) (diagonal fun _ => 1 - e)) (fromCols (linear (outOf j) y) (diagonal fun _ => 1 - e))
  have zero {ι κ : Type} (φ : σ → Matrix ι κ ℤ) : linear φ (fun _ => (0 : N)) = 0 := by ext; simp [linear]
  simp only [fromRows_mul_fromCols, mul_linear, diagonal_mul_diagonal, mul_sub, sub_mul, one_mul, mul_one, h.right, h.idem, sub_self, sub_zero, zero,
    diagonal_zero, mrank_fromBlocks, mrank_diagonal, sum_const, card_univ, nsmul_eq_mul] at this
  have sq : linear (into j) x * fromCols (linear (outOf j) y) (diagonal fun _ => 1 - e) = 0 := by simp [h.sq, linear_mul, mul_sub, h.left, zero]
  have one := Neumann.add h.idem (IsIdempotentElem.one_sub h.idem).eq (by simp [mul_sub, h.idem]) (by simp [sub_mul, h.idem])
  rw [add_sub_cancel, Neumann.norm_one] at one
  refine ((exact_iff_mrank _ _).2 ⟨sq, le_antisymm ?_ ?_⟩ c).1 ?_
  · simpa only [Matrix.mul_one, Matrix.one_mul, sq, mrank_zero, mrank_one, add_zero] using
      mrank_frobenius (linear (into j) x) 1 (fromCols (linear (outOf j) y) (diagonal fun _ => 1 - e))
  · unfold defect at d; linear_combination d + this + Fintype.card (Wedge σ j) * one
  · ext (T | T) <;> simp [z, vecMul_diagonal, mul_sub, m]

variable {k : Type} [Field k] [Algebra k N] {X : Variety k} [X.Projective] {S : X.System σ} {n : ℕ}

abbrev defectAt (ω : A → N) (e : ℕ → A) (x : σ → A) (a j : ℕ) : ℝ := defect j (ω (e (a + 1))) (fun s => ω (e a * x s)) fun s => ω (e (a + 1) * x s)

variable (S n) in
abbrev rayDefect (ω : Ray.Alg S n → N) (a j : ℕ) : ℝ := defectAt ω (fun a => (Ray.univ S n).e a) (fun s => (Ray.univ S n).x (.X s)) a j

omit [Fintype σ] [LinearOrder σ] [X.Projective] in
theorem step_ray {ω : Ray.Alg S n → A} (m : ∀ a b, ω (a * b) = ω a * ω b) (a : ℕ) : letI u := Ray.univ S n
    Step (ω (u.e (a + 1 : ℕ))) (fun s => ω (u.e a * u.x (.X s))) fun s => ω (u.e (a + 1 : ℕ) * u.x (.X s)) := by
  have h := Step.of ((Ray.univ S n).ortho.idem (a + 1 : ℕ)).eq ((Ray.univ S n).e_x a) fun s t => (Commute.all ..).map (Ray.univ S n).x
  exact ⟨by rw [← m, h.idem], fun _ => by rw [← m, h.left], fun _ => by rw [← m, h.right], fun _ _ => by rw [← m, ← m, h.comm]⟩

theorem regular_of_defect (long : Long S n) {ρ : Ray.Alg S n →ₐ[k] N}
    (h : ∀ g j, g + Fintype.card σ < n → j ≤ Fintype.card σ → rayDefect S n ρ (g + j) j ≤ 0) : long.window.Regular ρ 1 := by
  refine ⟨by simp, (Test.regular_congr ((WindowAlgebraModule.self ρ).isHom_subtype (N ∙ 1) _) ⟨Subtype.val_injective, fun x => ⟨⟨x, by simp⟩, rfl⟩⟩).2 (long.regular_iff.2 fun g p l c m z => ?_)⟩
  obtain ⟨g, rfl⟩ : ∃ a : ℕ, g = a + 1 := ⟨(g - 1).toNat, by omega⟩
  let E (j : ℕ) := ρ ((Ray.univ S n).e (g + j : ℕ))
  have cast (j : ℕ) : (g + 1 + j : ℤ) = (g + (j + 1) : ℕ) := by omega
  replace m (T) : c T * E (#T + 1) = c T := by
    obtain ⟨u, e⟩ := m T
    rw [← e, cast]; exact (mul_assoc ..).trans (congrArg _ (((Ray.univ S n).ortho.idem _).map ρ).eq)
  have (j : ℕ) : ∃ w : Finset σ → N, ∀ U, #U = j → ∑ i ∈ U, sign i U • (w (U.erase i) * E j * ρ ((Ray.univ S n).x (.X i))) = c U := by
    obtain le | lt := le_or_gt j (Fintype.card σ)
    swap; · exact ⟨0, fun U e => by have := card_le_univ U; omega⟩
    refine ((step_ray (map_mul ρ) (g + j)).exact j (h g j (by omega) le) (c := (c ·)) (fun ⟨T, e⟩ => e ▸ m T) (funext fun U => ?_)).imp fun w e U q => ?_
    · rw [vecMul_outOf, vecMul_koszul]
      refine .trans (sum_congr rfl fun i mem => ?_) (z U)
      have := m (U.1.erase i)
      rw [show #(U.1.erase i) = j by grind] at this
      rw [map_mul, ← mul_assoc]; exact congr(_ • ($this * _))
    · exact .trans (.symm ((vecMul_koszul w _ U).trans (by simp only [map_mul, mul_assoc, E]))) (congrFun e ⟨U, q⟩ : (w ᵥ* linear koszul _) U = _)
  choose w e using this
  refine ⟨fun T => w (#T + 1) T * E (#T + 1), fun T => ⟨w (#T + 1) T, by rw [cast]; rfl⟩, fun U => .trans (sum_congr rfl fun i mem => ?_) (e _ U rfl)⟩
  simp only [card_erase_add_one mem]; rfl

end GaussianCohomology.State
