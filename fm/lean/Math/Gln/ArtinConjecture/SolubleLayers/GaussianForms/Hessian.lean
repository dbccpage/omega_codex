import Gln.ArtinConjecture.SolubleLayers.GaussianForms.GrassmannianForms
namespace ArtinSoluble.Lin
open Matrix Polynomial
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [Infinite K] {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def der (x : m → K) (y : n → K) (g : Matrix m n K → K) (w : Matrix m n K) : K := g (w + vecMulVec x y) - g w

def HessEq (g : Matrix m n K → K) : Prop := ∀ w, g w ≠ 0 → ∀ x₁ x₂ y₁ y₂,
  g w * der x₁ y₂ (der x₂ y₁ g) w - der x₁ y₂ g w * der x₂ y₁ g w = -(der x₁ y₁ g w * der x₂ y₂ g w)

theorem two_eq (x₁ x₂ : m → K) (y₁ y₂ : n → K) (a b c d : K) :
    (of ![x₁, x₂])ᵀ * !![a, b; c, d] * of ![y₁, y₂] =
      a • vecMulVec x₁ y₁ + b • vecMulVec x₁ y₂ + c • vecMulVec x₂ y₁ + d • vecMulVec x₂ y₂ := by
  ext i j; simp [Matrix.mul_apply, vecMulVec_apply]; ring

theorem IsForm.alt {f : Matrix m n K → K} (h : IsForm f) (w : Matrix m n K) (x₁ x₂ y₁ y₂) :
    der x₁ y₂ (der x₂ y₁ f) w + der x₁ y₁ (der x₂ y₂ f) w = 0 := by
  have key : ∀ g : Matrix (Fin 2) (Fin 2) K → K, IsForm g → g !![0,1;1,0] + g !![1,0;0,1] + 2 * g !![0,0;0,0] =
      g !![1,0;0,0] + g !![0,1;0,0] + g !![0,0;1,0] + g !![0,0;0,1] := by
    intro g hg
    induction hg with
    | det c C => simp only [det_fin_two, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]; simp; ring
    | add _ _ h1 h2 => linear_combination h1 + h2
  have := key _ (h.comp w (of ![x₁, x₂])ᵀ (of ![y₁, y₂]))
  simp only [two_eq, zero_smul, one_smul, add_zero, ← add_assoc] at this
  simp only [der]; linear_combination this

theorem hessEq_det (k : K) (G : Matrix n m K) : HessEq fun w : Matrix m n K => k * (1 + w * G).det := by
  intro w hw x₁ x₂ y₁ y₂
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 2) (Fin 2) K, ∀ M : Matrix (Fin 2) (Fin 2) K,
      (1 + (w + (of ![x₁, x₂])ᵀ * M * of ![y₁, y₂]) * G).det = (1 + w * G).det * (1 + M * N).det :=
    ⟨of ![y₁, y₂] * G * (1 + w * G)⁻¹ * (of ![x₁, x₂])ᵀ, fun M => by
      simp only [Matrix.add_mul, ← add_assoc, Matrix.mul_assoc]
      rw [det_add_mul _ _ (right_ne_zero_of_mul hw).isUnit]; simp only [Matrix.mul_assoc]⟩
  have h1 := hN !![0,1;1,0]; have h2 := hN !![1,0;0,0]; have h3 := hN !![0,1;0,0]
  have h4 := hN !![0,0;1,0]; have h5 := hN !![0,0;0,1]
  simp only [two_eq, zero_smul, one_smul, add_zero, ← add_assoc] at h1 h2 h3 h4 h5
  simp only [der, h1, h2, h3, h4, h5, det_fin_two, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp; ring

theorem hessian {F : Matrix (m ⊕ m) (n ⊕ n) K → K} {g : Matrix m n K → K} (hF : IsForm F) (hg : IsForm g)
    (h2 : (2 : K) ≠ 0) {z z' a b c : K} (hz : z * z' = 1) (hz2 : z ^ 2 ≠ 1)
    (rot : ∀ w u v, F (fromBlocks w (z • u) (z' • v) w) = a * F (fromBlocks w u v w))
    (refl : ∀ w u v, F (fromBlocks w v u w) = b * F (fromBlocks w u v w))
    (drot : ∀ w w', F (fromBlocks w 0 0 w') = g w * g w')
    (drefl : ∀ w u, F (fromBlocks w u u w) = c * (g (w + u) * g (w - u))) : HessEq g := by
  intro w hw x₁ x₂ y₁ y₂
  have ha : a = 1 := by simpa [drot, hw] using (rot w 0 0).symm
  have hb : b = 1 := by simpa [drot, hw] using (refl w 0 0).symm
  have hc : c = 1 := by simpa [drot, hw] using (drefl w 0).symm
  simp only [ha, hb, hc, one_mul] at rot refl drefl
  have vv : ∀ (x x' : m → K) (y y' : n → K), vecMulVec (Sum.elim x x') (Sum.elim y y') =
      fromBlocks (vecMulVec x y) (vecMulVec x y') (vecMulVec x' y) (vecMulVec x' y') := by
    intro x x' y y'; ext (i | i) (j | j) <;> rfl
  have v0 : ∀ x : m → K, vecMulVec x (0 : n → K) = 0 := fun x => by ext; simp [vecMulVec_apply]
  obtain ⟨P, hP⟩ : ∃ P : K → K → K → K → K, ∀ s t s' t', P s t s' t' = F (fromBlocks w
    (s • vecMulVec x₁ y₂ + t • vecMulVec x₂ y₁) (s' • vecMulVec x₁ y₂ + t' • vecMulVec x₂ y₁) w) := ⟨_, fun _ _ _ _ => rfl⟩
  have A := fun u v x y => hF.affine (fromBlocks w u v w) (Sum.elim x 0) (Sum.elim 0 y)
  have B := fun u v x y => hF.affine (fromBlocks w u v w) (Sum.elim 0 x) (Sum.elim y 0)
  simp only [vv, v0, zero_vecMulVec, fromBlocks_smul, fromBlocks_add, smul_zero, add_zero] at A B
  have a1 : ∀ s t s' t', P s t s' t' = P 0 t s' t' + s * (P 1 t s' t' - P 0 t s' t') := fun s t s' t' => by
    simp only [hP, add_comm _ (t • vecMulVec x₂ y₁), zero_smul, one_smul, add_zero]; exact A _ _ _ _ _
  have a2 : ∀ t s s' t', P s t s' t' = P s 0 s' t' + t * (P s 1 s' t' - P s 0 s' t') := fun t s s' t' => by
    simp only [hP, zero_smul, one_smul, add_zero]; exact A _ _ _ _ _
  have sw : ∀ s t s' t', P s t s' t' = P s' t' s t := fun _ _ _ _ => by rw [hP, hP, refl]
  have ro : ∀ s t s' t', P (z * s) (z * t) (z' * s') (z' * t') = P s t s' t' := fun _ _ _ _ => by
    simp only [hP, mul_smul, ← smul_add, rot]
  obtain ⟨e0, e1, e2, e3, e11, e22, e12, e13, e23, e33, E⟩ : ∃ e0 e1 e2 e3 e11 e22 e12 e13 e23 e33 : K, ∀ s t s' t', P s t s' t' =
      e0 + e1 * (s + s') + e2 * (t + t') + e3 * (s * t + s' * t') + e11 * s * s' + e22 * t * t' + e12 * (s * t' + t * s')
      + e13 * s * s' * (t + t') + e23 * t * t' * (s + s') + e33 * s * t * s' * t' := by
    let d1 : (K → K → K) → K := fun f => f 1 0 - f 0 0
    let d2 : (K → K → K) → K := fun f => f 0 1 - f 0 0
    let d3 : (K → K → K) → K := fun f => f 1 1 - f 1 0 - f 0 1 + f 0 0
    refine ⟨P 0 0 0 0, d1 (P 0 0), d2 (P 0 0), d3 (P 0 0), d1 fun s t => d1 (P s t), d2 fun s t => d2 (P s t), d1 fun s t => d2 (P s t),
      d1 fun s t => d3 (P s t), d2 fun s t => d3 (P s t), d3 fun s t => d3 (P s t), fun s t s' t' => ?_⟩
    simp only [d1, d2, d3, a1 s, a2 t, sw _ _ s' t', a1 s', a2 t', sw 1 0 0 0, sw 0 1 0 0, sw 1 1 0 0, sw 0 1 1 0, sw 1 1 1 0, sw 1 1 0 1]
    ring
  have hz1 : z - 1 ≠ 0 := fun h => hz2 (by rw [sub_eq_zero.1 h, one_pow])
  simp only [E] at ro
  obtain rfl : e1 = 0 := mul_left_cancel₀ hz1 (by linear_combination ro 1 0 0 0)
  obtain rfl : e2 = 0 := mul_left_cancel₀ hz1 (by linear_combination ro 0 1 0 0)
  obtain rfl : e3 = 0 := mul_left_cancel₀ (sub_ne_zero.2 hz2) (by linear_combination ro 1 1 0 0)
  have ge : ∀ s t : K, g (w + (s • vecMulVec x₁ y₂ + t • vecMulVec x₂ y₁)) =
      g w + s * der x₁ y₂ g w + t * der x₂ y₁ g w + s * t * der x₁ y₂ (der x₂ y₁ g) w := fun s t => by
    rw [← add_assoc, hg.affine, add_right_comm w, hg.affine, hg.affine, add_right_comm w]; simp only [der]; ring
  have D := fun s t => (E s t s t).symm.trans ((hP s t s t).trans (drefl _ _))
  simp only [sub_eq_add_neg, neg_add, ← neg_smul, ge] at D
  have h12 : e12 = g w * der x₁ y₂ (der x₂ y₁ g) w - der x₁ y₂ g w * der x₂ y₁ g w :=
    mul_left_cancel₀ (pow_ne_zero 3 h2) (by linear_combination D 1 1 + D (-1) (-1) - D 1 (-1) - D (-1) 1)
  have al := hF.alt (fromBlocks w 0 0 w) (Sum.elim x₁ 0) (Sum.elim 0 x₂) (Sum.elim y₁ 0) (Sum.elim 0 y₂)
  simp only [der, vv, v0, zero_vecMulVec, fromBlocks_add, add_zero, zero_add, drot] at al
  have q1 := E 1 0 0 1; have q2 := E 1 0 0 0; have q3 := E 0 0 0 1; have q4 := E 0 0 0 0
  simp only [hP, zero_smul, one_smul, add_zero, zero_add, drot] at q1 q2 q3 q4
  rw [← h12]; simp only [der]
  linear_combination al - q1 + q2 + q3 - q4

theorem HessEq.unique {f g : Matrix m n K → K} (hf : IsForm f) (hg : IsForm g) (ef : HessEq f) (eg : HessEq g)
    (h0 : g 0 ≠ 0) (e0 : f 0 = g 0) (e1 : ∀ i j, f (single i j 1) = g (single i j 1)) (w) : f w = g w := by
  have sg : ∀ (i : m) (j : n), vecMulVec (Pi.single i (1 : K)) (Pi.single j 1) = single i j 1 :=
    fun i j => (single_eq_single_vecMulVec_single i j).symm
  suffices ∀ (S : Finset (m × n)) (w : Matrix m n K), (∀ i j, (i, j) ∉ S → w i j = 0) →
    f w = g w ∧ ∀ i j, f (w + single i j 1) = g (w + single i j 1) from (this .univ w (by simp)).1
  intro S
  induction S using Finset.induction with
  | empty => intro w hw; obtain rfl : w = 0 := (by ext i j; exact hw i j (by simp)); simpa using ⟨e0, e1⟩
  | insert a S ha ih =>
    obtain ⟨k, l⟩ := a
    intro w hw
    obtain ⟨v, t, hv, rfl⟩ : ∃ (v : Matrix m n K) (t : K), (∀ i j, (i, j) ∉ S → v i j = 0) ∧ w = v + t • single k l 1 := by
      refine ⟨w - w k l • single k l 1, w k l, fun i j h => ?_, by abel⟩
      by_cases e : k = i ∧ l = j
      · simp [e.1, e.2]
      · simpa [Matrix.single_apply, e] using hw i j (by grind)
    have two : ∀ i j, f (v + single i j 1 + single k l 1) = g (v + single i j 1 + single k l 1) := by
      intro i j
      obtain ⟨P, hP⟩ := hf.line (single i j 1 + single k l 1) v
      obtain ⟨Q, hQ⟩ := hg.line (single i j 1 + single k l 1) v
      obtain ⟨R, hR⟩ := hg.line 0 v
      have : P = Q := poly_eq (f := R) (fun h => h0 (by simpa [h] using (hR 0).symm)) fun x hx => by
        rw [hR, zero_add] at hx
        obtain ⟨i0, i1⟩ := ih (x • v) fun i j h => by simp [hv i j h]
        have p := ef _ (i0 ▸ hx) (Pi.single i 1) (Pi.single k 1) (Pi.single l 1) (Pi.single j 1)
        have q := eg _ hx (Pi.single i 1) (Pi.single k 1) (Pi.single l 1) (Pi.single j 1)
        simp only [der, sg, i0, i1] at p q
        rw [hP, hQ, add_comm _ (x • v), ← add_assoc]
        exact mul_left_cancel₀ hx (by linear_combination p - q)
      have := congrArg (eval 1) this
      rwa [hP, hQ, one_smul, add_comm _ v, ← add_assoc] at this
    have af := fun w => hf.affine w (Pi.single k 1) (Pi.single l 1) t
    have ag := fun w => hg.affine w (Pi.single k 1) (Pi.single l 1) t
    rw [sg] at af ag
    obtain ⟨i0, i1⟩ := ih v hv
    exact ⟨by rw [af, ag, i0, i1], fun i j => by rw [add_right_comm, af, ag, i1, two]⟩

theorem HessEq.decomposable {g : Matrix m n K → K} (eg : HessEq g) (hg : IsForm g) (h0 : g 0 ≠ 0) :
    ∃ G : Matrix n m K, ∀ w, g w = g 0 * (1 + w * G).det := by
  refine ⟨of fun j i => g (single i j 1) / g 0 - 1, fun w =>
    (HessEq.unique (IsForm.det _ _) hg (hessEq_det _ _) eg h0 (by simp) (fun i j => ?_) w).symm⟩
  have : ∀ G : Matrix n m K, (1 + single i j (1 : K) * G).det = 1 + G j i := fun G => by
    rw [single_eq_single_vecMulVec_single, vecMulVec_mul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]; simp
  rw [this, of_apply]; field_simp; ring

end ArtinSoluble.Lin
