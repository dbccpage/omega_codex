import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Transformation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

open scoped Kronecker

def e8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0;
    0, -1, -1, 2, -1, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0;
    0, 0, 0, 0, 0, -1, 2, -1; 0, 0, 0, 0, 0, 0, -1, 2]

def e8Inv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![4, 5, 7, 10, 8, 6, 4, 2; 5, 8, 10, 15, 12, 9, 6, 3; 7, 10, 14, 20, 16, 12, 8, 4;
    10, 15, 20, 30, 24, 18, 12, 6; 8, 12, 16, 24, 20, 15, 10, 5; 6, 9, 12, 18, 15, 12, 8, 4;
    4, 6, 8, 12, 10, 8, 6, 3; 2, 3, 4, 6, 5, 4, 3, 2]

def e8Roots : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, -1, -1, -1, -1, -1, -1, 1; 2, 2, 0, 0, 0, 0, 0, 0; -2, 2, 0, 0, 0, 0, 0, 0;
    0, -2, 2, 0, 0, 0, 0, 0; 0, 0, -2, 2, 0, 0, 0, 0; 0, 0, 0, -2, 2, 0, 0, 0;
    0, 0, 0, 0, -2, 2, 0, 0; 0, 0, 0, 0, 0, -2, 2, 0]

theorem e8Roots_mul_transpose : e8Roots * e8Rootsᵀ = 4 • e8 := by decide

section ring
variable {R S : Type*} [CommRing R] [CommRing S]

theorem e8_mul_e8Inv : e8.map (Int.cast : ℤ → R) * e8Inv.map (Int.cast : ℤ → R) = 1 := by
  have := congrArg (Int.castRingHom R).mapMatrix (by decide : e8 * e8Inv = 1)
  rwa [map_mul, map_one] at this

theorem e8Inv_mul_e8 : e8Inv.map (Int.cast : ℤ → R) * e8.map (Int.cast : ℤ → R) = 1 :=
  mul_eq_one_comm.1 e8_mul_e8Inv

theorem e8_transpose : (e8.map (Int.cast : ℤ → R))ᵀ = e8.map (↑) := by
  rw [← transpose_map, (by decide : e8ᵀ = e8)]

theorem e8_even : ∃ K, e8.map (Int.cast : ℤ → R) = K + Kᵀ := by
  obtain ⟨K, h⟩ : ∃ K, e8 = K + Kᵀ :=
    ⟨of fun i j => if i < j then e8 i j else if i = j then e8 i j / 2 else 0, by decide⟩
  exact ⟨K.map (↑), by ext; simp [h]⟩

theorem e8Inv_even : ∃ K, e8Inv.map (Int.cast : ℤ → R) = K + Kᵀ := by
  obtain ⟨K, h⟩ : ∃ K, e8Inv = K + Kᵀ :=
    ⟨of fun i j => if i < j then e8Inv i j else if i = j then e8Inv i j / 2 else 0, by decide⟩
  exact ⟨K.map (↑), by ext; simp [h]⟩

def e8Matrix : Matrix (n ⊕ n) (n ⊕ n) R →* Matrix (n × Fin 8 ⊕ n × Fin 8) (n × Fin 8 ⊕ n × Fin 8) R where
  toFun u := fromBlocks (u.toBlocks₁₁ ⊗ₖ 1) (u.toBlocks₁₂ ⊗ₖ e8.map (↑)) (u.toBlocks₂₁ ⊗ₖ e8Inv.map (↑))
    (u.toBlocks₂₂ ⊗ₖ 1)
  map_one' := by
    rw [← fromBlocks_one (l := n), toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂]
    simp
  map_mul' u v := by
    rw [← fromBlocks_toBlocks u, ← fromBlocks_toBlocks v]
    simp [fromBlocks_multiply, ← mul_kronecker_mul, add_kronecker, e8_mul_e8Inv, e8Inv_mul_e8]

theorem e8Matrix_apply (u : Matrix (n ⊕ n) (n ⊕ n) R) : e8Matrix u = fromBlocks (u.toBlocks₁₁ ⊗ₖ 1)
    (u.toBlocks₁₂ ⊗ₖ e8.map (↑)) (u.toBlocks₂₁ ⊗ₖ e8Inv.map (↑)) (u.toBlocks₂₂ ⊗ₖ 1) := rfl

theorem e8Matrix_map (f : R →+* S) (u : Matrix (n ⊕ n) (n ⊕ n) R) :
    (e8Matrix u).map f = e8Matrix (u.map f) := by
  ext (i | i) (j | j) <;>
    simp [e8Matrix_apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, one_apply, apply_ite f]

theorem e8Matrix_map_intCast (γ : Matrix (n ⊕ n) (n ⊕ n) ℤ) :
    (e8Matrix γ).map (Int.cast : ℤ → R) = e8Matrix (γ.map (↑)) := e8Matrix_map (Int.castRingHom R) γ

theorem e8Matrix_injective : Function.Injective (e8Matrix (n := n) (R := R)) := by
  intro u v h
  ext (i | i) (j | j)
  · simpa [e8Matrix_apply, toBlocks₁₁] using congrFun₂ h (.inl (i, 0)) (.inl (j, 0))
  · simpa [e8Matrix_apply, toBlocks₁₂, show e8 0 2 = -1 from rfl] using
      congrFun₂ h (.inl (i, 0)) (.inr (j, 2))
  · have h4 := congrFun₂ h (.inr (i, 0)) (.inl (j, 0))
    have h5 := congrFun₂ h (.inr (i, 0)) (.inl (j, 1))
    simp [e8Matrix_apply, toBlocks₂₁, show e8Inv 0 0 = 4 from rfl, show e8Inv 0 1 = 5 from rfl] at h4 h5
    linear_combination h5 - h4
  · simpa [e8Matrix_apply, toBlocks₂₂] using congrFun₂ h (.inr (i, 0)) (.inr (j, 0))

theorem dvd_e8Matrix_sub_one_iff (d : R) (u : Matrix (n ⊕ n) (n ⊕ n) R) :
    (∀ i j, d ∣ (e8Matrix u - 1) i j) ↔ ∀ i j, d ∣ (u - 1) i j := by
  have key {m : Type} [DecidableEq m] (w : Matrix m m R) :
      (∀ i j, d ∣ (w - 1) i j) ↔ w.map (Ideal.Quotient.mk (.span {d})) = 1 := by
    rw [← Matrix.map_one (Ideal.Quotient.mk (.span {d})) (map_zero _) (map_one _), ← Matrix.ext_iff]
    simp only [map_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton, Matrix.sub_apply]
  rw [key, key, e8Matrix_map, map_eq_one_iff _ e8Matrix_injective]

theorem continuous_e8Matrix [TopologicalSpace R] [ContinuousMul R] :
    Continuous (e8Matrix (n := n) (R := R)) := by
  refine continuous_matrix ?_
  rintro (i | i) (j | j) <;> exact (continuous_id.matrix_elem _ _).mul continuous_const

theorem isSimilitude_of_even_blocks {ν : Rˣ} {A B C D K L : Matrix n n R} (h₁ : Aᵀ * C = K + Kᵀ)
    (h₂ : Bᵀ * D = L + Lᵀ) (h₃ : Aᵀ * D = (ν : R) • 1 + Cᵀ * B) : IsSimilitude ν (fromBlocks A B C D) := by
  have dot (M N : Matrix n n R) (x y : n → R) : M *ᵥ x ⬝ᵥ N *ᵥ y = x ⬝ᵥ (Mᵀ * N) *ᵥ y := by
    rw [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  have tr (M : Matrix n n R) (x y : n → R) : x ⬝ᵥ Mᵀ *ᵥ y = y ⬝ᵥ M *ᵥ x := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  obtain ⟨b, hb⟩ : ∃ b : (n ⊕ n → R) → (n ⊕ n → R) → R, ∀ y z,
      (fromBlocks A B C D *ᵥ y) ∘ .inl ⬝ᵥ (fromBlocks A B C D *ᵥ z) ∘ .inr =
        ν * (y ∘ .inl ⬝ᵥ z ∘ .inr) + b y z + b z y := by
    refine ⟨fun y z => y ∘ .inl ⬝ᵥ K *ᵥ z ∘ .inl + y ∘ .inr ⬝ᵥ L *ᵥ z ∘ .inr +
      y ∘ .inl ⬝ᵥ (Cᵀ * B) *ᵥ z ∘ .inr, fun y z => ?_⟩
    have h₄ : Bᵀ * C = (Cᵀ * B)ᵀ := by simp
    simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, add_dotProduct, dotProduct_add,
      dot, h₁, h₂, h₃, h₄, add_mulVec, tr, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  have hp (y z : n ⊕ n → R) : pairing y z = y ∘ .inl ⬝ᵥ z ∘ .inr - z ∘ .inl ⬝ᵥ y ∘ .inr := by
    simp [pairing, dotProduct, mul_comm]
  have hs (y : n ⊕ n → R) : splitForm y = y ∘ .inl ⬝ᵥ y ∘ .inr := rfl
  exact ⟨fun y z => by rw [hp, hp, hb, hb]; ring, fun y => ⟨b y y, by rw [hs, hs, hb]; ring⟩⟩

theorem isSimilitude_e8Matrix {ν : Rˣ} {u : Matrix (n ⊕ n) (n ⊕ n) R}
    (h : ∀ y z, pairing (u *ᵥ y) (u *ᵥ z) = ν * pairing y z) : IsSimilitude ν (e8Matrix u) := by
  have entry (i j) := h (Pi.single i 1) (Pi.single j 1)
  have h₁ : (u.toBlocks₁₁ᵀ * u.toBlocks₂₁)ᵀ = u.toBlocks₁₁ᵀ * u.toBlocks₂₁ := by
    ext i j
    simpa [pairing, mul_apply, toBlocks₁₁, toBlocks₂₁, sub_eq_zero, mul_comm] using entry (.inl j) (.inl i)
  have h₂ : (u.toBlocks₁₂ᵀ * u.toBlocks₂₂)ᵀ = u.toBlocks₁₂ᵀ * u.toBlocks₂₂ := by
    ext i j
    simpa [pairing, mul_apply, toBlocks₁₂, toBlocks₂₂, sub_eq_zero, mul_comm] using entry (.inr j) (.inr i)
  have h₃ : u.toBlocks₁₁ᵀ * u.toBlocks₂₂ = (ν : R) • 1 + u.toBlocks₂₁ᵀ * u.toBlocks₁₂ := by
    ext i j
    simpa [pairing, mul_apply, toBlocks₁₁, toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, sub_eq_iff_eq_add,
      Pi.single_apply, one_apply, eq_comm (a := j)] using entry (.inl i) (.inr j)
  obtain ⟨K, hK⟩ := e8Inv_even (R := R)
  obtain ⟨L, hL⟩ := e8_even (R := R)
  have hT : (e8Inv.map (Int.cast : ℤ → R))ᵀ = e8Inv.map (↑) := by rw [hK]; simp [add_comm]
  refine isSimilitude_of_even_blocks (K := (u.toBlocks₁₁ᵀ * u.toBlocks₂₁) ⊗ₖ K)
    (L := (u.toBlocks₁₂ᵀ * u.toBlocks₂₂) ⊗ₖ L) ?_ ?_ ?_ <;>
    simp only [← kroneckerMap_transpose, ← mul_kronecker_mul, transpose_one, one_mul, mul_one]
  · rw [h₁, hK, kronecker_add]
  · rw [h₂, e8_transpose, hL, kronecker_add]
  · rw [hT, e8Inv_mul_e8, h₃, add_kronecker, smul_kronecker, one_kronecker_one]

end ring

theorem e8_posDef : (e8.map (Int.cast : ℤ → ℝ)).PosDef := by
  have h : e8.map (Int.cast : ℤ → ℝ) =
      (4⁻¹ : ℝ) • (e8Roots.map (Int.cast : ℤ → ℝ) * (e8Roots.map (Int.cast : ℤ → ℝ))ᴴ) := by
    ext i j
    have := congrArg (Int.cast : ℤ → ℝ) (congrFun₂ e8Roots_mul_transpose i j)
    rw [mul_apply, Matrix.smul_apply] at this
    simp [mul_apply] at this ⊢
    linarith
  have hs : (e8.map (Int.cast : ℤ → ℝ)).PosSemidef :=
    h ▸ (posSemidef_self_mul_conjTranspose _).smul (by norm_num)
  exact hs.posDef_iff_isUnit.2 ⟨⟨_, _, e8_mul_e8Inv, e8Inv_mul_e8⟩, rfl⟩

def e8Period : Matrix n n ℂ →ₗ[ℂ] Matrix (n × Fin 8) (n × Fin 8) ℂ where
  toFun τ := τ ⊗ₖ e8.map (↑)
  map_add' _ _ := add_kronecker ..
  map_smul' _ _ := smul_kronecker ..

omit [Fintype n] [DecidableEq n] in
theorem e8Period_apply (τ : Matrix n n ℂ) : e8Period τ = τ ⊗ₖ e8.map (↑) := rfl

omit [Fintype n] [DecidableEq n] in
theorem e8Period_injective : Function.Injective (e8Period (n := n)) := fun τ τ' h => by
  ext i j
  simpa [e8Period_apply, show e8 0 0 = 2 from rfl] using congrFun₂ h (i, 0) (j, 0)

omit [Fintype n] [DecidableEq n] in
theorem isSymm_e8Period {τ : Matrix n n ℂ} (h : τ.IsSymm) : (e8Period τ).IsSymm := by
  rw [Matrix.IsSymm, e8Period_apply, ← kroneckerMap_transpose, h.eq, e8_transpose]

omit [DecidableEq n] in
theorem e8Period_mem {τ : Matrix n n ℂ} (h : τ ∈ upperHalfSpace n) : e8Period τ ∈ upperHalfSpace _ := by
  refine ⟨isSymm_e8Period h.1, ?_⟩
  rw [show (e8Period τ).map Complex.im = τ.map Complex.im ⊗ₖ e8.map (↑) by ext; simp [e8Period_apply]]
  exact h.2.kronecker e8_posDef

theorem denom_e8Matrix (γ : Matrix (n ⊕ n) (n ⊕ n) ℤ) (τ : Matrix n n ℂ) :
    denom (e8Matrix γ) (e8Period τ) = denom γ τ ⊗ₖ 1 := by
  rw [denom, e8Matrix_map_intCast]
  simp [e8Matrix_apply, e8Period_apply, ← mul_kronecker_mul, e8Inv_mul_e8, denom, add_kronecker]

theorem moebius_e8Matrix (γ : Matrix (n ⊕ n) (n ⊕ n) ℤ) (τ : Matrix n n ℂ) :
    moebius (e8Matrix γ) (e8Period τ) = e8Period (moebius γ τ) := by
  rw [moebius, denom_e8Matrix, e8Matrix_map_intCast]
  simp [e8Matrix_apply, e8Period_apply, ← mul_kronecker_mul, inv_kronecker, moebius, ← add_kronecker]

def e8Theta (τ : Matrix n n ℂ) (u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) (y : n × Fin 8 ⊕ n × Fin 8 → ℚ_[p]) : ℂ :=
  theta (e8Period τ) (act (e8Matrix u) y)

variable {τ : Matrix n n ℂ} {ν : ℤ_[p]ˣ} {u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]}

omit [DecidableEq n] in
private theorem act_act (u w : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) (y) : act u (act w y) = act (u * w) y := by
  rw [act, act, mulVec_mulVec]
  exact congrArg (· *ᵥ y) (Matrix.map_mul (f := PadicInt.Coe.ringHom)).symm

private theorem act_onto (h : IsUnit u) : Function.Surjective (act u) := fun y =>
  ⟨act ↑h.unit⁻¹ y, by
    rw [act_act, h.mul_val_inv]
    exact (congrArg (· *ᵥ y) (PadicInt.Coe.ringHom (p := p)).mapMatrix.map_one).trans (one_mulVec y)⟩

theorem e8Theta_mul (τ : Matrix n n ℂ) (u w : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) (y) :
    e8Theta τ (u * w) y = e8Theta τ u (act (e8Matrix w) y) := by
  rw [e8Theta, e8Theta, act_act, map_mul]

theorem hasPeriod_e8Theta (hτ : τ ∈ upperHalfSpace n) (h : ∀ y z, pairing (u *ᵥ y) (u *ᵥ z) = ν * pairing y z)
    (κ : ℂ) : HasPeriod (fun t : ℚ_[p] => stdChar p ((ν : ℤ_[p]) * t)) (fun y => κ * e8Theta τ u y) (e8Period τ)
      (e8Matrix u) :=
  ⟨e8Period_mem hτ, ⟨ν, isSimilitude_e8Matrix h, fun _ => rfl⟩, κ, fun _ => rfl⟩

theorem e8Theta_ne_zero (hτ : τ ∈ upperHalfSpace n) (hu : IsUnit u) : e8Theta τ u ≠ 0 := fun h =>
  theta_ne_zero (p := p) (e8Period_mem hτ) (funext ((act_onto (hu.map e8Matrix)).forall.2 (congrFun h)))

theorem e8Theta_moebius (hτ : τ ∈ upperHalfSpace n) {γ : Matrix (n ⊕ n) (n ⊕ n) ℤ}
    (hγ : ∀ y z, pairing (γ *ᵥ y) (γ *ᵥ z) = pairing y z) : ∃ κ : ℂ, κ ≠ 0 ∧
      ∀ (u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) y,
        e8Theta (moebius γ τ) (γ.map (Int.cast : ℤ → ℤ_[p]) * u) y = κ * e8Theta τ u y := by
  obtain ⟨-, κ, h0, -, -, h⟩ :=
    transformation p _ _ (isSimilitude_e8Matrix (ν := 1) (u := γ) (by simpa using hγ)) _ (e8Period_mem hτ)
  refine ⟨κ, h0, fun u y => ?_⟩
  rw [e8Theta_mul, e8Theta, e8Theta, ← h, moebius_e8Matrix, ← e8Matrix_map_intCast]
  rfl

theorem e8Theta_immersive (h : Immersion p (n × Fin 8)) (hτ : τ ∈ upperHalfSpace n) (hu : IsUnit u)
    {Δ : Matrix n n ℂ} {s : ℂ} (hΔ : Δ.IsSymm)
    (hs : ∀ y, deriv (fun t : ℂ => e8Theta (τ + t • Δ) u y) 0 = s * e8Theta τ u y) : Δ = 0 :=
  (map_eq_zero_iff _ e8Period_injective).1 <| h _ (e8Period_mem hτ) _ s (isSymm_e8Period hΔ) <|
    (act_onto (hu.map e8Matrix)).forall.2 (by simpa [e8Theta] using hs)

end MainClauses.AnabelianReciprocity.Forms.Siegel
