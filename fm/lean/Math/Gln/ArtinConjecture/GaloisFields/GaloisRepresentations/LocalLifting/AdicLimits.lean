import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.TwistedGroupLifts
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.LocalAuxiliaryPrimes
open ArtinGalois.Lift

variable {n : ℕ}

theorem inverseTranspose_val₅ {A : Type} [CommRing A] (X : GL (Fin n) A) : (inverseTranspose₆ X).val = (X⁻¹).valᵀ := rfl

theorem inverseTranspose_inverseTranspose₃ {A : Type} [CommRing A] (X : GL (Fin n) A) : inverseTranspose₆ (inverseTranspose₆ X) = X := by
  ext i j; simp [inverseTranspose₆]

theorem inverseTranspose_mul₅ {A : Type} [CommRing A] (X Y : GL (Fin n) A) : inverseTranspose₆ (X * Y) = inverseTranspose₆ X * inverseTranspose₆ Y := by
  ext i j; simp [inverseTranspose₆, Matrix.transpose_mul]

def iT (A : Type) [CommRing A] (n : ℕ) : MulAut (GL (Fin n) A) where
  toFun := inverseTranspose₆
  invFun := inverseTranspose₆
  left_inv X := inverseTranspose_inverseTranspose₃ X
  right_inv X := inverseTranspose_inverseTranspose₃ X
  map_mul' X Y := inverseTranspose_mul₅ X Y

theorem iT_mul_self_eq_one (A : Type) [CommRing A] (n : ℕ) : iT A n * iT A n = 1 := by
  ext X i j; simp [iT, inverseTranspose_inverseTranspose₃]

def thA (A : Type) [CommRing A] (n : ℕ) : ℤˣ →* MulAut (GL (Fin n) A) where
  toFun u := if u = 1 then 1 else iT A n
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [iT_mul_self_eq_one]

theorem th_eq {A : Type} [CommRing A] (u : ℤˣ) (X : GL (Fin n) A) : th u X = thA A n u X := by
  simp only [th, thA, MonoidHom.coe_mk, OneHom.coe_mk]; split_ifs <;> rfl

abbrev GeneralLinearSemidirectSign (n : ℕ) (A : Type) [CommRing A] := SemidirectProduct (GL (Fin n) A) ℤˣ (thA A n)

theorem map_inverseTranspose₂ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (X : GL (Fin n) A) :
    Matrix.GeneralLinearGroup.map f (inverseTranspose₆ X) = inverseTranspose₆ (Matrix.GeneralLinearGroup.map f X) := by
  ext i j; simp [inverseTranspose₆, Matrix.GeneralLinearGroup.map]

def semidirectGLMap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : GeneralLinearSemidirectSign n A →* GeneralLinearSemidirectSign n B :=
  SemidirectProduct.map (Matrix.GeneralLinearGroup.map f) (MonoidHom.id _) fun u => by
    ext X i j
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp [thA]
    · simp [thA, iT, map_inverseTranspose₂]

@[simp] theorem semidirectGLMap_left {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : GeneralLinearSemidirectSign n A) :
    (semidirectGLMap f x).left = Matrix.GeneralLinearGroup.map f x.left := rfl
@[simp] theorem semidirectGLMap_right {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : GeneralLinearSemidirectSign n A) :
    (semidirectGLMap f x).right = x.right := rfl

theorem semidirectGL_mk_mul_mk {A : Type} [CommRing A] (X Y : GL (Fin n) A) (u v : ℤˣ) :
    (⟨X, u⟩ : GeneralLinearSemidirectSign n A) * ⟨Y, v⟩ = ⟨X * th u Y, u * v⟩ := by
  rw [th_eq]; rfl

theorem gp_mk_mul_of_ghom {A : Type} [CommRing A] {η : CharactersWithLocalConditions.G → ℤˣ} {H : Subgroup CharactersWithLocalConditions.G} {ρ : CharactersWithLocalConditions.G → GL (Fin n) A}
    (h : IsTwistedGroupHom η H ρ) (hη : ∀ a ∈ H, ∀ b ∈ H, η (a * b) = η a * η b) :
    ∀ a ∈ H, ∀ b ∈ H, (⟨ρ (a * b), η (a * b)⟩ : GeneralLinearSemidirectSign n A) = ⟨ρ a, η a⟩ * ⟨ρ b, η b⟩ := fun a ha b hb => by
  rw [semidirectGL_mk_mul_mk, h a ha b hb, hη a ha b hb]

theorem ghom_of_gp_mk_mul {A : Type} [CommRing A] {η : CharactersWithLocalConditions.G → ℤˣ} {H : Subgroup CharactersWithLocalConditions.G} {ρ : CharactersWithLocalConditions.G → GL (Fin n) A}
    (h : ∀ a ∈ H, ∀ b ∈ H, (⟨ρ (a * b), η (a * b)⟩ : GeneralLinearSemidirectSign n A) = ⟨ρ a, η a⟩ * ⟨ρ b, η b⟩) :
    IsTwistedGroupHom η H ρ := fun a ha b hb => by
  have := congrArg SemidirectProduct.left (h a ha b hb)
  rw [semidirectGL_mk_mul_mk] at this; exact this

section lim
variable {A : Type} [CommRing A] (I : Ideal A)

def CongrModIdealPow (j : ℕ) (X Y : Matrix (Fin n) (Fin n) A) : Prop := ∀ a b, X a b - Y a b ∈ I ^ j

theorem ent_mul_left {J : Ideal A} {D : Matrix (Fin n) (Fin n) A} (hD : ∀ a b, D a b ∈ J)
    (Y : Matrix (Fin n) (Fin n) A) : ∀ a b, (D * Y) a b ∈ J := fun a b => by
  simp only [Matrix.mul_apply]; exact J.sum_mem fun c _ => J.mul_mem_right _ (hD a c)

theorem ent_mul_right {J : Ideal A} {D : Matrix (Fin n) (Fin n) A} (hD : ∀ a b, D a b ∈ J)
    (X : Matrix (Fin n) (Fin n) A) : ∀ a b, (X * D) a b ∈ J := fun a b => by
  simp only [Matrix.mul_apply]; exact J.sum_mem fun c _ => J.mul_mem_left _ (hD c b)

variable {I}
theorem cg_refl (j : ℕ) (X : Matrix (Fin n) (Fin n) A) : CongrModIdealPow I j X X := fun a b => by simp

theorem cg_mono {i j : ℕ} (h : i ≤ j) {X Y : Matrix (Fin n) (Fin n) A} (hc : CongrModIdealPow I j X Y) : CongrModIdealPow I i X Y :=
  fun a b => Ideal.pow_le_pow_right h (hc a b)

theorem cg_trans {j : ℕ} {X Y Z : Matrix (Fin n) (Fin n) A} (h1 : CongrModIdealPow I j X Y) (h2 : CongrModIdealPow I j Y Z) :
    CongrModIdealPow I j X Z := fun a b => by
  have := (I ^ j).add_mem (h1 a b) (h2 a b); rwa [sub_add_sub_cancel] at this

theorem cg_symm {j : ℕ} {X Y : Matrix (Fin n) (Fin n) A} (h : CongrModIdealPow I j X Y) : CongrModIdealPow I j Y X := fun a b => by
  have := (I ^ j).neg_mem (h a b); rwa [neg_sub] at this

theorem cg_mul {j : ℕ} {X X' Y Y' : Matrix (Fin n) (Fin n) A} (h1 : CongrModIdealPow I j X X') (h2 : CongrModIdealPow I j Y Y') :
    CongrModIdealPow I j (X * Y) (X' * Y') := fun a b => by
  have e : X * Y - X' * Y' = (X - X') * Y + X' * (Y - Y') := by
    rw [Matrix.sub_mul, Matrix.mul_sub]; abel
  have := congrFun (congrFun e a) b
  rw [Matrix.sub_apply, Matrix.add_apply] at this
  rw [this]
  exact (I ^ j).add_mem (ent_mul_left (fun c d => by rw [Matrix.sub_apply]; exact h1 c d) _ a b)
    (ent_mul_right (fun c d => by rw [Matrix.sub_apply]; exact h2 c d) _ a b)

theorem cg_cauchy (Y : ℕ → Matrix (Fin n) (Fin n) A) (h : ∀ j, CongrModIdealPow I j (Y j) (Y (j + 1))) :
    ∀ m k, m ≤ k → CongrModIdealPow I m (Y m) (Y k) := fun m k hmk => by
  induction k, hmk using Nat.le_induction with
  | base => exact cg_refl m _
  | succ k hk ih => exact cg_trans ih (cg_mono hk (h k))

theorem smul_top (m : ℕ) : (I ^ m • ⊤ : Submodule A A) = I ^ m := by
  rw [smul_eq_mul, Ideal.mul_top]

theorem mat_lim [IsPrecomplete I A] (Y : ℕ → Matrix (Fin n) (Fin n) A)
    (h : ∀ m k, m ≤ k → CongrModIdealPow I m (Y m) (Y k)) : ∃ L, ∀ j, CongrModIdealPow I j L (Y j) := by
  have key : ∀ a b, ∃ L : A, ∀ k, Y k a b ≡ L [SMOD I ^ k • (⊤ : Submodule A A)] := fun a b =>
    IsPrecomplete.prec inferInstance fun {m k} hmk => by
      rw [SModEq.sub_mem, smul_top]; exact h m k hmk a b
  choose L hL using key
  refine ⟨Matrix.of L, fun j a b => ?_⟩
  have := hL a b j
  rw [SModEq.sub_mem, smul_top] at this
  have := (I ^ j).neg_mem this
  rwa [neg_sub] at this

theorem mat_sep [IsHausdorff I A] {X Y : Matrix (Fin n) (Fin n) A} (h : ∀ j, CongrModIdealPow I j X Y) : X = Y := by
  ext a b
  refine sub_eq_zero.1 (IsHausdorff.haus (inferInstance : IsHausdorff I A) _ fun j => ?_)
  rw [SModEq.zero, smul_top]; exact h j a b

theorem gl_lim [IsAdicComplete I A] (Y : ℕ → GL (Fin n) A)
    (h : ∀ j, CongrModIdealPow I j (Y j).val (Y (j + 1)).val) : ∃ L : GL (Fin n) A, ∀ j, CongrModIdealPow I j L.val (Y j).val := by
  obtain ⟨L, hL⟩ := mat_lim (fun k => (Y k).val) (cg_cauchy _ h)
  have hi : ∀ j, CongrModIdealPow I j (Y j)⁻¹.val (Y (j + 1))⁻¹.val := fun j a b => by
    have e : (Y j)⁻¹.val - (Y (j + 1))⁻¹.val =
        (Y j)⁻¹.val * ((Y (j + 1)).val - (Y j).val) * (Y (j + 1))⁻¹.val := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, Units.inv_mul,
        Matrix.one_mul]
    have := congrFun (congrFun e a) b
    rw [Matrix.sub_apply] at this
    rw [this]
    exact ent_mul_left (ent_mul_right (fun c d => by
      rw [Matrix.sub_apply]; exact cg_symm (h j) c d) _) _ a b
  obtain ⟨L', hL'⟩ := mat_lim (fun k => ((Y k)⁻¹).val) (cg_cauchy _ hi)
  have e1 : L * L' = 1 := mat_sep (I := I) fun j => by
    have := cg_mul (hL j) (hL' j)
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one] at this; exact this
  have e2 : L' * L = 1 := mat_sep (I := I) fun j => by
    have := cg_mul (hL' j) (hL j)
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one] at this; exact this
  exact ⟨⟨L, L', e1, e2⟩, hL⟩

theorem cg_iff_map (j : ℕ) (X Y : GL (Fin n) A) :
    CongrModIdealPow I j X.val Y.val ↔ Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (I ^ j)) X =
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (I ^ j)) Y := by
  constructor
  · intro h; ext a b
    simp only [Matrix.GeneralLinearGroup.map]
    exact Ideal.Quotient.eq.2 (h a b)
  · intro h a b
    have := congrArg (fun u : GL (Fin n) (A ⧸ I ^ j) => u.val a b) h
    simp only [Matrix.GeneralLinearGroup.map] at this
    exact Ideal.Quotient.eq.1 this

end lim

end ArtinGaloisProofs.LocalAuxiliaryPrimes
