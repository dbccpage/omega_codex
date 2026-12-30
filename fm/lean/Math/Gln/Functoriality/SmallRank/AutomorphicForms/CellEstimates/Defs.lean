import Mathlib
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F]

abbrev FinitePrime (F : Type) [Field F] [NumberField F] := HeightOneSpectrum (𝓞 F)
abbrev RPl (F : Type) [Field F] := F →+* ℝ
abbrev SIntegerRing₂ (S : Finset (FinitePrime F)) : Subalgebra (𝓞 F) F := Set.integer (S : Set (FinitePrime F)) F
def finitePlaceAbs₂ (v : FinitePrime F) (x : F) : ℝ := NumberField.HeightOneSpectrum.adicAbv F v x
def finiteAbsOutside (S : Finset (FinitePrime F)) (x : F) : ℝ := ∏ᶠ (v : FinitePrime F) (_ : v ∉ S), finitePlaceAbs₂ v x
def PrimeTo (S : Finset (FinitePrime F)) (a : 𝓞 F) : Prop := a ≠ 0 ∧ ∀ v ∈ S, a ∉ v.asIdeal
def nrm (a : 𝓞 F) : ℝ := |(Algebra.norm ℤ a : ℝ)|
def Balanced (C₀ : ℝ) (D : 𝓞 F) : Prop :=
  ∀ σ : RPl F, C₀⁻¹ * nrm D ^ ((Module.finrank ℚ F : ℝ)⁻¹) ≤ |σ (D : F)| ∧
    |σ (D : F)| ≤ C₀ * nrm D ^ ((Module.finrank ℚ F : ℝ)⁻¹)

abbrev Arch (F : Type) [Field F] (n : ℕ) := Fin n → RPl F → ℝ
abbrev Loc (S : Finset (FinitePrime F)) (n : ℕ) := Fin n → (v : S) → v.1.adicCompletion F
abbrev Rn (S : Finset (FinitePrime F)) (n : ℕ) := Arch F n × Loc S n
def emb (S : Finset (FinitePrime F)) {n : ℕ} (r : Fin n → F) : Rn S n :=
  (fun i σ => σ (r i), fun i v => FinitePlace.embedding v.1 (r i))
def Omega (S : Finset (FinitePrime F)) (n i₀ : ℕ) : Set (Loc S n) :=
  {x | ∀ i v, ‖x i v‖ ≤ (Ideal.absNorm v.1.asIdeal : ℝ) ^ i₀}
def box (S : Finset (FinitePrime F)) (n i₀ : ℕ) (Λ : ℝ) : Set (Rn S n) :=
  {x | ‖x.1‖ ≤ Λ ∧ x.2 ∈ Omega S n i₀}
def cond {S : Finset (FinitePrime F)} {n : ℕ} (θ : AddChar (Fin n → SIntegerRing₂ S) ℂ) : Ideal (𝓞 F) where
  carrier := {a | ∀ ζ, θ (a • ζ) = 1}
  zero_mem' := fun ζ => by simp
  add_mem' := fun {a b} ha hb ζ => by rw [add_smul, AddChar.map_add_eq_mul, ha ζ, hb ζ, one_mul]
  smul_mem' := fun c a ha ζ => by rw [smul_eq_mul, mul_comm, mul_smul]; exact ha _
def den (S : Finset (FinitePrime F)) {n : ℕ} (β : Matrix (Fin n) (Fin n) F) : Ideal (𝓞 F) where
  carrier := {a | ∀ i j, (a : F) * β i j ∈ SIntegerRing₂ S}
  zero_mem' := fun i j => by simp
  add_mem' := fun {a b} ha hb i j => by
    rw [RingOfIntegers.coe_eq_algebraMap, map_add, add_mul]; exact add_mem (ha i j) (hb i j)
  smul_mem' := fun c a ha i j => by
    rw [smul_eq_mul, RingOfIntegers.coe_eq_algebraMap, map_mul, mul_assoc]
    exact mul_mem ((SIntegerRing₂ S).algebraMap_mem c) (ha i j)

def Prop44 (S : Finset (FinitePrime F)) (n : ℕ) {P : Type} [TopologicalSpace P] (sz : P → ℝ)
    (c : (Fin n → F) → P → ℂ) (C₀ C₂ C₃ : ℝ) (i₀ K : ℕ) (ς b'' C M : ℝ) : Prop :=
  ∀ (D ν : 𝓞 F) (Y : ℝ), PrimeTo S D → Balanced C₀ D → PrimeTo S ν → nrm ν ≤ nrm D → 1 ≤ Y →
    ∃ (Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ)) (G : AddChar (Fin n → SIntegerRing₂ S) ℂ → Rn S n → P → ℂ),
      (∀ θ ∈ Θ, IsOfFinOrder θ) ∧
      (∀ θ ∈ Θ, Continuous (Function.uncurry (G θ))) ∧
      (∀ θ ∈ Θ, ∀ x₂ p, ContDiff ℝ K fun x₁ => G θ (x₁, x₂) p) ∧
      (∀ Λ p, 2 ≤ Λ → sz p ≤ Λ → ∀ ζ : Fin n → SIntegerRing₂ S,
        emb S (fun i => (ζ i : F) / D) ∈ box S n i₀ Λ →
        ‖c (fun i => (ζ i : F) / D) p - ∑ θ ∈ Θ, θ ζ * G θ (emb S fun i => (ζ i : F) / D) p‖
          ≤ C * Λ ^ M * (nrm D ^ b'' * (Y ^ (-ς / 2) + nrm D ^ (-ς)))) ∧
      (∀ Λ p, 2 ≤ Λ → sz p ≤ Λ → ∃ B : AddChar (Fin n → SIntegerRing₂ S) ℂ → ℝ,
        (∀ θ ∈ Θ, ∀ k ≤ K, ∀ x ∈ box S n i₀ Λ,
          ‖iteratedFDeriv ℝ k (fun x₁ => G θ (x₁, x.2) p) x.1‖ ≤ B θ) ∧
        ∑ θ ∈ Θ, B θ ≤ C * Λ ^ M * nrm D ^ b'') ∧
      (∀ θ ∈ Θ, ∃ β : Matrix (Fin n) (Fin n) F, β.IsSymm ∧ den S ((ν : F) • β) ≤ cond θ ∧
        (Ideal.absNorm (den S β) : ℝ) ≤ C₂ * Y) ∧
      (∀ θ ∈ Θ, ∀ x₁ p, ∀ x₂ ∈ Omega S n i₀, ∀ x₂' ∈ Omega S n i₀,
        (∀ i v, ‖x₂ i v - x₂' i v‖ ≤ (C₃ * Y)⁻¹) → G θ (x₁, x₂) p = G θ (x₁, x₂') p)

def Prop46 (S : Finset (FinitePrime F)) (n : ℕ) {P : Type} [TopologicalSpace P] (sz : P → ℝ)
    (c : (Fin n → F) → P → ℂ) (M : ℝ) : Prop :=
  DenseRange (emb S (n := n)) ∧ ∃ Cx : Rn S n → P → ℂ, Continuous (Function.uncurry Cx) ∧
    (∀ r p, Cx (emb S r) p = c r p) ∧ ∃ C : ℝ, ∀ x p, ‖Cx x p‖ ≤ C * (2 + ‖x.1‖ + sz p) ^ M

def entrySupNorm {m : Type} [Fintype m] (A : Matrix m m ℝ) : ℝ := ‖(fun i j => A i j : m → m → ℝ)‖
abbrev ArchimedeanComponent₃ (F : Type) [Field F] (n : ℕ) := RPl F → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ
def gnorm {n : ℕ} (g : ArchimedeanComponent₃ F n) : ℝ := ⨆ σ, max (entrySupNorm (g σ)) (entrySupNorm (g σ)⁻¹)

def minor {n : ℕ} (c c' : Matrix (Fin n) (Fin n) F) (s : Fin n → Fin n ⊕ Fin n) : F :=
  ((fromCols c c').submatrix id s).det
def leftColumnCount {n : ℕ} (s : Fin n → Fin n ⊕ Fin n) : ℕ := (Finset.univ.filter fun i => (s i).isLeft).card
def htH {n : ℕ} (c c' : Matrix (Fin n) (Fin n) F) : ℝ := ∏ σ : RPl F, ⨆ s, |σ (minor c c' s)|
def htδ {n : ℕ} (c : Matrix (Fin n) (Fin n) F) : ℝ := ∏ σ : RPl F, |σ c.det|
def htA {n : ℕ} (c c' : Matrix (Fin n) (Fin n) F) (T : ℕ) : ℝ :=
  ∏ σ : RPl F, ⨆ s, |σ (minor c c' s)| * (T : ℝ) ^ (2 * leftColumnCount s)
def htB {n : ℕ} (c c' : Matrix (Fin n) (Fin n) F) (T : ℕ) : ℝ :=
  ∏ σ : RPl F, ⨆ s, |σ (minor c c' s)| * (T : ℝ) ^ (2 * (leftColumnCount s : ℤ) - 2 * n)
def lastRows {n : ℕ} (c c' : Matrix (Fin n) (Fin n) F) (T : ℕ) (g : ArchimedeanComponent₃ F n) (σ : RPl F) :
    Matrix (Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromCols ((T : ℝ) • c.map σ) ((T : ℝ)⁻¹ • c'.map σ) * g σ
def gram {n : ℕ} (c c' : Matrix (Fin n) (Fin n) F) (T : ℕ) (g : ArchimedeanComponent₃ F n) (σ : RPl F) :
    Matrix (Fin n) (Fin n) ℝ := lastRows c c' T g σ * (lastRows c c' T g σ)ᵀ
def htT {n : ℕ} (c c' : Matrix (Fin n) (Fin n) F) (T : ℕ) (g : ArchimedeanComponent₃ F n) : ℝ :=
  ∏ σ : RPl F, √(gram c c' T g σ).det
def realPlaceEuclideanNorm {n : ℕ} (c c' : Matrix (Fin n) (Fin n) F) (T : ℕ) (g : ArchimedeanComponent₃ F n) (y : Fin n → F)
    (σ : RPl F) : ℝ := √((fun i => σ (y i)) ⬝ᵥ (gram c c' T g σ)⁻¹ *ᵥ fun i => σ (y i))
def archimedeanBracket {n : ℕ} (c c' : Matrix (Fin n) (Fin n) F) (T : ℕ) (g : ArchimedeanComponent₃ F n) (y : Fin n → F) : ℝ :=
  ∏ σ : RPl F, (1 + realPlaceEuclideanNorm c c' T g y σ)

def rowsFrom {n : ℕ} {R : Type} (a : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    Matrix {i : Fin n // k ≤ i.1} (Fin n) R := a.submatrix Subtype.val id
def wedgeF {n : ℕ} (v : FinitePrime F) (a : Matrix (Fin n) (Fin n) F) (k : ℕ) : ℝ :=
  ⨆ s : {i : Fin n // k ≤ i.1} → Fin n, finitePlaceAbs₂ v ((rowsFrom a k).submatrix id s).det
def finiteTorusAbs {n : ℕ} (v : FinitePrime F) (a : Matrix (Fin n) (Fin n) F) (i : Fin n) : ℝ :=
  wedgeF v a i / wedgeF v a (i + 1)
def wedgeR {n : ℕ} (c c' : Matrix (Fin n) (Fin n) F) (T : ℕ) (g : ArchimedeanComponent₃ F n) (σ : RPl F)
    (a : Matrix (Fin n) (Fin n) F) (k : ℕ) : ℝ :=
  √(rowsFrom (a.map σ) k * (gram c c' T g σ)⁻¹ * (rowsFrom (a.map σ) k)ᵀ).det
def realTorusAbs {n : ℕ} (c c' : Matrix (Fin n) (Fin n) F) (T : ℕ) (g : ArchimedeanComponent₃ F n) (σ : RPl F)
    (a : Matrix (Fin n) (Fin n) F) (i : Fin n) : ℝ :=
  wedgeR c c' T g σ a i / wedgeR c c' T g σ a (i + 1)

def avgMod {n : ℕ} (M : 𝓞 F) (φ : (Fin n → 𝓞 F) → ℂ) : ℂ :=
  (∑ᶠ q : Fin n → 𝓞 F ⧸ Ideal.span {M}, φ fun i => (q i).out) /
    Nat.card (Fin n → 𝓞 F ⧸ Ideal.span {M})
open Classical in
def mean {n : ℕ} (φ : (Fin n → 𝓞 F) → ℂ) : ℂ :=
  if h : ∃ M : 𝓞 F, M ≠ 0 ∧ ∀ z w, φ (z + M • w) = φ z then avgMod h.choose φ else 0
end CellEstimates
end
end
section
open Matrix
noncomputable section
namespace CellEstimates

theorem d_det_mul_sum {R m n : Type} [CommRing R] [Fintype m] [DecidableEq m] [Fintype n]
    (X : Matrix m n R) (B : Matrix n m R) :
    (X * B).det = ∑ s : m → n, (∏ j, B (s j) j) * (X.submatrix id s).det := by
  classical
  simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ,
    submatrix_apply, id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]; ring

theorem d_cauchy_binet {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] (X : Matrix m n ℝ) :
    ∑ s : m → n, (X.submatrix id s).det ^ 2 = (Fintype.card m).factorial * (X * Xᵀ).det := by
  classical
  have h : ∀ s : m → n, (X.submatrix id s).det ^ 2 = ∑ π : Equiv.Perm m,
      ((Equiv.Perm.sign π : ℤ) : ℝ) * (∏ j, X (π j) (s j)) * (X.submatrix id s).det := by
    intro s
    rw [← Finset.sum_mul, sq]; congr 1
    simp [det_apply']
  simp only [h]
  rw [Finset.sum_comm, ← Fintype.card_perm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [d_det_mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl n)) _ _ fun s => ?_
  have e1 : X.submatrix id (Equiv.arrowCongr π.symm (Equiv.refl n) s) =
      (X.submatrix id s).submatrix id π := by ext; simp
  rw [e1, det_permute']
  have e2 : ∏ j, X (π j) (Equiv.arrowCongr π.symm (Equiv.refl n) s j) = ∏ j, Xᵀ (s j) j := by
    rw [← Equiv.prod_comp π fun j => Xᵀ (s j) j]; simp
  rw [e2]
  have e3 : ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  linear_combination (-(∏ j, Xᵀ (s j) j) * (X.submatrix id s).det) * e3

theorem d_minor_le {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] (X : Matrix m n ℝ)
    (s : m → n) : |(X.submatrix id s).det| ≤ (Fintype.card m).factorial * √(X * Xᵀ).det := by
  classical
  have h1 : (X.submatrix id s).det ^ 2 ≤ (Fintype.card m).factorial * (X * Xᵀ).det := by
    rw [← d_cauchy_binet]
    exact Finset.single_le_sum (f := fun s : m → n => (X.submatrix id s).det ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ s)
  have hf : (1 : ℝ) ≤ (Fintype.card m).factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have h0 : 0 ≤ (X * Xᵀ).det := by
    by_contra hh
    push Not at hh
    nlinarith [sq_nonneg (X.submatrix id s).det]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |> abs_le.2
  rw [mul_pow, Real.sq_sqrt h0]
  nlinarith [mul_le_mul_of_nonneg_right hf (mul_nonneg (zero_le_one.trans hf) h0)]

theorem d_le_entrySupNorm {m : Type} [Fintype m] (A : Matrix m m ℝ) (i j : m) : |A i j| ≤ entrySupNorm A :=
  (norm_le_pi_norm (fun j => A i j) j).trans (norm_le_pi_norm (fun i j => A i j : m → m → ℝ) i)

open scoped MatrixOrder in
theorem d_minor_le_gram {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) (G : Matrix n n ℝ) (hG : G.PosDef) {l : ℝ} (hl : 0 ≤ l)
    (hGl : entrySupNorm G ≤ l ^ 2) (s : m → n) :
    |(X.submatrix id s).det| ≤ (Fintype.card n * l) ^ Fintype.card m *
      (Fintype.card m).factorial * √(X * G⁻¹ * Xᵀ).det := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.posSemidef.nonneg
  have hB' : G = Bᵀ * B := by rw [hB]; rfl
  have hdet : IsUnit B.det := by
    have := hG.det_pos
    rw [hB', det_mul, det_transpose] at this
    exact isUnit_iff_ne_zero.2 fun h => by simp [h] at this
  have hBl : ∀ i j, |B i j| ≤ l := by
    intro i j
    have h1 : B i j ^ 2 ≤ G j j := by
      rw [hB', mul_apply]
      simp only [transpose_apply, ← sq]
      exact Finset.single_le_sum (f := fun i => B i j ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    exact abs_le.2 (abs_le_of_sq_le_sq' (h1.trans ((le_abs_self _).trans
      ((d_le_entrySupNorm G j j).trans hGl))) hl)
  have e1 : X * G⁻¹ * Xᵀ = (X * B⁻¹) * (X * B⁻¹)ᵀ := by
    rw [hB', Matrix.mul_inv_rev, transpose_mul, transpose_nonsing_inv]
    simp only [Matrix.mul_assoc]
  have e2 : X.submatrix id s = (X * B⁻¹) * B.submatrix id s := by
    have : (X * B⁻¹) * B.submatrix id s = ((X * B⁻¹) * B).submatrix id s := by
      ext; simp [mul_apply]
    rw [this, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]
  rw [e1, e2, d_det_mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (l ^ Fintype.card m * ((Fintype.card m).factorial *
    √((X * B⁻¹) * (X * B⁻¹)ᵀ).det)) fun s' _ => ?_).trans (le_of_eq ?_)
  · rw [abs_mul]
    refine mul_le_mul ?_ (d_minor_le _ _) (abs_nonneg _) (by positivity)
    rw [Finset.abs_prod, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hBl _ _
  · simp [mul_pow]; ring

theorem d_rows_mul {R : Type} [CommRing R] {n : ℕ} (a b : Matrix (Fin n) (Fin n) R) (k : ℕ)
    (s : {i : Fin n // k ≤ i.1} → Fin n) :
    (rowsFrom (a * b) k).submatrix id s = rowsFrom a k * b.submatrix id s := by
  ext; simp [rowsFrom, mul_apply]

theorem d_exists_minor {R : Type} [Field R] {n : ℕ} (a : Matrix (Fin n) (Fin n) R)
    (ha : a.det ≠ 0) (k : ℕ) : ∃ s : {i : Fin n // k ≤ i.1} → Fin n,
      ((rowsFrom a k).submatrix id s).det ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := d_rows_mul a a⁻¹ k (fun i => i.1)
  rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.2 ha)] at h1
  have h2 := d_det_mul_sum (rowsFrom a k) (a⁻¹.submatrix id fun i : {i : Fin n // k ≤ i.1} => i.1)
  rw [← h1] at h2
  have h3 : (rowsFrom (1 : Matrix (Fin n) (Fin n) R) k).submatrix id
      (fun i : {i : Fin n // k ≤ i.1} => i.1) = 1 := by
    ext i j; simp [rowsFrom, one_apply, Subtype.ext_iff]
  simp [h3, h] at h2

theorem d_unip_aux {R : Type} [Field R] {n : ℕ} (ν : Matrix (Fin n) (Fin n) R) (k j : Fin n)
    (hj : j ≤ k) (ih : ∀ i > k, ∀ j ≤ i, ν i j = if i = j then 1 else 0) :
    ((rowsFrom ν k).submatrix id fun i => if i.1 = k then j else i.1).det = ν k j := by
  rw [det_of_isUpperTriangular]
  · rw [Finset.prod_eq_single ⟨k, le_rfl⟩]
    · simp [rowsFrom]
    · intro i _ hi
      have h1 : i.1 ≠ k := fun h => hi (Subtype.ext h)
      have h2 : i.1 > k := lt_of_le_of_ne i.2 h1.symm
      simp [rowsFrom, h1, ih _ h2]
    · simp
  · intro i i' hii
    have h1 : i'.1 < i.1 := hii
    have h2 : i.1 > k := lt_of_le_of_lt (show k ≤ i'.1 from i'.2) h1
    simp only [rowsFrom, submatrix_apply, id]
    split_ifs with h
    · rw [ih _ h2 _ (hj.trans h2.le), if_neg (hj.trans_lt h2).ne']
    · rw [ih _ h2 _ h1.le, if_neg h1.ne']

theorem d_coset {R : Type} [Field R] {n : ℕ} (a a' : Matrix (Fin n) (Fin n) R) (ha : a.det ≠ 0)
    (h : ∀ (k : Fin n) (s : {i : Fin n // k.1 ≤ i.1} → Fin n),
      ((rowsFrom a' k).submatrix id s).det = ((rowsFrom a k).submatrix id s).det) :
    ∃ ν : Matrix (Fin n) (Fin n) R, ν.BlockTriangular id ∧ (∀ i, ν i i = 1) ∧ a' = ν * a := by
  have hu := isUnit_iff_ne_zero.2 ha
  have h1 : ∀ (k : Fin n) (s : {i : Fin n // k.1 ≤ i.1} → Fin n),
      ((rowsFrom (a' * a⁻¹) k).submatrix id s).det =
        ((rowsFrom (1 : Matrix (Fin n) (Fin n) R) k).submatrix id s).det := by
    intro k s
    rw [← mul_nonsing_inv _ hu, d_rows_mul, d_rows_mul, d_det_mul_sum, d_det_mul_sum]
    simp only [h]
  have h2 : ∀ k : Fin n, ∀ j ≤ k, (a' * a⁻¹) k j = if k = j then 1 else 0 := by
    intro k
    induction k using WellFoundedGT.induction with
    | ind k ih =>
      intro j hj
      rw [← d_unip_aux _ k j hj ih, h1, d_unip_aux _ k j hj fun i _ j _ => one_apply, one_apply]
  refine ⟨a' * a⁻¹, fun i j hij => ?_, fun i => by simp [h2 i i le_rfl], ?_⟩
  · have : j < i := hij
    rw [h2 i j this.le, if_neg this.ne']
  · rw [Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
end CellEstimates
end
end
section
open MeasureTheory
noncomputable section
namespace CellEstimates

def dJ (n : ℕ) (e ς : ℝ) (Γ W : ℝ → ℂ) (x U t : ℝ) : ℂ :=
  Complex.exp ((e * ς + t * Complex.I) ^ 2) * (U : ℂ) ^ (e * ς + t * Complex.I) * Γ t *
    (x : ℂ) ^ (e * (e * ς + t * Complex.I) + 1 + n / 2) * W t

theorem norm_dJ_le_gaussian {n : ℕ} {e ς : ℝ} (he : e = 1 ∨ e = -1) {Γ W : ℝ → ℂ} {C B : ℝ} {m : ℕ}
    (hΓ : ∀ t, ‖Γ t‖ ≤ C * (1 + |t|) ^ m) (hW : ∀ t, ‖W t‖ ≤ B) {x U : ℝ} (hx : 0 < x) (hU : 0 < U)
    (t : ℝ) : ‖dJ n e ς Γ W x U t‖ ≤ U ^ (e * ς) * x ^ (ς + 1 + n / 2) * B *
      (C * Real.exp (ς ^ 2 + m ^ 2 / 2) * Real.exp (-(1 / 2) * t ^ 2)) := by
  have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hΓ 0)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hW 0)
  have e1 : ((e * ς + t * Complex.I : ℂ) ^ 2).re = ς ^ 2 - t ^ 2 := by
    simp [sq]; linear_combination ς * ς * he2
  have e2 : (e * ς + t * Complex.I : ℂ).re = e * ς := by simp
  have e3 : (e * (e * ς + t * Complex.I) + 1 + n / 2 : ℂ).re = ς + 1 + n / 2 := by
    simp; linear_combination ς * he2
  have h1 : (1 + |t|) ^ m ≤ Real.exp (m ^ 2 / 2 + t ^ 2 / 2) := by
    calc (1 + |t|) ^ m ≤ Real.exp |t| ^ m := by
          gcongr; rw [add_comm]; exact Real.add_one_le_exp _
      _ = Real.exp (m * |t|) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
          gcongr; nlinarith [sq_nonneg ((m : ℝ) - |t|), sq_abs t]
  simp only [dJ, norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    Complex.norm_cpow_eq_rpow_re_of_pos hU, e1, e2, e3]
  calc _ ≤ Real.exp (ς ^ 2 - t ^ 2) * U ^ (e * ς) * (C * Real.exp (m ^ 2 / 2 + t ^ 2 / 2)) *
        x ^ (ς + 1 + n / 2) * B := by
        gcongr
        · exact (hΓ t).trans (by gcongr)
        · exact hW t
    _ = U ^ (e * ς) * x ^ (ς + 1 + n / 2) * B *
        (C * (Real.exp (ς ^ 2 - t ^ 2) * Real.exp (m ^ 2 / 2 + t ^ 2 / 2))) := by ring
    _ = _ := by
        rw [mul_assoc C, ← Real.exp_add, ← Real.exp_add]; congr 3; ring

theorem d_int_le (n : ℕ) {e : ℝ} (ς : ℝ) (he : e = 1 ∨ e = -1) {Γ : ℝ → ℂ} {C : ℝ} {m : ℕ}
    (hΓ : ∀ t, ‖Γ t‖ ≤ C * (1 + |t|) ^ m) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (W : ℝ → ℂ) (B x U : ℝ),
      (∀ t, ‖W t‖ ≤ B) → 0 < x → 0 < U →
      ‖(2 * Real.pi : ℂ)⁻¹ * ∫ t, dJ n e ς Γ W x U t‖ ≤
        K * (U ^ e) ^ ς * x ^ (ς + 1 + n / 2) * B := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hΓ 0)
  refine ⟨‖(2 * Real.pi : ℂ)⁻¹‖ *
    ∫ t : ℝ, C * Real.exp (ς ^ 2 + m ^ 2 / 2) * Real.exp (-(1 / 2) * t ^ 2),
    mul_nonneg (norm_nonneg _) (integral_nonneg fun t => by positivity), fun W B x U hW hx hU => ?_⟩
  have h := norm_integral_le_of_norm_le (μ := volume)
    (((integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
      (C * Real.exp (ς ^ 2 + m ^ 2 / 2))).const_mul (U ^ (e * ς) * x ^ (ς + 1 + n / 2) * B))
    (Filter.Eventually.of_forall (norm_dJ_le_gaussian (n := n) he hΓ hW hx hU))
  rw [integral_const_mul] at h
  rw [norm_mul, ← Real.rpow_mul hU.le]
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (le_of_eq ?_)
  ring

theorem d_int_cont (n : ℕ) {e : ℝ} (ς : ℝ) (he : e = 1 ∨ e = -1) {Γ W : ℝ → ℂ} {C B x : ℝ} {m : ℕ}
    (hΓ : ∀ t, ‖Γ t‖ ≤ C * (1 + |t|) ^ m) (hW : ∀ t, ‖W t‖ ≤ B) (hx : 0 < x) (cΓ : Continuous Γ)
    (cW : Continuous W) {U₀ : ℝ} (hU : 0 < U₀) :
    ContinuousAt (fun U => ∫ t, dJ n e ς Γ W x U t) U₀ := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hΓ 0)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hW 0)
  have h1 : ∀ᶠ U in nhds U₀, 0 < U := lt_mem_nhds hU
  have h2 : ∀ᶠ U in nhds U₀, U ^ (e * ς) < U₀ ^ (e * ς) + 1 :=
    (Real.continuousAt_rpow_const U₀ (e * ς) (Or.inl hU.ne')).eventually (gt_mem_nhds (by simp))
  refine continuousAt_of_dominated (bound := fun t => (U₀ ^ (e * ς) + 1) * x ^ (ς + 1 + n / 2) * B *
      (C * Real.exp (ς ^ 2 + m ^ 2 / 2) * Real.exp (-(1 / 2) * t ^ 2))) ?_ ?_
    (((integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul _).const_mul _) ?_
  · filter_upwards [h1] with U hU
    refine Continuous.aestronglyMeasurable ?_
    unfold dJ
    have : (U : ℂ) ≠ 0 := by exact_mod_cast hU.ne'
    have : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    refine (((Continuous.mul (by fun_prop) ?_).mul cΓ).mul ?_).mul cW <;>
      exact Continuous.const_cpow (by fun_prop) (Or.inl ‹_›)
  · filter_upwards [h1, h2] with U hU hU'
    refine Filter.Eventually.of_forall fun t => (norm_dJ_le_gaussian he hΓ hW hx hU t).trans ?_
    gcongr
  · refine Filter.Eventually.of_forall fun t => ?_
    unfold dJ
    refine (((continuousAt_const.mul ?_).mul continuousAt_const).mul continuousAt_const).mul
      continuousAt_const
    exact Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hU.ne')
end CellEstimates
end
end
