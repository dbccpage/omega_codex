import Mathlib
import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements

set_option autoImplicit false

namespace AbelianUniformBounds.P.IsogenyConjugation
open AbelianUniformBounds Matrix
open scoped Kronecker

section
variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem hom_iff {L : Sys Γ ι} {L' : Sys Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ (zc ℝ a * L.j = L'.j * zc ℝ a ∧ ∀ s ∈ Δ, zc ProfiniteIntegerRing a * L.ρ s = L'.ρ s * zc ProfiniteIntegerRing a) := Iff.rfl

theorem hom_bot {L : Sys Γ ι} {L' : Sys Γ κ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' ⊥ ↔ zc ℝ a * L.j = L'.j * zc ℝ a := by
  rw [hom_iff]
  refine ⟨And.left, fun h => ⟨h, fun s hs => ?_⟩⟩
  rw [Subgroup.mem_bot.1 hs, map_one, map_one, Matrix.mul_one, Matrix.one_mul]

theorem intCastMatrix_nsmul₂ {R : Type} [Ring R] (n : ℕ) (a : Matrix κ ι ℤ) : zc R (n • a) = n • zc R a := by
  ext; simp

theorem intCastMatrix_map_one {R : Type} [Ring R] : zc R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem rho_inv (L : Sys Γ ι) (s : Γ) : L.ρ s * L.ρ s⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem cancelR {m n : Type} (d : ℕ) (hd : 0 < d) (X Y : Matrix m n ℝ) (h : d • X = d • Y) : X = Y := by
  ext i j
  have := congr_fun (congr_fun h i) j
  simp only [Matrix.smul_apply, nsmul_eq_mul] at this
  exact mul_left_cancel₀ (by exact_mod_cast hd.ne') this

theorem cancelZ (zh : CoherentResidueProperties) {m n : Type} (d : ℕ) (hd : 0 < d) (X Y : Matrix m n ProfiniteIntegerRing) (h : d • X = d • Y) :
    X = Y := by
  refine Matrix.ext fun i j => ?_
  have := congr_fun (congr_fun h i) j
  simp only [Matrix.smul_apply] at this
  refine sub_eq_zero.1 (zh.2.1 (d : ℤ) (X i j - Y i j) (by exact_mod_cast hd.ne') ?_)
  rw [smul_sub, Nat.cast_smul_eq_nsmul ℤ, Nat.cast_smul_eq_nsmul ℤ, this, sub_self]

theorem exists_eq_nsmul_of_intCast_eq_nsmul (zh : CoherentResidueProperties) {m n : Type} (d : ℕ) (a : Matrix m n ℤ) (M : Matrix m n ProfiniteIntegerRing) (h : zc ProfiniteIntegerRing a = d • M) :
    ∃ c : Matrix m n ℤ, a = d • c := by
  have hd : ∀ i j, (d : ℤ) ∣ a i j := fun i j => zh.2.2.2.1 d (a i j) (M i j) (by
    have := congr_fun (congr_fun h i) j
    simp only [zc, Matrix.map_apply, Matrix.smul_apply] at this
    rw [Nat.cast_smul_eq_nsmul ℤ, ← this])
  choose c hc using hd
  exact ⟨of c, by ext i j; simp [hc i j]⟩

theorem conjugateHomomorphisms_of_isogeny (zh : CoherentResidueProperties) (L : Sys Γ ι) (L' : Sys Γ κ) (hI : Isog L L') (hN : Nor L' L') : Nor L L := by
  obtain ⟨hcard, T, hT, δ, hδ, T', hT'⟩ := hI
  have hTT' : T * T' = δ • 1 := by
    have hδ0 : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
    have h1 : ((δ : ℚ)⁻¹ • zc ℚ T') * zc ℚ T = 1 := by
      rw [Matrix.smul_mul, ← intCastMatrix_mul₃, hT', intCastMatrix_nsmul₂, intCastMatrix_map_one, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        inv_mul_cancel₀ hδ0, one_smul]
    have h2 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).1 h1
    rw [Matrix.mul_smul, ← intCastMatrix_mul₃] at h2
    have h3 : zc ℚ (T * T') = zc ℚ (δ • (1 : Matrix κ κ ℤ)) := by
      rw [intCastMatrix_nsmul₂, intCastMatrix_map_one, ← Nat.cast_smul_eq_nsmul ℚ, ← h2, smul_smul, mul_inv_cancel₀ hδ0, one_smul]
    ext i j
    have := congr_fun (congr_fun h3 i) j
    exact Int.cast_injective (α := ℚ) (by simpa only [zc, Matrix.map_apply] using this)
  have e1 : ∀ (R : Type) [Ring R], zc R T' * zc R T = δ • (1 : Matrix ι ι R) := fun R _ => by
    rw [← intCastMatrix_mul₃, hT', intCastMatrix_nsmul₂, intCastMatrix_map_one]
  have e2 : ∀ (R : Type) [Ring R], zc R T * zc R T' = δ • (1 : Matrix κ κ R) := fun R _ => by
    rw [← intCastMatrix_mul₃, hTT', intCastMatrix_nsmul₂, intCastMatrix_map_one]
  have hT1 : zc ℝ T * L.j = L'.j * zc ℝ T := (hom_iff.1 hT).1
  have hT2 : ∀ s, zc ProfiniteIntegerRing T * L.ρ s = L'.ρ s * zc ProfiniteIntegerRing T := fun s => (hom_iff.1 hT).2 s (Subgroup.mem_top s)
  have hT1' : zc ℝ T' * L'.j = L.j * zc ℝ T' := by
    apply cancelR δ hδ
    calc δ • (zc ℝ T' * L'.j) = zc ℝ T' * L'.j * (zc ℝ T * zc ℝ T') := by
          rw [e2, Matrix.mul_smul, Matrix.mul_one]
      _ = zc ℝ T' * (zc ℝ T * L.j) * zc ℝ T' := by rw [hT1]; simp only [Matrix.mul_assoc]
      _ = (zc ℝ T' * zc ℝ T) * L.j * zc ℝ T' := by simp only [Matrix.mul_assoc]
      _ = δ • (L.j * zc ℝ T') := by rw [e1, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  intro s a ha
  rw [hom_bot] at ha
  have hb : T * a * T' ∈ Hom L' L' ⊥ := by
    rw [hom_bot, intCastMatrix_mul₃, intCastMatrix_mul₃]
    simp only [Matrix.mul_assoc]
    rw [hT1', ← Matrix.mul_assoc (zc ℝ a), ha]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (zc ℝ T) L.j, hT1]
    simp only [Matrix.mul_assoc]
  obtain ⟨b', hb', hbs⟩ := hN s _ hb
  have hb'R := hom_bot.1 hb'
  have key : zc ProfiniteIntegerRing (T' * b' * T) * L.ρ s = (δ * δ) • (L.ρ s * zc ProfiniteIntegerRing a) := by
    rw [intCastMatrix_mul₃, intCastMatrix_mul₃]
    calc zc ProfiniteIntegerRing T' * zc ProfiniteIntegerRing b' * zc ProfiniteIntegerRing T * L.ρ s = zc ProfiniteIntegerRing T' * (zc ProfiniteIntegerRing b' * L'.ρ s) * zc ProfiniteIntegerRing T := by
          simp only [Matrix.mul_assoc, hT2]
      _ = zc ProfiniteIntegerRing T' * (L'.ρ s * zc ProfiniteIntegerRing (T * a * T')) * zc ProfiniteIntegerRing T := by rw [hbs]
      _ = (zc ProfiniteIntegerRing T' * (L'.ρ s * zc ProfiniteIntegerRing T)) * zc ProfiniteIntegerRing a * (zc ProfiniteIntegerRing T' * zc ProfiniteIntegerRing T) := by
          rw [intCastMatrix_mul₃, intCastMatrix_mul₃]; simp only [Matrix.mul_assoc]
      _ = (δ * δ) • (L.ρ s * zc ProfiniteIntegerRing a) := by
          rw [← hT2, ← Matrix.mul_assoc (zc ProfiniteIntegerRing T'), e1 ProfiniteIntegerRing]
          simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have key2 : zc ProfiniteIntegerRing (T' * b' * T) = (δ * δ) • (L.ρ s * zc ProfiniteIntegerRing a * L.ρ s⁻¹) := by
    calc zc ProfiniteIntegerRing (T' * b' * T) = zc ProfiniteIntegerRing (T' * b' * T) * (L.ρ s * L.ρ s⁻¹) := by rw [rho_inv, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, key, Matrix.smul_mul]
  obtain ⟨c, hc⟩ := exists_eq_nsmul_of_intCast_eq_nsmul zh (δ * δ) _ _ key2
  have hc0 : zc ℝ (T' * b' * T) * L.j = L.j * zc ℝ (T' * b' * T) := by
    rw [intCastMatrix_mul₃, intCastMatrix_mul₃]
    simp only [Matrix.mul_assoc]
    rw [hT1, ← Matrix.mul_assoc (zc ℝ b'), hb'R, Matrix.mul_assoc, ← Matrix.mul_assoc (zc ℝ T'), hT1']
    simp only [Matrix.mul_assoc]
  refine ⟨c, hom_bot.2 ?_, ?_⟩
  · apply cancelR (δ * δ) (Nat.mul_pos hδ hδ)
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← intCastMatrix_nsmul₂, ← hc]
    exact hc0
  · apply cancelZ zh (δ * δ) (Nat.mul_pos hδ hδ)
    rw [← key, hc, intCastMatrix_nsmul₂, Matrix.smul_mul]

theorem conjugateHomomorphisms_sum (L : Sys Γ ι) (L' : Sys Γ κ) (h1 : Nor L L) (h2 : Nor L L') (h3 : Nor L' L) (h4 : Nor L' L') :
    Nor (L.sum L') (L.sum L') := by
  intro s a ha
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, a = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks a).symm⟩
  have hj : (L.sum L').j = fromBlocks L.j 0 0 L'.j := rfl
  have hr : (L.sum L').ρ s = fromBlocks (L.ρ s) 0 0 (L'.ρ s) := rfl
  rw [hom_bot, hj] at ha
  simp only [zc, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add] at ha
  rw [fromBlocks_inj] at ha
  obtain ⟨hA, hB, hC, hD⟩ := ha
  obtain ⟨A', hA', eA⟩ := h1 s A (hom_bot.2 hA)
  obtain ⟨B', hB', eB⟩ := h3 s B (hom_bot.2 hB)
  obtain ⟨C', hC', eC⟩ := h2 s C (hom_bot.2 hC)
  obtain ⟨D', hD', eD⟩ := h4 s D (hom_bot.2 hD)
  refine ⟨fromBlocks A' B' C' D', hom_bot.2 ?_, ?_⟩
  · rw [hj]
    simp only [zc, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    exact fromBlocks_inj.2 ⟨hom_bot.1 hA', hom_bot.1 hB', hom_bot.1 hC', hom_bot.1 hD'⟩
  · rw [hr]
    simp only [zc, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    exact fromBlocks_inj.2 ⟨eA, eB, eC, eD⟩

section pow
variable {μ : Type} [Fintype μ] [DecidableEq μ]

def blk {R : Type} (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) : Matrix ι ι R := of fun k k' => X (k, p) (k', q)

theorem blk_ext {R : Type} {X Y : Matrix (ι × μ) (ι × μ) R} (h : ∀ p q, blk X p q = blk Y p q) : X = Y := by
  ext ⟨i, p⟩ ⟨i', q⟩
  exact congr_fun (congr_fun (h p q) i) i'

theorem blk_bd_mul {R : Type} [Semiring R] (B : μ → Matrix ι ι R) (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) :
    blk (blockDiagonal B * X) p q = B p * blk X p q := by
  ext i i'
  simp only [blk, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ite_mul]

theorem blk_mul_bd {R : Type} [Semiring R] (B : μ → Matrix ι ι R) (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) :
    blk (X * blockDiagonal B) p q = blk X p q * B q := by
  ext i i'
  simp only [blk, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_ite]

theorem block_intCastMatrix {R : Type} [Ring R] (X : Matrix (ι × μ) (ι × μ) ℤ) (p q : μ) :
    blk (zc R X) p q = zc R (blk X p q) := by
  ext; rfl

theorem pow_j (L : Sys Γ ι) : (L.pow μ).j = blockDiagonal fun _ => L.j := rfl
theorem pow_rho (L : Sys Γ ι) (s : Γ) : (L.pow μ).ρ s = blockDiagonal fun _ => L.ρ s := rfl

theorem conjugateHomomorphisms_pow (L : Sys Γ ι) (h : Nor L L) : Nor (L.pow μ) (L.pow μ) := by
  intro s a ha
  rw [hom_bot, pow_j] at ha
  have hb : ∀ p q, ∃ b ∈ Hom L L ⊥, L.ρ s * zc ProfiniteIntegerRing (blk a p q) = zc ProfiniteIntegerRing b * L.ρ s := by
    intro p q
    refine h s _ (hom_bot.2 ?_)
    have := congrArg (fun X => blk X p q) ha
    simpa only [blk_mul_bd, blk_bd_mul, block_intCastMatrix] using this
  choose b hb hbs using hb
  let a' : Matrix (ι × μ) (ι × μ) ℤ := fun x y => b x.2 y.2 x.1 y.1
  have hblk : ∀ p q, blk a' p q = b p q := fun p q => by ext; rfl
  refine ⟨a', hom_bot.2 ?_, ?_⟩
  · rw [pow_j]
    refine blk_ext fun p q => ?_
    rw [blk_mul_bd, blk_bd_mul, block_intCastMatrix, hblk]
    exact hom_bot.1 (hb p q)
  · rw [pow_rho]
    refine blk_ext fun p q => ?_
    rw [blk_mul_bd, blk_bd_mul, block_intCastMatrix, block_intCastMatrix, hblk]
    exact hbs p q

theorem pol_pow (χ : Γ → ProfiniteIntegerRing) (L : Sys Γ ι) (h : Pol χ L) : Pol χ (L.pow μ) := by
  obtain ⟨E, hj, ⟨hE, hpos⟩, hs⟩ := h
  refine ⟨blockDiagonal fun _ => E, ?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · rw [pow_j, ← blockDiagonal_mul, hj]
    ext ⟨i, p⟩ ⟨i', q⟩
    by_cases hp : p = q <;> by_cases hi : i = i' <;> simp [blockDiagonal_apply, Matrix.one_apply, hp, hi]
  · have hE' : ∀ i i', E i' i = -E i i' := fun i i' => by
      simpa using congr_fun (congr_fun hE i) i'
    ext ⟨i, p⟩ ⟨i', q⟩
    by_cases hp : p = q
    · subst hp; simpa [blockDiagonal_apply] using hE' i i'
    · simp [blockDiagonal_apply, hp, Ne.symm hp]
  · have e : (L.pow μ).jᵀ * (blockDiagonal fun _ : μ => E).map (Int.cast : ℤ → ℝ) =
        (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) ⊗ₖ (1 : Matrix μ μ ℝ) := by
      rw [pow_j, blockDiagonal_transpose, blockDiagonal_map _ _ Int.cast_zero, ← blockDiagonal_mul]
      ext ⟨i, p⟩ ⟨i', q⟩
      by_cases hp : p = q <;> simp [blockDiagonal_apply, kroneckerMap_apply, Matrix.one_apply, hp]
    rw [e]
    exact hpos.kronecker PosDef.one
  · have hm : zc ProfiniteIntegerRing (blockDiagonal fun _ : μ => E) = blockDiagonal fun _ => zc ProfiniteIntegerRing E :=
      blockDiagonal_map _ _ Int.cast_zero
    rw [hm, pow_rho, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_smul]
    congr 1
    funext p
    exact hs s

end pow
end
end AbelianUniformBounds.P.IsogenyConjugation

theorem AbelianUniformBounds.P.is2 (zh : AbelianUniformBounds.CoherentResidueProperties) (_is1 : AbelianUniformBounds.IS1) : AbelianUniformBounds.ConjugationAlongIsogenies := by
  intro Γ ι κ _ _ _ _ _ L L'
  exact ⟨AbelianUniformBounds.P.IsogenyConjugation.conjugateHomomorphisms_of_isogeny zh L L', AbelianUniformBounds.P.IsogenyConjugation.conjugateHomomorphisms_sum L L',
    fun μ _ _ => ⟨AbelianUniformBounds.P.IsogenyConjugation.conjugateHomomorphisms_pow L, fun χ => AbelianUniformBounds.P.IsogenyConjugation.pol_pow χ L⟩⟩
