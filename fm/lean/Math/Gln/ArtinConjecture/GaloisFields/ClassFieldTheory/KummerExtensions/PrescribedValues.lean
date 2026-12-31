import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.KummerExtensions.MovingElement
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly
namespace ArtinGaloisProofs.KummerCharacter

theorem open_pow {p : ℕ} [Fact p.Prime] {d N : ℕ} (hN : 0 < N) :
    IsOpen (Set.range (fun z : ZMod p → Multiplicative (Fin d → ℤ_[p]) => z ^ N)) := by
  set B : Set ℤ_[p] := Metric.closedBall 0 ‖(N : ℤ_[p])‖ with hBdef
  have hN0 : (N : ℤ_[p]) ≠ 0 := by exact_mod_cast hN.ne'
  have hNn : ‖(N : ℤ_[p])‖ ≠ 0 := norm_ne_zero_iff.2 hN0
  have hB : IsOpen B := IsUltrametricDist.isOpen_closedBall 0 hNn
  have key : Set.range (fun z : ZMod p → Multiplicative (Fin d → ℤ_[p]) => z ^ N) =
      ⋂ j, ⋂ i, (fun f : ZMod p → Multiplicative (Fin d → ℤ_[p]) => Multiplicative.toAdd (f j) i) ⁻¹' B := by
    ext f
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_preimage, hBdef, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨z, rfl⟩ j i
      have : Multiplicative.toAdd ((z ^ N) j) i = (N : ℤ_[p]) * Multiplicative.toAdd (z j) i := by
        simp [Pi.pow_apply, toAdd_pow, nsmul_eq_mul]
      rw [this, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
    · intro hf
      have hNq : (N : ℚ_[p]) ≠ 0 := by exact_mod_cast hN.ne'
      refine ⟨fun j => Multiplicative.ofAdd (fun i =>
        (⟨(Multiplicative.toAdd (f j) i : ℚ_[p]) / (N : ℚ_[p]), ?_⟩ : ℤ_[p])), ?_⟩
      · rw [norm_div, div_le_one (norm_pos_iff.2 hNq)]
        have h1 := hf j i
        rw [PadicInt.norm_def, PadicInt.norm_def] at h1
        push_cast at h1
        exact h1
      · funext j
        apply Multiplicative.toAdd.injective
        funext i
        simp only [Pi.pow_apply, toAdd_pow, Pi.smul_apply, nsmul_eq_mul]
        apply Subtype.ext
        show (N : ℚ_[p]) * ((Multiplicative.toAdd (f j) i : ℚ_[p]) / N) = _
        field_simp
  rw [key]
  exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i =>
    hB.preimage ((continuous_apply i).comp (continuous_toAdd.comp (continuous_apply j)))


theorem gen_elem {p : ℕ} [Fact p.Prime] (D : Setting p) {τ : 𝔾 p} {a m : ℕ} (hτK1 : τ ∈ D.K1)
    (hepsτ : ((eps p τ : ℤ_[p]ˣ) : ℤ_[p]) = (a : ℕ)) (ha : 1 ≤ a)
    (hm : ∀ x : ZMod p → D.W, ∃ g ∈ D.K1, eps p g = 1 ∧ ∀ j, D.ξ j g = x j ^ p ^ m)
    (z : ZMod p → D.W) : ∃ h : 𝔾 p, h ∈ D.K1 ∧
      (∀ (k : ℕ) (y : Qb), (∀ g ∈ D.F, toAbsoluteGalois p g (y ^ p ^ k) = y ^ p ^ k) → toAbsoluteGalois p h y = y) ∧
      ∀ j, D.ξ j h = z j ^ (p ^ m * (a - 1)) := by
  obtain ⟨σ, hσK1, hσε, hσξ⟩ := hm (fun j => (z j)⁻¹)
  have hτF : τ ∈ D.F := D.K_le_F (D.K1_le_K hτK1)
  have hσF : σ ∈ D.F := D.K_le_F (D.K1_le_K hσK1)
  let T : D.K1.toSubgroup := ⟨τ, hτK1⟩
  let Sg : D.K1.toSubgroup := ⟨σ, hσK1⟩
  let H : D.K1.toSubgroup := T * Sg * T⁻¹ * (Sg ^ a)⁻¹
  have hH : (H : 𝔾 p) = τ * σ * τ⁻¹ * (σ ^ a)⁻¹ := rfl
  refine ⟨H, H.2, ?_, ?_⟩
  · intro k y hy
    rw [hH, map_mul, map_mul, map_mul, map_inv, map_inv, map_pow]
    refine comm_fix (p := p) (n := k) (fun t ht => eps_root hepsτ ht) (fun t ht => ?_)
      (hy τ hτF) (hy σ hσF)
    have e1 : ((eps p σ : ℤ_[p]ˣ) : ℤ_[p]) = ((1 : ℕ) : ℤ_[p]) := by rw [hσε]; simp
    rw [eps_root e1 ht, pow_one]
  · intro j
    have e : D.ξ j (H : 𝔾 p) = xiHom D j H := rfl
    rw [e, map_mul, map_mul, map_mul, map_inv, map_inv, map_pow]
    change D.ξ j τ * D.ξ j σ * (D.ξ j τ)⁻¹ * ((D.ξ j σ) ^ a)⁻¹ = _
    rw [hσξ j]
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    set A := D.ξ j τ
    set Z := z j
    rw [pow_succ, mul_inv, mul_comm A, mul_assoc, mul_assoc, mul_inv_cancel_left, ← mul_assoc]
    rw [mul_comm (Z⁻¹ ^ p ^ m) _, mul_assoc, mul_inv_cancel, mul_one, ← pow_mul, inv_pow, inv_inv]
end ArtinGaloisProofs.KummerCharacter
