import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Parts.Part02
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cells

open Fintype Matrix
noncomputable section
namespace HeightLimitLattices.Ending
open AbcFoundations HCone

variable {Ω R Γ : Type} [Fintype R]

theorem exists_unimod [DecidableEq R] (ψ v : R → ℤ) (h : ψ ⬝ᵥ v = 1) :
    ∃ (B B' : Matrix R R ℤ) (ρ₀ : R), B' * B = 1 ∧ B ρ₀ = ψ := by
  let f : (R → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun x => x ⬝ᵥ v, map_add' := fun x y => add_dotProduct x y v,
      map_smul' := fun c x => smul_dotProduct c x v }
  have hf : f ψ = 1 := h
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ R) (LinearMap.ker f)
  let b' := Module.Basis.mkFinCons ψ b (fun c x hx e => by
      have := congrArg f e
      rwa [map_add, map_smul, hf, LinearMap.mem_ker.1 hx, map_zero, add_zero, smul_eq_mul, mul_one] at this)
    (fun z => ⟨-f z, by rw [LinearMap.mem_ker, map_add, map_smul, hf]; simp⟩)
  have h0 : b' 0 = ψ := by simp [b']
  let e := b'.indexEquiv (Pi.basisFun ℤ R)
  refine ⟨((Pi.basisFun ℤ R).toMatrix (b'.reindex e))ᵀ, ((b'.reindex e).toMatrix (Pi.basisFun ℤ R))ᵀ, e 0, ?_, ?_⟩
  · rw [← transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, transpose_one]
  · funext ρ
    simp [Module.Basis.toMatrix_apply, h0]

theorem abs_sum_le (φ d : R → ℤ) {M : ℤ} (h : ∀ σ, |d σ| ≤ M) : |∑ σ, φ σ * d σ| ≤ (∑ σ, |φ σ|) * M := by
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h σ) (abs_nonneg _))

theorem det_step [Fintype Ω] {N M N₀ c : ℕ} [NeZero N₀] (hN : N ∣ N₀) (hM : M ∣ N₀) (T : Matrix R R ℤ)
    (φ e : R → ℤ) (hT : ∀ ρ, ∑ σ, |T ρ σ| ≤ c) (hφ : 1 + ∑ σ, |φ σ| ≤ c) (he : ∀ ρ, |e ρ| * M ≤ N)
    (E₁ E₂ Z₁ Z₂ : Ω → R → ZMod N₀) (w : Ω → Γ) (hZ : ∀ ω ρ, Z₂ ω ρ = ∑ σ, (T ρ σ : ZMod N₀) * Z₁ ω σ)
    (hE : ∀ ω ρ, E₂ ω ρ = E₁ ω ρ + e ρ * ∑ σ, (φ σ : ZMod N₀) * Z₁ ω σ) :
    Det ((2 * c + 1) ^ card R * ((2 * c + 1) ^ card R * 1))
      (Setoid.ker fun ω => (cell (fun _ => N) (E₁ ω), cell (fun _ => M) (Z₁ ω), w ω))
      (Setoid.ker fun ω => (cell (fun _ => N) (E₂ ω), cell (fun _ => M) (Z₂ ω), w ω)) := by
  refine Det.pair (heightLimitLattices_lemma1 Ω R N₀ _ (fun _ => hN) _ E₂ c fun ω ω' k ρ => ?_)
    (Det.pair (heightLimitLattices_lemma1 Ω R N₀ _ (fun _ => hM) _ Z₂ c fun ω ω' k ρ => ?_)
      (Det.of_le fun _ _ k => congrArg (fun t => t.2.2) k))
  · choose d hd using fun σ => exists_of_div_eq hM (congrFun (congrArg (fun t => t.2.1) k) σ)
    obtain ⟨d₀, h₀, h₁⟩ := exists_of_div_eq hN (congrFun (congrArg (fun t => t.1) k) ρ)
    refine ⟨d₀ + e ρ * ∑ σ, φ σ * d σ, ?_, ?_⟩
    · have a := abs_sum_le φ d fun σ => (hd σ).1.le
      have p : 0 ≤ ∑ σ, |φ σ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have b := mul_le_mul_of_nonneg_left a (abs_nonneg (e ρ))
      have b' := mul_le_mul_of_nonneg_left (he ρ) p
      have b'' := mul_le_mul_of_nonneg_right hφ (Int.natCast_nonneg N)
      linarith
    · rw [hE, hE, h₁, Finset.sum_congr rfl fun σ _ => by rw [(hd σ).2]]
      push_cast
      simp only [mul_add, Finset.sum_add_distrib]
      ring
  · choose d hd using fun σ => exists_of_div_eq hM (congrFun (congrArg (fun t => t.2.1) k) σ)
    refine ⟨∑ σ, T ρ σ * d σ, (abs_sum_le _ d fun σ => (hd σ).1.le).trans
      (mul_le_mul_of_nonneg_right (hT ρ) (Int.natCast_nonneg M)), ?_⟩
    rw [hZ, hZ, Finset.sum_congr rfl fun σ _ => by rw [(hd σ).2]]
    push_cast
    simp only [mul_add, Finset.sum_add_distrib]

def actZ {N₀ : ℕ} (T : Matrix R R ℤ) (Z : R → ZMod N₀) : R → ZMod N₀ := fun ρ => ∑ σ, (T ρ σ : ZMod N₀) * Z σ
theorem intMatrixAction_left_inv [DecidableEq R] {N₀ : ℕ} {B B' : Matrix R R ℤ} (h : B' * B = 1) (Z : R → ZMod N₀) :
    actZ B' (actZ B Z) = Z := by
  change B'.map (Int.castRingHom (ZMod N₀)) *ᵥ (B.map (Int.castRingHom (ZMod N₀)) *ᵥ Z) = Z
  rw [mulVec_mulVec, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]

theorem unif_shear [Fintype Ω] [Fintype Γ] [DecidableEq R] {N₀ : ℕ} [NeZero N₀] {B B' : Matrix R R ℤ}
    (h : B' * B = 1) (f : (R → ZMod N₀) → R → ZMod N₀) {E Z : Ω → R → ZMod N₀} {w : Ω → Γ}
    (hu : Unif fun ω => (E ω, Z ω, w ω)) : Unif fun ω => (E ω - f (Z ω), actZ B (Z ω), w ω) := by
  refine unif_bij hu (e := fun t => (t.1 - f t.2.1, actZ B t.2.1, t.2.2)) (Finite.injective_iff_bijective.1 ?_)
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ e
  simp only [Prod.mk.injEq] at e ⊢
  have : b = b' := by rw [← intMatrixAction_left_inv h b, e.2.1, intMatrixAction_left_inv h]
  subst this
  exact ⟨sub_left_inj.1 e.1, rfl, e.2.2⟩

end HeightLimitLattices.Ending
