import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.Statement

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def standardAlternatingForm₂ : LinearMap.BilinForm ℤ_[p] (Fin 2 → ℤ_[p]) :=
  LinearMap.mk₂ ℤ_[p] (fun a b => a 0 * b 1 - a 1 * b 0)
    (fun a a' b => by simp only [Pi.add_apply]; ring)
    (fun c a b => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun a b b' => by simp only [Pi.add_apply]; ring)
    (fun c a b => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem standardAlternatingForm_apply (a b : Fin 2 → ℤ_[p]) : standardAlternatingForm₂ p a b = a 0 * b 1 - a 1 * b 0 := rfl

theorem std_bij : Function.Bijective (standardAlternatingForm₂ p) := by
  constructor
  · intro a a' h
    have h0 := LinearMap.congr_fun h (Pi.single 1 1)
    have h1 := LinearMap.congr_fun h (Pi.single 0 1)
    simp [standardAlternatingForm_apply] at h0 h1
    funext i
    fin_cases i
    exacts [h0, h1]
  · intro φ
    refine ⟨![φ (Pi.single 1 1), -φ (Pi.single 0 1)], LinearMap.ext fun b => ?_⟩
    have hb : b = b 0 • (Pi.single 0 1 : Fin 2 → ℤ_[p]) + b 1 • Pi.single 1 1 := by
      funext i
      fin_cases i <;> simp
    rw [standardAlternatingForm_apply]
    conv_rhs => rw [hb]
    rw [map_add, map_smul, map_smul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring

theorem mem_ker_one (l : Fin 2 → ℤ_[p]) :
    l ∈ LinearMap.ker ((1 : Module.End ℤ_[p] (Fin 2 → ℤ_[p])) - 1) := by
  rw [sub_self, LinearMap.ker_zero]
  exact Submodule.mem_top

theorem End_Inst :
    ∃ (ω : LinearMap.BilinForm ℤ_[p] (Fin 2 → ℤ_[p]))
      (ω' : LinearMap.BilinForm ℤ_[p]
        (LinearMap.ker ((1 : Module.End ℤ_[p] (Fin 2 → ℤ_[p])) - 1))),
      (1 : Module.End ℤ_[p] (Fin 2 → ℤ_[p])) ^ p = 1 ∧ 2 = 2 + p * 0 ∧
      Module.finrank ℤ_[p] (LinearMap.ker ((1 : Module.End ℤ_[p] (Fin 2 → ℤ_[p])) - 1)) =
        2 + 0 ∧
      Function.Bijective ω ∧
      (∀ a b, ω ((1 : Module.End ℤ_[p] (Fin 2 → ℤ_[p])) a)
        ((1 : Module.End ℤ_[p] (Fin 2 → ℤ_[p])) b) = ω a b) ∧
      (∀ a, ω a a = 0) ∧ Function.Bijective ω' ∧
      ∀ a b : LinearMap.ker ((1 : Module.End ℤ_[p] (Fin 2 → ℤ_[p])) - 1),
        ω (a : Fin 2 → ℤ_[p]) (b : Fin 2 → ℤ_[p]) = (1 : ℤ_[p]) * ω' a b := by
  let ω' := (standardAlternatingForm₂ p).compl₁₂
    (LinearMap.ker ((1 : Module.End ℤ_[p] (Fin 2 → ℤ_[p])) - 1)).subtype
    (LinearMap.ker ((1 : Module.End ℤ_[p] (Fin 2 → ℤ_[p])) - 1)).subtype
  refine ⟨standardAlternatingForm₂ p, ω', one_pow p, by ring, ?_, std_bij p, fun a b => rfl,
    fun a => by rw [standardAlternatingForm_apply]; ring, ⟨?_, ?_⟩, fun a b => by simp [ω']⟩
  · rw [sub_self, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun]
  · intro a a' h
    apply Subtype.ext
    apply (std_bij p).1
    refine LinearMap.ext fun l => ?_
    have := LinearMap.congr_fun h ⟨l, mem_ker_one p l⟩
    simpa [ω'] using this
  · intro φ
    obtain ⟨a, ha⟩ := (std_bij p).2 (φ ∘ₗ LinearMap.codRestrict _ LinearMap.id
      (fun l => mem_ker_one p l))
    refine ⟨⟨a, mem_ker_one p a⟩, LinearMap.ext fun b => ?_⟩
    have := LinearMap.congr_fun ha b
    rw [LinearMap.comp_apply, show LinearMap.codRestrict _ LinearMap.id
      (fun l => mem_ker_one p l) (b : Fin 2 → ℤ_[p]) = b from Subtype.ext rfl] at this
    simpa [ω'] using this

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
