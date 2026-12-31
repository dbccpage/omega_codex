import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.WildPlaceGaloisData
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.ReductionPart03

open Matrix

namespace PadicSections
namespace B

def GalOut2 (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k] (S : Finset ℕ) (Fg : Type)
    [Group Fg] [TopologicalSpace Fg] (α : AbsGaloisGroup k →* MulAut Fg) (c : ℕ → AbsGaloisGroup k → Fg)
    (ab : Fg → (Fin g × Bool → ℤ_[p]))
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (q m d : ℕ) (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)) : Prop :=
  (∀ W' : Submodule ℚ_[p] (Fin g × Bool → ℚ_[p]), W' ≠ ⊥ →
      (∀ v ∈ W', (fun i => algebraMap ℚ_[p] (PadicAlgCl p) (v i)) ∈ PrimitiveSubmodule q m d w) →
      (∀ γ, ∀ v ∈ W', (ρ γ).map PadicInt.Coe.ringHom *ᵥ v ∈ W') →
      (∀ v ∈ W', Dt.map PadicInt.Coe.ringHom *ᵥ v ∈ W') →
      (∀ h : AbsGaloisGroup k, (∃ M, ρ h = 1 + (p : ℤ_[p]) • M) → ∃ al : ℤ_[p],
        (∀ v ∈ W', (ρ h).map PadicInt.Coe.ringHom *ᵥ v = (al : ℚ_[p]) • v) ∧ al ^ 2 = χ h) →
      False) ∧
  ∀ (c₀ : AbsGaloisGroup k → Fg) (α' : AbsGaloisGroup k →* MulAut Fg) (φ : ℕ → ℕ),
    IsCocycle α c₀ → IsConjugatedByCocycle α α' c₀ → StrictMono φ →
    (∀ U : Subgroup Fg, U.Normal → IsOpen (U : Set Fg) →
      ∃ i₀, ∀ i, i₀ ≤ i → ∀ γ, rel (c (φ i)) c₀ γ ∈ U) →
    (∀ σ ∈ InertiaElementsOver₂ k {r | r ∉ S}, c₀ σ = 1 ∧ α' σ = 1) →
    ∃ Wl : Submodule ℤ_[p] (Fin g × Bool → ℤ_[p]), (∀ u ∈ Wl, IsInnerAtSecondStep α' ab u) ∧
      (∀ u ∈ Wl, L9_ext u ∈ PrimitiveSubmodule q m d w) ∧ (∀ γ, ∀ u ∈ Wl, ρ γ *ᵥ u ∈ Wl) ∧ Wl ≠ ⊥

def ArithShape3b : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F], IsFunField K F →
    GenusGeTwo K F → {V : HPlace K F | V.deg = 1}.Infinite →
  ∃ (p : ℕ) (_ : Fact p.Prime) (g : ℕ) (k : Type) (_ : Field k) (_ : NumberField k)
    (S : Finset ℕ) (Fg : Type) (_ : Group Fg) (_ : TopologicalSpace Fg) (_ : IsTopologicalGroup Fg)
    (x : Fin g × Bool → Fg) (α : AbsGaloisGroup k →* MulAut Fg) (Y : Type) (pt : ℕ → Y)
    (c : ℕ → AbsGaloisGroup k → Fg) (ab : Fg → (Fin g × Bool → ℤ_[p]))
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (B : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p)) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (q m m0 : ℕ) (ζ : PadicAlgCl p) (P : Subgroup (AbsGaloisGroup k)) (d : ℕ)
    (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)),
    W_In p g k S Fg x α Y pt c ab ρ Dt B χ ∧ WildOut p g k ρ χ q m m0 Dt ζ P d κ w ∧
      GalOut2 p g k S Fg α c ab ρ χ q m d Dt w

theorem innerModuleRepresentationData_of_wildOut (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k] (S : Finset ℕ) (Fg : Type)
    [Group Fg] [TopologicalSpace Fg] (x : Fin g × Bool → Fg) (α : AbsGaloisGroup k →* MulAut Fg)
    (Y : Type) (pt : ℕ → Y) (c : ℕ → AbsGaloisGroup k → Fg) (ab : Fg → (Fin g × Bool → ℤ_[p]))
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (B : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p)) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (q m m0 : ℕ) (ζ : PadicAlgCl p) (P : Subgroup (AbsGaloisGroup k)) (d : ℕ)
    (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p))
    (Wl : Submodule ℤ_[p] (Fin g × Bool → ℤ_[p]))
    (hI : W_In p g k S Fg x α Y pt c ab ρ Dt B χ) (hW : WildOut p g k ρ χ q m m0 Dt ζ P d κ w)
    (hG : GalOut2 p g k S Fg α c ab ρ χ q m d Dt w)
    (hWv : ∀ u ∈ Wl, L9_ext u ∈ PrimitiveSubmodule q m d w) (hWs : ∀ γ, ∀ u ∈ Wl, ρ γ *ᵥ u ∈ Wl)
    (hW0 : Wl ≠ ⊥) : InnerRepresentationDataPrimitive p g (AbsGaloisGroup k) ρ Wl := by
  obtain ⟨hp5, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hB1, hB2, hB3⟩ := hI
  obtain ⟨hq, hq2, hqp, hm0, hm0m, hpq, hDt1, hDt2, hζ, hl1, hl2, -, hli', hsp, -, -, hW2, hκn,
    hord, -, -, hχP, -⟩ := hW
  have hm : 1 ≤ m := le_trans hm0 hm0m
  have hhigh : ∀ j : ZMod (q ^ m), IsUnit j → W_high q m m0 j :=
    fun j hj => W_high_of_unit hq hm hm0m hj
  have hlog : ∀ h : AbsGaloisGroup k, (∃ M, ρ h = 1 + (p : ℤ_[p]) • M) → ∃ A, IsFirstOrderLogarithm ρ h A := by
    intro h' ⟨M, hM⟩
    obtain ⟨A, hA⟩ := padicMatrixLogarithm_holds p (Fin g × Bool) M
    refine ⟨A, ⟨M, hM⟩, fun n hn => ?_⟩
    obtain ⟨M', hM'⟩ := hA n hn
    exact ⟨M', by rw [map_pow, hM, hM']⟩
  have hτ := cyclotomicFrobeniusExtension_holds p (q ^ m)
    (Nat.Coprime.pow_left m ((Nat.coprime_primes hq (Fact.out)).2 hqp))
  unfold InnerRepresentationDataPrimitive
  refine ⟨by omega, q, m, hq, hq2, hqp, hm, hpq, Dt, ζ, P, d, κ, w, hDt1, hDt2, hζ, ?_⟩
  refine ⟨fun j i hj => hl1 j i (hhigh j hj), fun j i hj => hl2 j i (hhigh j hj), hli',
    fun j hj => hsp j (hhigh j hj), hWv, hWs, hW0, hW2, hκn, hord, ?_⟩
  exact ⟨B, χ, hB1, hB2, hB3, hχP, hG.1, hlog, hτ⟩

theorem arithShape_of_three2 (h : ArithShape3b) : ArithShape InnerModuleDataPrimitive := by
  intro K F _ _ _ _ hF hg hinf
  obtain ⟨p, _, g, k, _, _, S, Fg, _, _, _, x, α, Y, pt, c, ab, ρ, Dt, B, χ, q, m, m0, ζ, P, d, κ,
    w, hI, hW, hG⟩ := h K F hF hg hinf
  have hI' := hI
  obtain ⟨hp5, hg4, hpS, hx, hα, hpt, hc, hU, hC, hSp, hK, hab1, hab2, hab3, hab4, -⟩ := hI'
  refine ⟨p, inferInstance, hp5, g, hg4, k, inferInstance, inferInstance, S, hpS, Fg,
    inferInstance, inferInstance, inferInstance, x, hx, α, hα, Y, pt, hpt, c, hc, hU, hC, hSp, hK,
    fun c₀ α' φ h1 h2 h3 h4 h5 => ?_⟩
  obtain ⟨Wl, hWi, hWv, hWs, hW0⟩ := hG.2 c₀ α' φ h1 h2 h3 h4 h5
  have hab0 : ab 1 = 0 := by
    have e := hab2 1 1
    rw [mul_one] at e
    simpa using e
  have hinv : ∀ t, ab t⁻¹ = - ab t := fun t => by
    have e := hab2 t t⁻¹
    rw [mul_inv_cancel, hab0] at e
    exact (neg_eq_of_add_eq_zero_right e.symm).symm
  have hab' : ∀ γ f, ab (α' γ f) = ρ γ *ᵥ ab f := by
    intro γ f
    rw [h2 γ f, hab2, hab2, hinv, hab4]
    abel
  have hR := innerModuleRepresentationData_of_wildOut p g k S Fg x α Y pt c ab ρ Dt B χ q m m0 ζ P d κ w Wl hI hW hG hWv hWs hW0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h₀, A₀, hA₀, c0, hc0,
    hc0s⟩ := hW
  exact ⟨ab, ρ, hab1, hab2, hab3, hab', Wl, hWi, hR, h₀, A₀, hA₀, c0, hc0,
    fun u hu => hc0s u (hWv u hu)⟩

end B
end PadicSections
