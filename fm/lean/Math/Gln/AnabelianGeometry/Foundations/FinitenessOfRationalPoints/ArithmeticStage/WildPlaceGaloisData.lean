import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.ReductionPart02
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.MatrixLogarithm
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.CyclotomicFrobenius

open Matrix

namespace PadicSections
namespace B

noncomputable def PrimitiveSubmodule {p : ℕ} [Fact p.Prime] {g : ℕ} (q m d : ℕ)
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)) :
    Submodule (PadicAlgCl p) (Fin g × Bool → PadicAlgCl p) :=
  Submodule.span (PadicAlgCl p)
    (Set.range fun x : {j : ZMod (q ^ m) // IsUnit j} × Fin d => w x.1.1 x.2)

def W_high (q m m0 : ℕ) (j : ZMod (q ^ m)) : Prop := ¬ (q ^ (m - m0 + 1) ∣ j.val)

def W_In (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k] (S : Finset ℕ) (Fg : Type) [Group Fg]
    [TopologicalSpace Fg] (x : Fin g × Bool → Fg) (α : AbsGaloisGroup k →* MulAut Fg) (Y : Type)
    (pt : ℕ → Y) (c : ℕ → AbsGaloisGroup k → Fg) (ab : Fg → (Fin g × Bool → ℤ_[p]))
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (B : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p)) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ) : Prop :=
  5 ≤ p ∧ 4 ≤ g ∧ p ∈ S ∧ IsPresented p Fg x {surfaceWord g} ∧ (∀ γ, Continuous (α γ)) ∧
  Function.Injective pt ∧ (∀ i, IsCocycle α (c i)) ∧
  UnrStage k S Fg α c ∧ ContStage k Fg α c ∧ SpecStage k S Fg α c Y pt ∧ KummerTwistedSectionsFinitelyManyPoints k Fg α c ∧
  Continuous ab ∧ (∀ a b, ab (a * b) = ab a + ab b) ∧ (∀ i, ab (x i) = Pi.single i 1) ∧
  (∀ γ f, ab (α γ f) = ρ γ *ᵥ ab f) ∧
  (∀ v, v ≠ 0 → ∃ y, v ⬝ᵥ (B *ᵥ y) ≠ 0) ∧
  (∀ γ v y, (PadicAlgClMatrix (ρ γ) *ᵥ v) ⬝ᵥ (B *ᵥ (PadicAlgClMatrix (ρ γ) *ᵥ y)) =
    L9_toΩ (χ γ : ℤ_[p]) * (v ⬝ᵥ (B *ᵥ y))) ∧
  (∀ v y, (PadicAlgClMatrix Dt *ᵥ v) ⬝ᵥ (B *ᵥ (PadicAlgClMatrix Dt *ᵥ y)) = v ⬝ᵥ (B *ᵥ y))

def WildOut (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k]
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (q m m0 : ℕ) (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : PadicAlgCl p)
    (P : Subgroup (AbsGaloisGroup k)) (d : ℕ) (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)) : Prop :=
  q.Prime ∧ q ≠ 2 ∧ q ≠ p ∧ 1 ≤ m0 ∧ m0 ≤ m ∧ ((p : ZMod q) = -1) ∧
  Dt ^ (q ^ m) = 1 ∧ (∀ γ, Dt * ρ γ = ρ γ * Dt) ∧ IsPrimitiveRoot ζ (q ^ m) ∧
  (∀ (j : ZMod (q ^ m)) (i : Fin d), W_high q m m0 j →
    PadicAlgClMatrix Dt *ᵥ w j i = ζ ^ j.val • w j i) ∧
  (∀ (j : ZMod (q ^ m)) (i : Fin d), W_high q m m0 j → ∀ σ : P,
    PadicAlgClMatrix (ρ σ) *ᵥ w j i = ((κ i σ : (PadicAlgCl p)ˣ) : PadicAlgCl p) ^ j.val • w j i) ∧
  LinearIndependent (PadicAlgCl p)
    (fun x : {j : ZMod (q ^ m) // W_high q m m0 j} × Fin d => w x.1.1 x.2) ∧
  LinearIndependent (PadicAlgCl p)
    (fun x : {j : ZMod (q ^ m) // IsUnit j} × Fin d => w x.1.1 x.2) ∧
  (∀ j : ZMod (q ^ m), W_high q m m0 j → ∀ v, PadicAlgClMatrix Dt *ᵥ v = ζ ^ j.val • v →
    v ∈ Submodule.span (PadicAlgCl p) (Set.range (w j))) ∧
  (∀ j : ZMod (q ^ m), ¬ W_high q m m0 j → ∀ v, PadicAlgClMatrix Dt *ᵥ v = ζ ^ j.val • v →
    ∀ σ : P, PadicAlgClMatrix (ρ σ) *ᵥ v = v) ∧
  (∀ n : Fin d → ℤ, (Finset.univ.filter fun i => n i ≠ 0).card ≤ 4 → (∃ i, ¬ (q : ℤ) ∣ n i) →
    ∃ σ : P, ∏ i, (κ i σ) ^ n i ≠ 1) ∧
  (∀ j : ZMod (q ^ m), IsUnit j → ∀ i i' : Fin d, i ≠ i' →
    ∃ σ : P, (κ i σ) ^ j.val ≠ (κ i' σ) ^ j.val) ∧
  (∀ i σ, (κ i σ) ^ (q ^ m) = 1) ∧
  (∀ (i : Fin d) (j : ZMod (q ^ m)), IsUnit j → ∃ (σ : P) (r : ℕ),
    IsPrimitiveRoot (((κ i σ ^ j.val : (PadicAlgCl p)ˣ)) : PadicAlgCl p) (q ^ r) ∧
      3 ≤ orderOf (p : ZMod (q ^ r))) ∧
  (ρ '' (P : Set (AbsGaloisGroup k))).Finite ∧ Nat.Coprime (Nat.card (ρ '' (P : Set (AbsGaloisGroup k)))) p ∧
  (∀ σ : P, χ σ = 1) ∧
  ∃ (h₀ : AbsGaloisGroup k) (A₀ : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]), IsFirstOrderLogarithm ρ h₀ A₀ ∧
    ∃ c : ℤ_[p], c ≠ 0 ∧ ∀ u, L9_ext u ∈ PrimitiveSubmodule q m d w → A₀ *ᵥ u = c • u

def GalOut (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k] (S : Finset ℕ) (Fg : Type)
    [Group Fg] [TopologicalSpace Fg] (α : AbsGaloisGroup k →* MulAut Fg) (c : ℕ → AbsGaloisGroup k → Fg)
    (ab : Fg → (Fin g × Bool → ℤ_[p]))
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (q m d : ℕ) (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)) : Prop :=
  (∀ W' : Submodule ℚ_[p] (Fin g × Bool → ℚ_[p]), W' ≠ ⊥ →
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

def ArithShape3 : Prop :=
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
      GalOut p g k S Fg α c ab ρ χ q m d Dt w

theorem W_high_of_unit {q m m0 : ℕ} (hq : q.Prime) (hm : 1 ≤ m) (hm0 : m0 ≤ m)
    {j : ZMod (q ^ m)} (hj : IsUnit j) : W_high q m m0 j := by
  obtain ⟨u, rfl⟩ := hj
  intro hdvd
  have hcop := ZMod.val_coe_unit_coprime u
  have h1 : q ∣ (u : ZMod (q ^ m)).val := (dvd_pow_self q (by omega)).trans hdvd
  have h2 : q ∣ q ^ m := dvd_pow_self q (by omega)
  have h3 : q ∣ Nat.gcd (u : ZMod (q ^ m)).val (q ^ m) := Nat.dvd_gcd h1 h2
  rw [Nat.Coprime.gcd_eq_one hcop] at h3
  exact hq.one_lt.ne' (Nat.dvd_one.mp h3)

theorem W_rep (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k] (S : Finset ℕ) (Fg : Type)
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
    (hG : GalOut p g k S Fg α c ab ρ χ q m d Dt w)
    (hWv : ∀ u ∈ Wl, L9_ext u ∈ PrimitiveSubmodule q m d w) (hWs : ∀ γ, ∀ u ∈ Wl, ρ γ *ᵥ u ∈ Wl)
    (hW0 : Wl ≠ ⊥) : L9RepNO p g (AbsGaloisGroup k) ρ Wl := by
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
  unfold L9RepNO
  refine ⟨by omega, q, m, hq, hq2, hqp, hm, hpq, Dt, ζ, P, d, κ, w, hDt1, hDt2, hζ, ?_⟩
  refine ⟨fun j i hj => hl1 j i (hhigh j hj), fun j i hj => hl2 j i (hhigh j hj), hli',
    fun j hj => hsp j (hhigh j hj), hWv, hWs, hW0, hW2, hκn, hord, ?_⟩
  exact ⟨B, χ, hB1, hB2, hB3, hχP, hG.1, hlog, hτ⟩

theorem arithShape_of_three (h : ArithShape3) : ArithShape InnerModuleDataWeakOdd := by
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
  have hR := W_rep p g k S Fg x α Y pt c ab ρ Dt B χ q m m0 ζ P d κ w Wl hI hW hG hWv hWs hW0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h₀, A₀, hA₀, c0, hc0,
    hc0s⟩ := hW
  exact ⟨ab, ρ, hab1, hab2, hab3, hab', Wl, hWi, hR, h₀, A₀, hA₀, c0, hc0,
    fun u hu => hc0s u (hWv u hu)⟩

end B
end PadicSections
