import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.Completion.Statement

noncomputable section

namespace NonPolarizableAndCovers
open MvPolynomial

def RelPrimeAway {n : ℕ} (h D D' : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ q : MvPolynomial (Fin n) ℂ, Irreducible q → q ∣ D → q ∣ D' → q ∣ h

theorem relPrimeAway_of_isRelPrime {n : ℕ} {h D D' : MvPolynomial (Fin n) ℂ} (hr : IsRelPrime D D') :
    RelPrimeAway h D D' :=
  fun _ hq h1 h2 => (hq.not_isUnit (hr h1 h2)).elim

def F1r : Prop := ∀ {n : ℕ} (h : MvPolynomial (Fin n) ℂ), h ≠ 0 → ∀ {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h)
  (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite), Nonempty Y →
  ∃ f ∈ IntegralContinuousFunctions h p, ∃ f' ∈ IntegralContinuousFunctions h p, ∃ D D' : MvPolynomial (Fin n) ℂ,
    HasDisc p hfin f D ∧ HasDisc p hfin f' D' ∧ D ≠ 0 ∧ D' ≠ 0 ∧ RelPrimeAway h D D'

def F2r : Prop := ∀ {n : ℕ} (h : MvPolynomial (Fin n) ℂ), h ≠ 0 → ∀ {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h),
  IsCoveringMap p → (∀ x, (p ⁻¹' {x}).Finite) → ∀ (b b' : Y → ℂ), b ∈ IntegralContinuousFunctions h p → b' ∈ IntegralContinuousFunctions h p →
  ∀ D D' : MvPolynomial (Fin n) ℂ, D ≠ 0 → RelPrimeAway h D D' →
  (∀ y, eval (p y : Fin n → ℂ) D' * b y = eval (p y : Fin n → ℂ) D * b' y) →
  ∃ γ ∈ IntegralContinuousFunctions h p, ∀ y, b y = eval (p y : Fin n → ℂ) D * γ y

def CoprimePairSeparatesFibres : Prop := ∀ {n : ℕ} (h : MvPolynomial (Fin n) ℂ), h ≠ 0 → ∀ {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h)
  (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) (f f' : Y → ℂ) (D D' : MvPolynomial (Fin n) ℂ),
  f ∈ IntegralContinuousFunctions h p → f' ∈ IntegralContinuousFunctions h p → HasDisc p hfin f D → HasDisc p hfin f' D' → D ≠ 0 → D' ≠ 0 → RelPrimeAway h D D' →
  ∀ x : NonvanishingLocus₃ h, ∀ e : Y → ℂ, ∃ b ∈ IntegralContinuousFunctions h p, ∀ y, (p y : Fin n → ℂ) = (x : Fin n → ℂ) → b y = e y

def ArtinReesCoprimeSeparation : Prop := TaylorApproxAlongSection → VanishingOrderMemIdealPow → F2r → CoprimePairSeparatesFibres

theorem coprimePairSeparatesFibres_of (ha : TaylorApproxAlongSection) (hb : VanishingOrderMemIdealPow) (h2 : F2r) (hc : ArtinReesCoprimeSeparation) : CoprimePairSeparatesFibres := hc ha hb h2

theorem F2_of_F2r (H : F2r) : F2 := by
  intro n h hh Y _ p hp hfin b b' hb hb' D D' hD hr heq
  exact H h hh p hp hfin b b' hb hb' D D' hD (relPrimeAway_of_isRelPrime hr) heq

theorem separates_of_cut (h1 : F1r) (h34 : CoprimePairSeparatesFibres) {n : ℕ} (h : MvPolynomial (Fin n) ℂ) (hh : h ≠ 0)
    {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h) (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (x : NonvanishingLocus₃ h) :
    ∃ b ∈ IntegralContinuousFunctions h p, ∀ y y' : Y, (p y : Fin n → ℂ) = (x : Fin n → ℂ) → (p y' : Fin n → ℂ) = (x : Fin n → ℂ) →
      b y = b y' → y = y' := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨fun _ => 0, ⟨continuous_const, 1, 0, fun _ => 0, fun t => isEmptyElim t⟩, fun y => isEmptyElim y⟩
  · obtain ⟨f, hf, f', hf', D, D', hD, hD', hD0, hD0', hrel⟩ := h1 h hh p hp hfin hY
    have := (hfin x).to_subtype
    let ι := Finite.equivFin (p ⁻¹' {x})
    let e : Y → ℂ := fun y => if hy : p y = x then ((ι ⟨y, hy⟩ : ℕ) : ℂ) else 0
    obtain ⟨b, hb, hbe⟩ := h34 h hh p hp hfin f f' D D' hf hf' hD hD' hD0 hD0' hrel x e
    refine ⟨b, hb, fun y y' hy hy' hbb => ?_⟩
    have hy1 : p y = x := Subtype.ext hy
    have hy1' : p y' = x := Subtype.ext hy'
    have h2 : e y = e y' := by rw [← hbe y hy, ← hbe y' hy']; exact hbb
    dsimp only [e] at h2
    rw [dif_pos hy1, dif_pos hy1'] at h2
    have h3 := ι.injective (Fin.ext (Nat.cast_injective h2))
    exact congrArg Subtype.val h3

end NonPolarizableAndCovers

end
