import Gln.GaussianModel.ArthurParameters.BaseChange.HasseNorm.KummerGrunwaldWang

set_option backward.isDefEq.respectTransparency false
namespace ArthurParameters.Change
open NumberField Module
open GaloisExtensionPrimes (Property Reaches exists_prime)
open GaussianFoundations.Ideles (Place)
variable {N d e f : ℕ} {Q : Property} {E : Type} [Field E] [NumberField E] {v : Place E}

def Ascends (N : ℕ) (Q : Property) : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] (v : Place E) (w : Place F), Convenient v w → N < finrank E F → Q E v → Q F w

theorem Ascends.step (A : Ascends N Q) (h : Q E v) (a : Attains v e f) (lt : N < e * f) : Reaches Q (v.asIdeal.absNorm ^ f) (v.asIdeal.ramificationIdx ℤ * e) := by
  obtain ⟨F, _, _, _, w, c, deg, rfl, rfl⟩ := a
  have := c.liesOver
  exact ⟨F, _, _, w, A E F v w c (deg ▸ lt) h, (Ideal.absNorm_pow_inertiaDeg ..).symm, Ideal.ramificationIdx_tower v.asIdeal w.asIdeal⟩

theorem Ascends.reaches (A : Ascends N Q) (h : Q E v) (hd : d.Prime) (lt : N < d) (big : v.asIdeal.absNorm < d) (r₀ : ℕ) :
    ∃ r ≥ r₀, Reaches Q (v.asIdeal.absNorm ^ d) r := by
  induction r₀ with
  | zero => exact ⟨_, Nat.zero_le _, A.step h (exists_inert v hd big) (by omega)⟩
  | succ r₀ ih =>
    obtain ⟨_, le, F, _, _, w, h, e, rfl⟩ := ih
    have two := NumberField.HeightOneSpectrum.one_lt_absNorm v
    obtain ⟨l, hl, more, one, -⟩ := exists_prime two hd big
    exact ⟨_, le.trans_lt (lt_mul_of_one_lt_right (w.asIdeal.ramificationIdx_pos ℤ) hl.one_lt),
      by simpa [e] using A.step h (exists_ramified w hl (by omega) (by simpa [e] using one)) (by omega)⟩

def _root_.ArthurParameters.Chevalley.BaseChange {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) : Prop :=
  ∃ N : ℕ, ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] (v : Place E) (w : Place F),
    Convenient v w → N < finrank E F → ∀ g, G.InSpectrum v g → G.InSpectrum w (g ^ w.asIdeal.inertiaDeg (𝓞 E))

end ArthurParameters.Change
