import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.EulerProductsTwists
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InducedSystem

open NumberField Filter Complex RamanujanSelberg
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Soluble GeneralLinearForms.Main.Top GeneralLinearForms.Descent
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.Local (lr Has TraceMatchesFrobenius)
open GeneralLinearForms.Twisted (eW)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry GaussianGammaProductLeft GaussianGammaProductRight entrySums)
open GeneralLinearForms.SelbergMembership (ig)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsEntireFiniteOrderInStrips)
open GeneralLinearForms.DeepCharacters (IsPlacesOverModulus dc)
open GeneralLinearForms.Arcs (FarRight)
open Module (finrank)
namespace Twist
variable {Z : Scene} {k : Type} [Field k] [NumberField k] {φ φ' : C(Z.M.H k, ℂ)} {γ γ' : Sys k} {l l' : (k →+* ℂ) → Multiset ℂ}

theorem traceFrobenius_mul_pair (h : TraceMatchesFrobenius (Z.M.Fr k) φ γ) (h' : TraceMatchesFrobenius (Z.M.Fr k) φ' γ') : TraceMatchesFrobenius (Z.M.Fr k) (φ * φ') (pair γ γ') :=
  have ⟨⟨_, c⟩, e⟩ := h
  have ⟨⟨_, c'⟩, e'⟩ := h'
  ⟨⟨_, c.mul c'⟩, (e.and e').mono fun v x u hu j => by rw [pair, NoTransfers.powerSum_tensor₆, ← x.1 u hu, ← x.2 u hu]; rfl⟩
theorem lists_mul (h : Lists Z k φ l) (h' : Lists Z k φ' l') : Lists Z k (φ * φ') fun σ => sums (l σ) (l' σ) := fun x ζ => by
  rw [tx_sums_eq_mul, ← h, ← h']
  unfold extend
  split_ifs <;> simp
theorem card_lists (t : TraceMatchesFrobenius (Z.M.Fr k) φ γ) (h : Lists Z k φ l) {n : ℕ} (c : ∀ᶠ v in cofinite, (γ v).card = n) (σ) : (l σ).card = n := by
  obtain ⟨d, hd⟩ := t.1
  obtain ⟨v, -, e, e'⟩ := ((degs k).inf.and_eventually (c.and (s_over Z k φ γ d t hd).2.1)).exists
  obtain ⟨y, rfl⟩ := (Z.P.b k).surjective σ
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  have := h x 0
  have o : eW 0 = 1 := by
    rw [eW, show expUnit₃ 0 = 1 from Units.ext (by simp [expUnit₃]), map_one]
  obtain ⟨ρ, -, -, hρ⟩ := hd
  rw [o, map_one, mul_one, inv_mul_cancel, extend, dite_eq_left (one_mem _), ← hρ, show (⟨1, one_mem _⟩ : Z.M.H k) = 1 from rfl, map_one] at this
  rw [← e, e']
  simpa [tx, ex, eq_comm] using this

theorem divide {Y : Multiset CharacterEntry} {Λ L : ℂ → ℂ} {C : ℂ} {e : ℂ → ℂ}
    (fac : ∀ s, letI g := exp (Y.map fun x => (s + x.2) ^ 2).sum
      GaussianGammaProductLeft ℂ Y s = g * ig (shifts Y) s ∧ I ^ (Y.map (·.1.natAbs)).sum * GaussianGammaProductRight ℂ Y s = g * conj (ig (shifts Y) (1 - conj s)))
    (fo : IsEntireFiniteOrderInStrips Λ) (r : FarRight fun s => Λ s * ig (shifts Y) s = L s)
    (fe : ∀ s, Λ s = I ^ (((Y.map (·.1.natAbs)).sum + Y.card : ℕ) : ℤ) * C * e s * conj (Λ (1 - conj s))) :
    ∃ Λ', IsEntireFiniteOrderInStrips Λ' ∧ FarRight fun s => Λ' s * GaussianGammaProductLeft ℂ Y s = L s ∧ Λ' (1 - s) * GaussianGammaProductRight ℂ Y (1 - s) = I ^ Y.card * C * (e (1 - s) * conj (L (conj s))) := by
  obtain ⟨σ, r⟩ := r
  refine ⟨_, converseParameterLists_fo_holds.1 _ _ fo (finiteOrder_inv_exp_sum_sq Y), σ, fun s hs => ⟨?_, ?_⟩⟩
  · rw [Pi.mul_apply, (fac s).1, mul_assoc, inv_mul_cancel_left₀ (exp_ne_zero _), r s hs]
  · have a := (fac (1 - s)).2
    have b := fe (1 - s)
    rw [map_sub, map_one, sub_sub_cancel] at a b
    rw [Pi.mul_apply, ← r (conj s) hs, map_mul, b, zpow_natCast, pow_add, ← (inv_mul_eq_iff_eq_mul₀ (exp_ne_zero _)).2 a]
    ring

end Twist
end GeneralLinearForms.OneLevel
