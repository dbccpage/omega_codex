import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Statement
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer
open Filter MeasureTheory
open scoped ENNReal

variable {g k : ℕ} {P : ProfiniteGrp.{0}}

def RuleDominated (v : Qbar → ℝ) (u : Set (cuspForms g P k)) (c : ℝ) (f : Rule g P) : Prop :=
  ∀ X, ∃ s ∈ u, ∃ a, v a ≤ c ∧ ∀ q, f X q = a * s.1 X q

def BoundedOn (Λ : Functional g P k) (u : Set (cuspForms g P k)) (v : Qbar → ℝ) (h : ℝ) : Prop :=
  ∀ f, ∀ c > 0, RuleDominated v u c f.1 → v (Λ f) ≤ Real.exp h * c

variable {Λ : Functional g P k} {u : Set (cuspForms g P k)}

theorem boundedOn_of_normLE {𝕜 : Type} [NormedField 𝕜] {ι : Qbar →+* 𝕜} {h b : ℝ}
    (hΛ : Λ.NormLE ι (Real.exp h)) (hu : ∀ s ∈ u, supNorm ι s.1 ≤ .ofReal (Real.exp b)) :
    BoundedOn Λ u (‖ι ·‖) (h + b) := by
  intro f c hc hf
  have key : supNorm ι f.1 ≤ .ofReal c * .ofReal (Real.exp b) := iSup_le fun X => by
    obtain ⟨s, hs, a, ha, he⟩ := hf X
    refine le_trans ?_ (mul_le_mul_right ((le_iSup _ X).trans (hu s hs)) _)
    simp only [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]
    refine iInf₂_mono fun q _ => ?_
    rw [he, map_mul, enorm_mul, ← ofReal_norm]
    gcongr
  have := (hΛ f).trans (mul_le_mul_right key _)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  exact this.trans_eq (by rw [Real.exp_add]; ring)

theorem FormsAreBounded.boundedOn (hB : FormsAreBounded g P) : ∀ᶠ k in atTop, ∀ Λ : Functional g P k,
    Λ.HasFiniteHeight → ∀ u : Set (cuspForms g P k), u.Finite →
      ∃ h : Place → ℝ, Integrable h ∧ ∀ᵐ w : Place, BoundedOn Λ u w.abs (h w) := by
  classical
  filter_upwards [hB] with k hB Λ hΛ u hu
  obtain ⟨h, hh, hae⟩ := Place.exists_normLE hΛ
  choose c S hc hS using fun s : cuspForms g P k => hB s.1 s.2
  obtain ⟨b, hb, hcb⟩ := ((eventually_ge_atTop 0).and
    (hu.eventually_all.2 fun s _ => Real.tendsto_exp_atTop.eventually_ge_atTop (c s))).exists
  let B : ℕ → ℝ := fun ℓ => if ℓ ∈ hu.toFinset.biUnion S then b else 0
  have hsB : Summable B := summable_of_ne_finset_zero fun _ h => ite_eq_right h
  have hs : Summable fun v : Option Nat.Primes => v.elim b fun ℓ => B ℓ.1 :=
    (Equiv.optionEquivSumPUnit.{0} Nat.Primes).symm.summable_iff.1
      (Summable.sum _ (hsB.comp_injective Nat.Primes.coe_nat_injective) .of_finite)
  refine ⟨_, hh.add (Place.integrable_comp_fst hs), hae.mono fun w hw => ?_⟩
  rw [Pi.add_apply]
  rcases Option.eq_none_or_eq_some w.1 with h1 | ⟨ℓ, h1⟩
  · obtain ⟨ι, he, hι⟩ := hw.1 h1
    rw [funext he, h1]
    exact boundedOn_of_normLE hι fun s hs => (hc s ι).trans (ENNReal.ofReal_le_ofReal (hcb s hs))
  have : Fact ℓ.1.Prime := ⟨ℓ.2⟩
  obtain ⟨ι, he, hι⟩ := hw.2 ℓ h1
  rw [funext he, h1, Option.elim_some]
  refine boundedOn_of_normLE hι fun s hs => (hS s ℓ.1 ι).trans (ENNReal.ofReal_le_ofReal ?_)
  split_ifs with hℓ
  · rw [show B ℓ.1 = b from ite_eq_left (Finset.mem_biUnion.2 ⟨s, hu.mem_toFinset.2 hs, hℓ⟩)]
    exact hcb s hs
  · exact Real.one_le_exp (ite_nonneg hb le_rfl)

end MainClauses.AnabelianReciprocity.Forms.Transfer
