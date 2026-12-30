import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussProlongation.ResidueCharacteristic
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem one_le_norm_multiset_prod {K : Type} [NormedField K] (s : Multiset K) (h : ∀ z ∈ s, 1 ≤ ‖z‖) : 1 ≤ ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (h a (Multiset.mem_cons_self _ _))
      (ih (fun z hz => h z (Multiset.mem_cons_of_mem hz)))

section
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ)

theorem norm_lt_one_of_residue_eq_zero₄ (e : b.O) (h : b.r e = 0) : ‖b.j e‖ < 1 := by
  have h1 : ‖b.j e‖ ≤ 1 := (b.ok.2.2.1 e).1 e.2
  refine lt_of_le_of_ne h1 (fun h2 => ?_)
  have he : (e : Ω) ≠ 0 := by
    intro h0; rw [h0, map_zero, norm_zero] at h2; exact zero_ne_one h2
  have hi : (e : Ω)⁻¹ ∈ b.O := (b.ok.2.2.1 _).2 (by rw [map_inv₀, norm_inv, h2, inv_one])
  have hu : IsUnit e := isUnit_iff_exists_inv.mpr ⟨⟨_, hi⟩, Subtype.ext (by simp [he])⟩
  have := hu.map b.r
  rw [h] at this
  exact not_isUnit_zero this

include b in
theorem exists_pos_pow_prime_pow_eq_self (x : κ) : ∃ F, 0 < F ∧ x ^ l ^ F = x := by
  haveI := residueDatum_charP b
  have hint : IsIntegral ℤ x := residueField_isAlgebraicOverFiniteField b x
  letI : Algebra (ZMod l) κ := ZMod.algebra κ l
  have hint' : IsIntegral (ZMod l) x := hint.tower_top
  haveI : FiniteDimensional (ZMod l) (ZMod l)⟮x⟯ := IntermediateField.adjoin.finiteDimensional hint'
  haveI : Finite (ZMod l)⟮x⟯ := Module.finite_of_finite (ZMod l)
  letI : Fintype (ZMod l)⟮x⟯ := Fintype.ofFinite _
  have hcard : Fintype.card (ZMod l)⟮x⟯ = l ^ Module.finrank (ZMod l) (ZMod l)⟮x⟯ := by
    rw [Module.card_eq_pow_finrank (K := ZMod l), ZMod.card]
  have hpos : 0 < Module.finrank (ZMod l) (ZMod l)⟮x⟯ := Module.finrank_pos
  refine ⟨_, hpos, ?_⟩
  have h1 := FiniteField.pow_card (⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩ : (ZMod l)⟮x⟯)
  rw [hcard] at h1
  have h2 := congrArg (fun y : (ZMod l)⟮x⟯ => (y : κ)) h1
  simpa using h2
end
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ)

theorem exists_pow_fixed_norm_sub_lt_one (c : b.O) : ∃ F, 0 < F ∧ ∃ ζ : Ω, ζ ^ l ^ F = ζ ∧ ‖b.j c - b.j ζ‖ < 1 := by
  obtain ⟨F, hF, hx⟩ := exists_pos_pow_prime_pow_eq_self b (b.r c)
  refine ⟨F, hF, ?_⟩
  have hs : ‖b.j (((c ^ l ^ F - c : b.O)) : Ω)‖ < 1 :=
    norm_lt_one_of_residue_eq_zero₄ b _ (by rw [map_sub, map_pow, hx, sub_self])
  have hq : 1 < l ^ F := Nat.one_lt_pow hF.ne' (Fact.out : l.Prime).one_lt
  have hdeg : degree (X : ℂ_[l][X]) < ((l ^ F : ℕ) : WithBot ℕ) := by
    rw [degree_X]; exact_mod_cast hq
  have hm : (X ^ (l ^ F) - X : ℂ_[l][X]).Monic := monic_X_pow_sub hdeg
  have hev := (IsAlgClosed.splits (X ^ (l ^ F) - X : ℂ_[l][X])).eval_eq_prod_roots_of_monic hm (b.j c)
  have hpY : (X ^ (l ^ F) - X : ℂ_[l][X]).eval (b.j c) = b.j (((c ^ l ^ F - c : b.O)) : Ω) := by simp
  by_contra hne
  push_neg at hne
  have hall : ∀ z ∈ (X ^ (l ^ F) - X : ℂ_[l][X]).roots, 1 ≤ ‖b.j c - z‖ := by
    intro z hz
    have hz' : z ^ l ^ F = z := by
      have h0 := (mem_roots hm.ne_zero).mp hz
      simp only [IsRoot, eval_sub, eval_pow, eval_X] at h0
      exact sub_eq_zero.mp h0
    have hdeg' : degree (X : ℚ_[l][X]) < ((l ^ F : ℕ) : WithBot ℕ) := by
      rw [degree_X]; exact_mod_cast hq
    have halg : IsAlgebraic ℚ_[l] z := ⟨X ^ (l ^ F) - X, (monic_X_pow_sub hdeg').ne_zero, by simp [hz']⟩
    obtain ⟨ζ, hζ⟩ := (b.ok.2.2.2 z).2 halg
    have hζq : ζ ^ l ^ F = ζ := b.j.injective (by rw [map_pow, hζ, hz'])
    rw [← hζ]; exact hne ζ hζq
  have hprod : 1 ≤ ‖(((X ^ (l ^ F) - X : ℂ_[l][X]).roots).map (b.j c - ·)).prod‖ := by
    apply one_le_norm_multiset_prod
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
    exact hall w hw
  rw [← hev, hpY] at hprod
  linarith
end
end PadicSections.G.LocalCurveModels
