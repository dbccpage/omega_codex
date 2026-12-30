import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.HeightStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.ZeroSetInvariance
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products

noncomputable section

open Classical

namespace PadicSections.G.FixedPointsRadicial

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem charP_Ω {p : ℕ} (hU : IsUniversalDomain p K k Ω) : CharP Ω p := by
  haveI := hU.1
  exact charP_of_injective_algebraMap (algebraMap K Ω).injective p

theorem exists_pow_mem_of_fixed₂ {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {M L'' : IntermediateField K Ω} (hL'' : IsAlgClosedFiniteTrdeg L'')
    (hML : M ≤ L'') (halg : ∀ a ∈ L'', IsAlgebraic M a) (a : Ω)
    (ha : ∀ ρ : Ω ≃ₐ[K] Ω, (∀ c ∈ M, ρ c = c) → ρ a = a) : ∃ f : ℕ, a ^ (p ^ f) ∈ M := by
  have hc0 := PadicSections.G.Products₂.c0 p K k Ω hp hU
  have haL : a ∈ L'' := (hc0.2.1 L'' hL'').2 a (fun σ hσ => ha σ (fun c hc => hσ c (hML hc)))
  have hint : IsIntegral M a := (halg a haL).isIntegral
  haveI : CharP K p := hU.1
  haveI : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
  obtain ⟨n, g, hg, hgf⟩ := Polynomial.exists_separable_of_irreducible p (minpoly.irreducible hint) hp.ne_zero
  have hroot : Polynomial.aeval (a ^ (p ^ n)) g = 0 := by
    rw [← Polynomial.expand_aeval, hgf, minpoly.aeval]
  have hsep : IsSeparable M (a ^ (p ^ n)) := hg.of_dvd (minpoly.dvd M _ hroot)
  exact ⟨n, hc0.2.2.2 M (a ^ (p ^ n)) (fun σ hσ => by rw [map_pow, ha σ hσ]) hsep⟩

def PowerRootField {p : ℕ} (hU : IsUniversalDomain p K k Ω) (hp : p.Prime) (M : IntermediateField K Ω) (j : ℕ) : IntermediateField K Ω where
  carrier := {x | x ^ (p ^ j) ∈ M}
  mul_mem' := fun {x y} hx hy => by simp only [Set.mem_setOf_eq, mul_pow] at *; exact M.mul_mem hx hy
  one_mem' := by simp only [Set.mem_setOf_eq, one_pow]; exact M.one_mem
  add_mem' := fun {x y} hx hy => by
    haveI := charP_Ω hU
    haveI : Fact p.Prime := ⟨hp⟩
    simp only [Set.mem_setOf_eq] at *
    rw [add_pow_char_pow]; exact M.add_mem hx hy
  zero_mem' := by simp only [Set.mem_setOf_eq, zero_pow (pow_ne_zero _ hp.ne_zero)]; exact M.zero_mem
  algebraMap_mem' := fun r => by
    simp only [Set.mem_setOf_eq, ← map_pow]; exact M.algebraMap_mem _
  inv_mem' := fun x hx => by simp only [Set.mem_setOf_eq, inv_pow] at *; exact M.inv_mem hx

theorem exists_fieldOfDefinition_pow_smul_le {p h : ℕ} {T : ThetaVarietyData K Ω} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    (M : IntermediateField K Ω) :
    ∀ j : ℕ, ∀ X : T.M, T.fl X ≤ PowerRootField hU hp M j → ∃ e : ℕ, T.fl (p ^ e • X) ≤ M := by
  intro j
  induction j with
  | zero =>
    intro X hX
    refine ⟨0, fun a ha => ?_⟩
    rw [pow_zero, one_smul] at ha
    have := hX ha
    simpa [PowerRootField] using this
  | succ j ih =>
    intro X hX
    obtain ⟨e₁, he₁⟩ := hT.o5g X (PowerRootField hU hp M j) (fun a ha => by
      have := hX ha
      show (a ^ p) ^ (p ^ j) ∈ M
      rw [← pow_mul, ← pow_succ']
      exact this)
    obtain ⟨e₂, he₂⟩ := ih _ he₁
    refine ⟨e₂ + e₁, ?_⟩
    rw [pow_add, mul_smul]
    exact he₂

theorem fixed_rep {p h : ℕ} {T : ThetaVarietyData K Ω} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    {M L'' : IntermediateField K Ω} (hL'' : IsAlgClosedFiniteTrdeg L'') (hML : M ≤ L'') (halg : ∀ a ∈ L'', IsAlgebraic M a)
    (X : T.M) (hX : ∀ ρ : Ω ≃ₐ[K] Ω, (∀ c ∈ M, ρ c = c) → cl T (ρ • X) = cl T X) :
    ∃ e : ℕ, T.fl (p ^ e • X) ≤ M := by
  have hfix : ∀ a ∈ T.fl X, ∀ ρ : Ω ≃ₐ[K] Ω, (∀ c ∈ M, ρ c = c) → ρ a = a := fun a ha ρ hρ =>
    hT.o5f X ρ (QuotientAddGroup.eq_iff_sub_mem.mp (hX ρ hρ)) a ha
  obtain ⟨G, hG⟩ := hT.o5a X
  have hG' : ∀ g ∈ G, ∃ f : ℕ, g ^ (p ^ f) ∈ M := fun g hg =>
    exists_pow_mem_of_fixed₂ hp hU hL'' hML halg g (hfix g (hG ▸ IntermediateField.subset_adjoin _ _ hg))
  choose! fg hfg using hG'
  set f := G.sup fg with hfdef
  have hle : T.fl X ≤ PowerRootField hU hp M f := by
    rw [← hG, IntermediateField.adjoin_le_iff]
    intro g hg
    show g ^ (p ^ f) ∈ M
    have hfgle : fg g ≤ f := Finset.le_sup hg
    rw [show f = (f - fg g) + fg g by omega, pow_add, mul_comm, pow_mul]
    exact pow_mem (hfg g hg) _
  exact exists_fieldOfDefinition_pow_smul_le hp hU hT M f X hle

end PadicSections.G.FixedPointsRadicial
