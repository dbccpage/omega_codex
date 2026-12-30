import Gln.AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.AbelianGenericElement

namespace PadicSections.G.AbelianCase

open Finset PadicSections.G.FreeT1Four PadicSections.G.AbelianGenericElement

variable {P : Type} [CommGroup P] [Fintype P]
variable {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]

theorem ab_main {r k n : ℕ} (hr : r.Prime) (hr2 : 2 < r) (hn : n ^ 4 < r)
    (hcard : Fintype.card P = r ^ k) (σ₁ : P →* (V₁ →ₗ[ℂ] V₁)) (σ₂ : P →* (V₂ →ₗ[ℂ] V₂))
    (th : P → ℂ)
    (hth : ∀ y, th y = LinearMap.trace ℂ V₁ (σ₁ y) - LinearMap.trace ℂ V₂ (σ₂ y))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r) (hyp : ∀ y, ∃ f : Fin n → ℕ, th y = ∑ i, ζ ^ f i) :
    ∃ la : Fin n → (P →* Multiplicative (ZMod r)),
      ∀ y, th y = ∑ i, ζ ^ (Multiplicative.toAdd (la i y)).val := by
  classical
  set b := bco σ₁ σ₂ with hb
  set S := univ.filter (fun χ => b χ ≠ 0) with hS
  obtain ⟨hSabs, hScard⟩ := supp_bound hr σ₁ σ₂ th hth hζ hyp
  obtain ⟨y₀, hinj, htor⟩ := exists_generic hr hn hcard S hScard
  have hexp : ∀ y, th y = ∑ χ ∈ S, (b χ : ℂ) * ev χ y := by
    intro y
    rw [inversion σ₁ σ₂ th hth y, hS, Finset.sum_filter_of_ne]
    · rfl
    · intro χ _ h h0
      apply h
      rw [show (b χ : ℂ) = 0 from by rw [h0]; simp, zero_mul]
  obtain ⟨f₀, hf₀⟩ := hyp y₀
  have hmpos : 0 < r ^ (k + 1) := pow_pos hr.pos _
  have hω : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (r ^ (k + 1) : ℕ)))
      (r ^ (k + 1)) := Complex.isPrimitiveRoot_exp _ hmpos.ne'
  have hζm : ζ ^ (r ^ (k + 1)) = 1 := by
    rw [pow_succ, pow_mul', hζ.pow_eq_one, one_pow]
  have hval : ∀ χ ∈ S, ev χ y₀ ^ (r ^ (k + 1)) = 1 := by
    intro χ _
    rw [pow_succ, ← hcard, pow_mul, ev_pow_card, one_pow]
  have hmass : ∑ χ ∈ S, |b χ| + n < r := by
    have hS' : ∑ χ ∈ S, |b χ| ≤ (n : ℤ) ^ 2 := hSabs
    have h3 : ((n ^ 2 + n : ℕ) : ℤ) < r := by exact_mod_cast mass_lt hr2 hn
    push_cast at h3
    linarith
  obtain ⟨hcnt, hex⟩ := PadicSections.G.FreeT1Match.match_core hr hω hζm S b (fun χ => ev χ y₀) hval
    hinj f₀ (by rw [← hexp, hf₀]) hmass
  have hpos : ∀ χ ∈ S, 0 < b χ ∧ ∀ x, ev χ x ^ r = 1 := by
    intro χ hχ
    have hne : b χ ≠ 0 := (Finset.mem_filter.1 hχ).2
    have hc := hcnt χ hχ
    beta_reduce at hc
    have hcp : 0 < (univ.filter fun i => ζ ^ f₀ i = ev χ y₀).card := by
      by_contra h
      push Not at h
      have h0 : (univ.filter fun i => ζ ^ f₀ i = ev χ y₀).card = 0 := by omega
      rw [h0] at hc
      exact hne (by simpa using hc)
    refine ⟨by rw [hc]; exact_mod_cast hcp, ?_⟩
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hcp
    rw [Finset.mem_filter] at hi
    apply htor χ hχ
    rw [← hi.2, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  choose g hgS hgeq using hex
  have hsumN : ∑ χ ∈ S, (b χ).toNat = n := by
    have h := Finset.card_eq_sum_card_fiberwise (s := univ) (t := S) (f := g) (fun i _ => hgS i)
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [h]
    refine Finset.sum_congr rfl fun χ hχ => ?_
    have hb' := hcnt χ hχ
    beta_reduce at hb'
    have hfil : (univ.filter fun i => g i = χ) = (univ.filter fun i => ζ ^ f₀ i = ev χ y₀) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro rfl; exact hgeq i
      · intro h1; exact hinj _ (hgS i) _ hχ ((hgeq i).symm.trans h1)
    rw [hfil, hb', Int.toNat_natCast]
  obtain ⟨g', hg'S, hg'sum⟩ := PadicSections.G.FreeT1Hom.enum S (fun χ => (b χ).toNat) n hsumN
  have hL : ∀ χ ∈ S, ∃ la : P →* Multiplicative (ZMod r),
      ∀ x, ζ ^ (Multiplicative.toAdd (la x)).val = ev χ x :=
    fun χ hχ => PadicSections.G.FreeT1Hom.homOf hr hζ (ev χ) (ev_mul χ) (hpos χ hχ).2
  choose L hL using hL
  refine ⟨fun i => L (g' i) (hg'S i), fun y => ?_⟩
  rw [hexp y]
  simp only [hL]
  rw [hg'sum (fun χ => ev χ y)]
  refine Finset.sum_congr rfl fun χ hχ => ?_
  have h0 : ((b χ).toNat : ℤ) = b χ := Int.toNat_of_nonneg (hpos χ hχ).1.le
  have h1 : ((b χ : ℤ) : ℂ) = (((b χ).toNat : ℕ) : ℂ) := by rw [← Int.cast_natCast, h0]
  rw [nsmul_eq_mul, h1]

end PadicSections.G.AbelianCase
