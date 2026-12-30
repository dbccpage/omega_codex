import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EigenSectionExistence.ThetaNormalForm

noncomputable section

open Classical Finset

namespace PadicSections.G.TranslationPreservesSections

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.CharacterUnitNsmul PadicSections.G.CharacterMembership PadicSections.G.EigenSymmetricSections PadicSections.G.BicharacterTranslation PadicSections.G.TranslationProjectors

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem mem_of_pow_mem (L : IntermediateField K Ω) [IsAlgClosed L] {x : Ω} {n : ℕ} (hn : 0 < n)
    (hx : x ^ n ∈ L) : x ∈ L := by
  have hint : IsIntegral L x := by
    refine ⟨Polynomial.X ^ n - Polynomial.C ⟨x ^ n, hx⟩, Polynomial.monic_X_pow_sub_C _ hn.ne', ?_⟩
    simp [Polynomial.eval₂_sub]
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible hint)
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one L x hdeg
  rw [← hy]; exact y.2

theorem χx_zero (T : ThetaVarietyData K Ω) (X : T.M) : T.χx 0 X = 1 := by
  rw [χx_mem T T.Λ.zero_mem]
  have : (⟨0, T.Λ.zero_mem⟩ : T.Λ) = 0 := rfl
  rw [this]; simp [chU]

theorem χx_neg_left (T : ThetaVarietyData K Ω) {y : T.M} (hy : y ∈ T.Λ) (X : T.M) :
    T.χx (-y) X = (T.χx y X)⁻¹ := by
  have := χx_add_left T hy (T.Λ.neg_mem hy) X
  rw [add_neg_cancel, χx_zero] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem galoisFixed_add {T : ThetaVarietyData K Ω} {L : IntermediateField K Ω} {X Y : T.M} (hX : T.IsFixedOverSubfield L X)
    (hY : T.IsFixedOverSubfield L Y) : T.IsFixedOverSubfield L (X + Y) := fun σ hσ => by rw [smul_add, hX σ hσ, hY σ hσ]

theorem galoisFixed_neg {T : ThetaVarietyData K Ω} {L : IntermediateField K Ω} {X : T.M} (hX : T.IsFixedOverSubfield L X) :
    T.IsFixedOverSubfield L (-X) := fun σ hσ => by rw [smul_neg, hX σ hσ]

theorem galoisFixed_nsmul {T : ThetaVarietyData K Ω} {L : IntermediateField K Ω} {X : T.M} (hX : T.IsFixedOverSubfield L X) (n : ℕ) :
    T.IsFixedOverSubfield L (n • X) := fun σ hσ => by rw [smul_comm, hX σ hσ]

variable {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
variable {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
include hT

theorem cx_mem_k0 (hp : p.Prime) (hL : IsAlgClosedFiniteTrdeg (k0 K k Ω)) {y : T.M} (hy : y ∈ T.Λ)
    (hyF : T.IsFixedOverSubfield (k0 K k Ω) y) : T.cx y ∈ k0 K k Ω := by
  have : IsAlgClosed (k0 K k Ω) := hL.1
  obtain ⟨A, hAF, hA⟩ := hT.o11 {0} {1} (by
    intro n hn
    simp only [Finset.mem_singleton] at hn
    subst hn
    intro hd
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hd)))
  have hA0 : T.ϑ A ≠ 0 := by simpa using hA 0 (by simp) 1 (by simp)
  obtain ⟨ε, hε⟩ := hT.o3
  have hε0 : ((ε : ℤ) : Ω) ≠ 0 := by
    rcases Int.units_eq_one_or ε with h | h <;> simp [h]
  have m1 := (hT.o6a _ hL (A + y) (galoisFixed_add hAF hyF)).1
  have m2 := (hT.o6a _ hL (-A + y) (galoisFixed_add (galoisFixed_neg hAF) hyF)).1
  have m3 := (hT.o6a _ hL A hAF).1
  have m4 := (hT.o6a _ hL (-A) (galoisFixed_neg hAF)).1
  have e1 := hT.o1 A ⟨y, hy⟩
  have e2 := hT.o1 (-A) ⟨y, hy⟩
  have hv : T.χv ⟨y, hy⟩ A * T.χv ⟨y, hy⟩ (-A) = 1 := by
    have := congrArg (fun u : Ωˣ => (u : Ω)) (characterUnit_neg_right T ⟨y, hy⟩ A)
    simp only [chU] at this
    simp only [ThetaVarietyData.χv, this]
    simp
  have hm : T.ϑ (-A) ≠ 0 := by rw [hε]; exact mul_ne_zero hε0 hA0
  have key : T.cx y ^ 2 = T.ϑ (A + y) * T.ϑ (-A + y) / (T.ϑ A * T.ϑ (-A)) := by
    rw [thetaMultiplier_of_mem_lattice T hy]
    simp only at e1 e2
    rw [e1, e2, eq_div_iff (mul_ne_zero hA0 hm)]
    linear_combination -(↑(T.c ⟨y, hy⟩) : Ω) ^ 2 * T.ϑ A * T.ϑ (-A) * hv
  apply mem_of_pow_mem _ (n := 2) (by norm_num)
  rw [key]
  exact div_mem (mul_mem m1 m2) (mul_mem m3 m4)

theorem TP_of_mem_Sec (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hS0c : S0c) (hL : IsAlgClosedFiniteTrdeg (k0 K k Ω)) {ν : ℕ}
    (hν : 2 ≤ ν) {f : T.M → Ω} (hf : f ∈ T.Sec (k0 K k Ω) ν 0) : SatisfiesTranslationLaw T ν f := by
  intro X y hy
  have := ((hS0c p K k Ω hp hU h T hT _ hL).1 ν 0 0 f hν (fun σ _ => smul_zero σ)
    (fun σ _ => smul_zero σ) hf).2.2.2 X y hy
  simpa using this

theorem sec_Tw (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hS0c : S0c) (hS0d : S0d)
    (hL : IsAlgClosedFiniteTrdeg (k0 K k Ω)) {ν : ℕ} (hν : 2 ≤ ν) {w : T.M} (hwF : T.IsFixedOverSubfield (k0 K k Ω) w)
    (hw : ν • w ∈ T.Λ) {qw : Ω} (hq : qw ∈ k0 K k Ω) {f : T.M → Ω}
    (hf : f ∈ T.Sec (k0 K k Ω) ν 0) : NormalisedTranslation T ν w qw f ∈ T.Sec (k0 K k Ω) ν 0 := by
  have hF0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  have hc := (hS0c p K k Ω hp hU h T hT _ hL).1 ν 0 w f hν hF0 hwF hf
  have h1 := hc.1
  have hyF : T.IsFixedOverSubfield (k0 K k Ω) (-(ν • w)) := galoisFixed_neg (galoisFixed_nsmul hwF ν)
  have hA : T.IsFixedOverSubfield (k0 K k Ω) (0 + ν • w) := by simpa using galoisFixed_nsmul hwF ν
  have h2 := ((hS0c p K k Ω hp hU h T hT _ hL).1 ν (0 + ν • w) 0 _ hν hA hF0 h1).2.1
    (-(ν • w)) (T.Λ.neg_mem hw) hyF
  have e : (0 + ν • w + -(ν • w)) = 0 := by abel
  rw [e] at h2
  have h3 := (hS0d p K k Ω hp hU h T hT _ hL ν 0 hν hF0).2.2 ((qw ^ ν)⁻¹)
    (inv_mem (pow_mem hq ν)) _ h2
  have e2 : NormalisedTranslation T ν w qw f = (qw ^ ν)⁻¹ • fun X => T.χx (-(ν • w)) X * f (X + w) := by
    funext X
    simp only [Tw_apply, Pi.smul_apply, smul_eq_mul, χx_neg_left T hw]
    field_simp
  rw [e2]; exact h3

end PadicSections.G.TranslationPreservesSections
