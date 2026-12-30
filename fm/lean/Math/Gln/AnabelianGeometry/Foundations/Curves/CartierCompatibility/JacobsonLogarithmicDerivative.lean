import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.SecondClause
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.JacobsonFormula
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.PointAtInfinity

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem liftedDerivation_mem_place_of_kills_rational (hKa : KodairaSpencerStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (L : IntermediateField K Ω)
    (D : Ω → Ω) (δ : C.F → C.F) (hkL : k0 K k Ω ≤ L) (hDer : DerOn L.toSubfield D)
    (hLf : IsDerivationLiftToFunctions C L D δ) (hk : ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), δ f = 0) :
    ∀ V : C.CurvePlace₂, ∀ f ∈ C.FunctionSubfieldOver L, f ∈ V.1 → δ f ∈ V.1 := by
  intro V f hf hfV
  obtain ⟨t, htF, -, htu⟩ := (gn_holds₃ p K k Ω hp hU C hC).1 V
  have htk : t ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl htF)
  have htL : t ∈ C.FunctionSubfieldOver L := FL_monotone_of_le C hkL htk
  exact (hKa p K k Ω hp hU C hC Δ L D hDer).2.2.2.1 δ t V _ hLf htL htu
    (by rw [hk t htk]; exact V.1.zero_mem) f hf hfV

theorem subfield_charP {R : Type} [Field R] (p : ℕ) [CharP R p] (S : Subfield R) :
    CharP S p :=
  ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff R p x]
    constructor
    · intro h; have := congrArg (fun z : S => (z : R)) h; simpa using this
    · intro h; apply Subtype.ext; simpa using h⟩

theorem jacobson_logDeriv_pow_eq_neg_iterate {R : Type} [Field R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    (S : Subfield R) (δ : R → R) (hd : DerOn S δ) (hp0 : ∀ f ∈ S, δ^[p] f = 0)
    (γ : R) (hγ : γ ∈ S) (hγ0 : γ ≠ 0) :
    (δ γ / γ) ^ p = -(δ^[p - 1] (δ γ / γ)) := by
  have : CharP S p := subfield_charP p S
  set d := SubfieldDerivationOfFunction S δ hd
  have hgS : δ γ / γ ∈ S := S.div_mem (hd γ hγ γ hγ).1 hγ
  set G : S := ⟨γ, hγ⟩
  set u : S := ⟨δ γ / γ, hgS⟩
  have hG0 : G ≠ 0 := fun h => hγ0 (congrArg Subtype.val h)
  have hy : ∀ n, TwistedIterateOne d u n = d^[n] G / G := by
    intro n
    induction n with
    | zero => rw [twistedIterateOne_zero]; simp [div_self hG0]
    | succ n ih =>
      rw [twistedIterateOne_succ, ih, Function.iterate_succ_apply']
      have hu : u = d G / G := Subtype.ext rfl
      rw [hu, Derivation.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
      ring
  have hp' := twistedIterateOne_p d u p
  rw [hy p] at hp'
  have hz : d^[p] G = 0 := Subtype.ext (by rw [coe_subfieldDerivation_iterate]; exact hp0 γ hγ)
  rw [hz, zero_div] at hp'
  have h2 := congrArg (fun z : S => (z : R)) hp'
  simp only [ZeroMemClass.coe_zero, Subfield.coe_add, SubmonoidClass.coe_pow] at h2
  have hc : (((d^[p - 1] u : S)) : R) = δ^[p - 1] (δ γ / γ) := coe_subfieldDerivation_iterate S δ hd (p - 1) u
  rw [hc] at h2
  have hu' : ((u : S) : R) = δ γ / γ := rfl
  rw [hu'] at h2
  linear_combination -h2

end PadicSections.G.Mv
