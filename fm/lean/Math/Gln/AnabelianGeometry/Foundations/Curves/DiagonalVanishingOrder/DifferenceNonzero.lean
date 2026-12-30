import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.AutomorphismRepresentatives

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ThetaVarieties.SpecializationComposition PadicSections.G.ThetaVarieties.GenericPairOverField

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {h : ℕ} {T : ThetaVarietyData K Ω} {C : Cv K Ω}

theorem pointField_nsmul_rep_le_base (hT : T.IsThetaVariety p k h) (S : Sf T C C) (hS : S.IsAdmissible₂ k p) (x : S.X) :
    T.fl (S.m • S.rep x) ≤ S.E₀ (k0 K k Ω) := by
  set X := S.rep x
  set y₁ : T.M := Quotient.out (S.π₁ S.P₁) with hy₁d
  set y₂ : T.M := Quotient.out (S.π₂ S.P₂) with hy₂d
  have hy₁ : S.π₁ S.P₁ = ZarhinThetaJacobians.cl T y₁ := (QuotientAddGroup.out_eq' _).symm
  have hy₂ : S.π₂ S.P₂ = ZarhinThetaJacobians.cl T y₂ := (QuotientAddGroup.out_eq' _).symm
  have hX : S.m • X - (y₁ + y₂) ∈ T.Λ := by
    rw [← PadicSections.G.PointFieldHomFixed.cl_eq_iff]
    have e0 : ZarhinThetaJacobians.cl T X = x.1 := QuotientAddGroup.out_eq' _
    have := x.2
    rw [← e0] at this
    rw [show ZarhinThetaJacobians.cl T (y₁ + y₂) = ZarhinThetaJacobians.cl T y₁ + ZarhinThetaJacobians.cl T y₂ from rfl, ← hy₁, ← hy₂, ← this]
    rfl
  have e : S.m • X = (y₁ + y₂) + (S.m • X - (y₁ + y₂)) := by abel
  rw [e]
  refine (fl_add_le_of_mem_lattice hT _ _ hX).trans ((fl_add_le_sup hT y₁ y₂).trans (sup_le_sup ?_ ?_))
  · exact (hS.2.2.1 S.P₁ y₁ hy₁).1
  · exact (hS.2.2.2.1 S.P₂ y₂ hy₂).1

theorem isSeparable_of_mem_extension (hT : T.IsThetaVariety p k h) (S : Sf T C C) (hS : S.IsAdmissible₂ k p) (x : S.X) :
    ∀ z ∈ S.E (k0 K k Ω) x, IsSeparable (S.E₀ (k0 K k Ω)) z := by
  have hm : ¬ p ∣ S.m := hS.2.2.2.2.1
  refine sep_sup (S.E₀ (k0 K k Ω)) (S.E₀ (k0 K k Ω)) (T.fl (S.rep x)) le_rfl (fun z hz => ?_)
  exact isSeparable_of_intermediateField_le _ _ (pointField_nsmul_rep_le_base hT S hS x) z (hT.o12 S.m hm (S.rep x) z hz)

theorem aut_mem_extension_of_sub_mem_torsion (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) (S : Sf T C C) (hS : S.IsAdmissible₂ k p)
    (x : S.X) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ a ∈ S.E₀ (k0 K k Ω), σ a = a) (hσm : σ • S.rep x - S.rep x ∈ T.TorsionPreimageSubgroup S.m) :
    ∀ y ∈ S.E (k0 K k Ω) x, σ y ∈ S.E (k0 K k Ω) x := by
  have hpm : ¬ p ∣ S.m := hS.2.2.2.2.1
  have c0 := c0_of p K k Ω hp hU
  have hkE : k0 K k Ω ≤ S.E₀ (k0 K k Ω) := fun c hc =>
    le_sup_left (b := C.ptF (k0 K k Ω) S.P₂) (IntermediateField.subset_adjoin K _ (Or.inl hc))
  have hle : S.E (k0 K k Ω) x ≤ (S.E (k0 K k Ω) x).comap σ.toAlgHom := by
    refine sup_le (fun a ha => ?_) (fun a ha => ?_)
    · show σ a ∈ S.E (k0 K k Ω) x
      rw [hσ a ha]; exact le_sup_left (a := S.E₀ (k0 K k Ω)) ha
    · show σ a ∈ S.E (k0 K k Ω) x
      have h1 : σ a ∈ T.fl (σ • S.rep x) := by
        rw [(hT.o4 σ).2.1]; exact ⟨a, ha, rfl⟩
      have e : σ • S.rep x = S.rep x + (σ • S.rep x - S.rep x) := by abel
      rw [e] at h1
      have h2 := fl_add_le_sup hT _ _ h1
      have hflt : T.fl (σ • S.rep x - S.rep x) ≤ S.E (k0 K k Ω) x :=
        (PadicSections.G.PointFieldGenericSum.tors_le hT hpm hσm (k0 K k Ω) c0.1.1).trans
          (hkE.trans (le_sup_left (a := S.E₀ (k0 K k Ω))))
      exact sup_le (le_sup_right (a := S.E₀ (k0 K k Ω))) hflt h2
  exact fun y hy => hle hy

theorem coordinate_difference_ne_zero (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (S : Sf T C C) (hS : S.IsAdmissible₂ k p) :
    S.δ S.Δ₁.t₀ ≠ 0 := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hC0 : C.IsCurveModel := hS.1
  have hcj : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC0
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hC0.1).2.1 W
  have hG2 := hS.2.2.2.2.2.1
  have hkP : k0 K k Ω ≤ C.ptF (k0 K k Ω) S.P₂ := fun c hc => IntermediateField.subset_adjoin K _ (Or.inl hc)
  have ht₀ : S.Δ₁.t₀ ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl S.Δ₁.h₀)
  intro h0
  have heq : C.vl S.P₁ S.Δ₁.t₀ = C.vl S.P₂ S.Δ₁.t₀ := sub_eq_zero.1 h0
  have hb : algebraMap Ω C.F (C.vl S.P₂ S.Δ₁.t₀) ∈ C.FunctionSubfieldOver (C.ptF (k0 K k Ω) S.P₂) :=
    Subfield.subset_closure (Or.inr ⟨_, value_mem_pointField_of_mem_functionsOver C _ S.P₂ _ ht₀, rfl⟩)
  have e := eq_of_value_eq_at_generic_point C hcj hun _ S.P₁ hG2.2 (functionsOver_mono₃ C hkP ht₀) hb (by rw [heq, value_algebraMap₂])
  have := congrArg S.Δ₁.dr e
  rw [S.Δ₁.h₁, Derivation.map_algebraMap] at this
  exact one_ne_zero this

end

end PadicSections.G
