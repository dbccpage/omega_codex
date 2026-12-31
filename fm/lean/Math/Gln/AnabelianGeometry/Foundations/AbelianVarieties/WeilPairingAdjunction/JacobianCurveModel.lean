import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairingAdjunction.JacobianStatements
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.CanonicalDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.PointInjectivity

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem jacobianCurveModel_of_derivation (hJh : ThetaVarieties.PlaceDivisorSeventhStatement) (hDe : DerivationStatement) : MdJ := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T Φ d η i hJd hT
  have : IsAlgClosed Ω := hU.2.2.1
  refine ⟨hC, ?_⟩
  obtain ⟨Δ⟩ := hDe p K k Ω hp hU C hC
  obtain ⟨hRR, hyp194⟩ := riemannRoch_and_deg_canonical hU hC Δ
  have hK0ℓ := (canonicalDivisorDegreeDimension_holds p K k Ω hp hU C hC Δ).2
  have hJ := hJh p K k Ω hp hU C hC Φ d hJd.2.1
  have hdegadd : ∀ D₁ D₂ : C.Dv, B.HDiv.deg (D₁ + D₂) = B.HDiv.deg D₁ + B.HDiv.deg D₂ :=
    fun D₁ D₂ => map_add (B.degHom Ω C.F) D₁ D₂
  have hdegsub : ∀ D₁ D₂ : C.Dv, B.HDiv.deg (D₁ - D₂) = B.HDiv.deg D₁ - B.HDiv.deg D₂ :=
    fun D₁ D₂ => map_sub (B.degHom Ω C.F) D₁ D₂
  have hdeg0 : ∀ X : T.M, B.HDiv.deg (i X : C.Dv) = 0 := fun X => (i X).2
  have hκ : B.HDiv.deg C.κ = (C.g : ℤ) - 1 := hC.2.2.2.2.2.2.2.2.2.1
  have hdeg2 : B.HDiv.deg (2 • C.κ) = 2 * ((C.g : ℤ) - 1) := by
    have h := map_nsmul (B.degHom Ω C.F) 2 C.κ
    change B.HDiv.deg (2 • C.κ) = 2 • B.HDiv.deg C.κ at h
    rw [h, hκ, nsmul_eq_mul]; push_cast; ring
  have hθ : ∀ X : T.M, T.ϑ X = 0 ↔ C.ℓ (C.κ + (i X : C.Dv)) ≠ 0 := by
    intro X
    rw [hJd.2.2.2.1 X, mul_eq_zero, or_iff_right (Units.ne_zero _)]
    exact hJ.2.1 _ (by rw [hdegadd, hκ, hdeg0, add_zero])
  have hsym : ∀ E : C.Dv, B.HDiv.deg E = (C.g : ℤ) - 1 → C.ℓ E = C.ℓ (Δ.K₀ - E) := by
    intro E hE
    have := hRR E
    rw [hE] at this
    omega
  have hA0 : Δ.K₀ - 2 • C.κ ∈ B.DegreeZeroDivisors Ω C.F := by
    show B.HDiv.deg (Δ.K₀ - 2 • C.κ) = 0
    rw [hdegsub, hdeg2, hyp194]; ring
  set a : T.M := i.symm ⟨_, hA0⟩ with ha_def
  have hia : (i a : C.Dv) = Δ.K₀ - 2 • C.κ := by rw [ha_def, AddEquiv.apply_symm_apply]
  have hinv : ∀ X, T.ϑ (X + a) = 0 ↔ T.ϑ X = 0 := by
    intro X
    obtain ⟨ε, hε⟩ := hT.o3
    have hneg : T.ϑ (-X) = 0 ↔ T.ϑ X = 0 := by
      rw [hε X, mul_eq_zero]
      have : ((ε : ℤ) : Ω) ≠ 0 := by
        rcases Int.units_eq_one_or ε with h | h <;> rw [h] <;> simp
      simp [this]
    rw [← hneg, hθ, hθ]
    have e1 : (C.κ + (i (X + a) : C.Dv)) = C.κ + (i X : C.Dv) + (Δ.K₀ - 2 • C.κ) := by
      rw [map_add, AddSubgroup.coe_add, hia]; abel
    have e2 : (C.κ + (i (-X) : C.Dv)) = Δ.K₀ - (C.κ + (i X : C.Dv) + (Δ.K₀ - 2 • C.κ)) := by
      rw [map_neg, AddSubgroup.coe_neg]; abel
    rw [e1, e2, ← hsym]
    rw [hdegadd, hdegadd, hdegsub, hdeg2, hyp194, hκ, hdeg0]; ring
  have ha : a ∈ T.Λ := hT.o9 a hinv
  have hAP : Δ.K₀ - 2 • C.κ ∈ B.Prin Ω C.F := by rw [← hia]; exact (hJd.2.2.2.2.1 a).mp ha
  obtain ⟨f, hf0, hfA⟩ := hAP
  have hℓA : C.ℓ (Δ.K₀ - 2 • C.κ) = C.ℓ 0 := by
    have := PadicSections.V.finrank_riemannRochSpace_eq_sub_principal hC.2.1 hf0 (Δ.K₀ - 2 • C.κ) hfA
    rw [sub_self] at this
    exact this
  have hℓ0 : C.ℓ 0 = 1 := by
    have := hRR 0
    rw [sub_zero, hK0ℓ] at this
    have h0 : B.HDiv.deg (0 : C.Dv) = 0 := map_zero (B.degHom Ω C.F)
    rw [h0] at this
    omega
  have hfin := hRR (2 • C.κ)
  rw [hℓA, hℓ0, hdeg2] at hfin
  have hg := hC.2.2.1
  push_cast at hfin
  omega

end PadicSections.G.Mv
