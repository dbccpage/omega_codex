import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AdeleCorrespondence.DualBasis

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section L

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem adelePairing_zero_left {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (h : C.F) : Δ.pr 0 h = 0 := by
  unfold CoordinateDerivation₂.pr; simp

theorem adelePairing_sum_smul_left (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) {ι : Type} (s : Finset ι) (a : ι → Ω) (ξs : ι → C.CurvePlace₂ →₀ C.F) (h : C.F) :
    Δ.pr (∑ j ∈ s, a j • ξs j) h = ∑ j ∈ s, a j * Δ.pr (ξs j) h := by
  induction s using Finset.induction_on with
  | empty => simp [adelePairing_zero_left]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, adelePairing_add_left hp hU hC Δ,
      adelePairing_smul_left hp hU hC Δ, ih]

end L

theorem existsLinearPairingAdjoint_of_premises (hDe : DerivationStatementTwo) (hCa : CartierOperatorStatement) (hLeR : LocalEquationAuxiliaryC) (hRs : ResidueStatement) (hVx : LocalEquationAuxiliaryA) :
    ExistsLinearPairingAdjoint := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hPg X hX
  obtain ⟨ι, hι, b, ξs, hbmem, hbli, hbspan, hξs, hdual⟩ := exists_regularForms_basis_dual_adeles hDe hCa hp hU hC Δ
  have hP := residuePairingSpecialization_of_localEquation hLeR hDe hCa
  have hζs : ∀ i, ∃ ζ, PhR k p Δ Δ' P X (ξs i) ζ := fun i =>
    hP p K k Ω hp hU C hC Δ C' hC' Δ' P hPg X (ξs i) hX (hξs i)
  choose ζs hζs using hζs
  let B : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0 :=
    { toFun := fun η => ⟨∑ i, Δ'.pr (ζs i) η • b i,
        sum_mem fun i _ => Submodule.smul_mem _ _ (hbmem i).1⟩
      map_add' := by
        intro η η'
        apply Subtype.ext
        simp only [Submodule.coe_add, adelePairing_add_right hp hU hC' Δ', add_smul,
          Finset.sum_add_distrib]
      map_smul' := by
        intro c η
        apply Subtype.ext
        simp only [Submodule.coe_smul, adelePairing_smul_right hp hU hC' Δ', mul_smul, RingHom.id_apply,
          Finset.smul_sum] }
  refine ⟨B, fun ξ hξ => ?_⟩
  have hck : ∀ j, Δ.pr ξ (b j) ∈ k0 K k Ω := fun j =>
    adelePairing_mem_k0 hDe hCa hp hU hC Δ ξ hξ _ (hbmem j).2
  set c : ι → Ω := fun j => Δ.pr ξ (b j) with hc
  have hcomb : ∀ (a : ι → Ω), (∀ j, a j ∈ k0 K k Ω) → ∀ s : Finset ι,
      IsRationalRepartition k C (∑ j ∈ s, a j • ξs j) ∧
        PhR k p Δ Δ' P X (∑ j ∈ s, a j • ξs j) (∑ j ∈ s, a j • ζs j) := by
    intro a ha s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨fun V => ⟨by simp, fun h => absurd rfl h⟩, fun U => by simp, fun U hU => by simp at hU,
        fun s u rd rp u' rd' rp' _ _ _ f Df Y' _ _ _ => ?_⟩
      rw [adelePairing_zero_left, Finsupp.coe_zero, Pi.zero_apply,
        PlaceValueLinearity.value_eq_of_valuation_sub_lt_one₃ C' P 0 0 (by simp), sub_zero]
      exact zero_mem _
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      have e1 := xk_smul_add_smul (a j) 1 (ha j) (one_mem _) (ξs j) _ (hξs j) ih.1
      have e2 := adeleCorrespondence_smul_add_smul hDe hCa hLeR hp hU hC Δ hC' Δ' P hPg X hX (a j) 1 (ha j) (one_mem _)
        (ξs j) _ (ζs j) _ (hξs j) ih.1 (hζs j) ih.2
      simp only [one_smul] at e1 e2
      exact ⟨e1, e2⟩
  have hnc : ∀ j, -c j ∈ k0 K k Ω := fun j => neg_mem (hck j)
  obtain ⟨hxkS, hphS⟩ := hcomb (fun j => -c j) hnc Finset.univ
  set ξ' := ξ + ∑ j, (-c j) • ξs j with hξ'
  have hxk' : IsRationalRepartition k C ξ' := by
    have := xk_smul_add_smul 1 1 (one_mem _) (one_mem _) ξ _ hξ hxkS
    simp only [one_smul] at this
    exact this
  have hperp : ∀ h ∈ Δ.FormsWithBoundedPoles 0, Δ.pr ξ' h = 0 := by
    intro h hh
    rw [← hbspan] at hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [hξ', adelePairing_add_left hp hU hC Δ, adelePairing_sum_smul_left hp hU hC Δ]
      simp only [hdual]
      simp [hc]
    | zero =>
      have := adelePairing_sub_right hp hU hC Δ ξ' 0 0
      rw [sub_self, sub_self] at this; exact this
    | add x y _ _ hx hy => rw [adelePairing_add_right hp hU hC Δ, hx, hy, add_zero]
    | smul a x _ hx => rw [adelePairing_smul_right hp hU hC Δ, hx, mul_zero]
  obtain ⟨ζ', hζ', hζ'0⟩ := exists_orthogonal_image_adele_of_orthogonal hDe hCa hRs hVx hp hU hC Δ hC' Δ' P hPg X hX ξ' hxk' hperp
  obtain ⟨hxkC, hphC⟩ := hcomb c hck Finset.univ
  have hsum := adeleCorrespondence_smul_add_smul hDe hCa hLeR hp hU hC Δ hC' Δ' P hPg X hX 1 1 (one_mem _)
    (one_mem _) ξ' _ ζ' _ hxk' hxkC hζ' hphC
  simp only [one_smul] at hsum
  have hξe : ξ' + ∑ j, c j • ξs j = ξ := by
    rw [hξ']
    simp only [neg_smul, Finset.sum_neg_distrib]
    abel
  rw [hξe] at hsum
  refine ⟨ζ' + ∑ j, c j • ζs j, hsum, fun η => ?_⟩
  rw [adelePairing_add_left hp hU hC' Δ', hζ'0 η, zero_add, adelePairing_sum_smul_left hp hU hC' Δ']
  show _ = Δ.pr ξ (∑ i, Δ'.pr (ζs i) η • b i)
  rw [adelePairing_sum_smul_right hp hU hC Δ ξ Finset.univ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hc, mul_comm]

theorem adeleCorrespondence_of_residue_of_cartier (hLeR : LocalEquationAuxiliaryC) (hRs : ResidueStatement) (hVx : LocalEquationAuxiliaryA) (hDe : DerivationStatementTwo) (hCa : CartierOperatorStatement) : SrB :=
  adeleCorrespondence_of_cartier_of_pairingAdjoint hCa hLeR (existsLinearPairingAdjoint_of_premises hDe hCa hLeR hRs hVx)

end PadicSections.G.Mv
