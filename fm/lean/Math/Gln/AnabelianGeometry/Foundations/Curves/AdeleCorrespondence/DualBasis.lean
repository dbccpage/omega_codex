import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AdeleCorrespondence.OrthogonalImage

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section L

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem adelePairing_smul_right (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (ξ : C.CurvePlace₂ →₀ C.F) (c : Ω) (h : C.F) : Δ.pr ξ (c • h) = c * Δ.pr ξ h := by
  unfold CoordinateDerivation₂.pr Finsupp.sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  have := residue_smul_add hp hU hC Δ V c (ξ V * h) 0
  rw [add_zero, residue_zero₂ hp hU hC Δ, add_zero] at this
  show Δ.rs V (ξ V * (c • h)) = c * Δ.rs V (ξ V * h)
  rw [mul_smul_comm, this]

theorem adelePairing_sum_smul_right (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (ξ : C.CurvePlace₂ →₀ C.F) {ι : Type} (s : Finset ι) (a : ι → Ω) (h : ι → C.F) :
    Δ.pr ξ (∑ j ∈ s, a j • h j) = ∑ j ∈ s, a j * Δ.pr ξ (h j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := adelePairing_sub_right hp hU hC Δ ξ 0 0
    rw [sub_self, sub_self] at this; exact this
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, adelePairing_add_right hp hU hC Δ, ih,
      adelePairing_smul_right hp hU hC Δ]

theorem adelePairing_mem_k0 (hDe : DerivationStatementTwo) (hCa : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (ξ : C.CurvePlace₂ →₀ C.F) (hξ : IsRationalRepartition k C ξ) (h : C.F)
    (hh : h ∈ C.FunctionSubfieldOver (k0 K k Ω)) : Δ.pr ξ h ∈ k0 K k Ω := by
  unfold CoordinateDerivation₂.pr Finsupp.sum
  refine sum_mem fun V hV => ?_
  exact residue_mem_of_functionsOver hDe hCa hp hU hC Δ (k0 K k Ω) le_rfl V
    ((hξ V).2 (Finsupp.mem_support_iff.1 hV)) _ (mul_mem (hξ V).1 hh)

end L

theorem exists_regularForms_basis_dual_adeles (hDe : DerivationStatementTwo) (hCa : CartierOperatorStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → C.F) (ξs : ι → C.CurvePlace₂ →₀ C.F),
      (∀ i, b i ∈ Δ.FormsWithBoundedPoles 0 ∧ b i ∈ C.FunctionSubfieldOver (k0 K k Ω)) ∧ LinearIndependent Ω b ∧
      Submodule.span Ω (Set.range b) = Δ.FormsWithBoundedPoles 0 ∧ (∀ i, IsRationalRepartition k C (ξs i)) ∧
      ∀ i j, Δ.pr (ξs i) (b j) = if i = j then 1 else 0 := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hfd : FiniteDimensional Ω (Δ.FormsWithBoundedPoles 0) := by
    have := (hC.2.1.1 (Δ.K₀ + 0)).1; exact this
  have hK₀ := ((hDe p K k Ω hp hU C hC Δ).2.2.2 (k0 K k Ω)).1
  have hspan : Δ.FormsWithBoundedPoles 0 = Submodule.span Ω ((Δ.FormsWithBoundedPoles 0 : Set C.F) ∩ C.FunctionSubfieldOver (k0 K k Ω)) := by
    have := hK₀ 0
    unfold Cv.IsSpannedOverSubfield at this
    simpa [Cv.nInf, CoordinateDerivation₂.FormsWithBoundedPoles] using this
  set S' : Set (Δ.FormsWithBoundedPoles 0) := {x | (x : C.F) ∈ C.FunctionSubfieldOver (k0 K k Ω)} with hS'
  have hS'top : Submodule.span Ω S' = ⊤ := by
    apply Submodule.map_injective_of_injective (Δ.FormsWithBoundedPoles 0).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    conv_rhs => rw [hspan]
    congr 1
    ext x
    simp only [Set.mem_image, hS', Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe,
      Submodule.subtype_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1⟩, h2, rfl⟩
  obtain ⟨t, htS, htspan, htli⟩ := exists_linearIndependent Ω S'
  have htfin : t.Finite := htli.setFinite
  have : Fintype t := htfin.fintype
  set b : t → C.F := fun x => ((x : Δ.FormsWithBoundedPoles 0) : C.F) with hb
  have hbli : LinearIndependent Ω b :=
    htli.map' (Δ.FormsWithBoundedPoles 0).subtype (Submodule.ker_subtype _)
  have hbspan : Submodule.span Ω (Set.range b) = Δ.FormsWithBoundedPoles 0 := by
    have e : Set.range b = (Δ.FormsWithBoundedPoles 0).subtype '' t := by
      ext x; simp [hb, Set.mem_image]
    rw [e, ← Submodule.map_span, htspan, hS'top, Submodule.map_top, Submodule.range_subtype]
  have hbmem : ∀ i, b i ∈ Δ.FormsWithBoundedPoles 0 ∧ b i ∈ C.FunctionSubfieldOver (k0 K k Ω) := fun i => ⟨(i : Δ.FormsWithBoundedPoles 0).2, htS i.2⟩
  let M : Submodule (k0 K k Ω) (t → k0 K k Ω) :=
    { carrier := {v | ∃ ξ : C.CurvePlace₂ →₀ C.F, IsRationalRepartition k C ξ ∧ ∀ j, Δ.pr ξ (b j) = (v j : Ω)}
      zero_mem' := ⟨0, fun V => ⟨by simp, fun h => absurd rfl h⟩, fun j => by simp [CoordinateDerivation₂.pr]⟩
      add_mem' := by
        rintro v w ⟨ξ, hξ, hv⟩ ⟨ξ', hξ', hw⟩
        refine ⟨ξ + ξ', ?_, fun j => ?_⟩
        · have := xk_smul_add_smul 1 1 (one_mem _) (one_mem _) ξ ξ' hξ hξ'
          simpa using this
        · rw [adelePairing_add_left hp hU hC Δ, hv, hw]; simp
      smul_mem' := by
        rintro c v ⟨ξ, hξ, hv⟩
        refine ⟨(c : Ω) • ξ, ?_, fun j => ?_⟩
        · have := xk_smul_add_smul (c : Ω) 0 c.2 (zero_mem _) ξ 0 hξ
            (fun V => ⟨by simp, fun h => absurd rfl h⟩)
          simpa using this
        · rw [adelePairing_smul_left hp hU hC Δ, hv]; simp }
  have hMtop : M = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hfk⟩ := Submodule.exists_le_ker_of_lt_top M (lt_top_iff_ne_top.2 hne)
    set c : t → Ω := fun j => (f (Pi.single j 1) : Ω) with hc
    have hall : ∀ ξ, IsRationalRepartition k C ξ → Δ.pr ξ (∑ j, c j • b j) = 0 := by
      intro ξ hξ
      have hk : ∀ j, Δ.pr ξ (b j) ∈ k0 K k Ω := fun j =>
        adelePairing_mem_k0 hDe hCa hp hU hC Δ ξ hξ _ (hbmem j).2
      have hm : (fun j => (⟨Δ.pr ξ (b j), hk j⟩ : k0 K k Ω)) ∈ M := ⟨ξ, hξ, fun j => rfl⟩
      have h0 := hfk hm
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ f] at h0
      have h1 := congrArg (fun z : k0 K k Ω => (z : Ω)) h0
      simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, smul_eq_mul,
        IntermediateField.coe_zero] at h1
      have hsing : ∀ j : t, (fun i => if j = i then (1 : k0 K k Ω) else 0) = Pi.single j 1 := by
        intro j; ext i; simp [Pi.single_apply, eq_comm]
      rw [adelePairing_sum_smul_right hp hU hC Δ ξ Finset.univ c b, ← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hc]
      rw [hsing j, mul_comm]
      rfl
    have hz : ∑ j, c j • b j = 0 :=
      rationalPairingsSeparateForms_of_cartier hCa p K k Ω hp hU C hC Δ _
        (sum_mem fun j _ => Submodule.smul_mem _ _ (hbmem j).1) hall
    have hc0 := Fintype.linearIndependent_iff.1 hbli c hz
    apply hf0
    refine LinearMap.pi_ext (fun j x => ?_)
    have e : (Pi.single j x : t → k0 K k Ω) = x • Pi.single j 1 := by
      ext i; by_cases h : i = j
      · subst h; simp
      · simp [Pi.single_apply, h]
    have h1 : f (Pi.single j 1) = 0 := Subtype.ext (hc0 j)
    rw [e, f.map_smul, h1, smul_zero, LinearMap.zero_apply]
  have hdual : ∀ i, ∃ ξ, IsRationalRepartition k C ξ ∧ ∀ j, Δ.pr ξ (b j) = if i = j then 1 else 0 := by
    intro i
    have hm : (Pi.single i 1 : t → k0 K k Ω) ∈ M := by rw [hMtop]; trivial
    obtain ⟨ξ, hξ, hv⟩ := hm
    refine ⟨ξ, hξ, fun j => ?_⟩
    rw [hv]
    by_cases h : i = j
    · subst h; simp
    · simp [Pi.single_apply, Ne.symm h, h]
  choose ξs hξs hξsd using hdual
  exact ⟨t, inferInstance, b, ξs, hbmem, hbli, hbspan, hξs, fun i j => by convert hξsd i j⟩

end PadicSections.G.Mv
