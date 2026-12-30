import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ClassRepresentatives.UniqueEffective
import Gln.AnabelianGeometry.Foundations.Curves.TorsionReduction.Reduction

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

open RiemannRochSpaceMembership₂ DivisorDegreeRank

theorem exists_principal_add_rational_support (hJ5 : J5) (hPc : GaloisActionFirstClause) (hAc : PlaceDivisorThirdStatement) (hRa : PlaceDivisorFifthStatement) {p : ℕ} {K k Ω : Type} [Field K]
    [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hUm : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (L L' : IntermediateField K Ω)
    (X : C.Dv) (hL : IsAlgClosedFiniteTrdeg L') (hLL' : L ≤ L') (hX : X ∈ B.DegreeZeroDivisors Ω C.F) (hfl : C.fl X ≤ L) :
    ∃ y ∈ B.Prin Ω C.F, (∀ V ∈ (X + y).support, C.IsRationalPointOver L' V) ∧
      ∀ N : ℤ, C.IsSpannedOverSubfield L (B.LSp (X + y + C.nInf N)) := by
  have : IsAlgClosed Ω := hUm.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hg : B.IsGenus Ω C.F C.g := hC.2.1
  have hX0 : X.deg = 0 := hX
  have hinf : B.HDiv.deg (Finsupp.single C.inf (1 : ℤ)) = 1 := divisor_deg_single_eq_coeff hF _ 1
  have hn : ∀ N : ℤ, (C.nInf N).deg = N := by
    intro N
    unfold Cv.nInf
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, divisor_deg_single_eq_coeff hF]
  have hgS : C.ℓ (X + C.nInf ((C.g : ℕ) : ℤ)) ≠ 0 := by
    have h := (hg.1 (X + C.nInf ((C.g : ℕ) : ℤ))).2
    rw [divisor_deg_add₁₁, hX0, hn] at h
    unfold Cv.ℓ; omega
  have hrS : C.ℓ (X + C.nInf (C.rX X)) ≠ 0 :=
    Nat.sInf_mem (⟨C.g, hgS⟩ : Set.Nonempty {r : ℕ | C.ℓ (X + C.nInf r) ≠ 0})
  have hstep := PadicSections.K.riemann_roch_one_point_step Ω C.F hF
  have hr1 : C.ℓ (X + C.nInf (C.rX X)) ≤ 1 := by
    by_cases h0 : C.rX X = 0
    · have e : X + C.nInf (C.rX X) = (X - Finsupp.single C.inf 1) + Finsupp.single C.inf 1 := by
        rw [h0]; simp [Cv.nInf]
      have hz : Module.finrank Ω (B.LSp (X - Finsupp.single C.inf 1)) = 0 :=
        finrank_riemannRochSpace_eq_zero_of_deg_neg₂ hF (by rw [divisor_deg_sub₁₀, hX0, hinf]; norm_num)
      have := hstep (X - Finsupp.single C.inf 1) C.inf
      unfold Cv.ℓ; rw [e]; omega
    · have hlt : C.rX X - 1 < C.rX X := by omega
      have hz : C.ℓ (X + C.nInf ((C.rX X - 1 : ℕ) : ℤ)) = 0 := by
        by_contra hne; exact Nat.notMem_of_lt_sInf hlt hne
      have e : X + C.nInf (C.rX X) =
          (X + C.nInf ((C.rX X - 1 : ℕ) : ℤ)) + Finsupp.single C.inf 1 := by
        have : ((C.rX X : ℕ) : ℤ) = ((C.rX X - 1 : ℕ) : ℤ) + 1 := by omega
        rw [this]; simp [Cv.nInf, add_smul, add_assoc]
      have := hstep (X + C.nInf ((C.rX X - 1 : ℕ) : ℤ)) C.inf
      unfold Cv.ℓ at hz ⊢; rw [e]; omega
  have hne : B.LSp (X + C.nInf (C.rX X)) ≠ ⊥ := by
    intro h; apply hrS; unfold Cv.ℓ; rw [h]; exact finrank_bot Ω C.F
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨Df, hDf⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1 f hf0
  have hl1 : C.ℓ (X + C.nInf (C.rX X)) = 1 := by omega
  have hspan : B.LSp (X + C.nInf (C.rX X)) = Submodule.span Ω {f} := by
    apply le_antisymm
    · intro w hw
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨f, hf⟩ : B.LSp (X + C.nInf (C.rX X)))
        (fun h => hf0 (congrArg Subtype.val h))).1 hl1 ⟨w, hw⟩
      have : c • f = w := congrArg Subtype.val hc
      rw [← this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f)
    · rw [Submodule.span_le]; simpa using hf
  have hD0 : Df ∈ B.DegreeZeroDivisors Ω C.F := PadicSections.K.deg_principal_eq_zero Ω C.F hF Df ⟨f, hf0, hDf⟩
  have hDfP : Df ∈ B.Prin Ω C.F := ⟨f, hf0, hDf⟩
  have hE0 : 0 ≤ X + C.nInf (C.rX X) + Df := by
    have := add_nonneg_of_mem_riemannRochSpace_of_isDivOf hF hf hDf; rwa [add_comm] at this
  have hinfL : C.IsRationalPointOver L' C.inf := infinityRationalBaseChange_of_coefficients laurentExpansion_Cf_holds p K k Ω hp hUm C hC L'
  have hA := hAc p K k Ω hp hUm C hC
  have h5 := hJ5 p K k Ω hp hUm C hC L' X Df hX hD0
  have h5' := hJ5 p K k Ω hp hUm C hC L' Df Df hD0 hD0
  have hflD : C.fl Df = ⊥ := (h5.2.1 Df hDfP).2
  have key : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L', σ c = c) →
      C.gs σ (X + C.nInf (C.rX X) + Df) = X + C.nInf (C.rX X) + Df := by
    intro σ hσ
    have hgX : C.gs σ X - X ∈ B.Prin Ω C.F := (h5.2.2.2.1 σ).2 fun a ha => hσ a (hLL' (hfl ha))
    have hgD : C.gs σ Df - Df ∈ B.Prin Ω C.F := (h5'.2.2.2.1 σ).2 fun a ha => by
      rw [hflD, IntermediateField.mem_bot] at ha
      obtain ⟨c, rfl⟩ := ha
      exact σ.commutes c
    have hgI : C.gs σ (C.nInf (C.rX X)) = C.nInf (C.rX X) := by
      change Finsupp.mapDomain (C.gp σ) _ = _
      refine mapDomain_eq_self_of_fixed_support (C.gp σ) _ fun V hV => ?_
      have hV' : V = C.inf := by
        unfold Cv.nInf at hV
        have := Finsupp.support_smul hV
        simpa using Finsupp.support_single_subset this
      rw [hV']
      exact (hA.2.2 σ).2.2 L' C.inf hinfL hσ
    have hadd : C.gs σ (X + C.nInf (C.rX X) + Df) =
        C.gs σ X + C.gs σ (C.nInf (C.rX X)) + C.gs σ Df := by
      change B.HDiv.push (C.lift σ) _ = B.HDiv.push (C.lift σ) _ + B.HDiv.push (C.lift σ) _ +
        B.HDiv.push (C.lift σ) _
      rw [map_add, map_add]
    refine effective_eq_add_div_of_sub_principal hF hf0 hspan hDf (divisor_push_nonneg _ hE0) ?_
    have e : C.gs σ (X + C.nInf (C.rX X) + Df) - (X + C.nInf (C.rX X) + Df) =
        (C.gs σ X - X) + (C.gs σ Df - Df) := by
      rw [hadd, hgI]; abel
    change C.gs σ (X + C.nInf (C.rX X) + Df) - (X + C.nInf (C.rX X) + Df) ∈ _
    rw [e]; exact add_mem hgX hgD
  have hsuppE : ∀ V ∈ (X + C.nInf (C.rX X) + Df).support, C.IsRationalPointOver L' V := by
    intro V hV
    have hsub : {W | ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L', σ c = c) ∧ C.gp σ V = W} ⊆
        ((X + C.nInf (C.rX X) + Df).support : Set C.CurvePlace₂) := by
      rintro W ⟨σ, hσ, rfl⟩
      rw [Finset.mem_coe, Finsupp.mem_support_iff, ← key σ hσ]
      change B.HDiv.push (C.lift σ) _ (B.HPlace.push (C.lift σ) V) ≠ 0
      rw [B.HDiv.push_apply]
      exact Finsupp.mem_support_iff.1 hV
    have hPcV := hPc p K k Ω hp hUm C hC L' V hL
    exact hPcV.1.1 (hPcV.2 ((Finset.finite_toSet _).subset hsub))
  obtain ⟨G, hG, hGpt, hGX⟩ := hRa p K k Ω hp hUm C hC L
  have hinfL0 : C.IsRationalPointOver L C.inf := infinityRationalBaseChange_of_coefficients laurentExpansion_Cf_holds p K k Ω hp hUm C hC L
  have hEG : X + C.nInf (C.rX X) + Df ∈ G := by
    refine (hGX X hX).2 hfl _ hE0 ?_
    have e : X + C.nInf (C.rX X) + Df - C.nInf (C.rX X) - X = Df := by abel
    rw [e]; exact hDfP
  have hIG : ∀ N : ℤ, C.nInf N ∈ G := fun N => by
    unfold Cv.nInf; exact zsmul_mem (hGpt C.inf hinfL0) N
  have hXG : X + Df ∈ G := by
    have e : X + Df = (X + C.nInf (C.rX X) + Df) - C.nInf (C.rX X) := by abel
    rw [e]; exact sub_mem hEG (hIG _)
  refine ⟨Df, hDfP, ?_, fun N => (hG _).1 hXG N⟩
  have e : X + Df = (X + C.nInf (C.rX X) + Df) - C.nInf (C.rX X) := by abel
  rw [e]
  intro V hV
  rcases Finset.mem_union.1 (Finsupp.support_sub hV) with h | h
  · exact hsuppE V h
  · have hV' : V = C.inf := by
      unfold Cv.nInf at h
      have := Finsupp.support_smul h
      simpa using Finsupp.support_single_subset this
    rw [hV']; exact hinfL

end PadicSections.G.ThetaVarieties
