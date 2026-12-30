import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.Statement
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.NegativeDegree

noncomputable section

open Classical
open scoped Pointwise

namespace PadicSections.G.ThetaVarieties

open RiemannRochSpaceMembership₂ DivisorDegreeRank

theorem supportRationality_riemannRochSpace_holds : JsU := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C hC X hX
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
  have hrg : C.rX X ≤ C.g := Nat.sInf_le hgS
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
  have hD0 : Df.deg = 0 := PadicSections.K.deg_principal_eq_zero Ω C.F hF Df ⟨f, hf0, hDf⟩
  refine ⟨Df, ⟨f, hf0, hDf⟩, X + C.nInf (C.rX X) + Df, C.rX X, ?_, ?_, hrg, ?_, ?_⟩
  · have := add_nonneg_of_mem_riemannRochSpace_of_isDivOf hF hf hDf; rwa [add_comm] at this
  · rw [divisor_deg_add₁₁, divisor_deg_add₁₁, hX0, hn, hD0]; ring
  · abel
  · show B.LSp (X + C.nInf (C.rX X)) * B.LSp (C.nInf (3 * (C.g : ℤ) - C.rX X) - X) = _
    rw [hspan, ← Submodule.span_eq (B.LSp (C.nInf (3 * (C.g : ℤ) - C.rX X) - X)),
      Submodule.span_mul_span]
    have key : ∀ h : C.F, B.InL (C.nInf (3 * (C.g : ℤ)) - (X + C.nInf (C.rX X) + Df)) (f * h) ↔
        B.InL (C.nInf (3 * (C.g : ℤ) - C.rX X) - X) h := by
      intro h
      rw [inL_mul_iff_inL_add_of_isDivOf hDf]
      have e : C.nInf (3 * (C.g : ℤ)) - (X + C.nInf (C.rX X) + Df) + Df =
          C.nInf (3 * (C.g : ℤ) - C.rX X) - X := by
        simp only [Cv.nInf, sub_smul]; abel
      rw [e]
    have hset : ({f} : Set C.F) * (B.LSp (C.nInf (3 * (C.g : ℤ) - C.rX X) - X) : Set C.F) =
        (B.LSp (C.nInf (3 * (C.g : ℤ)) - (X + C.nInf (C.rX X) + Df)) : Set C.F) := by
      ext x
      simp only [Set.singleton_mul, Set.mem_image, SetLike.mem_coe]
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact mem_riemannRochSpace_iff_inL₅.2 ((key h).2 (mem_riemannRochSpace_iff_inL₅.1 hh))
      · intro hx
        refine ⟨f⁻¹ * x, mem_riemannRochSpace_iff_inL₅.2 ((key _).1 ?_), ?_⟩
        · rw [← mul_assoc, mul_inv_cancel₀ hf0, one_mul]; exact mem_riemannRochSpace_iff_inL₅.1 hx
        · rw [← mul_assoc, mul_inv_cancel₀ hf0, one_mul]
    rw [hset, Submodule.span_eq]

end PadicSections.G.ThetaVarieties
