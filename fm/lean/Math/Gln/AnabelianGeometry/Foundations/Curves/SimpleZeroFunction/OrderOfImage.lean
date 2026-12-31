import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SimpleZeroFunction.RestrictedEmbedding
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (IsPrincipalDivisorOf)
namespace GaloisActionOnValues
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem mem_push (s : ConstantPreservingAut₃ Ω F) (V : HPlace Ω F) (x : F) :
    x ∈ (HPlace.push s V).1 ↔ s.σ.symm x ∈ V.1 := Iff.rfl

theorem push_congr {s t : ConstantPreservingAut₃ Ω F} (h : ∀ x, s.σ x = t.σ x) (V : HPlace Ω F) :
    HPlace.push s V = HPlace.push t V := by
  apply Subtype.ext; ext x
  rw [mem_push, mem_push]
  have : s.σ.symm x = t.σ.symm x := by
    apply s.σ.injective; rw [RingEquiv.apply_symm_apply, h, RingEquiv.apply_symm_apply]
  rw [this]

theorem push_comp {s u w : ConstantPreservingAut₃ Ω F} (hs : ∀ f, s.σ f = u.σ (w.σ f)) (V : HPlace Ω F) :
    HPlace.push s V = HPlace.push u (HPlace.push w V) := by
  apply Subtype.ext; ext x
  rw [mem_push, mem_push, mem_push]
  have : s.σ.symm x = w.σ.symm (u.σ.symm x) := by
    apply s.σ.injective; rw [RingEquiv.apply_symm_apply, hs]; simp
  rw [this]

theorem push_id {s : ConstantPreservingAut₃ Ω F} (hs : ∀ f, s.σ f = f) (V : HPlace Ω F) : HPlace.push s V = V := by
  apply Subtype.ext; ext x
  rw [mem_push]
  have : s.σ.symm x = x := by apply s.σ.injective; rw [RingEquiv.apply_symm_apply, hs]
  rw [this]

theorem unif_val {V : HPlace Ω F} {t t' : F} (ht : IsUnif V t) (ht' : IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem stab {Q : HPlace Ω F} {f0 : F} {E0 : HDiv Ω F} (hu : ∀ V : HPlace Ω F, ∃ t, IsUnif V t)
    (hf : IsPrincipalDivisorOf f0 E0) (hQ : E0 Q < 0) (hV : ∀ V, V ≠ Q → 0 ≤ E0 V) (s : ConstantPreservingAut₃ Ω F) (hs : s.σ f0 = f0) :
    HPlace.push s Q = Q := by
  by_contra hne
  obtain ⟨t, ht⟩ := hu (HPlace.push s Q)
  have h1 : f0 ∈ (HPlace.push s Q).1 := by
    rw [← ValuationSubring.valuation_le_one_iff, hf.2 _ t ht]
    have := (valuation_zpow_le_zpow_iff_of_isUnif₂ ht (E0 (HPlace.push s Q)) 0).2 (hV _ hne)
    simpa using this
  rw [mem_push] at h1
  have h2 : s.σ.symm f0 = f0 := by apply s.σ.injective; rw [RingEquiv.apply_symm_apply, hs]
  rw [h2] at h1
  obtain ⟨π, hπ⟩ := hu Q
  rw [← ValuationSubring.valuation_le_one_iff, hf.2 Q π hπ] at h1
  have := (valuation_zpow_le_zpow_iff_of_isUnif₂ hπ (E0 Q) 0).1 (by simpa using h1)
  omega

theorem exists_function_single_pole [IsAlgClosed Ω] (hF : IsFunField Ω F) (Q : HPlace Ω F) :
    ∃ f0 E0, IsPrincipalDivisorOf f0 E0 ∧ E0 Q < 0 ∧ ∀ V, V ≠ Q → 0 ≤ E0 V := by
  obtain ⟨-, -, -, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base Ω F hF
  obtain ⟨g, -, hsec⟩ := riemannRoch_exists_section_basePointFree hF
  set D : HDiv Ω F := Finsupp.single Q ((2 * g + 1 : ℕ) : ℤ) with hD
  have hdeg : 2 * (g : ℤ) ≤ D.deg := by
    rw [hD, divisor_deg_single₃, hdeg1]; push_cast; omega
  obtain ⟨f, E, hfE, hpos, hzero⟩ := hsec D hdeg Q
  refine ⟨f, E, hfE, ?_, fun V hV => ?_⟩
  · have := hzero; rw [Finsupp.add_apply, hD, Finsupp.single_eq_same] at this; omega
  · have := hpos V
    rw [Finsupp.add_apply, hD, Finsupp.single_apply, if_neg (Ne.symm hV), Finsupp.coe_zero, Pi.zero_apply] at this
    omega

theorem mkf [IsAlgClosed Ω] (hF : IsFunField Ω F) (Q : HPlace Ω F) (O : Finset (HPlace Ω F)) (hQ : Q ∉ O) :
    ∃ f E, IsPrincipalDivisorOf f E ∧ E Q = 1 ∧ ∀ V ∈ O, 2 ≤ E V := by
  obtain ⟨-, -, -, -, hinf, hdeg1, -⟩ := PadicSections.V.CBaseT_base Ω F hF
  obtain ⟨g, -, hsec⟩ := riemannRoch_exists_section_basePointFree hF
  obtain ⟨P0, hP0⟩ := Infinite.exists_notMem_finset (insert Q O)
  have hP0Q : P0 ≠ Q := fun h => hP0 (h ▸ Finset.mem_insert_self _ _)
  have hP0O : P0 ∉ O := fun h => hP0 (Finset.mem_insert_of_mem h)
  set N : ℕ := 2 * g + 1 + 2 * O.card with hN
  set D : HDiv Ω F := Finsupp.single P0 (N : ℤ) - ∑ V ∈ O, Finsupp.single V 2 - Finsupp.single Q 1 with hD
  have hdeg : 2 * (g : ℤ) ≤ D.deg := by
    simp only [hD, divisor_deg_sub₄, SimpleZeroInterpolation.deg_sum, divisor_deg_single₃, hdeg1, Finset.sum_const, hN]
    push_cast
    simp
    omega
  obtain ⟨f, E, hfE, hpos, hzero⟩ := hsec D hdeg Q
  have hsumQ : (∑ V ∈ O, Finsupp.single V (2 : ℤ)) Q = 0 := by
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun V hV => by
      rw [Finsupp.single_apply, if_neg (fun h : V = Q => hQ (h ▸ hV))]
  have hDQ : D Q = -1 := by
    rw [hD, Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.single_apply, if_neg hP0Q, hsumQ,
      Finsupp.single_eq_same]; simp
  refine ⟨f, E, hfE, ?_, fun V hV => ?_⟩
  · have := hzero; rw [Finsupp.add_apply, hDQ] at this; omega
  · have hVP : V ≠ P0 := fun h => hP0O (h ▸ hV)
    have hVQ : V ≠ Q := fun h => hQ (h ▸ hV)
    have hsV : (∑ V' ∈ O, Finsupp.single V' (2 : ℤ)) V = 2 := by
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single V
        (fun V' _ h => by rw [Finsupp.single_apply, if_neg h]) (fun h => absurd hV h),
        Finsupp.single_eq_same]
    have hDV : D V = -2 := by
      rw [hD, Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hVP), hsV,
        Finsupp.single_apply, if_neg (Ne.symm hVQ)]; simp
    have := hpos V
    rw [Finsupp.add_apply, hDV, Finsupp.coe_zero, Pi.zero_apply] at this
    omega

theorem term_one {V : HPlace Ω F} (s : ConstantPreservingAut₃ Ω F) {f : F} {E : HDiv Ω F} (hf : IsPrincipalDivisorOf f E) (hE : E V = 1)
    {π : F} (hπ : IsUnif (HPlace.push s V) π) :
    (HPlace.push s V).1.valuation (s.σ f) = (HPlace.push s V).1.valuation π := by
  have e : π = s.σ (s.σ.symm π) := by simp
  rw [e, HPlace.push_eq_iff, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply,
    hf.2 V _ (IsUnif.of_push s V hπ), hE, zpow_one]

theorem term_two {V : HPlace Ω F} (s : ConstantPreservingAut₃ Ω F) {f : F} {E : HDiv Ω F} (hf : IsPrincipalDivisorOf f E) (hE : 2 ≤ E V)
    {π : F} (hπ : IsUnif (HPlace.push s V) π) :
    (HPlace.push s V).1.valuation (s.σ f) ≤ (HPlace.push s V).1.valuation (π ^ 2) := by
  have e : π ^ 2 = s.σ ((s.σ.symm π) ^ 2) := by simp
  have ht := IsUnif.of_push s V hπ
  rw [e, HPlace.push_le_iff, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, hf.2 V _ ht, map_pow]
  have := (valuation_zpow_le_zpow_iff_of_isUnif₂ ht (E V) 2).2 hE
  simpa using this

end GaloisActionOnValues
end PadicSections.G.LocalCurveModels
