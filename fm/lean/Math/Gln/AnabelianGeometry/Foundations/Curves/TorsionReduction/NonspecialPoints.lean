import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionReduction.Clauses
import Gln.AnabelianGeometry.Foundations.Curves.TorsionReduction.DivisorsTorsionFree
import Gln.AnabelianGeometry.Foundations.Curves.ClassRepresentatives.UniqueEffective
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

open RiemannRochSpaceMembership₂ DivisorDegreeRank

theorem deg_EP_eq_genus {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (C : Cv K Ω) (hF : B.IsFunField Ω C.F) (R : Fin C.g → C.CurvePlace₂) : (C.PlaceSumDivisor₂ R).deg = C.g := by
  show B.degHom Ω C.F (∑ j, Finsupp.single (R j) 1) = C.g
  rw [map_sum]
  have : ∀ V : C.CurvePlace₂, B.degHom Ω C.F (Finsupp.single V 1) = 1 := fun V =>
    divisor_deg_single_eq_coeff hF V 1
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem divisor_eq_zero_of_nonneg_of_deg_eq_zero₅ {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsAlgClosed Ω]
    (hF : B.IsFunField Ω F) {D : B.HDiv Ω F} (hD : 0 ≤ D) (hd : D.deg = 0) : D = 0 := by
  rw [divisor_deg_eq_sum_coeff hF] at hd
  unfold Finsupp.sum at hd
  ext x
  by_contra hx
  have hxs : x ∈ D.support := Finsupp.mem_support_iff.2 hx
  exact hx ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hD i)).1 hd x hxs)

theorem existsNonspecialRationalPoints_of (hAv : PlaceDivisorSixthStatement) : ExistsNonspecialRationalPoints := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C hC
  have hΩ : IsAlgClosed Ω := hUm.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hg : B.IsGenus Ω C.F C.g := hC.2.1
  obtain ⟨W, hWd, hRR⟩ := PadicSections.G.RiemannRochInterpolation.canon hF hg
  have hl0 : Module.finrank Ω (B.LSp (0 : C.Dv)) = 1 := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.2.1
  have hW : C.ℓ W = C.g := by
    have := hRR W
    rw [sub_self, hl0, hWd] at this
    unfold Cv.ℓ; push_cast at this; omega
  obtain ⟨Q, hQi, hQp, hQl⟩ := hAv p K k Ω hp hUm C hC {W} ∅
  have h0 := hQl W (Finset.mem_singleton_self W) C.g
  rw [hW, Nat.sub_self] at h0
  refine ⟨fun j => Q j, fun a b h => Fin.ext (hQi h), fun j => (hQp j).1, ?_⟩
  have hE : C.PlaceSumDivisor₂ (fun j : Fin C.g => Q j) = ∑ i ∈ Finset.range C.g, C.pnt (Q i) := by
    unfold Cv.PlaceSumDivisor₂ Cv.pnt
    exact Fin.sum_univ_eq_sum_range (fun i => Finsupp.single (Q i) (1 : ℤ)) C.g
  rw [← hE] at h0
  have := hRR (C.PlaceSumDivisor₂ fun j : Fin C.g => Q j)
  unfold Cv.ℓ at h0
  rw [h0, deg_EP_eq_genus C hF] at this
  unfold Cv.ℓ; push_cast at this; omega

theorem torsionReductionClause_of (hJ8 : J8) (hJ8L : J8L) : TorsionReductionClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C hC s u rd rp P A hs0 hRj hPi hPt hPl hA hmd
  have hΩ : IsAlgClosed Ω := hUm.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hg : B.IsGenus Ω C.F C.g := hC.2.1
  have h8 := hJ8 p K k Ω hp hUm C hC s u rd rp hs0 hRj
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hUm).1
  have hP0 : ∀ j, rp (P j) = P j := fun j => h8.2.1 _ (P j) hs0 hk0 (hPt j)
  have hA0 : A.deg = 0 := hA
  have hl : C.ℓ (A + C.PlaceSumDivisor₂ P) ≠ 0 := by
    have := (hg.1 (A + C.PlaceSumDivisor₂ P)).2
    rw [divisor_deg_add₁₁, hA0, deg_EP_eq_genus C hF] at this
    unfold Cv.ℓ; omega
  have hne : B.LSp (A + C.PlaceSumDivisor₂ P) ≠ ⊥ := by
    intro h; apply hl; unfold Cv.ℓ; rw [h]; exact finrank_bot Ω C.F
  obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨De, hDe⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1 e he0
  have hDeP : De ∈ B.Prin Ω C.F := ⟨e, he0, hDe⟩
  have hDe0 : De.deg = 0 := PadicSections.K.deg_principal_eq_zero Ω C.F hF De hDeP
  have hE0 : 0 ≤ A + C.PlaceSumDivisor₂ P + De := by
    have := add_nonneg_of_mem_riemannRochSpace_of_isDivOf hF he hDe; rwa [add_comm] at this
  have hmdE : Finsupp.mapDomain rp (A + C.PlaceSumDivisor₂ P + De) = C.PlaceSumDivisor₂ P + Finsupp.mapDomain rp De := by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, hmd, mapDomain_EP_eq_of_apply_eq C rp P P hP0, zero_add]
  have hmdDe : Finsupp.mapDomain rp De ∈ B.Prin Ω C.F :=
    (hJ8L p K k Ω hp hUm C hC s u rd rp hs0 hRj).1 De hDeP
  have hmdE0 : 0 ≤ Finsupp.mapDomain rp (A + C.PlaceSumDivisor₂ P + De) := by
    show 0 ≤ (A + C.PlaceSumDivisor₂ P + De).sum fun a b => Finsupp.single (rp a) b
    exact Finset.sum_nonneg fun a _ => Finsupp.single_nonneg.2 (hE0 a)
  have h1L : (1 : C.F) ∈ B.LSp (C.PlaceSumDivisor₂ P) := by
    have := mem_of_eff (isDivOf_algebraMap_zero₈ (F := C.F) (1 : Ω) one_ne_zero)
      (D := C.PlaceSumDivisor₂ P) (by rw [zero_add]; exact EP_nonneg₂ C P)
    rwa [map_one] at this
  have hspan : B.LSp (C.PlaceSumDivisor₂ P) = Submodule.span Ω {1} := by
    apply le_antisymm
    · intro w hw
      obtain ⟨c, rfl⟩ := mem_range_algebraMap_of_ell_eq_one C hF (EP_nonneg₂ C P) hPl hw
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)
    · rw [Submodule.span_le]; simpa using h1L
  have hD1 : B.IsDivOf Ω C.F (1 : C.F) 0 := by
    simpa using isDivOf_algebraMap_zero₈ (F := C.F) (1 : Ω) one_ne_zero
  have huq := effective_eq_add_div_of_sub_principal hF one_ne_zero hspan hD1 hmdE0 (by rw [hmdE, add_zero]; simpa using hmdDe)
  rw [add_zero] at huq
  have hex : ∀ j, ∃ x ∈ (A + C.PlaceSumDivisor₂ P + De).support, rp x = P j := by
    intro j
    have : P j ∈ (Finsupp.mapDomain rp (A + C.PlaceSumDivisor₂ P + De)).support := by
      rw [huq, Finsupp.mem_support_iff, EP_apply_eq_ite C P (P j) j (fun i hi => hPi hi), if_pos rfl]
      exact one_ne_zero
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support this)
    exact ⟨x, hx, hxe⟩
  choose Q hQs hQ using hex
  refine ⟨Q, hQ, ?_⟩
  have hQi : Function.Injective Q := fun a b h => hPi (by rw [← hQ a, ← hQ b, h])
  have hge : ∀ x, C.PlaceSumDivisor₂ Q x ≤ (A + C.PlaceSumDivisor₂ P + De) x := by
    intro x
    by_cases hx : ∃ j, Q j = x
    · obtain ⟨j, rfl⟩ := hx
      rw [EP_apply_eq_ite C Q (Q j) j (fun i hi => hQi hi), if_pos rfl]
      have h1 := Finsupp.mem_support_iff.1 (hQs j)
      have h2 := hE0 (Q j)
      simp only [Finsupp.coe_zero, Pi.zero_apply] at h2
      omega
    · push Not at hx
      rw [tupleDivisor_apply_eq_zero_of_forall_ne C Q x hx]; exact hE0 x
  have hz : A + C.PlaceSumDivisor₂ P + De - C.PlaceSumDivisor₂ Q = 0 := by
    apply divisor_eq_zero_of_nonneg_of_deg_eq_zero₅ hF
    · intro x
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply]
      linarith [hge x]
    · rw [divisor_deg_sub₁₀, divisor_deg_add₁₁, divisor_deg_add₁₁, hA0, hDe0,
        deg_EP_eq_genus C hF, deg_EP_eq_genus C hF]; ring
  have e : A + C.PlaceSumDivisor₂ P - C.PlaceSumDivisor₂ Q = -De := by
    have : A + C.PlaceSumDivisor₂ P - C.PlaceSumDivisor₂ Q = (A + C.PlaceSumDivisor₂ P + De - C.PlaceSumDivisor₂ Q) - De := by abel
    rw [this, hz, zero_sub]
  rw [e]; exact neg_mem hDeP

end PadicSections.G.ThetaVarieties
