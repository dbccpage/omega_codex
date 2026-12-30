import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoFixedPlaces.FiniteOrbits
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoFixedPlaces.Transcendence
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoFixedPlaces.PlacesStatement

noncomputable section

namespace PadicSections
namespace G
namespace KloostermanFixedPlaceCount

open PadicSections.B PadicSections.O Polynomial PlaceResidueConstants

theorem main (hPl : KloostermanCurvePlaces) : KloostermanFixedPlaces := by
  intro F _ _ _ hF a₀ ha₀ Y₀ _ _ z₀ y₀ κ₀ hP s hs m hm h
  refine ⟨KloostermanPlaceAction.orbits hP hs m h, ?_⟩
  have hchK : CharP (AlgebraicClosure F) 2 :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective 2
  have hq2 : 2 ≤ Fintype.card F := by rw [hF]; norm_num
  have hz0 : z₀ ≠ 0 := hP.2.2.1
  have heq := hP.2.2.2.1
  have hgen := hP.2.2.2.2.1
  set c : AlgebraicClosure F := algebraMap F (AlgebraicClosure F) a₀ with hcdef
  have hc : c ≠ 0 := by simp [hcdef, ha₀]
  have hz := KloostermanFixedPlaceAux.trans hP.1 21 c heq hgen
  obtain ⟨hA, hR, hI⟩ := hPl (AlgebraicClosure F) 21 (by decide) c hc Y₀ z₀ y₀ hz heq hgen
  set z' : Y₀ := algebraMap (AlgebraicClosure F) Y₀ c / z₀ with hz'def
  have hcY : algebraMap (AlgebraicClosure F) Y₀ c ≠ 0 := by simp [hc]
  have hcz : algebraMap (AlgebraicClosure F) Y₀ c / z' = z₀ := by
    rw [hz'def]; field_simp
  have heq' : y₀ ^ 2 + y₀ = z' ^ 21 + (algebraMap (AlgebraicClosure F) Y₀ c / z') ^ 21 := by
    rw [hcz, heq, add_comm]
  have hgen' : ∀ a : Y₀, a ∈ IntermediateField.adjoin (AlgebraicClosure F) ({z', y₀} : Set Y₀) := by
    intro a
    have hsub : IntermediateField.adjoin (AlgebraicClosure F) ({z₀, y₀} : Set Y₀) ≤
        IntermediateField.adjoin (AlgebraicClosure F) ({z', y₀} : Set Y₀) := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      obtain hw | hw := hw
      · rw [hw, ← hcz]
        exact div_mem (IntermediateField.algebraMap_mem _ c)
          (IntermediateField.subset_adjoin _ _ (by simp))
      · rw [Set.mem_singleton_iff] at hw
        rw [hw]; exact IntermediateField.subset_adjoin _ _ (by simp)
    exact hsub (hgen a)
  have hz' := KloostermanFixedPlaceAux.trans hP.1 21 c heq' hgen'
  obtain ⟨-, -, hI0⟩ := hPl (AlgebraicClosure F) 21 (by decide) c hc Y₀ z' y₀ hz' heq' hgen'
  have hζ : (h.2 : F) ≠ 0 := Units.ne_zero _
  set T := ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹)) with hT
  have hσc : ∀ a : AlgebraicClosure F, T.σ (algebraMap _ Y₀ a) =
      algebraMap _ Y₀ (a ^ (Fintype.card F ^ m)) := ArtinSchreierFrobeniusAction.act_const (κ := κ₀) hs m h
  have hσz : T.σ z₀ = algebraMap _ Y₀ (algebraMap F (AlgebraicClosure F) (((h.2 : F)⁻¹) ^ 3)) * z₀ :=
    KloostermanPlaceAction.act_z hP hs m h
  have hσy := KloostermanPlaceAction.act_y hP hs m h
  have hu : algebraMap F (AlgebraicClosure F) (((h.2 : F)⁻¹) ^ 3) ≠ 0 := by simp [hζ]
  have hv : algebraMap F (AlgebraicClosure F) ((h.2 : F) ^ 3) ≠ 0 := by simp [hζ]
  have huv : algebraMap (AlgebraicClosure F) Y₀ (algebraMap F (AlgebraicClosure F) ((h.2 : F) ^ 3)) *
      algebraMap (AlgebraicClosure F) Y₀ (algebraMap F (AlgebraicClosure F) (((h.2 : F)⁻¹) ^ 3)) = 1 := by
    rw [← map_mul, ← map_mul, ← mul_pow, mul_inv_cancel₀ hζ, one_pow, map_one, map_one]
  have hσc' : T.σ (algebraMap _ Y₀ c) = algebraMap _ Y₀ c := by rw [hσc, hcdef, ArtinSchreierFrobeniusAction.constF]
  have hσz' : T.σ z' = algebraMap _ Y₀ (algebraMap F (AlgebraicClosure F) ((h.2 : F) ^ 3)) * z' := by
    have hu' : algebraMap (AlgebraicClosure F) Y₀
        (algebraMap F (AlgebraicClosure F) (((h.2 : F)⁻¹) ^ 3)) ≠ 0 := by simp [hζ]
    rw [hz'def, map_div₀, hσc', hσz]
    calc _ = (algebraMap (AlgebraicClosure F) Y₀ (algebraMap F (AlgebraicClosure F) ((h.2 : F) ^ 3)) *
        algebraMap (AlgebraicClosure F) Y₀ (algebraMap F (AlgebraicClosure F) (((h.2 : F)⁻¹) ^ 3))) *
        (algebraMap (AlgebraicClosure F) Y₀ c / (algebraMap (AlgebraicClosure F) Y₀
          (algebraMap F (AlgebraicClosure F) (((h.2 : F)⁻¹) ^ 3)) * z₀)) := by rw [huv, one_mul]
      _ = _ := by field_simp
  have hchY : CharP Y₀ 2 :=
    charP_of_injective_algebraMap (algebraMap (AlgebraicClosure F) Y₀).injective 2
  have hα : ((Multiplicative.toAdd h⁻¹.1).val : Y₀) =
      - algebraMap (AlgebraicClosure F) Y₀ ((Multiplicative.toAdd h.1).val : AlgebraicClosure F) := by
    rw [map_natCast, ZMod.natCast_val, ZMod.natCast_val, Prod.fst_inv, toAdd_inv,
      ZMod.cast_neg dvd_rfl]
  have hpt : ∀ (V : HPlace (AlgebraicClosure F) Y₀) (a b : AlgebraicClosure F),
      V.1.valuation (z₀ - algebraMap (AlgebraicClosure F) Y₀ a) < 1 →
      V.1.valuation (y₀ - algebraMap (AlgebraicClosure F) Y₀ b) < 1 →
      (HPlace.push T V).1.valuation (z₀ - algebraMap (AlgebraicClosure F) Y₀
        (algebraMap F (AlgebraicClosure F) ((h.2 : F) ^ 3) * a ^ (Fintype.card F ^ m))) < 1 ∧
      (HPlace.push T V).1.valuation (y₀ - algebraMap (AlgebraicClosure F) Y₀
        (b ^ (Fintype.card F ^ m) + ((Multiplicative.toAdd h.1).val : AlgebraicClosure F))) < 1 := by
    intro V a b ha hb
    constructor
    · have h1 := (push_lt T V (z₀ - algebraMap (AlgebraicClosure F) Y₀ a)).2 ha
      have e0 : algebraMap (AlgebraicClosure F) Y₀ (algebraMap F (AlgebraicClosure F) (((h.2 : F)⁻¹) ^ 3)) *
          algebraMap (AlgebraicClosure F) Y₀ (algebraMap F (AlgebraicClosure F) ((h.2 : F) ^ 3) *
            a ^ (Fintype.card F ^ m)) = algebraMap (AlgebraicClosure F) Y₀ (a ^ (Fintype.card F ^ m)) := by
        rw [← map_mul, ← mul_assoc, ← map_mul, ← mul_pow, inv_mul_cancel₀ hζ, one_pow, map_one, one_mul]
      have e : T.σ (z₀ - algebraMap (AlgebraicClosure F) Y₀ a) =
          algebraMap (AlgebraicClosure F) Y₀ (algebraMap F (AlgebraicClosure F) (((h.2 : F)⁻¹) ^ 3)) *
            (z₀ - algebraMap (AlgebraicClosure F) Y₀ (algebraMap F (AlgebraicClosure F) ((h.2 : F) ^ 3) *
              a ^ (Fintype.card F ^ m))) := by
        rw [map_sub, hσz, hσc, mul_sub, e0]
      rw [e, place_valuation_algebraMap_mul (HPlace.push T V) hu] at h1
      exact h1
    · have h1 := (push_lt T V (y₀ - algebraMap (AlgebraicClosure F) Y₀ b)).2 hb
      have e : T.σ (y₀ - algebraMap (AlgebraicClosure F) Y₀ b) = y₀ - algebraMap (AlgebraicClosure F) Y₀
          (b ^ (Fintype.card F ^ m) + ((Multiplicative.toAdd h.1).val : AlgebraicClosure F)) := by
        rw [map_sub, hσy, hα, hσc, map_add]; ring
      rw [e] at h1
      exact h1
  obtain ⟨Vi, hVi, hVu⟩ := hI
  have hVifix : HPlace.push T Vi = Vi :=
    hVu _ (fun h' => hVi ((KloostermanFixedPlaceAux.mem_push_place_iff_of_eigen T Vi hu hσz).1 h'))
  obtain ⟨V0, hV0, hV0u⟩ := hI0
  have hpushPlaceFixed : HPlace.push T V0 = V0 :=
    hV0u _ (fun h' => hV0 ((KloostermanFixedPlaceAux.mem_push_place_iff_of_eigen T V0 hv hσz').1 h'))
  have hne : Vi ≠ V0 := by
    intro e
    exact KloostermanFixedPlaceAux.not_both Vi hVi (c := c) (by rw [e]; exact hV0)
  have hzi : ∀ V : HPlace (AlgebraicClosure F) Y₀, z' ∈ V.1 → z₀⁻¹ ∈ V.1 := by
    intro V hV
    have e : z₀⁻¹ = algebraMap (AlgebraicClosure F) Y₀ c⁻¹ * z' := by
      rw [hz'def, map_inv₀]; field_simp
    rw [e]; exact V.1.mul_mem _ _ (V.2.1 _) hV
  set NF : Set (AlgebraicClosure F × AlgebraicClosure F) := {P | P.1 ≠ 0 ∧
      P.2 ^ 2 + P.2 = P.1 ^ 21 + (algebraMap F (AlgebraicClosure F) a₀ / P.1) ^ 21 ∧
      algebraMap F (AlgebraicClosure F) ((h.2 : F) ^ 3) * P.1 ^ (Fintype.card F ^ m) = P.1 ∧
      P.2 ^ (Fintype.card F ^ m) + ((Multiplicative.toAdd h.1).val : AlgebraicClosure F) = P.2} with hNF
  have hNfix : KloostermanFixedPointCount a₀ m h = NF.ncard := rfl
  set S : Set (HPlace (AlgebraicClosure F) Y₀) := {V | HPlace.push T V = V} with hS
  let r : HPlace (AlgebraicClosure F) Y₀ → AlgebraicClosure F × AlgebraicClosure F :=
    fun V => (res V z₀, res V y₀)
  have hmem : ∀ V ∈ S \ {Vi, V0}, z₀ ∈ V.1 ∧ z₀⁻¹ ∈ V.1 := by
    intro V hV
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hV
    refine ⟨?_, hzi V ?_⟩
    · by_contra hz'; exact hV.2.1 (hVu V hz')
    · by_contra hz'; exact hV.2.2 (hV0u V hz')
  have hrNF : ∀ V ∈ S \ {Vi, V0}, r V ∈ NF := by
    intro V hV
    obtain ⟨hzV, hziV⟩ := hmem V hV
    obtain ⟨a, b, ha0, hab, ha, hb⟩ := hR V hzV hziV
    obtain ⟨ha', hb'⟩ := hpt V a b ha hb
    have hVS : HPlace.push T V = V := hV.1
    rw [hVS] at ha' hb'
    have e1 := res_uniq V ha ha'
    have e2 := res_uniq V hb hb'
    simp only [r, res_eq V ha, res_eq V hb]
    exact ⟨ha0, hab, e1.symm, e2.symm⟩
  have hinj : Set.InjOn r (S \ {Vi, V0}) := by
    intro V hV W hW hVW
    obtain ⟨a, b, ha0, hab, ha, hb⟩ := hR V (hmem V hV).1 (hmem V hV).2
    obtain ⟨a', b', -, -, ha', hb'⟩ := hR W (hmem W hW).1 (hmem W hW).2
    have e := hVW
    simp only [r, res_eq V ha, res_eq V hb, res_eq W ha', res_eq W hb', Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact (hA a b ha0 hab).unique ⟨ha, hb⟩ ⟨ha', hb'⟩
  have himg : r '' (S \ {Vi, V0}) = NF := by
    ext P
    constructor
    · rintro ⟨V, hV, rfl⟩; exact hrNF V hV
    · intro hPm
      obtain ⟨h0, heqP, h1, h2⟩ := hPm
      obtain ⟨V, ⟨ha, hb⟩, hu'⟩ := hA P.1 P.2 h0 heqP
      refine ⟨V, ⟨?_, ?_⟩, ?_⟩
      · show HPlace.push T V = V
        obtain ⟨ha', hb'⟩ := hpt V _ _ ha hb
        rw [h1] at ha'
        rw [h2] at hb'
        exact hu' _ ⟨ha', hb'⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨fun e => hVi (e ▸ mem_of_lt V ha), fun e => hV0 (e ▸ ?_)⟩
        rw [hz'def, div_eq_mul_inv]
        exact V.1.mul_mem _ _ (V.2.1 c) (KloostermanFixedPlaceAux.inv_mem V h0 ha)
      · simp only [r, res_eq V ha, res_eq V hb]
  have hqm : 2 ≤ Fintype.card F ^ m :=
    le_trans hq2 (Nat.le_self_pow (by omega) (Fintype.card F))
  have hg1 : (C (algebraMap F (AlgebraicClosure F) ((h.2 : F) ^ 3)) * X ^ (Fintype.card F ^ m) - X :
      (AlgebraicClosure F)[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun g => g.coeff 1) h0
    have hne : (1 : ℕ) ≠ Fintype.card F ^ m := by omega
    rw [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X] at this
    simp [hne] at this
  have hg2 : (X ^ (Fintype.card F ^ m) - X + C ((Multiplicative.toAdd h.1).val : AlgebraicClosure F) :
      (AlgebraicClosure F)[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun g => g.coeff 1) h0
    have hne : (1 : ℕ) ≠ Fintype.card F ^ m := by omega
    simp [coeff_X, coeff_X_pow, hne] at this
  have hNFfin : NF.Finite := by
    refine ((Polynomial.finite_setOfPred_isRoot hg1).prod
      (Polynomial.finite_setOfPred_isRoot hg2)).subset ?_
    rintro P ⟨-, -, h1, h2⟩
    constructor
    · show IsRoot _ _
      simp only [IsRoot, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
      rw [h1, sub_self]
    · show IsRoot _ _
      simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_C]
      rw [sub_add_eq_add_sub, h2, sub_self]
  have hSd : (S \ {Vi, V0}).Finite := Set.Finite.of_finite_image (himg ▸ hNFfin) hinj
  have hpair : ({Vi, V0} : Set (HPlace (AlgebraicClosure F) Y₀)) ⊆ S := by
    intro V hV
    rcases hV with rfl | hV
    · exact hVifix
    · rw [Set.mem_singleton_iff] at hV; rw [hV]; exact hpushPlaceFixed
  have hSfin : S.Finite := by
    refine (hSd.union (Set.toFinite ({Vi, V0} : Set (HPlace (AlgebraicClosure F) Y₀)))).subset ?_
    intro V hV
    by_cases h1 : V ∈ ({Vi, V0} : Set (HPlace (AlgebraicClosure F) Y₀))
    · exact Or.inr h1
    · exact Or.inl ⟨hV, h1⟩
  refine ⟨hSfin, ?_⟩
  change Nat.card S = _
  rw [Nat.card_coe_set_eq, ← Set.ncard_diff_add_ncard_of_subset hpair hSfin, Set.ncard_pair hne,
    hNfix, ← himg, Set.InjOn.ncard_image hinj]

end KloostermanFixedPlaceCount
end G
end PadicSections
