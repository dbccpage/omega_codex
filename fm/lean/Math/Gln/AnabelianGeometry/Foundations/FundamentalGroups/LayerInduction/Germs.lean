import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerInduction.ClassEquality
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.GeneralStatement

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

theorem layer_induction_germ (hyp : FramedCurveLimitHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hK3 : KummerRootLimitTransferGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (J : As →+* UP U A) (hJ : IsEmb Sf iota As J) {s : ℕ} (P : Fin s → ∀ i, HPlace (k i) (L i))
    (hP : AddedPlacesDistinct S P) (j : ℕ)
    (hLR : LimitLayerImage (l := l) S Sf pl As J P j = LayerBoundedGerms (A := A) (l := l) S P j)
    (hK1 : FrattiniLayerField (UP U k) Sf As l (j + 1) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) =
      IntermediateField.adjoin Sf {y | y ^ l ∈ FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))})
    (ys : ∀ i, twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)))
    (hys : ∀ᶠ i in (U : Filter ℕ), ys i ^ l ∈ FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)))
    (hN : ∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ),
      layerDegree₂ (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) (ys i ^ l) ≤ N) :
    mk U (fun i => (ys i : A i)) ∈ LimitLayerImage (l := l) S Sf pl As J P (j + 1) := by
  obtain ⟨hStd, -, -, -, hl, -, -, -, -, -, -, -, hAsC, -⟩ := id hyp
  have hl0 : l ≠ 0 := hl.ne_zero
  set Y : UP U A := mk U (fun i => (ys i : A i)) with hY
  have hf : mk U (fun i => ((ys i ^ l : twT (k i) (L i) (A i) l _) : A i)) ∈ LayerBoundedGerms (A := A) (l := l) S P j :=
    ⟨fun i => ys i ^ l, hys, hN, rfl⟩
  rw [← hLR] at hf
  obtain ⟨z, ⟨hzT, hzM⟩, hJz⟩ := hf
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (Nat.pos_of_ne_zero hl0)
  have hYl : J w ^ l = Y ^ l := by
    rw [← map_pow, hw, hJz, hY, ← map_pow]
    rfl
  rw [limitLayerImage_class_eq]
  by_cases hY0 : Y = 0
  · rw [hY0]
    exact ⟨0, zero_mem _, map_zero J⟩
  set ζ : UP U A := J w * Y⁻¹ with hζ
  have hζl : ζ ^ l = 1 := by
    rw [hζ, mul_pow, hYl, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hY0)]
  obtain ⟨ζi, hζi⟩ := Ideal.Quotient.mk_surjective ζ
  have hζae : ∀ᶠ i in (U : Filter ℕ), ζi i ^ l = 1 := by
    have : mk U (ζi ^ l) = mk U 1 := by
      show Ideal.Quotient.mk _ (ζi ^ l) = Ideal.Quotient.mk _ 1
      rw [map_pow, map_one, hζi, hζl]
    filter_upwards [ae_of_mk this] with i hi
    simpa using hi
  classical
  have hkC : ∀ i, IsAlgClosed (k i) := fun i => (hStd i).1
  let c : ∀ i, k i := fun i =>
    if h : ζi i ^ l = 1 then (haveI := hkC i; exists_algebraMap_eq_of_pow_eq_one₄ (k i) (L i) (A i) (Nat.pos_of_ne_zero hl0) h).choose else 0
  have hc : ∀ᶠ i in (U : Filter ℕ), algebraMap (L i) (A i) (algebraMap (k i) (L i) (c i)) = ζi i := by
    filter_upwards [hζae] with i hi
    simp only [c, dif_pos hi]
    exact (haveI := hkC i; exists_algebraMap_eq_of_pow_eq_one₄ (k i) (L i) (A i) (Nat.pos_of_ne_zero hl0) hi).choose_spec
  set e : As := algebraMap Sf As (algebraMap (UP U k) Sf (mk U c)) with he
  have hJe : J e = ζ := by
    rw [he, hJ, AlgHom.commutes, algebraMap_ultraproduct_constants_mk, ← hζi]
    exact ultraproduct_mk_eq_of_eventually_eq hc
  have hζ0 : ζ ≠ 0 := by
    intro h0; rw [h0, zero_pow hl0] at hζl; exact zero_ne_one hζl
  have hJw : J w = mk U (fun i => algebraMap (L i) (A i) (algebraMap (k i) (L i) (c i)) * (ys i : A i)) := by
    have h1 : J w = ζ * Y := by rw [hζ, mul_assoc, inv_mul_cancel₀ hY0, mul_one]
    rw [h1, ← hJe, he, hJ, AlgHom.commutes, algebraMap_ultraproduct_constants_mk, hY, ← map_mul]
    rfl
  have hwT : w ∈ twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) := by
    refine (hK3 hyp J hJ s P hP j hLR w _ hJw ⟨by rw [hw]; exact hzT, by simpa [hw] using hzM⟩).mpr ?_
    exact Filter.Eventually.of_forall fun i =>
        mul_mem (IntermediateField.algebraMap_mem _ _) (ys i).2
  have hwM : (⟨w, hwT⟩ : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) ∈
      FrattiniLayerField (UP U k) Sf As l (j + 1) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) := by
    rw [hK1]
    apply IntermediateField.subset_adjoin
    have h2 : (⟨w, hwT⟩ : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) ^ l = ⟨z, hzT⟩ :=
      Subtype.ext (by simpa using hw)
    simp only [Set.mem_setOf_eq]
    rw [h2]; exact hzM
  have heT : e ∈ twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) :=
    IntermediateField.algebraMap_mem _ _
  have heM : (⟨e, heT⟩ : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) ∈
      FrattiniLayerField (UP U k) Sf As l (j + 1) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) :=
    IntermediateField.algebraMap_mem _ (algebraMap (UP U k) Sf (mk U c))
  have hJw0 : J w ≠ 0 := by
    intro h0; rw [h0, zero_pow hl0] at hYl; exact pow_ne_zero l hY0 hYl.symm
  refine ⟨w * e⁻¹, mul_mem ⟨⟨w, hwT⟩, hwM, rfl⟩ (inv_mem ⟨⟨e, heT⟩, heM, rfl⟩), ?_⟩
  rw [map_mul, map_inv₀, hJe, hζ, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hJw0, one_mul]

end UltralimitFunctionField
end G
end PadicSections
