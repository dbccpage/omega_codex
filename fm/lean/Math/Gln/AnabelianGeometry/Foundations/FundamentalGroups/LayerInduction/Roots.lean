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

theorem labels_finite {K F : Type} [Field K] [Field F] [Algebra K F] {n s : ℕ} (S : Fin n → HPlace K F)
    (P : Fin s → HPlace K F) : (FrattiniFrame.labelledPlaces S P).Finite := by
  unfold FrattiniFrame.labelledPlaces
  exact (Set.finite_range _).union (Set.finite_range _)

theorem layer_induction_root (hyp : FramedCurveLimitHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hK1 : TowerGaloisKummerGenerated) (hDeg : RootDegreeBoundInLayer)
    (hK3 : KummerRootLimitTransferGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (J : As →+* UP U A) (hJ : IsEmb Sf iota As J) {s : ℕ} (P : Fin s → ∀ i, HPlace (k i) (L i))
    (hP : AddedPlacesDistinct S P) (j : ℕ)
    (hLR : LimitLayerImage (l := l) S Sf pl As J P j = LayerBoundedGerms (A := A) (l := l) S P j)
    (hfin : ∃ N' : ℕ, ∀ᶠ i in (U : Filter ℕ),
      FiniteDimensional (L i) (FrattiniLayerField (k i) (L i) (A i) l (j + 1) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) ∧
      Module.finrank (L i) (FrattiniLayerField (k i) (L i) (A i) l (j + 1) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) ≤ N')
    (y : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))))
    (hy : y ^ l ∈ FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) :
    J (y : As) ∈ LayerBoundedGerms (A := A) (l := l) S P (j + 1) := by
  obtain ⟨hStd, -, -, -, hl, hlk, hA, -⟩ := id hyp
  have hl0 : l ≠ 0 := hl.ne_zero
  obtain ⟨yi, hyi⟩ := Ideal.Quotient.mk_surjective (J (y : As))
  have hyl : (⟨(y : As) ^ l, pow_mem y.2 l⟩ : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) =
      y ^ l := Subtype.ext (by simp)
  have hyiT := (hK3 hyp J hJ s P hP j hLR (y : As) yi hyi.symm ⟨pow_mem y.2 l, by rw [hyl]; exact hy⟩).mp y.2
  have hJl : J ((y : As) ^ l) ∈ LimitLayerImage (l := l) S Sf pl As J P j :=
    ⟨(y : As) ^ l, ⟨pow_mem y.2 l, by rw [hyl]; exact hy⟩, rfl⟩
  rw [hLR] at hJl
  obtain ⟨zi, hzM, ⟨Nz, hNz⟩, hJz⟩ := hJl
  have hpow : ∀ᶠ i in (U : Filter ℕ), yi i ^ l = (zi i : A i) := by
    apply ae_of_mk
    rw [← hJz, map_pow, ← hyi]
    rfl
  classical
  let yt : ∀ i, twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) := fun i =>
    if h : yi i ∈ twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) then ⟨yi i, h⟩ else 0
  have hyt : ∀ᶠ i in (U : Filter ℕ), (yt i : A i) = yi i ∧ yt i ^ l = zi i := by
    filter_upwards [hyiT, hpow] with i h1 h2
    have h3 : (yt i : A i) = yi i := by simp only [yt, dif_pos h1]
    refine ⟨h3, Subtype.ext ?_⟩
    rw [SubmonoidClass.coe_pow, h3, h2]
  obtain ⟨N', hN'⟩ := hfin
  have hK1i : ∀ i, FrattiniLayerField (k i) (L i) (A i) l (j + 1) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) =
      IntermediateField.adjoin (L i) {y | y ^ l ∈ FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))} :=
    fun i => (hK1 (k i) (L i) (A i) l _ (hStd i).1 (hStd i).2.1 (hA i).1 (hA i).2 hl (hlk i)
      (labels_finite _ _)).2 j
  have hytM : ∀ᶠ i in (U : Filter ℕ), yt i ∈ FrattiniLayerField (k i) (L i) (A i) l (j + 1) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) ∧
      yt i ^ l ∈ FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) := by
    filter_upwards [hyt, hzM] with i h1 h2
    have h4 : yt i ^ l ∈ FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) := by
      rw [h1.2]; exact h2
    refine ⟨?_, h4⟩
    rw [hK1i i]
    exact IntermediateField.subset_adjoin _ _ h4
  refine ⟨yt, hytM.mono fun i h => h.1, ⟨N' * Nz, ?_⟩, ?_⟩
  · filter_upwards [hytM, hyt, hNz, hN'] with i h1 h2 h3 h4
    calc layerDegree₂ (k i) (L i) (A i) l (j + 1) _ (yt i)
        ≤ N' * layerDegree₂ (k i) (L i) (A i) l j _ (yt i ^ l) :=
          hDeg (k i) (L i) (A i) l _ j N' (yt i) (hStd i).1 (hStd i).2.1 (Nat.pos_of_ne_zero hl0) h1.2 h1.1 h4.1 h4.2
      _ ≤ N' * Nz := by rw [h2.2]; exact Nat.mul_le_mul_left _ h3
  · rw [← hyi]
    exact ultraproduct_mk_eq_of_eventually_eq (hyt.mono fun i h => h.1.symm)

end UltralimitFunctionField
end G
end PadicSections
