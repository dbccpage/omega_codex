import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.GeneralStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.FiniteLayer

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

theorem limitLayer_fd_of_uniformLayerBounds (h2 : UniformLayerBounds)
    (hD : LimitLayerDegreeOfGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hLim : LimitIsFunFieldGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hPT : LimitOrderDvdTransferGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hPA : UltralimitFunFieldAE (k := k) (L := L) U g) :
    KummerRootLimitTransferGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro hyp J hJ s P hP j hL y yi hy hyl
  obtain ⟨hT, hM⟩ := hyl
  have hyp0 := hyp
  obtain ⟨hStd, -, -, hCI, hl, hl0, hA, -, -, -, -, -, hAs, hAsA⟩ := hyp0
  by_cases hy0 : y = 0
  · subst hy0
    have h0 : ∀ᶠ i in (U : Filter ℕ), yi i = 0 := by
      have h := hy.symm
      rw [map_zero, Ideal.Quotient.eq_zero_iff_mem] at h
      exact h
    constructor
    · intro _
      filter_upwards [h0] with i hi
      rw [hi]
      exact zero_mem _
    · intro _
      exact zero_mem _
  have hin : J (y ^ l) ∈ LimitLayerImage (l := l) S Sf pl As J P j := ⟨y ^ l, ⟨hT, hM⟩, rfl⟩
  rw [hL] at hin
  obtain ⟨zi, hzM, hN, hz⟩ := hin
  have hyz : ∀ᶠ i in (U : Filter ℕ), (zi i : A i) = yi i ^ l := by
    have h : mk U (fun i => (zi i : A i)) = mk U (fun i => yi i ^ l) := by
      rw [← hz, map_pow, hy, ← map_pow]
      rfl
    rw [Ideal.Quotient.eq] at h
    filter_upwards [h] with i hi
    exact sub_eq_zero.mp hi
  have hyi0 : ∀ᶠ i in (U : Filter ℕ), yi i ≠ 0 := by
    have hJ0 : J y ≠ 0 := (map_ne_zero J).mpr hy0
    rw [hy] at hJ0
    have hx : ¬ ∀ᶠ i in (U : Filter ℕ), yi i = 0 := fun h =>
      hJ0 ((Ideal.Quotient.eq_zero_iff_mem).mpr h)
    simpa [Filter.not_eventually, Ultrafilter.frequently_iff_eventually] using hx
  obtain ⟨hK, hF⟩ := hLim hPA hyp
  have hl0' : (l : UP U k) ≠ 0 := by
    intro h
    rw [← map_natCast (Ideal.Quotient.mk (eventuallyZeroIdeal U k)) l, Ideal.Quotient.eq_zero_iff_mem] at h
    obtain ⟨i, hi⟩ := (show ∀ᶠ i in (U : Filter ℕ), (l : ∀ i, k i) i = 0 from h).exists
    exact hl0 i (by simpa using hi)
  have hfin : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {n s : ℕ} (S : Fin n → HPlace K F)
      (P : Fin s → HPlace K F), (FrattiniFrame.labelledPlaces S P).Finite := fun S P =>
    (Set.finite_range S).union (Set.finite_range P)
  obtain ⟨N2, hN2⟩ := h2 g l (n + s) j hl
  have hr : ∀ {X : Type} {m : ℕ} (f : Fin m → X), (Set.range f).ncard ≤ m := fun f => by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
  have hfdi : ∀ i, FiniteDimensional (L i)
      (FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) := fun i =>
    (hN2 (k i) (L i) (A i) _ (hStd i).1 (hStd i).2.1 (hStd i).2.2 (hCI i) (hA i).1 (hA i).2 (hl0 i) (hfin _ _)
      ((Set.ncard_union_le _ _).trans (add_le_add (hr _) (hr _)))).1
  have hfdL : FiniteDimensional Sf (FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) := by
    obtain ⟨d, hd1, hd2⟩ := hD hyp J hJ s P hP j hL
    obtain ⟨i, hi1, hi2⟩ := hd1.exists
    have hd0 : 0 < d := hi2 ▸ Module.finrank_pos
    exact Module.finite_of_finrank_pos (hd2 ▸ hd0)
  let x : FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) := ⟨⟨y ^ l, hT⟩, hM⟩
  have hx0 : x ≠ 0 := by
    intro h
    have h' : (x.1.1 : As) = 0 := by rw [h]; rfl
    exact hy0 ((pow_eq_zero_iff hl.ne_zero).mp h')
  rw [root_mem_tower_iff_orderDvdOffPlaces (UP U k) Sf As l _ hK hF hAs hAsA hl hl0' j y x rfl hy0 hfdL,
    hPT hPA hyp J hJ s P hP j hL x zi hzM hN hz hx0]
  constructor
  · intro H
    filter_upwards [H, hyz, hyi0] with i hH hzi hyi
    obtain ⟨h, hd⟩ := hH
    exact (root_mem_tower_iff_orderDvdOffPlaces (k i) (L i) (A i) l _ (hStd i).1 (hStd i).2.1 (hA i).1 (hA i).2 hl (hl0 i) j
      (yi i) ⟨zi i, h⟩ hzi hyi (hfdi i)).2 hd
  · intro H
    filter_upwards [H, hyz, hyi0, hzM] with i hH hzi hyi h
    exact ⟨h, (root_mem_tower_iff_orderDvdOffPlaces (k i) (L i) (A i) l _ (hStd i).1 (hStd i).2.1 (hA i).1 (hA i).2 hl (hl0 i) j
      (yi i) ⟨zi i, h⟩ hzi hyi (hfdi i)).1 hH⟩

end UltralimitFunctionField
end G
end PadicSections
