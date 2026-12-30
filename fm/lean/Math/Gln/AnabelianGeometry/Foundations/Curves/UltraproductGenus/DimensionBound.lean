import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.PlaceDegree

noncomputable section
namespace PadicSections
namespace G
namespace UltralimitFunctionField
open PadicSections.B

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

set_option synthInstance.maxHeartbeats 400000 in
theorem boundedElement_bound {g : ℤ} (hs : Std (k := k) (L := L) g) (hpole : BoundedDegreeMemRiemannRochSpace)
    {S : IntermediateField (UP U k) (UP U L)} {pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S}
    (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) (h4 : A4 S pl) (Pt : ∀ i, B.HPlace (k i) (L i)) (x : S) :
    ∃ (N : ℕ) (Q : Fin N → ∀ i, B.HPlace (k i) (L i)), x ∈ LSp (divLim pl Q (fun _ => (1 : ℤ))) := by
  classical
  have hx : (x : UP U L) ∈ BoundedDegreeClasses (k := k) U := hS ▸ x.2
  obtain ⟨f, hf, N, hN⟩ := hx
  let Qc : ∀ i, Fin N → B.HPlace (k i) (L i) := fun i =>
    if h : ∃ Q : Fin N → B.HPlace (k i) (L i), f i ∈ LSp (∑ j, Finsupp.single (Q j) (1 : ℤ)) then
      h.choose else fun _ => Pt i
  refine ⟨N, fun q i => Qc i q, ((h4 N _ _).1 x).2 ⟨f, hf, ?_⟩⟩
  filter_upwards [hN] with i hi
  have h := hpole _ _ (hs i).1 (hs i).2.1 (f i) N hi
  unfold divAt
  simp only [Qc, dif_pos h]
  exact h.choose_spec

set_option synthInstance.maxHeartbeats 400000 in
theorem boundedElement_dep {g : ℤ} (hs : Std (k := k) (L := L) g) (h1 : PlaceDegreeOne) (h2 : RiemannRochUpperBound)
    {S : IntermediateField (UP U k) (UP U L)} {pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S}
    (h4 : A4 S pl) {r : ℕ} (P : Fin r → ∀ i, B.HPlace (k i) (L i)) (n : Fin r → ℤ)
    {ι : Type} [Fintype ι] (y : ι → S) (hy : ∀ a, y a ∈ LSp (divLim pl P n))
    (hc : max 0 (∑ j, n j + 1) < (Fintype.card ι : ℤ)) :
    ¬ LinearIndependent (UP U k) y := by
  obtain ⟨hfin, d, hd, -, hdb⟩ := finrank_divLim hs h1 h2 h4 P n
  intro hli
  let yR : ι → LSp (divLim pl P n) := fun a => ⟨y a, hy a⟩
  have hliR : LinearIndependent (UP U k) yR :=
    LinearIndependent.of_comp (LSp (divLim pl P n)).subtype hli
  have := hliR.fintype_card_le_finrank
  omega

end UltralimitFunctionField
end G
end PadicSections
