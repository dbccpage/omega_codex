import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitUniqueness.LayerComparison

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

theorem labels_empty_eq_range {K F : Type} [Field K] [Field F] [Algebra K F] {r : ℕ} (T : Fin r → HPlace K F)
    (P : Fin 0 → HPlace K F) : FrattiniFrame.labelledPlaces T P = Set.range T := by
  rw [FrattiniFrame.labelledPlaces, Set.range_eq_empty P, Set.union_empty]

theorem limit_frattini_quotient_hom_unique [IsAlgClosed As] [Algebra.IsAlgebraic Sf As]
    (hsurj : ∀ i, Function.Surjective (nu i))
    (hker : ∀ i, (nu i).ker = FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i)) l m)
    (J J' : As →+* UP U A) (nuL nuL' : towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl) →* Q)
    (hL : IsLimNu (m := m) S nu Sf iota pl As J nuL)
    (hL' : IsLimNu (m := m) S nu Sf iota pl As J' nuL')
    (X : ∀ i, Set (HPlace (k i) (L i))) (Xs : Set (HPlace (UP U k) Sf))
    (hX : X = fun i => Set.range fun c => S c i) (hXs : Xs = Sst S Sf pl)
    (heq : J '' {y : As | ∃ h : y ∈ twT (UP U k) Sf As l Xs,
            (⟨y, h⟩ : twT (UP U k) Sf As l Xs) ∈ FrattiniLayerField (UP U k) Sf As l m Xs} =
          {x | ∃ yi : ∀ i, twT (k i) (L i) (A i) l (X i),
            (∀ᶠ i in (U : Filter ℕ), yi i ∈ FrattiniLayerField (k i) (L i) (A i) l m (X i)) ∧
            (∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ), layerDegree₂ (k i) (L i) (A i) l m (X i) (yi i) ≤ N) ∧
            x = mk U (fun i => (yi i : A i))})
    (hB : ∃ d : ℕ, (∀ᶠ i in (U : Filter ℕ),
        FiniteDimensional (L i) (FrattiniLayerField (k i) (L i) (A i) l m (X i)) ∧
        Module.finrank (L i) (FrattiniLayerField (k i) (L i) (A i) l m (X i)) = d) ∧
      Module.finrank Sf (FrattiniLayerField (UP U k) Sf As l m Xs) = d) :
    ∃ q : Q, ∀ x, nuL' x = q * nuL x * q⁻¹ := by
  subst hX
  subst hXs
  refine limit_hom_unique_of_bounded_layers S nu Sf iota pl As hsurj hker J J' nuL nuL' ?_ hB hL hL'
  intro y hy
  have hmem : J (y : As) ∈ J '' {y : As | ∃ h : y ∈ twT (UP U k) Sf As l (Sst S Sf pl),
      (⟨y, h⟩ : twT (UP U k) Sf As l (Sst S Sf pl)) ∈ FrattiniLayerField (UP U k) Sf As l m (Sst S Sf pl)} :=
    ⟨(y : As), ⟨y.2, hy⟩, rfl⟩
  rw [heq] at hmem
  obtain ⟨yi, h1, -, h3⟩ := hmem
  exact ⟨yi, h1, h3⟩

theorem limit_hom_unique_general
    (hLL0 : LimitLayerEqGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    LUniqG (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro hyp J J' nuL nuL' hL hL'
  obtain ⟨-, -, -, -, -, -, -, hi, -, -, -, -, hAc, hAa⟩ := id hyp
  have : IsAlgClosed As := hAc
  have : Algebra.IsAlgebraic Sf As := hAa
  let P0 : Fin 0 → ∀ i, HPlace (k i) (L i) := fun a => a.elim0
  have hP0 : ∀ i, Function.Injective (fun a => P0 a i) ∧ ∀ a c, P0 a i ≠ S c i :=
    fun i => ⟨fun a _ _ => a.elim0, fun a => a.elim0⟩
  obtain ⟨heq, d, hd1, hd2, -⟩ := hLL0 hyp J hL.1 0 P0 hP0 m
  exact limit_frattini_quotient_hom_unique S nu Sf iota pl As (fun i => (hi i).2.2.1) (fun i => (hi i).2.2.2.1)
    J J' nuL nuL' hL hL' (fun i => FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P0 a i))
    (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P0 a)))
    (funext fun i => labels_empty_eq_range _ _) (labels_empty_eq_range _ _) heq ⟨d, hd1, hd2⟩

theorem limit_hom_unique
    (hLL0 : LimitLayerEqBoundedGerms (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    LimitUniqueUpToInner (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro hyp J J' nuL nuL' hL hL'
  obtain ⟨-, -, -, -, -, -, -, -, hi, -, -, -, -, hAc, hAa⟩ := id hyp
  have : IsAlgClosed As := hAc
  have : Algebra.IsAlgebraic Sf As := hAa
  let P0 : Fin 0 → ∀ i, HPlace (k i) (L i) := fun a => a.elim0
  have hP0 : ∀ i, Function.Injective (fun a => P0 a i) ∧ ∀ a c, P0 a i ≠ S c i :=
    fun i => ⟨fun a _ _ => a.elim0, fun a => a.elim0⟩
  obtain ⟨heq, d, hd1, hd2, -⟩ := hLL0 hyp J hL.1 0 P0 hP0 m
  exact limit_frattini_quotient_hom_unique S nu Sf iota pl As (fun i => (hi i).2.2.1) (fun i => (hi i).2.2.2.1)
    J J' nuL nuL' hL hL' (fun i => FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P0 a i))
    (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P0 a)))
    (funext fun i => labels_empty_eq_range _ _) (labels_empty_eq_range _ _) heq ⟨d, hd1, hd2⟩

end UltralimitFunctionField
end G
end PadicSections
