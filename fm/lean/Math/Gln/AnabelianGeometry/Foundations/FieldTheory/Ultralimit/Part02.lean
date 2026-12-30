import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.EventualGenusHypotheses
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductRiemannRoch.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.BoundedUniformizer
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.Places
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.EventualGenusStatement

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField
namespace LimitRiemannRochSpaceAE

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] {S : IntermediateField (UP U k) (UP U L)}
  {pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S}

theorem mem (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) (hA : A3 S pl)
    (good : ℕ → Prop) (hg : ∀ᶠ i in (U : Filter ℕ), good i) (hne : ∀ i, Nonempty (B.HPlace (k i) (L i))) (N : ℕ)
    (hu : ∀ i, ∀ q : B.HPlace (k i) (L i), ∃ t, B.IsUnif q t ∧ (good i → functionDegree₂ (k i) (L i) t ≤ N))
    {r : ℕ} (P : Fin r → ∀ i, B.HPlace (k i) (L i)) (n : Fin r → ℤ) (x : S) {h : ∀ i, L i}
    (hx : mk U h = (x : UP U L)) :
    x ∈ B.LSp (divLim pl P n) ↔ ∀ᶠ i in (U : Filter ℕ), h i ∈ B.LSp (divAt P n i) := by
  choose u hu hN using hu
  let tS : (∀ i, B.HPlace (k i) (L i)) → S := fun Q =>
    ⟨mk U (fun i => u i (Q i)), by
      rw [← SetLike.mem_coe, hS]
      exact ⟨_, rfl, N, by filter_upwards [hg] with i hi; exact hN i (Q i) hi⟩⟩
  have htS : ∀ Q, B.IsUnif (pl Q) (tS Q) := fun Q =>
    uniformizer_limit_place hS hA Q (tS Q) rfl (fun i => hu i (Q i))
  choose Qo hQo using hA.2.1
  have huS : ∀ V, B.IsUnif V (tS (Qo V)) := fun V => by
    have := htS (Qo V); rwa [hQo V] at this
  rw [mem_riemannRochSpace_iff₄, inRiemannRoch_iff_mul_uniformizer_zpow_mem _ huS]
  have step : (∀ V, x * tS (Qo V) ^ (divLim pl P n V) ∈ V.1) ↔
      ∀ Q, x * tS Q ^ (divLim pl P n (pl Q)) ∈ (pl Q).1 := by
    constructor
    · intro H Q
      have := H (pl Q)
      exact (mul_zpow_mem_iff_of_uniformizers (huS (pl Q)) (htS Q) _).1 this
    · intro H V
      have := H (Qo V)
      rw [hQo V] at this
      exact this
  rw [step]
  have step2 : ∀ Q, x * tS Q ^ (divLim pl P n (pl Q)) ∈ (pl Q).1 ↔
      ∀ᶠ i in (U : Filter ℕ), h i * u i (Q i) ^ (divAt P n i (Q i)) ∈ (Q i).1 := by
    intro Q
    rw [mul_zpow_iff hS hA Q x (tS Q) hx rfl]
    constructor
    · intro H
      filter_upwards [H, div_ae hA P n Q] with i h1 h2
      rwa [h2]
    · intro H
      filter_upwards [H, div_ae hA P n Q] with i h1 h2
      rwa [← h2]
  simp only [step2]
  have step3 : ∀ i, h i ∈ B.LSp (divAt P n i) ↔
      ∀ q, h i * u i q ^ (divAt P n i q) ∈ q.1 := fun i => by
    rw [mem_riemannRochSpace_iff₄, inRiemannRoch_iff_mul_uniformizer_zpow_mem _ (hu i)]
  simp only [step3]
  constructor
  · intro H
    exact eventually_forall_of_forall_eventually_apply (fun i q => h i * u i q ^ (divAt P n i q) ∈ q.1) H
  · intro H Q
    filter_upwards [H] with i hi
    exact hi (Q i)


end LimitRiemannRochSpaceAE
end UltralimitFunctionField
end G
end PadicSections
