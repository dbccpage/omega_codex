import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductRiemannRoch.Uniformizers

noncomputable section

namespace PadicSections
namespace G

open UltralimitFunctionField

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

theorem mul_zpow_mem_iff_of_uniformizers {F K : Type} [Field K] [Field F] [Algebra K F] {V : B.HPlace K F} {t t' x : F}
    (ht : B.IsUnif V t) (ht' : B.IsUnif V t') (m : ℤ) :
    x * t ^ m ∈ V.1 ↔ x * t' ^ m ∈ V.1 := by
  rw [← neg_neg m, ← valuation_le_zpow_iff_mul_zpow_neg_mem _ (uniformizer_ne_zero₆ ht),
    ← valuation_le_zpow_iff_mul_zpow_neg_mem _ (uniformizer_ne_zero₆ ht'), valuation_eq_of_uniformizers ht ht']

open Classical in
theorem divLim_apply {S : IntermediateField (UP U k) (UP U L)}
    (pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S) {r : ℕ}
    (P : Fin r → ∀ i, B.HPlace (k i) (L i)) (n : Fin r → ℤ) (V : B.HPlace (UP U k) S) :
    divLim pl P n V = ∑ j, if pl (P j) = V then n j else 0 := by
  classical
  simp only [divLim, Finsupp.finsetSum_apply, Finsupp.single_apply]

open Classical in
theorem divAt_apply {r : ℕ} (P : Fin r → ∀ i, B.HPlace (k i) (L i)) (n : Fin r → ℤ) (i : ℕ)
    (q : B.HPlace (k i) (L i)) :
    divAt P n i q = ∑ j, if P j i = q then n j else 0 := by
  classical
  simp only [divAt, Finsupp.finsetSum_apply, Finsupp.single_apply]

variable {S : IntermediateField (UP U k) (UP U L)}
  {pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S}

theorem div_ae (hA : A3 S pl) {r : ℕ} (P : Fin r → ∀ i, B.HPlace (k i) (L i)) (n : Fin r → ℤ)
    (Q : ∀ i, B.HPlace (k i) (L i)) :
    ∀ᶠ i in (U : Filter ℕ), divAt P n i (Q i) = divLim pl P n (pl Q) := by
  have h : ∀ j, ∀ᶠ i in (U : Filter ℕ), (P j i = Q i ↔ pl (P j) = pl Q) := by
    intro j
    by_cases hj : pl (P j) = pl Q
    · filter_upwards [(hA.2.2 (P j) Q).1 hj] with i hi
      exact ⟨fun _ => hj, fun _ => hi⟩
    · have : ∀ᶠ i in (U : Filter ℕ), ¬ P j i = Q i :=
        Ultrafilter.eventually_not.2 fun hc => hj ((hA.2.2 (P j) Q).2 hc)
      filter_upwards [this] with i hi
      exact ⟨fun h => absurd h hi, fun h => absurd h hj⟩
  filter_upwards [Filter.eventually_all.2 h] with i hi
  rw [divAt_apply, divLim_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : pl (P j) = pl Q
  · rw [if_pos hj, if_pos ((hi j).2 hj)]
  · rw [if_neg hj, if_neg (fun h => hj ((hi j).1 h))]

theorem mem_riemannRochSpace_limit_divisor (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) (hA : A3 S pl)
    (hne : ∀ i, Nonempty (B.HPlace (k i) (L i))) (N : ℕ)
    (hu : ∀ i, ∀ q : B.HPlace (k i) (L i), ∃ t, B.IsUnif q t ∧ functionDegree₂ (k i) (L i) t ≤ N)
    {r : ℕ} (P : Fin r → ∀ i, B.HPlace (k i) (L i)) (n : Fin r → ℤ) (x : S) {h : ∀ i, L i}
    (hx : mk U h = (x : UP U L)) :
    x ∈ B.LSp (divLim pl P n) ↔ ∀ᶠ i in (U : Filter ℕ), h i ∈ B.LSp (divAt P n i) := by
  choose u hu hN using hu
  let tS : (∀ i, B.HPlace (k i) (L i)) → S := fun Q =>
    boundedDegreeSeqElement hS (fun i => u i (Q i)) N (fun i => hN i (Q i))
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

end G
end PadicSections
