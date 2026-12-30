import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import Gln.AnabelianGeometry.Foundations.Ordinarity.FixedPlaces.PlacesAndDivisors

universe u

namespace PadicSections
namespace O

open PadicSections.B PadicSections.V

def LangSemilinearFixedVectorsSpan : Prop :=
  ∀ (q : ℕ) (k W : Type u) [Field k] [IsAlgClosed k] [CharP k q] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W], q.Prime → ∀ s : ℕ, 0 < s → ∀ φ : W ≃+ W,
    (∀ (c : k) (w : W), φ (c • w) = c ^ (q ^ s) • φ w) →
    Submodule.span k {w : W | φ w = w} = ⊤

theorem isGenus_unique₁₄ {k F : Type u} [Field k] [Field F] [Algebra k F] {g g' : ℤ}
    (h : IsGenus k F g) (h' : IsGenus k F g') : g = g' := by
  obtain ⟨D, hD⟩ := h.2
  obtain ⟨D', hD'⟩ := h'.2
  have a := (h'.1 D).2
  have b := (h.1 D').2
  omega

theorem exists_fixed_function_pole_order_odd (iB : CurveBasicProperties.{u}) (iRR : RiemannRochAlgClosed.{u}) (iL : LangSemilinearFixedVectorsSpan.{u}) (q : ℕ)
    (k F : Type u) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharP k q]
    (hq : q.Prime) (hF : IsFunField k F) (pi : ConstantPreservingAut₃ k F) (s : ℕ) (hs : 0 < s)
    (hpi : ∀ c : k, pi.σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ s)))
    (P0 : HPlace k F) (hP0 : HPlace.push pi P0 = P0) (g : ℤ) (hg : IsGenus k F g) :
    ∃ u : F, pi.σ u = u ∧ InL (Finsupp.single P0 (2 * g + 1)) u ∧
      ¬ InL (Finsupp.single P0 (2 * g)) u := by
  obtain ⟨⟨g', hg'⟩, -, -, -, -, hdeg1, -⟩ := iB k F hF
  have hgg : g = g' := isGenus_unique₁₄ hg hg'
  obtain ⟨K, hK⟩ := iRR k F hF g' hg'
  have hdeg : ∀ n : ℤ, HDiv.deg (Finsupp.single P0 n : HDiv k F) = n := by
    intro n; rw [CPMove_deg_single, hdeg1]; simp
  have hKdeg : HDiv.deg K = 2 * (g' : ℤ) - 2 := by
    have a := hK K
    have b := hK 0
    rw [sub_self] at a
    rw [sub_zero, CPMove_deg_zero] at b
    omega
  have hvan : Module.finrank k (LSp (K - Finsupp.single P0 (2 * g))) = 0 := by
    have hB : HDiv.deg (K - Finsupp.single P0 (2 * g)) < 0 := by
      rw [CPMove_deg_sub, hdeg, hKdeg]; omega
    have : LSp (K - Finsupp.single P0 (2 * g)) = ⊥ := (Submodule.eq_bot_iff _).2 fun f hf =>
      CPMove_vanish hg' hK hB ((CPMove_mem _ _).1 hf)
    rw [this, finrank_bot]
  have hl0 := hK (Finsupp.single P0 (2 * g))
  have hl1 := hK (Finsupp.single P0 (2 * g + 1))
  rw [hvan, hdeg] at hl0
  rw [hdeg] at hl1
  have := (hg.1 (Finsupp.single P0 (2 * g))).1
  have := (hg.1 (Finsupp.single P0 (2 * g + 1))).1
  have hnot : ¬ LSp (Finsupp.single P0 (2 * g + 1)) ≤ LSp (Finsupp.single P0 (2 * g)) := by
    intro hle
    have := Submodule.finrank_mono hle
    omega
  have hinv : HPlace.push pi.inv P0 = P0 := by
    have := HPlace.inv_push pi P0
    rwa [hP0] at this
  set D1 : HDiv k F := Finsupp.single P0 (2 * g + 1) with hD1
  let φ : LSp D1 ≃+ LSp D1 :=
    { toFun := fun x => ⟨pi.σ x, (CPMove_mem _ _).2 (inL_single_map_of_push_eq pi hP0 _ ((CPMove_mem _ _).1 x.2))⟩
      invFun := fun x => ⟨pi.σ.symm x,
        (CPMove_mem _ _).2 (inL_single_map_of_push_eq pi.inv hinv _ ((CPMove_mem _ _).1 x.2))⟩
      left_inv := by intro x; ext; simp
      right_inv := by intro x; ext; simp
      map_add' := by intro x y; ext; simp }
  have hsemi : ∀ (c : k) (w : LSp D1), φ (c • w) = c ^ (q ^ s) • φ w := by
    intro c w
    ext
    simp [φ, Algebra.smul_def, map_mul, hpi]
  have hspan := iL q k (LSp D1) hq s hs φ hsemi
  by_contra hno
  apply hnot
  have hle : Submodule.span k {w : LSp D1 | φ w = w} ≤
      (LSp (Finsupp.single P0 (2 * g))).comap (LSp D1).subtype := by
    rw [Submodule.span_le]
    intro w hw
    have hw' : pi.σ (w : F) = w := congrArg Subtype.val hw
    by_contra hw0
    exact hno ⟨w, hw', (CPMove_mem _ _).1 w.2, fun h => hw0 ((CPMove_mem _ _).2 h)⟩
  rw [hspan] at hle
  intro x hx
  exact hle (Submodule.mem_top : (⟨x, hx⟩ : LSp D1) ∈ ⊤)

end O
end PadicSections
