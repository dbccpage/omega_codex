import Gln.AnabelianGeometry.Foundations.LinearAlgebra.AnticommutingOperators.Density

namespace PadicSections.G.LocalCurveModels

namespace AnticommutingCommutatorSquare

open Module

variable {K X : Type} [Field K] [AddCommGroup X] [Module K X]

theorem restr_unit (M : Submodule K X) [FiniteDimensional K M] (t : X →+ X)
    (ht : ∀ (c : K) (x : X), t (c • x) = c • t x) (hM : ∀ x ∈ M, t x ∈ M)
    (hinj : Function.Injective t) :
    ∃ w : (Module.End K M)ˣ, (∀ x : M, (w.1 x).1 = t x.1) ∧ (∀ x : M, t ((w⁻¹).1 x).1 = x.1) := by
  let f : Module.End K M :=
    { toFun := fun x => ⟨t x.1, hM _ x.2⟩
      map_add' := fun x y => Subtype.ext (t.map_add x.1 y.1)
      map_smul' := fun c x => Subtype.ext (ht c x.1) }
  have hf : Function.Injective f := fun x y h => Subtype.ext (hinj (congrArg Subtype.val h))
  have hs : Function.Surjective f := LinearMap.injective_iff_surjective.mp hf
  let e := LinearEquiv.ofBijective f ⟨hf, hs⟩
  refine ⟨⟨e.toLinearMap, e.symm.toLinearMap, ?_, ?_⟩, fun x => rfl, fun x => ?_⟩
  · ext x; simp
  · ext x; simp
  · have := e.apply_symm_apply x
    exact congrArg Subtype.val this

section P

variable [CharZero K]

def cm2 (t t' : Fin 4 → X →+ X) (x : X) : X :=
  (t 2 (t 3 (t' 2 (t' 3 (t 2 (t 3 (t' 2 (t' 3 x))) - x)))) - (t 2 (t 3 (t' 2 (t' 3 x))) - x))

theorem pkg (M : Submodule K X) [FiniteDimensional K M] (t t' : Fin 4 → X →+ X)
    (hinv : ∀ i x, t' i (t i x) = x)
    (hK : ∀ i (c : K) (x : X), t i (c • x) = c • t i x) (hM : ∀ i, ∀ x ∈ M, t i x ∈ M)
    (m n : K) (h01 : ∀ x, t 0 (t 1 x) = -(t 1 (t 0 x))) (h00 : ∀ x, t 0 (t 0 x) = m • x)
    (h11 : ∀ x, t 1 (t 1 x) = n • x)
    (hc : ∀ i j : Fin 4, i < 2 → 2 ≤ j → ∀ x, t i (t j x) = t j (t i x))
    (hL : finrank K M ≤ 4) (hC : ∃ x ∈ M, cm2 t t' x ≠ 0) :
    ∃ w : Fin 4 → (Module.End K M)ˣ, (∀ i x, ((w i).1 x).1 = t i x.1) ∧ finrank K M = 4 ∧
      (∀ N : Submodule K M, (∀ i, ∀ x ∈ N, (w i).1 x ∈ N) → N = ⊥ ∨ N = ⊤) ∧
      (∀ η : Module.End K M, (∀ i, (w i).1 * η = η * (w i).1) → ∃ c : K, η = c • 1) ∧
      Algebra.adjoin K (Set.range fun i => (w i).1) = ⊤ := by
  have hinj : ∀ i, Function.Injective (t i) := fun i x y h => by
    have := congrArg (t' i) h; rwa [hinv, hinv] at this
  choose w hw hw' using fun i => restr_unit M (t i) (hK i) (hM i) (hinj i)
  have hwi : ∀ i (x : M), ((w i)⁻¹.1 x).1 = t' i x.1 := fun i x => by
    have := congrArg (t' i) (hw' i x); rwa [hinv] at this
  obtain ⟨x0, hx0M, hx0⟩ := hC
  have hx0' : x0 ≠ 0 := by
    rintro rfl; apply hx0; simp [cm2]
  have hnt : Nontrivial M := ⟨⟨⟨x0, hx0M⟩, 0, fun h => hx0' (congrArg Subtype.val h)⟩⟩
  have hm : m ≠ 0 := by
    intro hm0; apply hx0'
    exact hinj 0 (hinj 0 (by rw [h00, hm0, zero_smul, map_zero, map_zero]))
  have hn : n ≠ 0 := by
    intro hn0; apply hx0'
    exact hinj 1 (hinj 1 (by rw [h11, hn0, zero_smul, map_zero, map_zero]))
  have ha : (w 0).1 * (w 0).1 = m • 1 := LinearMap.ext fun x => Subtype.ext (by
    simp only [Module.End.mul_apply, hw, LinearMap.smul_apply, Module.End.one_apply,
      Submodule.coe_smul]
    exact h00 x.1)
  have hb : (w 1).1 * (w 1).1 = n • 1 := LinearMap.ext fun x => Subtype.ext (by
    simp only [Module.End.mul_apply, hw, LinearMap.smul_apply, Module.End.one_apply,
      Submodule.coe_smul]
    exact h11 x.1)
  have hab : (w 0).1 * (w 1).1 = -((w 1).1 * (w 0).1) := LinearMap.ext fun x => Subtype.ext (by
    simp only [Module.End.mul_apply, hw, LinearMap.neg_apply, Submodule.coe_neg]
    exact h01 x.1)
  have hcm : ∀ i j : Fin 4, i < 2 → 2 ≤ j → (w i).1 * (w j).1 = (w j).1 * (w i).1 :=
    fun i j hi hj => LinearMap.ext fun x => Subtype.ext (by
      simp only [Module.End.mul_apply, hw]
      exact hc i j hi hj x.1)
  have hua := hcm 0 2 (by decide) (by decide)
  have hub := hcm 1 2 (by decide) (by decide)
  have hva := hcm 0 3 (by decide) (by decide)
  have hvb := hcm 1 3 (by decide) (by decide)
  have hCM : (((w 2) * (w 3) * (w 2)⁻¹ * (w 3)⁻¹).1 - 1) ^ 2 ≠ 0 := by
    intro h; apply hx0
    have := congrArg (fun φ : Module.End K M => (φ ⟨x0, hx0M⟩).1) h
    simp only [pow_two, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
      Units.val_mul, Submodule.coe_sub, hw, hwi, LinearMap.zero_apply, ZeroMemClass.coe_zero] at this
    simpa [cm2] using this
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  obtain ⟨h4, hsim⟩ := AnticommutingSimpleDimensionFour.four_simple h2 (w 0).1 (w 1).1 (w 2) (w 3) m n hm hn ha hb hab
    hua hub hva hvb hL hCM
  have hcom : ∀ η : Module.End K M, (∀ i, (w i).1 * η = η * (w i).1) → ∃ c : K, η = c • 1 :=
    fun η hη => AnticommutingCommutant.commutant (w 0).1 (w 1).1 (w 2) (w 3) m n hm hn ha hb hab hua hub hva hvb
      h4 hsim hCM η (hη 0) (hη 1) (hη 2) (hη 3)
  refine ⟨w, hw, h4, fun N hN => hsim N (hN 0) (hN 1) (hN 2) (hN 3), hcom, ?_⟩
  have mem : ∀ i, (w i).1 ∈ Algebra.adjoin K (Set.range fun i => (w i).1) :=
    fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  apply AnticommutingDensity.dense
  · intro N hN
    exact hsim N (hN _ (mem 0)) (hN _ (mem 1)) (hN _ (mem 2)) (hN _ (mem 3))
  · intro η hη
    exact hcom η fun i => hη _ (mem i)

end P

end AnticommutingCommutatorSquare
end PadicSections.G.LocalCurveModels
