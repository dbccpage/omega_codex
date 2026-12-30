import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.GeometricCurve
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem valuation_eq_of_isUnif₁₄ {y : B.HPlace k L} {s t : L} (hs : B.IsUnif y s) (ht : B.IsUnif y t) :
    y.1.valuation s = y.1.valuation t :=
  le_antisymm (ht.2 s hs.1) (hs.2 t ht.1)

theorem exists_differential_update_ne_zero {g : ℤ} {K0 : B.HDiv k L} {om : (B.HPlace k L → L) →ₗ[k] k}
    (hW : WeilDifferentialData k L g K0 om) (y : B.HPlace k L) : ∃ e : L,
    (∀ t, B.IsUnif y t → y.1.valuation e ≤ y.1.valuation t ^ (-(K0 y) - 1)) ∧
    om (Function.update (0 : B.HPlace k L → L) y e) ≠ 0 := by
  obtain ⟨-, -, -, -, -, hA, -, -⟩ := hW
  have hn : ¬ (K0 + Finsupp.single y 1 ≤ K0) := by
    intro h
    have := h y
    simp at this
  rw [← hA] at hn
  push Not at hn
  obtain ⟨a, ha, hom⟩ := hn
  have ha' : Function.update a y 0 ∈ PadicSections.K.RrA K0 := by
    intro V t ht
    by_cases hV : V = y
    · subst hV
      simp
    · rw [Function.update_of_ne hV]
      have := ha V t ht
      simpa [Finsupp.single_apply, Ne.symm hV] using this
  have hsplit : a = Function.update a y 0 + Function.update (0 : B.HPlace k L → L) y (a y) := by
    funext V
    by_cases hV : V = y
    · subst hV; simp
    · simp [Function.update_of_ne hV]
  refine ⟨a y, fun t ht => ?_, fun h0 => hom ?_⟩
  · have := ha y t ht
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    rwa [show -(K0 y + 1) = -(K0 y) - 1 by ring] at this
  · rw [hsplit, map_add, (hA K0).2 le_rfl _ ha', h0, add_zero]

theorem update_mem_repartitions {K0 : B.HDiv k L} (y : B.HPlace k L) (e : L)
    (he : ∀ t, B.IsUnif y t → y.1.valuation e ≤ y.1.valuation t ^ (-(K0 y) - 1)) :
    Function.update (0 : B.HPlace k L → L) y e ∈ PadicSections.K.RepartitionSpace k L := by
  refine Submodule.subset_span (Set.mem_iUnion.2 ⟨K0 + Finsupp.single y 1, ?_⟩)
  intro V t ht
  by_cases hV : V = y
  · subst hV
    simp only [Function.update_self, Finsupp.add_apply, Finsupp.single_eq_same]
    rw [show -(K0 V + 1) = -(K0 V) - 1 by ring]
    exact he t ht
  · rw [Function.update_of_ne hV]
    simp

theorem eq_zero_of_differential_smul_eq_zero {g : ℤ} {K0 : B.HDiv k L} {om : (B.HPlace k L → L) →ₗ[k] k}
    (hW : WeilDifferentialData k L g K0 om) [Nonempty (B.HPlace k L)] (Δ : L)
    (h : ∀ ξ ∈ PadicSections.K.RepartitionSpace k L, om (Δ • ξ) = 0) : Δ = 0 := by
  by_contra hΔ
  obtain ⟨y⟩ := (inferInstance : Nonempty (B.HPlace k L))
  obtain ⟨e, he, hom⟩ := exists_differential_update_ne_zero hW y
  have hm := update_mem_repartitions (K0 := K0) y e he
  apply hom
  have := h (Δ⁻¹ • Function.update (0 : B.HPlace k L → L) y e) (Submodule.smul_mem _ _ hm)
  rwa [smul_smul, mul_inv_cancel₀ hΔ, one_smul] at this

end

theorem order_ge_frobenius_mul {k L : Type} [Field k] [Field L] [Algebra k L] (φ : L →+* L) (q : ℕ)
    (hq : 0 < q) (hs : ∀ f : L, ∃ g : L, g ^ q = φ f) (hsur : ∀ g : L, ∃ f : L, φ f = g ^ q)
    (x y : B.HPlace k L) (hxy : y.1 = x.1.comap φ) (a : L) (n : ℤ) (ha : Og y a n) :
    Og x (φ a) ((q : ℤ) * n) := by
  intro s hsx
  obtain ⟨t', ht'⟩ := hsur s
  have heq : (y.1.valuation).IsEquiv (x.1.valuation.comap φ) := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro b
    rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
      ValuationSubring.valuation_le_one_iff, hxy]
    rfl
  have hw : ∀ b, (x.1.valuation.comap φ) b = x.1.valuation (φ b) := fun b => rfl
  have hlt : ∀ b, y.1.valuation b < 1 ↔ x.1.valuation (φ b) < 1 := by
    intro b
    have := heq.lt_iff_lt (x := b) (y := 1)
    rwa [map_one, map_one] at this
  have hle : ∀ b c, y.1.valuation b ≤ y.1.valuation c ↔ x.1.valuation (φ b) ≤ x.1.valuation (φ c) := by
    intro b c
    exact heq.le_iff_le
  have hu : B.IsUnif y t' := by
    refine ⟨(hlt t').2 ?_, fun b hb => ?_⟩
    · rw [ht', map_pow]
      exact pow_lt_one₀ zero_le hsx.1 hq.ne'
    · rw [hle, ht', map_pow]
      obtain ⟨g, hg⟩ := hs b
      have hb' := (hlt b).1 hb
      rw [← hg, map_pow] at hb' ⊢
      have hg1 : x.1.valuation g < 1 := by
        by_contra hc
        push Not at hc
        exact absurd (one_le_pow₀ hc : (1 : _) ≤ x.1.valuation g ^ q) (not_le.2 hb')
      exact pow_le_pow_left₀ zero_le (hsx.2 g hg1) q
  have h1 := ha t' hu
  rw [← map_zpow₀, hle, map_zpow₀, map_zpow₀, ht', map_pow] at h1
  rwa [zpow_mul, zpow_natCast]

theorem exists_pow_card_eq_frobenius_and_frobenius_eq_pow {ka K k L : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field k]
    [IsAlgClosed k] [Field L] [Algebra ka k] [Algebra k L] [Algebra K L] (φ : L →ₐ[k] L)
    (hcl : Subfield.closure (Set.range (algebraMap K L) ∪ Set.range (algebraMap k L)) = ⊤)
    (hφ : ∀ f, φ (algebraMap K L f) = algebraMap K L f ^ Nat.card ka) :
    (∀ f : L, ∃ g : L, g ^ Nat.card ka = φ f) ∧ ∀ g : L, ∃ f : L, φ f = g ^ Nat.card ka := by
  obtain ⟨p, hp⟩ := CharP.exists ka
  haveI := Fintype.ofFinite ka
  obtain ⟨n, hpr, hcard⟩ := FiniteField.card ka p
  haveI : Fact p.Prime := ⟨hpr⟩
  haveI : CharP k p := charP_of_injective_algebraMap (algebraMap ka k).injective p
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  haveI : ExpChar L p := ExpChar.prime hpr
  have hq : Nat.card ka = p ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card, hcard]
  have hFq : ∀ z : L, iterateFrobenius L p n z = z ^ Nat.card ka := by
    intro z; rw [hq, iterateFrobenius_def]
  have hroot : ∀ c : k, ∃ z : k, z ^ Nat.card ka = c := fun c =>
    IsAlgClosed.exists_pow_nat_eq c Nat.card_pos
  constructor
  · have hS : Subfield.closure (Set.range (algebraMap K L) ∪ Set.range (algebraMap k L)) ≤
        ((iterateFrobenius L p n).fieldRange).comap (φ : L →+* L) := by
      rw [Subfield.closure_le]
      rintro z (⟨b, rfl⟩ | ⟨c, rfl⟩)
      · refine ⟨algebraMap K L b, ?_⟩
        rw [hFq]; exact (hφ b).symm
      · obtain ⟨z, hz⟩ := hroot c
        refine ⟨algebraMap k L z, ?_⟩
        rw [hFq, ← map_pow, hz]
        exact (φ.commutes c).symm
    intro f
    obtain ⟨g, hg⟩ := hS (hcl ▸ Subfield.mem_top f)
    exact ⟨g, by rw [← hFq]; exact hg⟩
  · have hT : Subfield.closure (Set.range (algebraMap K L) ∪ Set.range (algebraMap k L)) ≤
        ((φ : L →+* L).fieldRange).comap (iterateFrobenius L p n) := by
      rw [Subfield.closure_le]
      rintro z (⟨b, rfl⟩ | ⟨c, rfl⟩)
      · refine ⟨algebraMap K L b, ?_⟩
        rw [hFq]; exact hφ b
      · refine ⟨algebraMap k L (c ^ Nat.card ka), ?_⟩
        rw [hFq, ← map_pow]
        exact φ.commutes _
    intro g
    obtain ⟨f, hf⟩ := hT (hcl ▸ Subfield.mem_top g)
    exact ⟨f, by rw [← hFq]; exact hf⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
