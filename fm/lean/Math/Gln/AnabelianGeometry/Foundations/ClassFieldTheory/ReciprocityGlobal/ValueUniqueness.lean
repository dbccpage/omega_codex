import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityGlobal.Defs
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.StableRoot
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.FrobeniusReduction
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityLocal.ResidueConstants
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {K : Type} [Field K]

theorem galois_apply_of_mem_closureConstantField {p : ℕ} (s : GK K) (c : Cl K) (hc : c ∈ ClosureConstantField (K := K) p) :
    s c ∈ ClosureConstantField (K := K) p := by
  have hle : ClosureConstantField (K := K) p ≤ (ClosureConstantField (K := K) p).comap (s : Cl K →+* Cl K) :=
    Subfield.closure_le.2 fun d hd => Subfield.subset_closure (galois_apply_of_mem_kSet₂ s hd)
  exact hle hc

def constantExtRingEquiv {p : ℕ} (s : GK K) : constantExtensionSubfield p K ≃+* constantExtensionSubfield p K where
  toFun z := ⟨s (z : Cl K), frobeniusQuotientMemConstantExt_stable s (z : Cl K) z.2⟩
  invFun z := ⟨s.symm (z : Cl K), frobeniusQuotientMemConstantExt_stable s.symm (z : Cl K) z.2⟩
  left_inv z := Subtype.ext (s.symm_apply_apply (z : Cl K))
  right_inv z := Subtype.ext (s.apply_symm_apply (z : Cl K))
  map_mul' a b := Subtype.ext (map_mul s (a : Cl K) (b : Cl K))
  map_add' a b := Subtype.ext (map_add s (a : Cl K) (b : Cl K))

theorem constantExtRingEquiv_apply {p : ℕ} (s : GK K) (z : constantExtensionSubfield p K) :
    ((constantExtRingEquiv s z : constantExtensionSubfield p K) : Cl K) = s (z : Cl K) := rfl

theorem constantExtRingEquiv_symm {p : ℕ} (s : GK K) (z : constantExtensionSubfield p K) :
    (((constantExtRingEquiv s).symm z : constantExtensionSubfield p K) : Cl K) = s.symm (z : Cl K) := rfl

theorem constantExtAut_keep {p : ℕ} (s : GK K) :
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.KeepsK (K := ClosureConstantField (K := K) p) (constantExtRingEquiv (p := p) s) := by
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  intro c
  refine ⟨⟨s (c : Cl K), galois_apply_of_mem_closureConstantField s c c.2⟩, ?_⟩
  apply Subtype.ext
  rw [constantExtRingEquiv_apply, coe_algebraMap_closureConstantField₂, coe_algebraMap_closureConstantField₂]

theorem constantExtAut_keepS {p : ℕ} (s : GK K) :
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
    B.KeepsK (K := ClosureConstantField (K := K) p) (constantExtRingEquiv (p := p) s).symm := by
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  intro c
  refine ⟨⟨s.symm (c : Cl K), galois_apply_of_mem_closureConstantField s.symm c c.2⟩, ?_⟩
  apply Subtype.ext
  rw [constantExtRingEquiv_symm, coe_algebraMap_closureConstantField₂, coe_algebraMap_closureConstantField₂]

def constantExtAut {p : ℕ} (s : GK K) :
    (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.ConstantPreservingAut₃ (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)) :=
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  ⟨constantExtRingEquiv s, constantExtAut_keep s, constantExtAut_keepS s⟩

theorem isDivOf_push₄ {k F : Type} [Field k] [Field F] [Algebra k F] (s : B.ConstantPreservingAut₃ k F) {f : F}
    {D : B.HDiv k F} (hfD : B.IsDivOf k F f D) : B.IsDivOf k F (s.σ f) (B.HDiv.push s D) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, B.HPlace.push s V = W := ⟨_, B.HPlace.push_inv s W⟩
  rw [B.HDiv.push_apply, ← map_zpow₀, B.HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hfD V _ (B.IsUnif.of_push s V ht)

theorem isDivOf_unique₈ {k F : Type} [Field k] [Field F] [Algebra k F] (hF : B.IsFunField k F)
    {f : F} {D D' : B.HDiv k F} (h : B.IsDivOf k F f D) (h' : B.IsDivOf k F f D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF V
  have e := (h V t ht).symm.trans (h' V t ht)
  exact zpow_right_injective₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)) ht.1.ne e

theorem isDivOf_pow₉ {k F : Type} [Field k] [Field F] [Algebra k F] {f : F} {D : B.HDiv k F}
    (h : B.IsDivOf k F f D) (n : ℕ) : B.IsDivOf k F (f ^ n) ((n : ℤ) • D) := by
  intro V t ht
  rw [map_pow, h V t ht, Finsupp.smul_apply, smul_eq_mul, mul_comm, zpow_mul, zpow_natCast]

theorem isDivOf_mul₁₁ {k F : Type} [Field k] [Field F] [Algebra k F] {f g : F} {D E : B.HDiv k F}
    (hf : B.IsDivOf k F f D) (hg : B.IsDivOf k F g E) : B.IsDivOf k F (f * g) (D + E) := by
  intro V t ht
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]

theorem place_value_unique₅ {k F : Type} [Field k] [Field F] [Algebra k F] (V : B.HPlace k F) {f : F}
    {c c' : k} (h : PadicSections.V.IsValueAtPlace V f c) (h' : PadicSections.V.IsValueAtPlace V f c') : c = c' := by
  by_contra hne
  have hd : c' - c ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have h1 : V.1.valuation (algebraMap k F (c' - c)) < 1 := by
    have := Valuation.map_sub V.1.valuation (f - algebraMap k F c) (f - algebraMap k F c')
    rw [show f - algebraMap k F c - (f - algebraMap k F c') = algebraMap k F (c' - c) by
      rw [map_sub]; ring] at this
    exact lt_of_le_of_lt this (max_lt h h')
  have h2 : V.1.valuation (algebraMap k F (c' - c)) = 1 := by
    have hm := V.2.1 (c' - c)
    have hi := V.2.1 (c' - c)⁻¹
    rw [map_inv₀] at hi
    have h0 : algebraMap k F (c' - c) ≠ 0 := (map_ne_zero (algebraMap k F)).2 hd
    refine le_antisymm ((V.1.valuation_le_one_iff _).2 hm) ?_
    have h3 := (V.1.valuation_le_one_iff _).2 hi
    rw [map_inv₀] at h3
    have h4 : 0 < V.1.valuation (algebraMap k F (c' - c)) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0)
    exact (inv_le_one₀ h4).1 h3
  exact absurd h2 (ne_of_lt h1)

end FunctionFieldLFunctionRoots
end G
end PadicSections
