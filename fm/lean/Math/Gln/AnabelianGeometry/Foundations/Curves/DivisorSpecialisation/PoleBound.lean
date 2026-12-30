import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialisation.Part01
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.LargeDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.NonspecialDivisor
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section Z2c
variable {k F K L : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k F] [Algebra k K] [Algebra K L] [Algebra F L]

theorem divisor_reduction_iff_eq_mapDomain (V : ValuationSubring K) (r : HPlace K L → HPlace k F)
    (hr : ∀ R P, IsCompositePlace V R P ↔ r R = P) (E : HDiv K L) (E' : HDiv k F) :
    IsDivisorReduction₂ V E E' ↔ E' = E.mapDomain r := by
  constructor
  · intro h; ext P; rw [h P]
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Finsupp.single_apply]
    by_cases hR : r R = P
    · rw [if_pos ((hr R P).2 hR), if_pos hR]
    · rw [if_neg (fun h => hR ((hr R P).1 h)), if_neg hR]
  · intro h P; rw [h]
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Finsupp.single_apply]
    by_cases hR : r R = P
    · rw [if_pos ((hr R P).2 hR), if_pos hR]
    · rw [if_neg (fun h => hR ((hr R P).1 h)), if_neg hR]

theorem valuation_eq_of_isUnif₁₀ {R : HPlace K L} {t t' : L} (ht : IsUnif R t) (ht' : IsUnif R t') :
    R.1.valuation t = R.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem inL_smul_single_algebraMap (hy : IsConstantFieldExtension₂ k F K L) {o : HPlace k F} {o' : HPlace K L}
    (ho : o'.1.comap (algebraMap F L) = o.1) (N : ℤ) {f : F} (hf : InL (N • Finsupp.single o 1) f) :
    InL (N • Finsupp.single o' 1) (algebraMap F L f) := by
  obtain ⟨hk, hK, hF, hL, hCS, hc, hW, hQ⟩ := hy
  intro R t ht
  by_cases hRo : R = o'
  · subst hRo
    obtain ⟨t0, ht0⟩ := (PadicSections.V.CBaseT_base k F hF).2.1 o
    have ht0' := (hW o).2 R ho t0 ht0
    have h1 := hf o t0 ht0
    have e1 : (N • Finsupp.single R (1:ℤ)) R = N := by simp
    have e2 : (N • Finsupp.single o (1:ℤ)) o = N := by simp
    rw [e2, ← map_zpow₀] at h1
    rw [e1, valuation_eq_of_isUnif₁₀ ht ht0', ← map_zpow₀, ← map_zpow₀ (algebraMap F L)]
    exact (valuation_le_iff_of_comap_eq₃ ho f (t0 ^ (-N))).1 h1
  · have h0 : (N • Finsupp.single o' (1:ℤ)) R = 0 := by simp [Finsupp.single_apply, hRo, Ne.symm hRo]
    rw [h0, neg_zero, zpow_zero]
    by_cases htop : R.1.comap (algebraMap F L) = ⊤
    · have h : f ∈ R.1.comap (algebraMap F L) := by rw [htop]; exact ValuationSubring.mem_top f
      exact (R.1.valuation_le_one_iff _).2 h
    · let W : HPlace k F := ⟨R.1.comap (algebraMap F L), fun c => by
        show algebraMap F L (algebraMap k F c) ∈ R.1
        rw [hc]; exact R.2.1 _, htop⟩
      have hWo : W ≠ o := by
        intro e
        apply hRo
        exact (hW o).1.unique (y₁ := R) (y₂ := o') (by rw [← e]) ho
      obtain ⟨t1, ht1⟩ := (PadicSections.V.CBaseT_base k F hF).2.1 W
      have h1 := hf W t1 ht1
      have h0 : (N • Finsupp.single o (1:ℤ)) W = 0 := by simp [Finsupp.single_apply, hWo, Ne.symm hWo]
      rw [h0, neg_zero, zpow_zero] at h1
      have h2 : f ∈ W.1 := (W.1.valuation_le_one_iff _).1 h1
      exact (R.1.valuation_le_one_iff _).2 h2


theorem finrank_riemannRochSpace_smul_single_le (hy : IsConstantFieldExtension₂ k F K L) {o : HPlace k F} {o' : HPlace K L}
    (ho : o'.1.comap (algebraMap F L) = o.1) (N : ℤ) :
    Module.finrank k (LSp (N • Finsupp.single o (1:ℤ))) ≤ Module.finrank K (LSp (N • Finsupp.single o' (1:ℤ))) := by
  obtain ⟨hk, hK, hF, hL, hCS, hc, hW, hQ⟩ := hy
  haveI := hk; haveI := hK
  obtain ⟨⟨g, hg⟩, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨⟨g', hg'⟩, -⟩ := PadicSections.V.CBaseT_base K L hL
  haveI := (hg.1 (N • Finsupp.single o (1:ℤ))).1
  haveI := (hg'.1 (N • Finsupp.single o' (1:ℤ))).1
  set S := LSp (N • Finsupp.single o (1:ℤ))
  set b := Module.finBasis k S
  set c : Fin (Module.finrank k S) → F := fun i => (b i : F)
  have hcl : LinearIndependent k c := b.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
  have hinj : Function.Injective c := hcl.injective
  set s : Finset F := Finset.univ.image c
  let gs : Fin (Module.finrank k S) → s := fun i => ⟨c i, Finset.mem_image_of_mem c (Finset.mem_univ i)⟩
  have hgi : Function.Injective gs := fun i j h => hinj (by simpa [gs] using congrArg Subtype.val h)
  have hgs : Function.Surjective gs := fun x => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 x.2
    exact ⟨i, Subtype.ext hi⟩
  have hs : LinearIndependent k (fun x : s => (x : F)) :=
    (linearIndependent_equiv (Equiv.ofBijective gs ⟨hgi, hgs⟩)).1 hcl
  have hs' := hCS.2 s hs
  have hv : LinearIndependent K (fun i => algebraMap F L (c i)) := hs'.comp gs hgi
  have hmem : ∀ i, algebraMap F L (c i) ∈ LSp (N • Finsupp.single o' (1:ℤ)) := fun i =>
    PadicSections.G.mem_riemannRochSpace_iff_inL₃.2 (inL_smul_single_algebraMap ⟨hk, hK, hF, hL, hCS, hc, hW, hQ⟩ ho N
      (PadicSections.G.mem_riemannRochSpace_iff_inL₃.1 (b i).2))
  have hv' : LinearIndependent K
      (fun i => (⟨algebraMap F L (c i), hmem i⟩ : LSp (N • Finsupp.single o' (1:ℤ)))) :=
    LinearIndependent.of_comp (LSp _).subtype hv
  have := hv'.fintype_card_le_finrank
  simpa using this

theorem LtL_Z2c_cm_o (hy : IsConstantFieldExtension₂ k F K L) {V : ValuationSubring K} (hV : IsRationalValuationSubring (k := k) V)
    {o : HPlace k F} {o' : HPlace K L} (ho : o'.1.comap (algebraMap F L) = o.1) : IsCompositePlace V o' o := by
  obtain ⟨hk, hK, hF, hL, hCS, hc, hW, hQ⟩ := hy
  haveI := hk
  intro z
  constructor
  · intro hz
    obtain ⟨c, hc1⟩ := exists_constant_valuation_sub_lt_one₂ hF o hz
    refine ⟨algebraMap k K c, hV.2.1 c, ?_⟩
    show o'.1.valuation (algebraMap F L z - algebraMap K L (algebraMap k K c)) < 1
    rw [← hc, ← map_sub]
    have h2 := (valuation_le_iff_of_comap_eq₃ ho 1 (z - algebraMap k F c)).not
    rw [not_le, not_le, Valuation.map_one, map_one, Valuation.map_one] at h2
    exact h2.1 hc1
  · rintro ⟨a, -, ha⟩
    have h1 := valuation_le_one_of_val₃ ha
    have h2 : algebraMap F L z ∈ o'.1 := (o'.1.valuation_le_one_iff _).1 h1
    have h3 : z ∈ o'.1.comap (algebraMap F L) := h2
    rw [ho] at h3; exact h3

theorem nonneg_of_divisor_reduction {V : ValuationSubring K} {E : HDiv K L} {E' : HDiv k F} (h : IsDivisorReduction₂ V E E')
    (hE : 0 ≤ E) : 0 ≤ E' := by
  intro P; rw [h P]; exact Finset.sum_nonneg fun R _ => hE R

end Z2c
end PadicSections.G.LocalCurveModels
