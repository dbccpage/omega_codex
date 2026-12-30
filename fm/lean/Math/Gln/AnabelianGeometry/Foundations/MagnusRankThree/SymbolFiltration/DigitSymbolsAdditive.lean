import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolFiltration.Part02
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.LinearData.SymbolSubgroup
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.NormalForm.Inversions
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.FiltrationProperties

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration MagnusFiltration.SurfaceWeightFiltration MagnusFiltration.SurfaceWordRingMaps MagnusFiltration.SurfaceMagnusMaps

theorem normal_of_mem_rankThreeSymbolSubgroup {g : ℕ} (hg : 1 ≤ g) {s : IntWordComb (SL g)} (hs : s ∈ rankThreeSymbolSubgroup g hg) :
    ∀ l ∈ s.support, SNormal hg l := by
  intro l hl
  by_contra hn
  exact (Finsupp.mem_support_iff.mp hl) (((mem_rankThreeSymbolSubgroup_iff hg s).mp hs).1.1 l hn)

theorem digitSymbol_mul_sub_add_mem (hR : AdaptedNormalWords) (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (g : ℕ) (hg : 3 ≤ g)
    (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F) (hF : IsPresented p F x {surfaceWord g})
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (hκ : S2Adapted p g (by omega) κ)
    (w r : ℕ) (hwr : r + 1 ≤ w) (sg : ℕ → F → IntWordComb (SL g))
    (hsg : ∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, IsSymbolModDigits p g w r (by omega) κ x m f (sg m f)) :
    ∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, ∀ f' ∈ SurfaceMagnusStep p g w x m,
      sg m (f * f') - (sg m f + sg m f') ∈ WordWeightFiltration p (fun _ : SL g => w) (m + r) := by
  intro m hm f hf f' hf'
  have hw : 1 ≤ w := by omega
  obtain ⟨φ, hφ⟩ := exists_good p hw x hF (m + r)
  have hff : f * f' ∈ SurfaceMagnusStep p g w x m := Subgroup.mul_mem _ hf hf'
  have e1 := (hsg m hm f hf).2.2 φ hφ.1 hφ.2
  have e2 := (hsg m hm f' hf').2.2 φ hφ.1 hφ.2
  have e3 := (hsg m hm _ hff).2.2 φ hφ.1 hφ.2
  have hA := mem_J p hw x hF (by omega : m ≤ m + r) φ hφ f hf
  have hA' := mem_J p hw x hF (by omega : m ≤ m + r) φ hφ f' hf'
  rw [e1, add_sub_cancel_left] at hA
  rw [e2, add_sub_cancel_left] at hA'
  have hm3 : (φ (f * f') : SurfaceWordRing p g w (m + r)) = φ f * φ f' := by rw [map_mul, Units.val_mul]
  rw [e1, e2, e3] at hm3
  have h0 := eq_zero (by omega : m + r ≤ m + m) (mul_mem hA hA')
  have key : SurfaceWordRing.mk p g w (m + r) (s3back p (m + r) g κ (wordCombToFreeAlgebra (sg m (f * f') - (sg m f + sg m f')))) = 0 := by
    rw [wordCombToFreeAlgebra_sub, wordCombToFreeAlgebra_add, map_sub, map_add, map_sub, map_add]
    have : SurfaceWordRing.mk p g w (m + r) (s3back p (m + r) g κ (wordCombToFreeAlgebra (sg m (f * f')))) =
        SurfaceWordRing.mk p g w (m + r) (s3back p (m + r) g κ (wordCombToFreeAlgebra (sg m f))) +
        SurfaceWordRing.mk p g w (m + r) (s3back p (m + r) g κ (wordCombToFreeAlgebra (sg m f'))) +
        SurfaceWordRing.mk p g w (m + r) (s3back p (m + r) g κ (wordCombToFreeAlgebra (sg m f))) *
        SurfaceWordRing.mk p g w (m + r) (s3back p (m + r) g κ (wordCombToFreeAlgebra (sg m f'))) := by
      have := hm3
      rw [add_mul, one_mul, mul_add, mul_one] at this
      rw [← add_left_cancel_iff (a := 1), this]; abel
    rw [this, h0]; abel
  have hP : sg m (f * f') - (sg m f + sg m f') ∈ rankThreeSymbolSubgroup g (by omega) :=
    sub_mem (hsg m hm _ hff).1 (add_mem (hsg m hm f hf).1 (hsg m hm f' hf').1)
  exact ((hR p hp g hg κ hκ w (m + r) (m + r) hw le_rfl).2 _ (normal_of_mem_rankThreeSymbolSubgroup _ hP)).mp key

theorem digitSymbol_mem_iff_mem_surfaceMagnusStep (hR : AdaptedNormalWords) (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (g : ℕ) (hg : 3 ≤ g)
    (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F) (hF : IsPresented p F x {surfaceWord g})
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (hκ : S2Adapted p g (by omega) κ)
    (w r : ℕ) (hwr : r + 1 ≤ w) (sg : ℕ → F → IntWordComb (SL g))
    (hsg : ∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, IsSymbolModDigits p g w r (by omega) κ x m f (sg m f)) :
    ∀ m m', w ≤ m → m ≤ m' → m' ≤ m + r → ∀ f ∈ SurfaceMagnusStep p g w x m,
      (sg m f ∈ WordWeightFiltration p (fun _ : SL g => w) m' ↔ f ∈ SurfaceMagnusStep p g w x m') := by
  intro m m' hm hmm' hm'r f hf
  have hw : 1 ≤ w := by omega
  have := hF.prop.grp
  obtain ⟨φ, hφ⟩ := exists_good p hw x hF (m + r)
  have e := (hsg m hm f hf).2.2 φ hφ.1 hφ.2
  rw [← (hR p hp g hg κ hκ w m' (m + r) hw hm'r).2 _ (normal_of_mem_rankThreeSymbolSubgroup _ (hsg m hm f hf).1),
    step_eq p x hF m' _ (down_good p hw hm'r x φ hφ), MonoidHom.mem_ker, ← Units.val_eq_one,
    down_val, e, map_add, map_one, proj_mk]
  constructor
  · intro h; rw [h, add_zero]
  · intro h; simpa using h

theorem digitSymbol_sub_succ_mem (hR : AdaptedNormalWords) (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (g : ℕ) (hg : 3 ≤ g)
    (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F) (hF : IsPresented p F x {surfaceWord g})
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (hκ : S2Adapted p g (by omega) κ)
    (w r : ℕ) (hwr : r + 1 ≤ w) (sg : ℕ → F → IntWordComb (SL g))
    (hsg : ∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, IsSymbolModDigits p g w r (by omega) κ x m f (sg m f)) :
    ∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x (m + 1),
      sg m f - sg (m + 1) f ∈ WordWeightFiltration p (fun _ : SL g => w) (m + r) := by
  intro m hm f hf1
  have hw : 1 ≤ w := by omega
  have := hF.prop.grp
  have hf : f ∈ SurfaceMagnusStep p g w x m := SurfaceStepProperties.anti_step p hw x hF (Nat.le_succ m) hf1
  obtain ⟨φ, hφ⟩ := exists_good p hw x hF (m + 1 + r)
  have hle : m + r ≤ m + 1 + r := by omega
  have eb := (hsg (m + 1) (by omega) f hf1).2.2 φ hφ.1 hφ.2
  have es := (hsg m hm f hf).2.2 _ (down_good p hw hle x φ hφ).1 (down_good p hw hle x φ hφ).2
  rw [down_val, eb, map_add, map_one, proj_mk, add_right_inj,
    symbolFiltration_lemma1 p (le_refl (m + r)) hle κ] at es
  have key : SurfaceWordRing.mk p g w (m + r) (s3back p (m + 1 + r) g κ (wordCombToFreeAlgebra (sg m f - sg (m + 1) f))) = 0 := by
    rw [wordCombToFreeAlgebra_sub, map_sub, map_sub, es, sub_self]
  have hP : sg m f - sg (m + 1) f ∈ rankThreeSymbolSubgroup g (by omega) :=
    sub_mem (hsg m hm f hf).1 (hsg (m + 1) (by omega) f hf1).1
  exact ((hR p hp g hg κ hκ w (m + r) (m + 1 + r) hw hle).2 _ (normal_of_mem_rankThreeSymbolSubgroup _ hP)).mp key

end MagnusRankThree
end PadicSections
