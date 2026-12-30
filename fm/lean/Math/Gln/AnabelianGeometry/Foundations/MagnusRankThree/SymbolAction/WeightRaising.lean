import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolAction.LetterStatement
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolAction.Products
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolAction.LettersRaiseFiltration
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolFiltration.Main
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.SurfaceFiltration

namespace PadicSections
namespace MagnusRankThree
open PadicSections.MagnusFiltration PadicSections.MagnusFiltration.SurfaceWeightFiltration PadicSections.MagnusFiltration.SurfaceWordRingMaps PadicSections.MagnusFiltration.SurfaceMagnusMaps

theorem int_pow_dvd_of_padicInt_cast_eq_pow_mul (p : ℕ) [Fact p.Prime] {c : ℤ} {r : ℕ} {z : ℤ_[p]}
    (h : (c : ℤ_[p]) = (p : ℤ_[p]) ^ r * z) : (p : ℤ) ^ r ∣ c := by
  have := (PadicInt.norm_int_le_pow_iff_dvd (p := p) (k := c) (n := r)).1 (by
    rw [h, norm_mul, PadicInt.norm_p_pow]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one z))
  exact_mod_cast this

theorem mem_step_weight (p : ℕ) [Fact p.Prime] {g w : ℕ} (hw : 1 ≤ w) {F : Type} [Group F]
    [TopologicalSpace F] (x : SL g → F) (hF : IsPresented p F x {surfaceWord g}) (f : F) :
    f ∈ SurfaceMagnusStep p g w x w := by
  obtain ⟨φ, hφ⟩ := exists_good p hw x hF w
  rw [step_eq p x hF w φ hφ, MonoidHom.mem_ker]
  apply Units.ext
  have := eq_zero le_rfl (img p x hF w φ hφ f)
  rw [Units.val_one]; exact sub_eq_zero.mp this

theorem map_sub_one_mem_weightIdeal_of_mem_step (p : ℕ) [Fact p.Prime] {g w : ℕ} (hw : 1 ≤ w) {F : Type} [Group F]
    [TopologicalSpace F] (x : SL g → F) (hF : IsPresented p F x {surfaceWord g}) {m L : ℕ}
    (hmL : m ≤ L) (φ : F →* (SurfaceWordRing p g w L)ˣ) (hφ : Good p g w x L φ) {f : F}
    (hf : f ∈ SurfaceMagnusStep p g w x m) : ((φ f : (SurfaceWordRing p g w L)ˣ) : SurfaceWordRing p g w L) - 1 ∈ J p g w L m := by
  have := hF.prop.grp
  have hd := down_good p hw hmL x φ hφ
  rw [step_eq p x hF m _ hd, MonoidHom.mem_ker] at hf
  apply proj_ker p g hw hmL
  rw [map_one, ← down_val, hf, Units.val_one]


theorem inducedEndRaising_raise (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (g : ℕ) (hg : 3 ≤ g)
    (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F)
    (hF : IsPresented p F x {surfaceWord g})
    (ab : F → (SL g → ℤ_[p])) (hab : Continuous ab) (hadd : ∀ a b, ab (a * b) = ab a + ab b)
    (hx : ∀ i, ab (x i) = Pi.single i 1)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (hκ : S2Adapted p g (by omega) κ)
    (w r : ℕ) (hwr : r + 1 ≤ w) (gen : SL g → F) (hgen : ∀ a, κ (ab (gen a)) = Pi.single a 1)
    (sg : ℕ → F → IntWordComb (SL g))
    (hsg : ∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, IsSymbolModDigits p g w r (by omega) κ x m f (sg m f))
    (φ : MulAut F) (hφ : Continuous φ) (v : ℕ)
    (hv : ∀ a, (gen a)⁻¹ * φ (gen a) ∈ SurfaceMagnusStep p g w x (w + v))
    (L : ℕ) (hL : w + v ≤ L) (φL : F →* (SurfaceWordRing p g w L)ˣ) (hφL : Good p g w x L φL)
    (k : ℕ) (y : SurfaceWordRing p g w L) (hy : y ∈ J p g w L k) :
    CharacteristicSteps.theta p (by omega : 1 ≤ w) x hF L φL hφL φ y - y ∈ J p g w L (k + v) := by
  refine LetterRaisingWeights.shift _ v (fun i => ?_) (fun i => ?_) k y hy
  · rw [CharacteristicSteps.theta_X]; exact CharacteristicSteps.cc_mem p x hF L φL hφL φ i
  · rw [CharacteristicSteps.theta_X, CharacteristicSteps.cc]
    have hd := rankThreeGeneratorRaising_of_steps s2Step p hp g hg F x hF ab hab hadd hx κ hκ w r hwr gen hgen sg hsg φ hφ
      v hv w le_rfl (x i) (mem_step_weight p (w := w) (by omega) x hF (x i))
    have h1 := map_sub_one_mem_weightIdeal_of_mem_step p (by omega) x hF hL φL hφL hd
    rw [← mul_inv_cancel_left (x i) (φ (x i)), map_mul, Units.val_mul, hφL.2 i]
    convert mul_left_mem (1 + SurfaceWordRing.mk p g w L (FreeAlgebra.ι ℤ i)) h1 using 1
    noncomm_ring

theorem inducedEndRaising_gen (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (g : ℕ) (hg : 3 ≤ g)
    (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F)
    (hF : IsPresented p F x {surfaceWord g})
    (ab : F → (SL g → ℤ_[p])) (hab : Continuous ab) (hadd : ∀ a b, ab (a * b) = ab a + ab b)
    (hx : ∀ i, ab (x i) = Pi.single i 1)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (hκ : S2Adapted p g (by omega) κ)
    (w r : ℕ) (hwr : r + 1 ≤ w) (gen : SL g → F) (hgen : ∀ a, κ (ab (gen a)) = Pi.single a 1)
    (sg : ℕ → F → IntWordComb (SL g))
    (hsg : ∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, IsSymbolModDigits p g w r (by omega) κ x m f (sg m f))
    (a : SL g) :
    sg w (gen a) - Finsupp.single [a] 1 ∈ WordWeightFiltration p (fun _ : SL g => w) (w + r) := by
  have hf := mem_step_weight p (w := w) (by omega) x hF (gen a)
  have hs := hsg w le_rfl (gen a) hf
  have h5 := (s3filt p hp g hg F x hF ab hab hadd hx κ hκ w r hwr sg hsg).2.2.2.2 w le_rfl
    (gen a) hf
  have h0 : sg w (gen a) [] = 0 := by
    have h1 := hs.1
    unfold rankThreeSymbolSubgroup at h1
    simp only [AddSubgroup.mem_inf, AddMonoidHom.mem_ker] at h1
    simpa using h1.1.2
  intro l
  rw [listWeight_const, Finsupp.sub_apply]
  match l with
  | [] => simp [h0]
  | [b] =>
    obtain ⟨z, hz⟩ := h5 b
    rw [hgen a, Nat.sub_self, Nat.zero_add] at hz
    rw [List.length_singleton, Nat.one_mul, show w + r - w = r by omega]
    apply int_pow_dvd_of_padicInt_cast_eq_pow_mul p (z := z)
    have e : ((Finsupp.single [a] (1 : ℤ) [b] : ℤ) : ℤ_[p]) =
        (Pi.single a (1 : ℤ_[p]) : SL g → ℤ_[p]) b := by
      by_cases h : b = a
      · subst h; simp
      · simp [h]
    rw [Int.cast_sub, e]; exact hz
  | _ :: _ :: l =>
    rw [List.length_cons, List.length_cons, add_mul, add_mul, Nat.one_mul]
    generalize l.length * w = W
    rw [show w + r - (W + w + w) = 0 by omega, pow_zero]
    exact one_dvd _

end MagnusRankThree
end PadicSections
