import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.GaussRing

noncomputable section

namespace PadicSections
namespace G

variable {Om F L : Type} [Field Om] [Field F] [Field L] [Algebra Om F]
  {O : ValuationSubring Om} [Algebra (IsLocalRing.ResidueField O) L]
  {M : Subring F} {red : M →+* L} (hO : ConstantsReduceByResidue O M red) (hP : IsConstantTimesUnitQuotient M red Om)

theorem red_div_red_eq_of_mul_eq {f : F} {x n x' n' : M} (hn : red n ≠ 0) (hn' : red n' ≠ 0)
    (h : f * (n : F) = x) (h' : f * (n' : F) = x') : red x / red n = red x' / red n' := by
  have e : x * n' = x' * n := Subtype.ext (by push_cast; rw [← h, ← h']; ring)
  have := congr_arg red e
  rw [map_mul, map_mul] at this
  rw [div_eq_div_iff hn hn']; exact this

def GaussResidueFun (f : GaussValuationSubringOfReduction hO hP) : L :=
  red f.2.choose / red f.2.choose_spec.choose

theorem gaussResidueFun_eq (f : GaussValuationSubringOfReduction hO hP) {x n : M} (hn : red n ≠ 0)
    (h : (f : F) * (n : F) = x) : GaussResidueFun hO hP f = red x / red n :=
  red_div_red_eq_of_mul_eq f.2.choose_spec.choose_spec.1 hn f.2.choose_spec.choose_spec.2 h

def GaussResidueHom : GaussValuationSubringOfReduction hO hP →+* L where
  toFun := GaussResidueFun hO hP
  map_one' := by
    rw [gaussResidueFun_eq hO hP 1 (n := 1) (x := 1) (by simp) (by simp)]; simp
  map_mul' := by
    intro f g
    obtain ⟨x, n, hn, hf⟩ := f.2
    obtain ⟨x', n', hn', hg⟩ := g.2
    rw [gaussResidueFun_eq hO hP f hn hf, gaussResidueFun_eq hO hP g hn' hg,
      gaussResidueFun_eq hO hP (f * g) (x := x * x') (reduction_mul_ne_zero hn hn')
        (by push_cast; rw [← hf, ← hg]; ring)]
    rw [map_mul, map_mul]; field_simp
  map_zero' := by
    rw [gaussResidueFun_eq hO hP 0 (n := 1) (x := 0) (by simp) (by simp)]; simp
  map_add' := by
    intro f g
    obtain ⟨x, n, hn, hf⟩ := f.2
    obtain ⟨x', n', hn', hg⟩ := g.2
    rw [gaussResidueFun_eq hO hP f hn hf, gaussResidueFun_eq hO hP g hn' hg,
      gaussResidueFun_eq hO hP (f + g) (x := x * n' + x' * n) (reduction_mul_ne_zero hn hn')
        (by push_cast; rw [← hf, ← hg]; ring)]
    rw [map_add, map_mul, map_mul, map_mul]; field_simp

theorem gaussResidueHom_eq (f : GaussValuationSubringOfReduction hO hP) {x n : M} (hn : red n ≠ 0)
    (h : (f : F) * (n : F) = x) : GaussResidueHom hO hP f = red x / red n :=
  gaussResidueFun_eq hO hP f hn h

theorem mem_of_algebraMap_mul_mem_gaussValuationSubring {c : Om} {m : M} (hm : red m ≠ 0)
    (h : algebraMap Om F c * (m : F) ∈ GaussValuationSubringOfReduction hO hP) : c ∈ O := by
  obtain ⟨x, n, hn, he⟩ := h
  by_contra hc
  have hc0 : c ≠ 0 := fun h => hc (h ▸ O.zero_mem)
  have hci : c⁻¹ ∈ O := (O.mem_or_inv_mem c).resolve_left hc
  have hr : IsLocalRing.residue O ⟨c⁻¹, hci⟩ = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1 hu
    have : (c⁻¹ * (v : Om)) = 1 := congr_arg Subtype.val hv
    have hvc : (v : Om) = c := by field_simp at this; exact this
    exact hc (hvc ▸ v.2)
  obtain ⟨h1, h2⟩ := hO ⟨c⁻¹, hci⟩
  have hcF : algebraMap Om F c ≠ 0 := (map_ne_zero _).2 hc0
  have e : m * n = ⟨_, h1⟩ * x := by
    apply Subtype.ext
    simp only [Subring.coe_mul, map_inv₀]
    rw [← he]; field_simp
  have := congr_arg red e
  rw [map_mul, map_mul, h2, hr, map_zero, zero_mul] at this
  exact mul_ne_zero hm hn this

theorem algebraMap_mem_gaussValuationSubring_iff (c : Om) :
    algebraMap Om F c ∈ GaussValuationSubringOfReduction hO hP ↔ c ∈ O := by
  constructor
  · intro h
    refine mem_of_algebraMap_mul_mem_gaussValuationSubring hO hP (m := 1) (by simp) ?_
    simpa using h
  · intro h
    obtain ⟨h1, -⟩ := hO ⟨c, h⟩
    exact ⟨⟨_, h1⟩, 1, by simp, by simp⟩

theorem gaussResidueHom_const (o : O) (h : algebraMap Om F (o : Om) ∈ GaussValuationSubringOfReduction hO hP) :
    GaussResidueHom hO hP ⟨_, h⟩ =
      algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O o) := by
  obtain ⟨h1, h2⟩ := hO o
  rw [gaussResidueHom_eq hO hP _ (x := ⟨_, h1⟩) (n := 1) (by simp) (by simp), h2]; simp

theorem isUnit_iff_gaussResidueHom_ne_zero (f : GaussValuationSubringOfReduction hO hP) :
    IsUnit f ↔ GaussResidueHom hO hP f ≠ 0 := by
  constructor
  · intro hu; exact (hu.map (GaussResidueHom hO hP)).ne_zero
  · intro h
    obtain ⟨x, n, hn, he⟩ := f.2
    have hx : red x ≠ 0 := by
      intro h0; apply h; rw [gaussResidueHom_eq hO hP f hn he, h0, zero_div]
    have hf0 : (f : F) ≠ 0 := by
      intro h0; apply h
      rw [show f = 0 from Subtype.ext h0, map_zero]
    have hinv : (f : F)⁻¹ ∈ GaussValuationSubringOfReduction hO hP := ⟨n, x, hx, by
      have hx0 : (x : F) ≠ 0 := fun h0 => hx (by rw [show x = 0 from Subtype.ext h0, map_zero])
      rw [← he]; field_simp⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hf0)⟩

theorem gaussResidueHom_eq_zero (f : GaussValuationSubringOfReduction hO hP) :
    GaussResidueHom hO hP f = 0 ↔ (GaussValuationSubringOfReduction hO hP).valuation (f : F) < 1 := by
  rw [← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_iff_gaussResidueHom_ne_zero, not_not]

theorem exists_gauss_valuation_eq_algebraMap (a : F) :
    ∃ c : Om, (GaussValuationSubringOfReduction hO hP).valuation a =
      (GaussValuationSubringOfReduction hO hP).valuation (algebraMap Om F c) := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  obtain ⟨c, m, n, hm, hn, he⟩ := hP a ha
  have hn0 : (n : F) ≠ 0 := fun h0 => hn (by rw [show n = 0 from Subtype.ext h0, map_zero])
  have hu : (m : F) / n ∈ GaussValuationSubringOfReduction hO hP := ⟨m, n, hn, by field_simp⟩
  have hunit : IsUnit (⟨_, hu⟩ : GaussValuationSubringOfReduction hO hP) := by
    rw [isUnit_iff_gaussResidueHom_ne_zero, gaussResidueHom_eq hO hP _ hn (x := m) (by simp; field_simp)]
    exact div_ne_zero hm hn
  rw [ValuationSubring.valuation_eq_one_iff] at hunit
  refine ⟨c, ?_⟩
  have : a = algebraMap Om F c * ((m : F) / n) := by rw [mul_div_assoc', ← he]; field_simp
  rw [this, map_mul, hunit, mul_one]

end G
end PadicSections
