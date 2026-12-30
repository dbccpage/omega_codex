import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorsOnDiscs.GenericNonvanishing
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section H
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem mem_and_valuation_eq_one_of_red_ne_zero₂ {i : Fin M.n} {y : F} (h : M.red i y ≠ 0) : y ∈ M.V i ∧ (M.V i).valuation y = 1 := by
  have hm : y ∈ M.V i := by
    by_contra hn; apply h; unfold GaussModel.red; rw [dif_neg hn]
  refine ⟨hm, ?_⟩
  rw [reduction_eq_residueMap M i hm] at h
  exact (residueMap_ne_zero_iff₂ M i _).1 h

theorem isDivOf_red_scaled {i : Fin M.n} {h : F} {c' : Ω} {Es : HDiv κ (M.Fb i)}
    (hd : IsPrincipalDivisorOf (M.red i (algebraMap Ω F c' * h)) Es) {d : Ω}
    (hv : (M.V i).valuation (algebraMap Ω F d * h) = 1) :
    IsDivOf κ (M.Fb i) (M.red i (algebraMap Ω F d * h)) Es := by
  obtain ⟨hym, hyv⟩ := mem_and_valuation_eq_one_of_red_ne_zero₂ M hd.1
  have hc' : c' ≠ 0 := by
    rintro rfl; rw [map_zero, zero_mul, map_zero] at hyv; exact zero_ne_one hyv
  have hy0 : algebraMap Ω F c' * h ≠ 0 := by intro h0; rw [h0, map_zero] at hyv; exact zero_ne_one hyv
  have hcF : algebraMap Ω F c' ≠ 0 := (_root_.map_ne_zero _).2 hc'
  set u := d / c' with hu
  have hz : algebraMap Ω F d * h = algebraMap Ω F u * (algebraMap Ω F c' * h) := by
    rw [hu, map_div₀]; field_simp
  have huv : (M.V i).valuation (algebraMap Ω F u) = 1 := by
    have := hv; rw [hz, map_mul, hyv, mul_one] at this; exact this
  have huO : u ∈ b.O := (algebraMap_mem_valuationRing_iff M i).1 (((M.V i).valuation_le_one_iff _).1 huv.le)
  have hum : algebraMap Ω F u ∈ M.V i := ((M.V i).valuation_le_one_iff _).1 huv.le
  have hred : M.red i (algebraMap Ω F d * h) =
      algebraMap κ (M.Fb i) (b.r ⟨u, huO⟩) * M.red i (algebraMap Ω F c' * h) := by
    rw [hz, LtL_red_mul M hum hym, reduction_eq_residueMap M i hum]
    congr 1
    exact (M.rd i).2.2.2 ⟨u, huO⟩ hum
  have hk : b.r ⟨u, huO⟩ ≠ 0 := by
    intro hk0
    have h1 := (residueMap_ne_zero_iff₂ M i ⟨_, hum⟩).2 huv
    apply h1
    rw [(M.rd i).2.2.2 ⟨u, huO⟩ hum, hk0, map_zero]
  intro W π hπ
  rw [hred, map_mul, hd.2 W π hπ, valuation_algebraMap_const_eq_one₉ W hk, one_mul]

theorem red_sum_smul_eq_sum (i : Fin M.n) {m : ℕ} (y : Fin m → F) (hy : ∀ s, y s ∈ M.V i)
    (lam : Fin m → b.O) :
    (∑ s, algebraMap Ω F (lam s : Ω) * y s) ∈ M.V i ∧
    M.red i (∑ s, algebraMap Ω F (lam s : Ω) * y s) =
      ∑ s, algebraMap κ (M.Fb i) (b.r (lam s)) * M.red i (y s) := by
  have hc : ∀ s, algebraMap Ω F (lam s : Ω) ∈ M.V i := fun s => (algebraMap_mem_valuationRing_iff M i).2 (lam s).2
  set Y : M.V i := ∑ s, (⟨_, hc s⟩ : M.V i) * ⟨y s, hy s⟩ with hY
  have hYc : (Y : F) = ∑ s, algebraMap Ω F (lam s : Ω) * y s := by rw [hY]; push_cast; rfl
  refine ⟨hYc ▸ Y.2, ?_⟩
  rw [← hYc, reduction_eq_residueMap M i Y.2]
  have e3 : (⟨(Y : F), Y.2⟩ : M.V i) = Y := rfl
  rw [e3, hY, map_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [map_mul, reduction_eq_residueMap M i (hy s)]
  congr 1
  exact (M.rd i).2.2.2 (lam s) (hc s)
end H
end PadicSections.G.LocalCurveModels
