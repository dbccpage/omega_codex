import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolFiltration.DigitSymbolsAdditive
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolFiltration.PowersOfUnits

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration MagnusFiltration.SurfaceWeightFiltration MagnusFiltration.SurfaceWordRingMaps MagnusFiltration.SurfaceMagnusMaps

theorem mk_letterSpanElement_eq_sum (p : ℕ) [Fact p.Prime] {g w n N : ℕ} (hg : 3 ≤ g)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (u : Fin 3 → ℤ) :
    SurfaceWordRing.mk p g w n (s3back p N g κ (wordCombToFreeAlgebra (letterSpanElement (rankThreeLetter g hg) u))) =
      ∑ i, (∑ k, u k * padicIntRepresentative p N (κ.symm (Pi.single (rankThreeLetter g hg k) 1) i)) •
        SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i) := by
  unfold letterSpanElement
  simp only [wordCombToFreeAlgebra_eq_linearCombination, map_sum, Finsupp.linearCombination_single, map_zsmul]
  simp only [freeAlgebraWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    s3back, FreeAlgebra.lift_ι_apply, map_sum, map_zsmul]
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem letterSpanElement_mem_rankThreeSymbolSubgroup {g : ℕ} (hg : 3 ≤ g) (u : Fin 3 → ℤ) :
    letterSpanElement (rankThreeLetter g hg) u ∈ rankThreeSymbolSubgroup g (by omega) :=
  sum_mem fun k _ => single_letter_mem_rankThreeSymbolSubgroup (by omega) _ _

theorem exists_symbol_sub_smul_letterSpanElement_mem (hR : AdaptedNormalWords) (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (g : ℕ) (hg : 3 ≤ g)
    (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F) (hF : IsPresented p F x {surfaceWord g})
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (hκ : S2Adapted p g (by omega) κ)
    (w r : ℕ) (hwr : r + 1 ≤ w) (sg : ℕ → F → IntWordComb (SL g))
    (hsg : ∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, IsSymbolModDigits p g w r (by omega) κ x m f (sg m f)) :
    ∀ u : Fin 3 → ℤ, ∀ m, w ≤ m → ∀ μ : ℤ, (p : ℤ) ^ (m - w) ∣ μ →
      ∃ f ∈ SurfaceMagnusStep p g w x m, sg m f - μ • letterSpanElement (rankThreeLetter g hg) u ∈
        WordWeightFiltration p (fun _ : SL g => w) (m + r) := by
  intro u m hm μ hμ
  have hw : 1 ≤ w := by omega
  have := hF.prop.grp
  obtain ⟨φ, hφ⟩ := exists_good p hw x hF (m + r)
  set c : SL g → ℤ := fun i => ∑ k, u k * padicIntRepresentative p (m + r) (κ.symm (Pi.single (rankThreeLetter g hg k) 1) i)
    with hc
  set y : F := (Finset.univ.toList.map fun i => x i ^ c i).prod with hy
  have hlin := symbolFiltration_lemma2 p g w (m + r) φ (img p x hF (m + r) φ hφ) x hφ.2 c
  rw [← hy] at hlin
  have hA := img p x hF (m + r) φ hφ y
  obtain ⟨t, rfl⟩ := hμ
  set e := m - w with he
  have hP0 : (0 : ℤ) < (p : ℤ) ^ (w + r) := by
    have := (Fact.out : p.Prime).pos
    positivity
  set ν : ℕ := (t % (p : ℤ) ^ (w + r)).toNat with hν
  have hνz : (ν : ℤ) = t % (p : ℤ) ^ (w + r) := Int.toNat_of_nonneg (Int.emod_nonneg _ hP0.ne')
  have hdvd : (p : ℤ) ^ (w + r) ∣ (ν : ℤ) - t := by
    rw [hνz, Int.emod_def]; exact ⟨-(t / (p : ℤ) ^ (w + r)), by ring⟩
  have hpow := one_add_pow_prime_pow_mul_sub_mem_weightIdeal (r := r) (by omega) hwr hA e ν
  rw [add_sub_cancel] at hpow
  have hval : ((φ (y ^ (p ^ e * ν)) : (SurfaceWordRing p g w (m + r))ˣ) : SurfaceWordRing p g w (m + r)) =
      ((φ y : (SurfaceWordRing p g w (m + r))ˣ) : SurfaceWordRing p g w (m + r)) ^ (p ^ e * ν) := by
    rw [map_pow, Units.val_pow_eq_pow_val]
  have hJm : ((φ (y ^ (p ^ e * ν)) : (SurfaceWordRing p g w (m + r))ˣ) : SurfaceWordRing p g w (m + r)) - 1 ∈
      J p g w (m + r) m := by
    rw [hval]
    have e1 : ((φ y : (SurfaceWordRing p g w (m + r))ˣ) : SurfaceWordRing p g w (m + r)) ^ (p ^ e * ν) - 1 =
        (((φ y : (SurfaceWordRing p g w (m + r))ˣ) : SurfaceWordRing p g w (m + r)) ^ (p ^ e * ν) - 1 -
          (ν : SurfaceWordRing p g w (m + r)) * ((p : SurfaceWordRing p g w (m + r)) ^ e *
            (((φ y : (SurfaceWordRing p g w (m + r))ˣ) : SurfaceWordRing p g w (m + r)) - 1))) +
        (ν : SurfaceWordRing p g w (m + r)) * ((p : SurfaceWordRing p g w (m + r)) ^ e *
            (((φ y : (SurfaceWordRing p g w (m + r))ˣ) : SurfaceWordRing p g w (m + r)) - 1)) := by abel
    rw [e1]
    exact add_mem (anti (by omega) hpow) (mul_left_mem _ (anti (by omega) (pow_mul_mem_weightIdeal e hA)))
  have hf : y ^ (p ^ e * ν) ∈ SurfaceMagnusStep p g w x m := by
    rw [step_eq p x hF m _ (down_good p hw (by omega : m ≤ m + r) x φ hφ), MonoidHom.mem_ker,
      ← Units.val_eq_one, down_val]
    have h0 := eq_zero le_rfl (proj_mem_weightIdeal p g hw (by omega : m ≤ m + r) hJm)
    rwa [map_sub, map_one, sub_eq_zero] at h0
  refine ⟨y ^ (p ^ e * ν), hf, ?_⟩
  have e3 := (hsg m hm _ hf).2.2 φ hφ.1 hφ.2
  have key : SurfaceWordRing.mk p g w (m + r) (s3back p (m + r) g κ
      (wordCombToFreeAlgebra (sg m (y ^ (p ^ e * ν)) - ((p : ℤ) ^ e * t) • letterSpanElement (rankThreeLetter g hg) u))) = 0 := by
    rw [wordCombToFreeAlgebra_sub, wordCombToFreeAlgebra_smul, map_sub, map_sub, map_zsmul, map_zsmul, mk_letterSpanElement_eq_sum]
    have e4 : SurfaceWordRing.mk p g w (m + r) (s3back p (m + r) g κ (wordCombToFreeAlgebra (sg m (y ^ (p ^ e * ν))))) =
        ((φ (y ^ (p ^ e * ν)) : (SurfaceWordRing p g w (m + r))ˣ) : SurfaceWordRing p g w (m + r)) - 1 := by
      rw [e3, add_sub_cancel_left]
    rw [e4, hval]
    apply eq_zero (le_refl (m + r))
    have e5 : ∀ (X L : SurfaceWordRing p g w (m + r)), X ^ (p ^ e * ν) - 1 - ((p : ℤ) ^ e * t) • L =
        (X ^ (p ^ e * ν) - 1 - (ν : SurfaceWordRing p g w (m + r)) * ((p : SurfaceWordRing p g w (m + r)) ^ e * (X - 1))) +
        (ν : SurfaceWordRing p g w (m + r)) * ((p : SurfaceWordRing p g w (m + r)) ^ e * ((X - 1) - L)) +
        (((ν : ℤ) * (p : ℤ) ^ e - (p : ℤ) ^ e * t) • L) := by
      intro X L
      rw [sub_smul, zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      generalize X ^ (p ^ e * ν) = Y
      noncomm_ring
    rw [e5]
    refine add_mem (add_mem (anti (by omega) hpow)
      (mul_left_mem _ (anti (by omega) (pow_mul_mem_weightIdeal e hlin)))) ?_
    have hd : (p : ℤ) ^ (m + r) ∣ (ν : ℤ) * (p : ℤ) ^ e - (p : ℤ) ^ e * t := by
      rw [show (ν : ℤ) * (p : ℤ) ^ e - (p : ℤ) ^ e * t = (p : ℤ) ^ e * ((ν : ℤ) - t) by ring,
        show m + r = e + (w + r) by omega, pow_add]
      exact mul_dvd_mul_left _ hdvd
    have := zsmul_mem_weightIdeal_of_pow_dvd _ hd (mem_zero (∑ i, c i • SurfaceWordRing.mk p g w (m + r) (FreeAlgebra.ι ℤ i)))
    rw [Nat.add_zero] at this
    exact this
  have hPm : sg m (y ^ (p ^ e * ν)) - ((p : ℤ) ^ e * t) • letterSpanElement (rankThreeLetter g hg) u ∈ rankThreeSymbolSubgroup g (by omega) :=
    sub_mem (hsg m hm _ hf).1 (zsmul_mem (letterSpanElement_mem_rankThreeSymbolSubgroup hg u) _)
  exact ((hR p hp g hg κ hκ w (m + r) (m + r) hw le_rfl).2 _ (normal_of_mem_rankThreeSymbolSubgroup _ hPm)).mp key

end MagnusRankThree
end PadicSections
