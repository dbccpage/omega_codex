import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.Main
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {r : MatRep F.G (Fin (n + 1)) O} {c : ℕ}
open Polynomial

structure IsFramed (r : MatRep F.G (Fin (n + 1)) O) (S T : F.Lev) (j₀ : F.Prime → Mat n O[X]) (e m : ℕ)
    (x : F.G → Mat n O[X]) (j : F.Prime → Mat n O[X]) (η : F.Prime → Fin (n + 1) → O[X]) : Prop where
  cont : IsLocallyConstant fun g => x g - (r g).map Polynomial.C
  mul : ∀ g h i l, (p : O[X]) ^ m ∣ (x (g * h) - x g * x h) i l
  unr : ∀ g ∈ inertiaOff F.G T.set, ∀ i l, (p : O[X]) ^ m ∣ (x g - 1) i l
  frame : ∀ v ∈ S.primes, ∀ g ∈ Dec v, ∀ i l, (p : O[X]) ^ m ∣ (x g * j v - j v * (r g).map Polynomial.C) i l
  chart : ∀ w ∈ T.primes \ S.primes, ∀ i l, (p : O[X]) ^ m ∣ (x (tau w) - 1 - ∑ a, η w a • (x (frob w) - 1) ^ a.1) i l
  x_near : ∀ g i l, (p : O[X]) ^ e * X ∣ x g i l - Polynomial.C (r g i l)
  j_near : ∀ v i l, (p : O[X]) ^ e * X ∣ j v i l - j₀ v i l
  η_near : ∀ w a, (p : O[X]) ^ e * X ∣ η w a
  η_zero : ∀ w ∉ T.primes \ S.primes, η w = 0

theorem exists_framed {S : F.Lev} (hr : r.IsRep O S.set) (h1 : ∀ g i l, (p : O) ∣ (r g - 1) i l)
    (hs : ∀ y : Mat n O, (p : O) ^ c • y ∈ Submodule.span O (r '' {g | F.ε g = 1})) {𝒮 : Set F.Prime} (h𝒮 : IsFrobeniusDense 𝒮) :
    ∃ T, S.DeepLE T ∧ (∀ w ∈ T.primes \ S.primes, w ∈ 𝒮) ∧ ∀ e > F.q + 3 * c, ∀ j₀ : F.Prime → Mat n O[X],
      (∀ v ∈ S.primes, IsUnit (j₀ v) ∧ ∀ g ∈ Dec v, ∀ i l,
        (p : O[X]) ^ (e + F.q + 3 * c) * X ∣ ((r g).map Polynomial.C * j₀ v - j₀ v * (r g).map Polynomial.C) i l) →
      ∀ m, ∃ x j η, IsFramed r S T j₀ e m x j η := by
  obtain ⟨T, le, new, solv⟩ := Framed.exists_level hr hs h𝒮 (F.q + 3 * c + 1)
  refine ⟨T, ⟨le, fun w hT hS => ?_⟩, fun w hw => (new w hw).1, fun e he j₀ hj m => ?_⟩
  · have := Place.IsDeep.smul (new (F.prime w) (by simpa using ⟨hT, hS⟩)).2.deep (inv_mem (F.mover_mem w))
    rwa [← F.mover_smul, inv_smul_smul] at this
  rw [add_assoc e] at hj
  obtain ⟨x, j, η, H⟩ := Framed.exists_approx hr le (fun w hw => (new w hw).2) he solv hj m
  have d : (p : O[X]) ^ m ∣ (p : O[X]) ^ (e + (F.q + 3 * c) + m) * X := (pow_dvd_pow _ le_add_self).mul_right _
  refine ⟨x, fun v => if h : v ∈ S.primes then j ⟨v, h⟩ else j₀ v, fun w => if h : w ∈ T.primes \ S.primes then η ⟨w, h⟩ else 0,
    H.sm.isLocallyConstant, fun g h i l => dvd_sub_comm.1 (Framed.dividesMatrix_iff.1 ((H.mul g h).of_dvd d) i l), fun g hg => ?_,
    fun v hv g hg => ?_, fun w hw => ?_, fun g => Framed.dividesMatrix_iff.1 (H.x_near g), fun v => ?_, fun w => ?_, fun w hw => dif_neg hw⟩
  · rw [show x g = x 1 by simpa [hr.unr g (inertiaOff_anti le hg)] using H.sm.unr hg 1]
    exact Framed.dividesMatrix_iff.1 (.idem (by simpa using (H.x_near 1).of_dvd ((dvd_pow_self _ (by omega)).mul_right _))
      (by simpa only [mul_one] using (H.mul 1 1).of_dvd d))
  · rw [dif_pos hv]; exact Framed.dividesMatrix_iff.1 ((H.frame ⟨v, hv⟩ g hg).of_dvd d)
  · rw [dif_pos hw]; exact Framed.dividesMatrix_iff.1 ((H.chart ⟨w, hw⟩).of_dvd d)
  · split_ifs with h
    exacts [Framed.dividesMatrix_iff.1 (H.j_near ⟨v, h⟩), by simp]
  · split_ifs with h
    exacts [H.η_near ⟨w, h⟩, by simp]

end ArtinAllFields.Gal
