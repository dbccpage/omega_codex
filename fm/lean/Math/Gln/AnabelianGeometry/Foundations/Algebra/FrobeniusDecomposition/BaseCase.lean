import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.TraceAlongChain
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusDecomposition.PolynomialExpand
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusDecomposition.Frobenius

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusDecompositionBase

open Polynomial

theorem eval₂_expand_aux {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (q : ℕ) (c : A[X])
    (x : B) : (expand A q c).eval₂ g x = c.eval₂ g (x ^ q) := by
  induction c using Polynomial.induction_on with
  | C a => simp
  | add c d hc hd => simp [eval₂_add, hc, hd]
  | monomial n a _ =>
    simp only [map_mul, expand_C, map_pow, expand_X, eval₂_mul, eval₂_C, eval₂_X_pow, ← pow_mul]

theorem dec0_holds : PadicSections.G.StableImageTrace.LocalizedRingFrobeniusDecomposition := by
  intro R _ p f κ hp hf hκ Y hY
  set q := p ^ f with hqdef
  have hq : 0 < q := pow_pos hp.pos f
  set E : R[X] := X * ∏ a ∈ Y, (X - C a) with hEdef
  set A := Localization.Away E
  set ι := algebraMap R[X] A with hιdef
  obtain ⟨h, hh⟩ := PadicSections.G.Dec0Frob.frob_E p f hp Y (fun a ha => (hY a ha).1)
  have hιE : IsUnit (ι E) := IsLocalization.Away.algebraMap_isUnit E
  have hpk : ((p : A)) ^ κ = 0 := by
    have := congrArg (algebraMap R A) hκ
    simpa using this
  have hnil : ∀ y : A, ((p : A) * y) ^ κ = 0 := fun y => by rw [mul_pow, hpk, zero_mul]
  have hιq : ι E ^ q = ι (expand R q E) + (p : A) * ι h := by
    rw [← map_pow, hh, map_add, map_mul ι (p : R[X]) h, map_natCast]
  have hu : IsUnit (ι (expand R q E)) := by
    have : ι (expand R q E) = ι E ^ q + -((p : A) * ι h) := by rw [hιq]; ring
    rw [this]
    exact IsNilpotent.isUnit_add_left_of_commute ⟨κ, by rw [neg_pow, hnil, mul_zero]⟩
      (hιE.pow q) (Commute.all _ _)
  let si : A →+* A := IsLocalization.Away.lift (S := A) E (g := ι.comp (expand R q).toRingHom) hu
  have hsi : ∀ c : R[X], si (ι c) = ι (expand R q c) := fun c =>
    IsLocalization.Away.lift_eq (S := A) E hu c
  refine ⟨si, ?_, ?_, ?_⟩
  · rw [hsi, expand_X, map_pow]
  · intro r; rw [hsi, expand_C]
  have hEm : E.Monic := by
    rw [hEdef]; exact monic_X.mul (monic_prod_of_monic _ _ (fun a _ => monic_X_sub_C a))
  constructor
  · intro b b' hbb
    have hd : ∑ i, si ((b - b') i) * ι X ^ (i : ℕ) = 0 := by
      simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hbb
    obtain ⟨⟨m, hm⟩, hint⟩ :=
      IsLocalization.exist_integer_multiples (Submonoid.powers E) Finset.univ (b - b')
    choose c hc using fun i => hint i (Finset.mem_univ i)
    have hc' : ∀ i, ι (c i) = ι m * (b - b') i := fun i => by rw [hc i, Algebra.smul_def]
    have hP : ι (∑ i, expand R q (c i) * X ^ (i : ℕ)) = 0 := by
      rw [map_sum]
      simp_rw [map_mul, ← hsi, hc', map_pow, map_mul, mul_assoc, ← Finset.mul_sum, hd, mul_zero]
    obtain ⟨⟨m', hm'⟩, hm'P⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers E) A _).mp hP
    obtain ⟨k, rfl⟩ := hm'
    have hP0 := (hEm.pow k).mul_right_eq_zero_iff.mp hm'P
    have hc0 : ∀ j, c j = 0 := fun j => by
      ext n; rw [← PadicSections.G.Dec0Poly.coeff_decomp q hq c n j, hP0]; simp
    funext j
    have h1 : ι m * (b - b') j = 0 := by rw [← hc' j, hc0 j, map_zero]
    have hmu : IsUnit (ι m) := IsLocalization.map_units A ⟨m, hm⟩
    exact sub_eq_zero.mp (hmu.mul_right_eq_zero.mp h1)
  · intro z
    let T := (eval₂RingHom si (ι X)).range
    have hX : ι X ∈ T := ⟨X, eval₂_X _ _⟩
    have hS : ∀ w, si w ∈ T := fun w => ⟨C w, eval₂_C _ _⟩
    have hCT : ∀ r : R, ι (C r) ∈ T := fun r => by
      have := hS (ι (C r)); rwa [hsi, expand_C] at this
    have hR : ∀ g : R[X], ι g ∈ T := by
      intro g
      induction g using Polynomial.induction_on with
      | C r => exact hCT r
      | add g g' hg hg' => rw [map_add]; exact T.add_mem hg hg'
      | monomial n r _ => rw [map_mul, map_pow]; exact T.mul_mem (hCT r) (T.pow_mem hX _)
    set s := si (↑hιE.unit⁻¹ : A) with hsdef
    have hs1 : ι (expand R q E) * s = 1 := by
      rw [← hsi, hsdef, ← map_mul, IsUnit.mul_val_inv, map_one]
    set ν := (p : A) * ι h * s with hνdef
    have hνT : ν ∈ T := T.mul_mem (T.mul_mem (natCast_mem T p) (hR h)) (hS _)
    set w := ∑ k ∈ Finset.range κ, (-ν) ^ k with hwdef
    have hwT : w ∈ T := T.sum_mem (fun k _ => T.pow_mem (T.neg_mem hνT) k)
    have hw : (1 + ν) * w = 1 := by
      have := mul_neg_geom_sum (-ν) κ
      rw [sub_neg_eq_add, neg_pow, hνdef, mul_assoc (p : A), hnil, mul_zero, sub_zero] at this
      rw [hwdef, hνdef, mul_assoc (p : A)]; exact this
    set v := ι E ^ (q - 1) * s * w with hvdef
    have hvT : v ∈ T := T.mul_mem (T.mul_mem (T.pow_mem (hR E) _) (hS _)) hwT
    have hv : ι E * v = 1 := by
      have e1 : ι E * v = ι E ^ q * s * w := by
        rw [hvdef, ← mul_assoc, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hq]
      rw [e1, hιq, add_mul, hs1]; linear_combination hw
    have hzT : z ∈ T := by
      obtain ⟨⟨g, ⟨m, n, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers E) z
      have hz' : z * ι E ^ n = ι g := by rw [← map_pow]; exact hz
      have : z = ι g * v ^ n := by rw [← hz', mul_assoc, ← mul_pow, hv, one_pow, mul_one]
      rw [this]; exact T.mul_mem (hR g) (T.pow_mem hvT n)
    obtain ⟨P, hP⟩ := hzT
    obtain ⟨c, hc⟩ := PadicSections.G.Dec0Poly.exists_decomp q hq P
    refine ⟨fun i => (c i).eval (ι X), ?_⟩
    simp only
    rw [← hP, hc, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul, map_pow, coe_eval₂RingHom, eval₂_X, eval₂_expand_aux]
    congr 1
    rw [eval, hom_eval₂, RingHom.comp_id, hsi, expand_X, map_pow]

end FrobeniusDecompositionBase
end G
end PadicSections
