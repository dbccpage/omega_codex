import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.Statements

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section
open Finset AddMonoidAlgebra

variable (p : ℕ) [Fact p.Prime] (t k : ℕ)

instance instNeZeroPrimePowKoszul : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

def koszulGroupRingOfCoeff (g : (Fin t → ZMod (p ^ k)) → 𝓞_ℂ_[p]) : KoszulGroupRing p t k :=
  AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm g)

@[simp] lemma coeff_koszulGroupRingOfCoeff (g : (Fin t → ZMod (p ^ k)) → 𝓞_ℂ_[p]) (a : Fin t → ZMod (p ^ k)) :
    (koszulGroupRingOfCoeff p t k g).coeff a = g a := rfl

variable {p t k}

lemma koszulGroupRing_ext_coeff {x y : KoszulGroupRing p t k} (h : ∀ a, x.coeff a = y.coeff a) : x = y :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

def oddDegreeContraction (i : Fin t) : KoszulGroupRing p t k →+ KoszulGroupRing p t k :=
  AddMonoidHom.mk' (fun r => koszulGroupRingOfCoeff p t k fun a =>
    -∑ j ∈ range (a i).val, r.coeff (Function.update a i ((j + 1 : ℕ) : ZMod (p ^ k))))
    (by intro r s; refine koszulGroupRing_ext_coeff fun a => ?_; simp [sum_add_distrib]; ring)

def evenDegreeContraction (i : Fin t) : KoszulGroupRing p t k →+ KoszulGroupRing p t k :=
  AddMonoidHom.mk' (fun r => koszulGroupRingOfCoeff p t k fun a => if a i = 0 then r.coeff a else 0)
    (by intro r s; refine koszulGroupRing_ext_coeff fun a => ?_; simp only [coeff_koszulGroupRingOfCoeff, coeff_add, Finsupp.add_apply]; split_ifs <;> simp)

def coordinateZeroProjection (i : Fin t) : KoszulGroupRing p t k →+ KoszulGroupRing p t k :=
  AddMonoidHom.mk' (fun r => koszulGroupRingOfCoeff p t k fun a => r.coeff (Function.update a i 0))
    (by intro r s; refine koszulGroupRing_ext_coeff fun a => ?_; simp)

lemma so_coeff (i : Fin t) (r : KoszulGroupRing p t k) (a) : (oddDegreeContraction i r).coeff a =
    -∑ j ∈ range (a i).val, r.coeff (Function.update a i ((j + 1 : ℕ) : ZMod (p ^ k))) := rfl
lemma coeff_se (i : Fin t) (r : KoszulGroupRing p t k) (a) : (evenDegreeContraction i r).coeff a =
    if a i = 0 then r.coeff a else 0 := rfl
lemma coeff_pc (i : Fin t) (r : KoszulGroupRing p t k) (a) : (coordinateZeroProjection i r).coeff a =
    r.coeff (Function.update a i 0) := rfl

lemma neg_add_update_of_apply_eq_zero (i : Fin t) (x a : Fin t → ZMod (p ^ k)) (hx : x i = 0) (v : ZMod (p ^ k)) :
    -x + Function.update a i v = Function.update (-x + a) i v := by
  funext l
  by_cases h : l = i
  · subst h; simp [hx]
  · simp [Function.update_of_ne h]

def commutesWithTranslationsFixing (i : Fin t) (F : KoszulGroupRing p t k →+ KoszulGroupRing p t k) : Prop :=
  ∀ x : Fin t → ZMod (p ^ k), x i = 0 → ∀ r : KoszulGroupRing p t k,
    F (AddMonoidAlgebra.single x 1 * r) = AddMonoidAlgebra.single x 1 * F r

lemma so_comm (i : Fin t) : commutesWithTranslationsFixing i (oddDegreeContraction (p := p) (k := k) i) := by
  intro x hx r; refine koszulGroupRing_ext_coeff fun a => ?_
  simp only [so_coeff, coeff_single_mul_apply, one_mul]
  have h1 : ((-x + a : Fin t → ZMod (p ^ k))) i = a i := by simp [hx]
  rw [h1]; congr 1; refine sum_congr rfl fun j _ => ?_
  rw [neg_add_update_of_apply_eq_zero i x a hx]

lemma comm_se (i : Fin t) : commutesWithTranslationsFixing i (evenDegreeContraction (p := p) (k := k) i) := by
  intro x hx r; refine koszulGroupRing_ext_coeff fun a => ?_
  simp only [coeff_se, coeff_single_mul_apply, one_mul]
  have h1 : ((-x + a : Fin t → ZMod (p ^ k))) i = a i := by simp [hx]
  rw [h1]

lemma comm_pc (i : Fin t) : commutesWithTranslationsFixing i (coordinateZeroProjection (p := p) (k := k) i) := by
  intro x hx r; refine koszulGroupRing_ext_coeff fun a => ?_
  simp only [coeff_pc, coeff_single_mul_apply, one_mul]
  rw [neg_add_update_of_apply_eq_zero i x a hx]

lemma map_koszulGenerator_mul_of_commutes {i j : Fin t} {F : KoszulGroupRing p t k →+ KoszulGroupRing p t k} (hF : commutesWithTranslationsFixing i F) (hj : j ≠ i)
    (r : KoszulGroupRing p t k) : F (KoszulGenerator p t k j * r) = KoszulGenerator p t k j * F r := by
  have h0 : (Pi.single j (1 : ZMod (p ^ k)) : Fin t → ZMod (p ^ k)) i = 0 := by
    simp [Pi.single_apply, Ne.symm hj]
  have h1 : F r = F (AddMonoidAlgebra.single 0 1 * r) := by rw [← one_def, one_mul]
  unfold KoszulGenerator
  rw [sub_mul, sub_mul, map_sub, one_mul, one_mul, hF _ h0, h1, hF 0 (by simp), ← one_def, one_mul]

lemma map_koszulNorm_mul_of_commutes {i j : Fin t} {F : KoszulGroupRing p t k →+ KoszulGroupRing p t k} (hF : commutesWithTranslationsFixing i F) (hj : j ≠ i)
    (r : KoszulGroupRing p t k) : F (KoszulNormElement p t k j * r) = KoszulNormElement p t k j * F r := by
  unfold KoszulNormElement
  rw [sum_mul, sum_mul, map_sum]
  refine sum_congr rfl fun v _ => ?_
  exact hF _ (by simp [Pi.single_apply, Ne.symm hj]) r

lemma map_koszulCoefficient_mul_of_commutes {i j : Fin t} {F : KoszulGroupRing p t k →+ KoszulGroupRing p t k} (hF : commutesWithTranslationsFixing i F) (hj : j ≠ i)
    (n : ℕ) (r : KoszulGroupRing p t k) : F (kc p t k j n * r) = kc p t k j n * F r := by
  unfold kc; split_ifs
  · exact map_koszulGenerator_mul_of_commutes hF hj r
  · exact map_koszulNorm_mul_of_commutes hF hj r

lemma addMonoidHom_map_intCast_mul_koszulGroupRing (F : KoszulGroupRing p t k →+ KoszulGroupRing p t k) (z : ℤ) (r : KoszulGroupRing p t k) :
    F ((z : KoszulGroupRing p t k) * r) = (z : KoszulGroupRing p t k) * F r := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

lemma T_coeff (i : Fin t) (r : KoszulGroupRing p t k) (a) : (KoszulGenerator p t k i * r).coeff a =
    r.coeff (-(Pi.single i 1) + a) - r.coeff a := by
  unfold KoszulGenerator; rw [sub_mul, one_mul, coeff_sub, Finsupp.sub_apply, coeff_single_mul_apply, one_mul]

lemma N_coeff (i : Fin t) (r : KoszulGroupRing p t k) (a) : (KoszulNormElement p t k i * r).coeff a =
    ∑ v : ZMod (p ^ k), r.coeff (-(Pi.single i v) + a) := by
  unfold KoszulNormElement; rw [sum_mul, coeff_sum, Finsupp.finset_sum_apply]
  simp [coeff_single_mul_apply]

lemma sum_zmod_pow_eq_sum_range (g : ZMod (p ^ k) → 𝓞_ℂ_[p]) :
    ∑ v : ZMod (p ^ k), g v = ∑ j ∈ range (p ^ k), g (j : ZMod (p ^ k)) := by
  refine sum_nbij' (fun x => x.val) (fun j => (j : ZMod (p ^ k))) ?_ ?_ ?_ ?_ ?_
  · intro a _; simp [ZMod.val_lt]
  · intro a _; simp
  · intro a _; simp
  · intro a ha; exact ZMod.val_cast_of_lt (mem_range.1 ha)
  · intro a _; simp

lemma neg_single_add_update (i : Fin t) (a : Fin t → ZMod (p ^ k)) (v w : ZMod (p ^ k)) :
    -(Pi.single i v) + Function.update a i w = Function.update a i (-v + w) := by
  funext l
  by_cases h : l = i
  · subst h; simp
  · simp [Function.update_of_ne h, Pi.single_apply, h]

lemma so_T (i : Fin t) (r : KoszulGroupRing p t k) : oddDegreeContraction i (KoszulGenerator p t k i * r) = r - coordinateZeroProjection i r := by
  refine koszulGroupRing_ext_coeff fun a => ?_
  rw [so_coeff, coeff_sub, Finsupp.sub_apply, coeff_pc]
  simp only [T_coeff, neg_single_add_update]
  have h : ∀ j : ℕ, -(1 : ZMod (p ^ k)) + ((j + 1 : ℕ) : ZMod (p ^ k)) = (j : ZMod (p ^ k)) := by
    intro j; push_cast; ring
  simp only [h]
  rw [sum_range_sub' (fun j : ℕ => r.coeff (Function.update a i (j : ZMod (p ^ k))))]
  simp [ZMod.natCast_zmod_val]

lemma KT_mul_pc (i : Fin t) (r : KoszulGroupRing p t k) : KoszulGenerator p t k i * coordinateZeroProjection i r = 0 := by
  refine koszulGroupRing_ext_coeff fun a => ?_
  rw [T_coeff, coeff_pc, coeff_pc]
  have : Function.update (-(Pi.single i 1) + a) i 0 = Function.update a i 0 := by
    funext l; by_cases h : l = i
    · subst h; simp
    · simp [Function.update_of_ne h, Pi.single_apply, h]
  rw [this, sub_self]; rfl

lemma KN_mul_se (i : Fin t) (r : KoszulGroupRing p t k) : KoszulNormElement p t k i * evenDegreeContraction i r = coordinateZeroProjection i r := by
  refine koszulGroupRing_ext_coeff fun a => ?_
  rw [N_coeff, coeff_pc]
  simp only [coeff_se]
  have h1 : ∀ v : ZMod (p ^ k), ((-(Pi.single i v) + a : Fin t → ZMod (p ^ k))) i = -v + a i := by
    intro v; simp
  simp only [h1, neg_add_eq_zero]
  rw [sum_ite_eq']
  simp only [mem_univ, if_true]
  refine congrArg (fun b => r.coeff b) ?_
  funext l; by_cases h : l = i
  · subst h; simp
  · simp [Function.update_of_ne h, Pi.single_apply, h]

lemma T_so (i : Fin t) (r : KoszulGroupRing p t k) : KoszulGenerator p t k i * oddDegreeContraction i r + evenDegreeContraction i (KoszulNormElement p t k i * r) = r := by
  refine koszulGroupRing_ext_coeff fun a => ?_
  rw [coeff_add, Finsupp.add_apply, T_coeff, coeff_se, so_coeff, so_coeff]
  obtain ⟨m, hm⟩ : ∃ m, p ^ k = m + 1 := ⟨p ^ k - 1, by have := (instNeZeroPrimePowKoszul p k).out; omega⟩
  have hupd : ∀ v : ZMod (p ^ k), Function.update (-(Pi.single i 1) + a) i v = Function.update a i v := by
    intro v; funext l; by_cases h : l = i
    · subst h; simp
    · simp [Function.update_of_ne h, Pi.single_apply, h]
  simp only [hupd]
  by_cases ha : a i = 0
  · have hv : ((-(Pi.single i (1 : ZMod (p ^ k))) + a : Fin t → ZMod (p ^ k))) i =
        ((m : ℕ) : ZMod (p ^ k)) := by
      have : ((m + 1 : ℕ) : ZMod (p ^ k)) = 0 := by rw [← hm]; exact ZMod.natCast_self _
      push_cast at this
      simp [ha]; linear_combination -this
    rw [hv, ZMod.val_cast_of_lt (by omega), ha, ZMod.val_zero, if_pos rfl, N_coeff]
    simp only [range_zero, sum_empty, neg_zero, sub_zero]
    have h2 : ∀ v : ZMod (p ^ k), -(Pi.single i v) + a = Function.update a i (-v) := by
      intro v; funext l; by_cases h : l = i
      · subst h; simp [ha]
      · simp [Function.update_of_ne h, Pi.single_apply, h]
    simp only [h2]
    rw [Fintype.sum_equiv (Equiv.neg (ZMod (p ^ k))) (fun v => r.coeff (Function.update a i (-v)))
      (fun v => r.coeff (Function.update a i v)) (by intro v; simp)]
    have hr : range (p ^ k) = range (m + 1) := by rw [hm]
    rw [sum_zmod_pow_eq_sum_range, hr, sum_range_succ']
    have h3 : Function.update a i ((0 : ℕ) : ZMod (p ^ k)) = a := by
      rw [Nat.cast_zero, ← ha, Function.update_eq_self]
    rw [h3]; try ring
  · obtain ⟨n, hn⟩ : ∃ n, (a i).val = n + 1 := by
      refine ⟨(a i).val - 1, ?_⟩
      have : (a i).val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
      omega
    have hai : a i = ((n + 1 : ℕ) : ZMod (p ^ k)) := by rw [← hn, ZMod.natCast_zmod_val]
    have hv : ((-(Pi.single i (1 : ZMod (p ^ k))) + a : Fin t → ZMod (p ^ k))) i =
        ((n : ℕ) : ZMod (p ^ k)) := by
      simp [hai]
    have hlt : n < p ^ k := by have := ZMod.val_lt (a i); omega
    rw [hv, ZMod.val_cast_of_lt hlt, hn, if_neg ha, sum_range_succ]
    have h3 : Function.update a i ((n + 1 : ℕ) : ZMod (p ^ k)) = a := by
      rw [← hai, Function.update_eq_self]
    rw [h3]; try ring

def oneVariableContraction (i : Fin t) (m : ℕ) : KoszulGroupRing p t k →+ KoszulGroupRing p t k := if Even m then evenDegreeContraction i else oddDegreeContraction i

lemma oneVariableContraction_commutes (i : Fin t) (m : ℕ) : commutesWithTranslationsFixing i (oneVariableContraction (p := p) (k := k) i m) := by
  unfold oneVariableContraction; split_ifs
  · exact comm_se i
  · exact so_comm i

lemma oneVariableContraction_one_eq_sub_projection (i : Fin t) (r : KoszulGroupRing p t k) : oneVariableContraction i 1 (kc p t k i 0 * r) = r - coordinateZeroProjection i r := by
  have he : Even 0 := ⟨0, rfl⟩
  simp only [oneVariableContraction, kc, Nat.not_even_one, if_false, he, if_true]
  exact so_T i r

lemma oneVariableContraction_homotopy_succ (i : Fin t) (m : ℕ) (r : KoszulGroupRing p t k) :
    kc p t k i m * oneVariableContraction i (m + 1) r + oneVariableContraction i (m + 1 + 1) (kc p t k i (m + 1) * r) = r := by
  by_cases h : Even m
  · have h1 : ¬ Even (m + 1) := by rw [Nat.even_add_one]; exact not_not.2 h
    have h2 : Even (m + 1 + 1) := by rw [Nat.even_add_one]; exact h1
    simp only [oneVariableContraction, kc, h, h1, h2, if_true, if_false]
    exact T_so i r
  · have h1 : Even (m + 1) := by rw [Nat.even_add_one]; exact h
    have h2 : ¬ Even (m + 1 + 1) := by rw [Nat.even_add_one]; exact not_not.2 h1
    simp only [oneVariableContraction, kc, h, h1, h2, if_true, if_false]
    rw [KN_mul_se, so_T]; abel

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
