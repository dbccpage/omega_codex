import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.RegularQuotients

namespace PadicSections.G.LtL_X1_C2s

open PadicSections.B PadicSections.G.LtL_X1_C2a PadicSections.G.LtL_X1_C2g Polynomial

variable {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
  [Algebra K L] [Algebra F L] (ι : F →ₐ[κ] K)

omit [Algebra κ F] [Algebra κ K] in
theorem ev_aeval (x : F) (H : K[X]) :
    aeval (algebraMap F L x) H = ev (aeval (MonoidAlgebra.single x (1 : K)) H) := by
  rw [← Polynomial.aeval_algHom_apply, ev_single, map_one, one_mul]

theorem cst_aeval (x : F) (H : K[X]) :
    cst ι (aeval (MonoidAlgebra.single x (1 : K)) H) = H.eval (ι x) := by
  rw [← Polynomial.aeval_algHom_apply, cst_single, one_mul, Polynomial.coe_aeval_eq_eval]

variable (hE : PadicSections.V.IsConstantFieldExtension κ F K L)
  (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
include hE hc

theorem gs_finset_sum {ι' : Type} (s : Finset ι') (f : ι' → L) (hf : ∀ i ∈ s, IsRegularQuotient ι (f i)) :
    IsRegularQuotient ι (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gs_algebraMap (L := L) ι 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isRegularQuotient_add ι hE hc (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit hE hc in
theorem poly_step (x : F) (H : K[X]) : ∃ g, IsRegularQuotient ι g ∧
    aeval (algebraMap F L x) H - algebraMap K L (H.eval (ι x)) =
      (algebraMap F L x - algebraMap K L (ι x)) * g := by
  refine ⟨aeval (algebraMap F L x) (H /ₘ (X - C (ι x))), by rw [ev_aeval]; exact gs_of_ev_monoidAlgebra ι _, ?_⟩
  have h := Polynomial.modByMonic_add_div H (X - C (ι x))
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h
  conv_lhs => rw [← h]
  simp [map_add, map_mul]

omit hE in
theorem exists_sub_eq_sub_mul (x c : F) (hcE : c ∈ IntermediateField.adjoin κ {x}) : ∃ g, IsRegularQuotient ι g ∧
    algebraMap F L c - algebraMap K L (ι c) = (algebraMap F L x - algebraMap K L (ι x)) * g := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := κ) (α := x) c).mp hcE
  by_cases hs : aeval x s = 0
  · refine ⟨0, by simpa using gs_algebraMap (L := L) ι 0, ?_⟩
    simp [hs]
  set a := ι x
  set R := r.map (algebraMap κ K)
  set S := s.map (algebraMap κ K)
  have hk : (algebraMap K L).comp (algebraMap κ K) = (algebraMap F L).comp (algebraMap κ F) :=
    RingHom.ext fun c => (hc c).symm
  have hL : ∀ p : κ[X], aeval (algebraMap F L x) (p.map (algebraMap κ K)) = algebraMap F L (aeval x p) := by
    intro p
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hk, Polynomial.aeval_def, Polynomial.hom_eval₂]
  have hK : ∀ p : κ[X], (p.map (algebraMap κ K)).eval a = ι (aeval x p) := by
    intro p
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply]
  have hSa : S.eval a ≠ 0 := by
    rw [hK]; exact fun h => hs (ι.toRingHom.injective (by simpa using h))
  have hsx : algebraMap F L (aeval x s) ≠ 0 := by simpa using hs
  set N := C (S.eval a) * R - C (R.eval a) * S
  obtain ⟨g, hg, e⟩ := poly_step (L := L) ι x N
  have hN : N.eval a = 0 := by simp only [N, eval_sub, eval_mul, eval_C]; ring
  rw [hN, map_zero, sub_zero] at e
  have hev : ev (L := L) (MonoidAlgebra.single (aeval x s) (S.eval a)) =
      algebraMap K L (S.eval a) * algebraMap F L (aeval x s) := ev_single _ _
  have hcst : cst ι (MonoidAlgebra.single (aeval x s) (S.eval a)) ≠ 0 := by
    rw [cst_single]; exact mul_ne_zero hSa (by rw [← hK]; exact hSa)
  refine ⟨g / ev (MonoidAlgebra.single (aeval x s) (S.eval a)), gs_div_ev_of_cst_ne_zero ι hg hcst, ?_⟩
  have hSaL : algebraMap K L (S.eval a) ≠ 0 := by simpa using hSa
  have eN : aeval (algebraMap F L x) N =
      algebraMap K L (S.eval a) * algebraMap F L (aeval x r) - algebraMap K L (R.eval a) * algebraMap F L (aeval x s) := by
    simp only [N, map_sub, map_mul, aeval_C, R, S, hL]
  rw [hev, mul_div_assoc', ← e, eN, map_div₀, map_div₀, ← hK, ← hK, map_div₀]
  simp only [R, S] at hSaL ⊢
  field_simp

theorem sep_step (x : F) (hsep : Algebra.IsSeparable (IntermediateField.adjoin κ {x}) F) (z : F) :
    ∃ g, IsRegularQuotient ι g ∧ algebraMap F L z - algebraMap K L (ι z) = (algebraMap F L x - algebraMap K L (ι x)) * g := by
  classical
  set E := IntermediateField.adjoin κ {x}
  set t := algebraMap F L x - algebraMap K L (ι x)
  set M := minpoly E z
  have hzi : IsIntegral E z := (Algebra.IsSeparable.isSeparable E z).isIntegral
  have hM0 : aeval z M = 0 := minpoly.aeval E z
  have hMs : M.Separable := Algebra.IsSeparable.isSeparable E z
  let ιE : E →+* K := (ι : F →+* K).comp (algebraMap E F)
  set w := ι z
  set Mι := M.map ιE
  have hev : ∀ P : E[X], (P.map ιE).eval w = ι (aeval z P) := by
    intro P
    rw [Polynomial.eval_map, Polynomial.aeval_def]
    exact (Polynomial.hom_eval₂ P (algebraMap E F) (ι : F →+* K) z).symm
  have hw : Mι.IsRoot w := by
    show (M.map ιE).eval w = 0
    rw [hev, hM0, map_zero]
  set H := Mι /ₘ (X - C w)
  have hH : (X - C w) * H = Mι := mul_divByMonic_eq_iff_isRoot.mpr hw
  have hHw : H.eval w ≠ 0 := by
    have hd : (derivative Mι).eval w = H.eval w := by
      rw [← hH, derivative_mul]; simp
    rw [← hd]
    show (derivative (M.map ιE)).eval w ≠ 0
    rw [Polynomial.derivative_map, hev]
    intro h0
    exact hMs.aeval_derivative_ne_zero hM0 (ι.toRingHom.injective (by simpa using h0))
  set Z := algebraMap F L z
  have h1 : aeval Z Mι = (Z - algebraMap K L w) * aeval Z H := by
    rw [← hH]; simp
  choose g hg e using fun i : ℕ => exists_sub_eq_sub_mul (L := L) ι hc x (M.coeff i : F) (M.coeff i).2
  set n := M.natDegree + 1
  have hn : Mι.natDegree < n := lt_of_le_of_lt (Polynomial.natDegree_map_le) (Nat.lt_succ_self _)
  have h0 : (0 : L) = ∑ i ∈ Finset.range n, algebraMap F L (M.coeff i : F) * Z ^ i := by
    have := congrArg (algebraMap F L) hM0
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self _), map_zero, map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]; rfl
  have h2 : aeval Z Mι = t * -(∑ i ∈ Finset.range n, g i * Z ^ i) := by
    rw [Polynomial.aeval_eq_sum_range' hn, ← sub_zero (∑ i ∈ Finset.range n, _), h0, ← Finset.sum_sub_distrib,
      mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_map, Algebra.smul_def]
    have hι : ιE (M.coeff i) = ι (M.coeff i : F) := rfl
    have e' := e i
    rw [hι]
    simp only [t]
    linear_combination (-(Z ^ i)) * e'
  have hD : ev (L := L) (aeval (MonoidAlgebra.single z (1 : K)) H) ≠ 0 :=
    ev_ne ι hE hc (by rw [cst_aeval]; exact hHw)
  refine ⟨-(∑ i ∈ Finset.range n, g i * Z ^ i) / ev (aeval (MonoidAlgebra.single z (1 : K)) H),
    gs_div_ev_of_cst_ne_zero ι (gs_neg_of_gs ι (gs_finset_sum ι hE hc _ _ fun i _ => isRegularQuotient_mul ι (hg i) ?_)) (by rw [cst_aeval]; exact hHw), ?_⟩
  · have := gs_of_ev_monoidAlgebra (L := L) ι ((MonoidAlgebra.single z (1 : K)) ^ i)
    rwa [map_pow, ev_single, map_one, one_mul] at this
  · rw [← ev_aeval] at hD ⊢
    rw [mul_div_assoc', ← h2, h1, mul_div_assoc, div_self hD, mul_one]

end PadicSections.G.LtL_X1_C2s
