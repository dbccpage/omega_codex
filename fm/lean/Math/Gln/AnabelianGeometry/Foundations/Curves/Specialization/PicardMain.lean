import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Specialization.PlaneEquation
import Gln.AnabelianGeometry.Foundations.Curves.Specialization.UltraproductMap
import Gln.AnabelianGeometry.Foundations.Curves.Specialization.CurveFamily

noncomputable section

namespace PadicSections
namespace G
namespace PicardSpecialisationAssembly

open Polynomial B UltralimitFunctionField BivariateCoefficientTable SpecialisationStatements

theorem algebraicClosure_zmod_isAlgebraicOverFiniteField (p : ℕ) [Fact p.Prime] : V.IsAlgebraicOverFiniteField (AlgebraicClosure (ZMod p)) := by
  intro x
  haveI : Algebra.IsIntegral ℤ (ZMod p) := Algebra.IsIntegral.of_finite ℤ (ZMod p)
  exact isIntegral_trans (R := ℤ) (A := ZMod p) x (Algebra.IsIntegral.isIntegral x)

theorem spec_of (hA : ApproximateSpecialisationsExist) (hB : PlaneCurveFunctionFieldStatement) (hC : LimitPolynomialStatement) : PicardReductionToSpecialisation.Spec := by
  classical
  intro ka L _ _ _ p hka hcnt hp hchar hL
  obtain ⟨t, y, G, ht, htop, hG0, hGd, huniv⟩ := PlaneEquationGenerators.gen hka hL
  haveI : Fact p.Prime := ⟨hp⟩
  have hchp : CharP (AlgebraicClosure (ZMod p)) p := inferInstance
  obtain ⟨r, hr⟩ := hA ka (AlgebraicClosure (ZMod p)) p hcnt hp hchar inferInstance hchp
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ Filter.cofinite := Filter.hyperfilter_le_cofinite
  obtain ⟨ψ, hψ⟩ := ApproximateSpecialisationHom.psi_exists U hU r hr
  set m := G.natDegree with hmdef
  let e := (Finset.range (m + 1)).sup (fun b => (G.coeff b).natDegree)
  have he : ∀ b, (G.coeff b).natDegree ≤ e := fun b => by
    by_cases hb : b < m + 1
    · exact Finset.le_sup (f := fun b => (G.coeff b).natDegree) (Finset.mem_range.2 hb)
    · rw [coeff_eq_zero_of_natDegree_lt (p := G) (by omega)]; simp
  let cG : ℕ → ℕ → ka := fun a b => (G.coeff b).coeff a
  let a0 := (G.coeff m).natDegree
  have hc0 : cG a0 m ≠ 0 := by
    show (G.coeff G.natDegree).coeff (G.coeff G.natDegree).natDegree ≠ 0
    exact leadingCoeff_ne_zero.2 (leadingCoeff_ne_zero.2 hG0)
  have ha0 : a0 < e + 1 := Nat.lt_succ_of_le (he m)
  have hgood : ∀ᶠ i in (U : Filter ℕ), r (cG a0 m) i ≠ 0 := hU (ApproximateSpecialisationHom.ne_zero_ev r hr hc0)
  obtain ⟨Li, fLi, aLi, g', m', idx, tt, yy, hidx, hstd, hm'1, hfdt, hfdy, hli, hev⟩ :=
    CurveFamilyFromCoefficients.family hB (AlgebraicClosure (ZMod p)) inferInstance U m e hGd
      (fun i a b => r (cG a b) i) a0 ha0 hgood
  obtain ⟨htr, hadj⟩ := hC U (fun _ => AlgebraicClosure (ZMod p)) Li (g' : ℤ) m' e tt yy hstd hm'1
    hfdt hfdy hli
  let θ : Polynomial ka →+* UP U Li :=
    Polynomial.eval₂RingHom ((algebraMap (UP U (fun _ => AlgebraicClosure (ZMod p))) (UP U Li)).comp ψ)
      (mk U tt)
  have hθC : ∀ c, θ (C c) = algebraMap _ (UP U Li) (ψ c) := fun c => by
    simp [θ]
  have hθX : θ X = mk U tt := by simp [θ]
  have hθ : ∀ q, q ≠ 0 → θ q ≠ 0 := fun q hq h0 =>
    htr ⟨q.map ψ, Polynomial.map_ne_zero hq, by rw [aeval_def, eval₂_map]; exact h0⟩
  have key : ∀ c : ka, algebraMap _ (UP U Li) (ψ c) =
      mk U (fun i => algebraMap (AlgebraicClosure (ZMod p)) (Li i) (r c (idx i))) := fun c => by
    rw [hψ]
    show mk U _ = mk U _
    rw [LimitDivisorLift.mk_eq_iff]
    filter_upwards [hidx] with i hi
    rw [hi]
    rfl
  have hY : (G.map θ).eval (mk U yy) = 0 := by
    rw [eq_polyOf G m e le_rfl he, polyOf_eval]
    have hz : (fun i => ∑ b ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (e + 1),
        algebraMap (AlgebraicClosure (ZMod p)) (Li i) (r (cG a b) (idx i)) * tt i ^ a * yy i ^ b) = 0 :=
      funext hev
    have h2 : mk U (fun i => ∑ b ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (e + 1),
        algebraMap (AlgebraicClosure (ZMod p)) (Li i) (r (cG a b) (idx i)) * tt i ^ a * yy i ^ b) = 0 := by
      rw [hz]; exact map_zero (Ideal.Quotient.mk _)
    rw [← h2]
    have h3 : (fun i => ∑ b ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (e + 1),
        algebraMap (AlgebraicClosure (ZMod p)) (Li i) (r (cG a b) (idx i)) * tt i ^ a * yy i ^ b) =
        ∑ b ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (e + 1),
          (fun i => algebraMap (AlgebraicClosure (ZMod p)) (Li i) (r (cG a b) (idx i))) * tt ^ a * yy ^ b := by
      funext i
      simp [Finset.sum_apply]
    rw [h3]
    show _ = Ideal.Quotient.mk (eventuallyZeroIdeal U Li) _
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, hθC, hθX, key]
  obtain ⟨j, hjt, hjy, hjc⟩ := huniv (UP U Li) θ hθ (mk U yy) hY
  obtain ⟨S, pl, hSe, -⟩ := ultralimit_function_field_picard U (g' : ℤ) hstd
  have hLs_t : mk U tt ∈ S := by
    rw [← SetLike.mem_coe, hSe]
    exact ⟨tt, rfl, m', Filter.Eventually.of_forall fun i => (hfdt i).le⟩
  have hLs_y : mk U yy ∈ S := by
    rw [← SetLike.mem_coe, hSe]
    exact ⟨yy, rfl, e, Filter.Eventually.of_forall hfdy⟩
  have hS : ∀ f : L, j f ∈ S := by
    intro f
    have hf : f ∈ IntermediateField.adjoin ka ({t, y} : Set L) := by rw [htop]; trivial
    induction hf using IntermediateField.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · rw [hjt, hθX]; exact hLs_t
      · rw [hjy]; exact hLs_y
    | algebraMap c =>
      rw [hjc, hθC]; exact S.algebraMap_mem _
    | add x z _ _ hx hz => rw [map_add]; exact S.add_mem hx hz
    | inv x _ hx => rw [map_inv₀]; exact S.inv_mem hx
    | mul x z _ _ hx hz => rw [map_mul]; exact S.mul_mem hx hz
  refine ⟨U, fun _ => AlgebraicClosure (ZMod p), Li, fun _ => inferInstance, fLi, aLi, (g' : ℤ), ψ, j,
    hU, hstd, fun _ => algebraicClosure_zmod_isAlgebraicOverFiniteField p, fun _ => hchp, fun c => by rw [hjc, hθC], fun f => ?_, fun x hx => ?_,
    t, ?_⟩
  · rw [← hSe]; exact hS f
  · refine IntermediateField.adjoin.mono _ _ _ ?_ (hadj x hx)
    rintro _ (rfl | rfl)
    · exact ⟨t, by rw [hjt, hθX]⟩
    · exact ⟨y, hjy⟩
  · rw [hjt, hθX]; exact htr

end PicardSpecialisationAssembly
end G
end PadicSections
