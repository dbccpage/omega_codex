import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.H1UpperBound.Statement
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

open ArtinSoluble.P PadicHodge Module
open scoped Classical

namespace ArtinGaloisProofs.TorsionH1UpperBound
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {m : ℕ} {R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]}

theorem exists_invariant_near_of_integral_coboundary : ∃ e : ℕ, ∀ u : Fin m → ℚ_[p],
    (∀ g ∈ H, ∀ l, ‖(ArtinGalois.TateEulerLimit.integralMatrixRep p R g u - u) l‖ ≤ 1) →
    ∃ f : Fin m → ℚ_[p], (∀ g ∈ H, ArtinGalois.TateEulerLimit.integralMatrixRep p R g f = f) ∧ ∀ l, ‖((p : ℚ_[p]) ^ e • u - f) l‖ ≤ 1 := by
  let S : Set (Module.End ℚ_[p] (Fin m → ℚ_[p])) := {φ | ∃ g ∈ H, φ = ArtinGalois.TateEulerLimit.integralMatrixRep p R g - 1}
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent ℚ_[p] S
  haveI : Fintype b := hbli.setFinite.fintype
  let L : (Fin m → ℚ_[p]) →ₗ[ℚ_[p]] (b → Fin m → ℚ_[p]) := LinearMap.pi fun φ => φ.1
  have hLapp : ∀ u φ, L u φ = φ.1 u := fun u φ => rfl
  have hker : ∀ u, L u = 0 → ∀ g ∈ H, ArtinGalois.TateEulerLimit.integralMatrixRep p R g u = u := by
    intro u hu g hg
    have hmem : ArtinGalois.TateEulerLimit.integralMatrixRep p R g - 1 ∈ Submodule.span ℚ_[p] b := by
      rw [hbspan]; exact Submodule.subset_span ⟨g, hg, rfl⟩
    have hall : ∀ ψ ∈ Submodule.span ℚ_[p] b, ψ u = 0 := by
      intro ψ hψ
      induction hψ using Submodule.span_induction with
      | mem x hx => rw [← hLapp u ⟨x, hx⟩, hu]; rfl
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul a x _ hx => simp [hx]
    have := hall _ hmem
    simpa [sub_eq_zero] using this
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker L)
  let L' := L.comp C.subtype
  have hL' : LinearMap.ker L' = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    exact Subtype.ext ((Submodule.disjoint_def.1 hC.disjoint) _ hc c.2)
  obtain ⟨P0, hP0⟩ := L'.exists_leftInverse_of_injective hL'
  let P : (b → Fin m → ℚ_[p]) →ₗ[ℚ_[p]] (Fin m → ℚ_[p]) := C.subtype.comp P0
  let Pc := LinearMap.toContinuousLinearMap P
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt ‖Pc‖ (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
  refine ⟨e, fun u hu => ?_⟩
  have hmem : u ∈ LinearMap.ker L ⊔ C := by rw [hC.sup_eq_top]; trivial
  obtain ⟨f, hf, c, hc, hfc⟩ := Submodule.mem_sup.1 hmem
  have hLu : L u = L' ⟨c, hc⟩ := by
    rw [← hfc, map_add, LinearMap.mem_ker.1 hf, zero_add]; rfl
  have hPc : P (L u) = c := by
    rw [hLu]
    show (C.subtype ((P0.comp L') ⟨c, hc⟩)) = c
    rw [hP0]; rfl
  have hLn : ‖L u‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun φ => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => ?_
    obtain ⟨g, hg, hφ⟩ := hbS φ.2
    rw [hLapp, hφ]
    simpa using hu g hg l
  have hPn : ‖Pc (L u)‖ ≤ (p : ℝ) ^ e :=
    ((Pc.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hLn)).trans he.le
  refine ⟨(p : ℚ_[p]) ^ e • f, fun g hg => ?_, fun l => ?_⟩
  · rw [map_smul, hker f hf g hg]
  · have e1 : (p : ℚ_[p]) ^ e • u - (p : ℚ_[p]) ^ e • f = (p : ℚ_[p]) ^ e • Pc (L u) := by
      rw [← smul_sub]; congr 1
      rw [show Pc (L u) = P (L u) from rfl, hPc, ← hfc, add_sub_cancel_left]
    rw [e1, Pi.smul_apply, norm_smul, Padic.norm_p_pow]
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    calc (p : ℝ) ^ (-(e : ℤ)) * ‖Pc (L u) l‖ ≤ (p : ℝ) ^ (-(e : ℤ)) * (p : ℝ) ^ e :=
          mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ l).trans hPn) (by positivity)
      _ = 1 := by rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]

end
end ArtinGaloisProofs.TorsionH1UpperBound
