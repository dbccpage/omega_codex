import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.SpecialUnitaryMean

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar haarOn)
open GaussianFoundations.Lie (S3)
open SteinbergRankThree.Full.Input (Mean)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Cuspidal BoundedParameterInverseRoots
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Deligne (Weil Constants)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

namespace DeligneLc
variable {K : Type} [Field K] {p : Nat.Primes} {t : K →+* PadicAlgCl p} {n : ℕ} {φ : CompletionLanglandsSubgroup t → ℂ} {σ : ℕ →₀ (CompletionLanglandsSubgroup t → ℂ)}

theorem traceOn_eq {A B : Matrix (Fin n) (Fin n) ℂ} {U : Submodule ℂ (Fin n → ℂ)} (h : ∀ x, B *ᵥ x ∈ U) (e : ∀ x ∈ U, A *ᵥ x = B *ᵥ x) : traceOn A U = B.trace := by
  have a : ∀ x ∈ U, toLin' A x ∈ U := fun x m => by rw [toLin'_apply, e x m]; exact h x
  rw [traceOn, dite_eq_left a, ← trace_toLin'_eq, ← LinearMap.trace_restrict_eq_of_forall_mem U (toLin' B) h]
  exact congrArg _ (LinearMap.ext fun x => Subtype.ext (e x x.2))

def duals (σ : ℕ →₀ (CompletionLanglandsSubgroup t → ℂ)) : ℕ →₀ (CompletionLanglandsSubgroup t → ℂ) := σ.mapRange dual rfl
theorem duals_sum {h : ℕ → (CompletionLanglandsSubgroup t → ℂ) → CompletionLanglandsSubgroup t → ℂ} (z : ∀ k, h k 0 = 0) : (duals σ).sum h = σ.sum fun k f => h k (dual f) := Finsupp.sum_mapRange_index z
theorem parts_dual (c : ∀ n (φ : CompletionLanglandsSubgroup t → ℂ), IsParameter n φ → IsParameter n (dual φ)) (h : Parts φ σ) : Parts (dual φ) (duals σ) :=
  ⟨fun k => ⟨fun g g' e => (h.1 k).1 _ _ (congrArg (·⁻¹) e), (h.1 k).2.imp fun _ => c _ _⟩, funext fun g => by
    rw [duals_sum (by simp), h.2]
    simp [dual, Finsupp.sum, sym, QuaternionForms.spinChar_inv]⟩
theorem flat_dual : flat (duals σ) = dual (flat σ) := funext fun g => by
  rw [flat, duals_sum (by simp), flat]
  simp only [dual, Finsupp.sum, Finset.sum_apply, Pi.mul_apply, nu_inv]
  refine Finset.sum_congr rfl fun k _ => congrArg _ ((Finset.sum_range_reflect _ _).symm.trans (Finset.sum_congr rfl fun j m => ?_))
  rw [Nat.add_sub_cancel, Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 m))]
  congr 1; ring

variable (D : WeilDeligne n t)
theorem mem_layer {x} : x ∈ D.layer 0 ↔ D.N *ᵥ x = 0 := by simp [WeilDeligne.layer]
theorem mem_core {x} : x ∈ D.core ↔ D.N *ᵥ x = 0 ∧ ∀ w : Weil t, WeilGroup.deg w.1 = 0 → D.r w *ᵥ x = x := by
  simp [WeilDeligne.core, mem_layer, Submodule.mem_iInf, sub_mulVec, sub_eq_zero]
theorem keeps (w : Weil t) {x} (h : D.N *ᵥ x = 0) : D.N *ᵥ D.r w *ᵥ x = 0 := by
  have := congrArg (· *ᵥ x) (D.rel w)
  simp only [← mulVec_mulVec, h, mulVec_zero, smul_mulVec] at this
  exact (smul_eq_zero.1 this.symm).resolve_left (zpow_ne_zero _ (Nat.cast_ne_zero.2 p.2.ne_zero))
theorem mean_trace [CompactSpace (Inertia t)] (ν : Measure (Inertia t)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] (w : Weil t) :
    ∫ τ, traceOn (D.r ((toWeil (inl τ))⁻¹ * w)) (D.layer 0) ∂ν = traceOn (D.r w) D.core := by
  let R : Inertia t →* Matrix (Fin n) (Fin n) ℂ := D.r.comp (.mk' (fun τ => toWeil (inl τ)) fun _ _ => rfl)
  have c : Continuous R := D.cont.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  obtain ⟨P, e⟩ := exists_mean_matrix ν c
  obtain ⟨P', e'⟩ := exists_mean_matrix ν (R := fun τ => R τ⁻¹) (c.comp continuous_inv)
  have a g : R g * P = P := ext_iff_trace_mul_left.2 fun A => by
    rw [← mul_assoc, ← e, ← e, ← integral_mul_left_eq_self (fun k => (A * R k).trace) g]
    simp only [map_mul, mul_assoc]
  have a' g : P' * R g = P' := ext_iff_trace_mul_left.2 fun A => by
    rw [← mul_assoc, trace_mul_cycle, ← e', ← e', ← integral_mul_left_eq_self (fun k => (A * R k⁻¹).trace) g⁻¹]
    simp only [_root_.mul_inv_rev, inv_inv, map_mul, ← mul_assoc, trace_mul_cycle A]
  have fix {X : Matrix (Fin n) (Fin n) ℂ} (h : ∀ g, R g * X = X) : P' * X = X := ext_iff_trace_mul_left.2 fun A => by
    rw [← mul_assoc, trace_mul_cycle, ← e']
    simp [trace_mul_comm X, mul_assoc, h]
  obtain rfl : P = P' := (fix a).symm.trans <| ext_iff_trace_mul_left.2 fun A => by
    rw [← mul_assoc, ← e]
    simp [mul_assoc, a']
  obtain ⟨Q, -, q, q'⟩ := UnitaryCharacterTheory.exists_proj (D.layer 0)
  have k u : traceOn (D.r u) (D.layer 0) = (D.r u * Q).trace :=
    traceOn_eq (fun x => by rw [← mulVec_mulVec, mem_layer]; exact keeps D u ((mem_layer D).1 (q x))) fun x m => by rw [← mulVec_mulVec, q' x m]
  have z : D.N * (P * (D.r w * Q)) = 0 := ext_iff_trace_mul_left.2 fun A => by
    have (g : Inertia t) : D.N * (R g * (D.r w * Q)) = 0 := ext_iff_mulVec.2 fun x => by
      simp only [← mulVec_mulVec, zero_mulVec]
      exact keeps D _ (keeps D _ ((mem_layer D).1 (q x)))
    rw [← mul_assoc, ← mul_assoc, trace_mul_cycle, ← e]
    simp only [mul_assoc (D.r w * Q), trace_mul_comm (D.r w * Q), mul_assoc _ _ (D.r w * Q), mul_assoc A, this]
    simp
  rw [traceOn_eq (B := P * (D.r w * Q)) (fun x => (mem_core D).2 ⟨by rw [mulVec_mulVec, z, zero_mulVec], fun u d => ?_⟩) fun x m => ?_, trace_mul_comm, ← e']
  · exact congrArg _ (funext fun τ => by rw [k, map_mul, mul_assoc, trace_mul_comm]; rfl)
  · rw [mulVec_mulVec, ← mul_assoc]
    exact congrArg (fun X => (X * _) *ᵥ x) (a ⟨⟨u.1, d⟩, u.2⟩)
  · rw [← mulVec_mulVec, ← mulVec_mulVec, q' x m.1]
    have := fix (X := of fun i _ => (D.r w *ᵥ x) i) fun g => Matrix.ext fun i _ => congrFun (show R g *ᵥ D.r w *ᵥ x = D.r w *ᵥ x by
      have d : WeilGroup.deg g.1.1 = 0 := g.1.2
      conv_rhs => rw [← ((mem_core D).1 m).2 (w⁻¹ * toWeil (inl g) * w) (show -WeilGroup.deg w.1 + WeilGroup.deg g.1.1 + WeilGroup.deg w.1 = 0 by omega)]
      rw [mulVec_mulVec, mulVec_mulVec, ← map_mul D.r w, mul_assoc, mul_inv_cancel_left, map_mul]
      rfl) i
    exact funext fun i => (congrFun₂ this i i).symm

end DeligneLc
end GeneralLinearForms.LocalBijection
