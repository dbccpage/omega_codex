import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnTerms.CoefficientMap
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.DerivativeOfLogarithm
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverConstruction.ContractingMap
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.Statement
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section O6fD
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  {S : Sv P r} {S' : Sv P r'} (W : DoubleSeries S S') (ζ : S.K ≃+* S.K) (h : ∀ t, ‖ζ t‖ ≤ ‖t‖) (h' : ∀ t, ‖ζ.symm t‖ ≤ ‖t‖)

def CoeffwiseEquivSymm : W.K ≃+* W.K := (CoeffwiseEquiv W.C.toLr ζ h h').symm

theorem coeff_coeffwiseEquivSymm (x : W.K) (j : Fin (r' + 1)) (i : ℤ) : W.C.co (CoeffwiseEquivSymm W ζ h h' x) j i = ζ.symm (W.C.co x j i) :=
  coeffwiseEquiv_symm_co W.C.toLr ζ h h' x j i

theorem norm_coeffwiseEquivSymm (x : W.K) : ‖CoeffwiseEquivSymm W ζ h h' x‖ = ‖x‖ := by
  refine le_antisymm (coeffwiseEquiv_symm_norm W.C.toLr ζ h h' x) ?_
  have := coeffwiseEquiv_norm W.C.toLr ζ h h' (CoeffwiseEquivSymm W ζ h h' x)
  simpa [CoeffwiseEquivSymm] using this

theorem symm_const_of_fix_const (hc : ∀ c, ζ (S.C.c c) = S.C.c c) (c : ℂ_[l]) : ζ.symm (S.C.c c) = S.C.c c :=
  ζ.symm_apply_eq.2 (hc c).symm

theorem coeffwiseEquivSymm_const (s : S.K) : CoeffwiseEquivSymm W ζ h h' (W.C.c s) = W.C.c (ζ.symm s) := by
  refine laurentCoeff_injective₂ W.C.toLr (funext fun j => funext fun i => ?_)
  rw [coeff_coeffwiseEquivSymm, laurentCoeff_const, laurentCoeff_const]
  split_ifs <;> simp

theorem coeffwiseEquivSymm_baseChange (hc : ∀ c, ζ (S.C.c c) = S.C.c c) (x : S'.K) : CoeffwiseEquivSymm W ζ h h' (W.ψ x) = W.ψ x := by
  refine laurentCoeff_injective₂ W.C.toLr (funext fun j => funext fun i => ?_)
  rw [coeff_coeffwiseEquivSymm, W.ok.2 x j i, symm_const_of_fix_const ζ hc]

theorem coeffwiseEquivSymm_monomial (e : Fin (r' + 1) → ℕ) :
    CoeffwiseEquivSymm W ζ h h' (W.C.of (fun j => Pi.single (e j : ℤ) 1)) = W.C.of (fun j => Pi.single (e j : ℤ) 1) := by
  have h1 : ‖(1 : S.K)‖ ≤ 1 := S.C.toCe.um.2.2.1
  have hco : W.C.co (W.C.of (fun j => Pi.single (e j : ℤ) (1 : S.K))) = fun j => Pi.single (e j : ℤ) 1 := by
    refine laurentCoeff_of₂ W.C.toLr _ ⟨1, fun j i => ?_⟩ (fun j => ?_)
    · by_cases hi : i = e j
      · subst hi; simpa using h1
      · simp [hi]
    · refine (tendsto_const_nhds (x := (0 : S.K))).congr' ?_
      filter_upwards [eventually_lt_atBot (e j : ℤ)] with n hn
      simp [hn.ne]
  refine laurentCoeff_injective₂ W.C.toLr (funext fun j => funext fun i => ?_)
  rw [coeff_coeffwiseEquivSymm, hco]
  by_cases hi : i = e j
  · subst hi; simp
  · simp [hi]

theorem coeffwiseEquivSymm_comm_projections (hc : ∀ c, ζ (S.C.c c) = S.C.c c) (x : W.K) :
    CoeffwiseEquivSymm W ζ h h' (W.C.a x) = W.C.a (CoeffwiseEquivSymm W ζ h h' x) ∧ CoeffwiseEquivSymm W ζ h h' (W.C.h x) = W.C.h (CoeffwiseEquivSymm W ζ h h' x) := by
  have hcont : Continuous (ζ.symm.toAddMonoidHom) :=
    AddMonoidHomClass.continuous_of_bound _ 1 (fun t => by rw [one_mul]; exact h' t)
  refine (L3_of L1_holds r' (IntegerSubring₃ k) S.K W.K S'.D W.C).2.2.2 S.K W.K W.C ζ.symm.toAddMonoidHom
    (CoeffwiseEquivSymm W ζ h h') hcont (fun c s => ?_) (fun x j i => coeff_coeffwiseEquivSymm W ζ h h' x j i) x
  rw [W.ok.1]
  simp [map_mul, symm_const_of_fix_const ζ hc]

theorem coeffwiseEquivSymm_mem_regularSubring (hc : ∀ c, ζ (S.C.c c) = S.C.c c) {x : W.K} (hx : x ∈ W.C.A) : CoeffwiseEquivSymm W ζ h h' x ∈ W.C.A := by
  rw [(W.C.sp _).2.2.2.1, ← (coeffwiseEquivSymm_comm_projections W ζ h h' hc x).1, (W.C.sp x).2.2.2.1.1 hx]

theorem coeffwiseEquivSymm_mem_powerSeriesSubring {x : W.K} (hx : x ∈ W.C.B) : CoeffwiseEquivSymm W ζ h h' x ∈ W.C.B := by
  have h0 := ((W.C.ft x).2.1).1 hx
  refine ((W.C.ft _).2.1).2 (funext fun p => ?_)
  have := congrFun h0 p
  unfold po at this ⊢
  rw [coeff_coeffwiseEquivSymm, this]
  simp

theorem coeffwiseEquivSymm_log {u : W.K} (hu : U1 u) : CoeffwiseEquivSymm W ζ h h' (lo l u) = lo l (CoeffwiseEquivSymm W ζ h h' u) :=
  map_lo_of_norm_le W.C.toCe W.C.toCe (doubleSeries_splitting_padic_condition (L3_of L1_holds) W) (doubleSeries_splitting_padic_condition (L3_of L1_holds) W)
    (CoeffwiseEquivSymm W ζ h h').toRingHom (fun x => (norm_coeffwiseEquivSymm W ζ h h' x).le) hu

theorem la_coeffwiseEquivSymm (hc : ∀ c, ζ (S.C.c c) = S.C.c c) {w : W.K} (hw : U1 w) (γ : PolarIndex r') :
    W.la (CoeffwiseEquivSymm W ζ h h' w) γ = ζ.symm (W.la w γ) := by
  unfold DoubleSeries.la
  rw [← coeffwiseEquivSymm_log W ζ h h' hw, ← (coeffwiseEquivSymm_comm_projections W ζ h h' hc (lo l w)).2]
  unfold po
  rw [coeff_coeffwiseEquivSymm]

end O6fD
end PadicSections.G.LocalCurveModels
