import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.SecondOperator.VectorDecomposition

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Matrix ProPGrothendieck.SO.P ProPGrothendieck.SO.F ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
attribute [local instance 2000] tR
theorem fs_in {k I L : Type} [Field k] [Fintype I] [DecidableEq I] [Fintype L] {g0 Gi0 : Matrix I I k} (h : Gi0 * g0 = 1) {ι : L → I} (inj : Function.Injective ι) : LinearIndependent k fun a : L => fun i => g0 i (ι a) :=
  Fintype.linearIndependent_iff.2 fun x o b => by
    have := congrFun (congrArg (Gi0 *ᵥ ·) o) (ι b)
    simp only [mulVec_sum, mulVec_smul, mulVec_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at this
    rw [Finset.sum_eq_single b (fun c _ n => by rw [show (Gi0 *ᵥ fun i => g0 i (ι c)) (ι b) = (Gi0 * g0) (ι b) (ι c) from rfl, h, one_apply_ne (fun w => n (inj w).symm), mul_zero]) (fun n => absurd (Finset.mem_univ b) n),
      show (Gi0 *ᵥ fun i => g0 i (ι b)) (ι b) = (Gi0 * g0) (ι b) (ι b) from rfl, h, one_apply_eq, mul_one] at this
    exact this
theorem iterate_mulVec_eq_pow_mulVec {R I : Type} [CommRing R] [Fintype I] [DecidableEq I] (M : Matrix I I R) (x : I → R) (n : ℕ) : (fun y => M *ᵥ y)^[n] x = M ^ n *ᵥ x :=
  n.rec (by simp) fun n ih => by rw [Function.iterate_succ_apply', ih, mulVec_mulVec, ← pow_succ']
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {G : Subgroup (MulAut Q)} {U : Subgroup Q} {θ d : MulAut Q →₀ ℂ_[p]} {E : U → PolynomialPowerSeries ℂ_[p]⟦X⟧}
theorem trace_eq_const_mul_X (H : AdK p G) (o : IsOpen (U : Set Q)) (m : ∀ k ∈ θ.support ∪ d.support, k ∈ G) {κ : ℂ_[p]} (k0 : κ ≠ 0) {r} {b : Fin r → U → PolynomialPowerSeries ℂ_[p]⟦X⟧} {μ : Fin r → ℂ_[p]} {B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries ℂ_[p]⟦X⟧)}
    (q : ∀ c ∈ PlaneCocycles E, ∀ i n j, IsPolynomialAlongLayer (xt i n j c)) (li : LinearIndependent (PolynomialPowerSeries ℂ_[p]⟦X⟧) b) (hb : ∀ i, b i ∈ PlaneCocycles E)
    (s : ∀ i, ActsOnCoefficients (lw θ) (b i) (D0 κ (2 * κ) ∘ b i - μ i • b i) ∧ ActsOnCoefficients (lw d) (b i) ((fun y => X * dw (b i y)) - ∑ j, B j i • b j))
    (nk : ∃ N, ∀ c : ℕ → U → PolynomialPowerSeries ℂ_[p]⟦X⟧, c 0 ∈ PlaneCocycles E → (∀ i, ActsOnCoefficients (ad θ d κ (2 * κ) 1) (c i) (c (i + 1))) → c N = 0) : B.trace = C (Polynomial.C (C (cf 1 0 0 B.trace) * X)) := by
  obtain ⟨N, nk⟩ := nk
  obtain ⟨M, hM⟩ : ∃ M, M = Tm κ (2 * κ) (2 * κ - κ) μ μ B := ⟨_, rfl⟩
  have A := fun x => ((operators_and_brackets_on_graded_span H o m q hb s _ rfl).2 1 x).ac
  have A' : ∀ x, ActsOnCoefficients (ad θ d κ (2 * κ) 1) (Fintype.linearCombination (PolynomialPowerSeries ℂ_[p]⟦X⟧) b x) (Fintype.linearCombination (PolynomialPowerSeries ℂ_[p]⟦X⟧) b (M *ᵥ x)) := fun x => by
    have := A x
    rwa [if_neg one_ne_zero, pow_one, neg_one_smul, zero_sub, neg_neg, de, if_neg one_ne_zero, add_zero, Function.iterate_one, ← hM] at this
  have z : M ^ N = 0 := Matrix.ext fun i j => by
    have := nk (fun n => Fintype.linearCombination (PolynomialPowerSeries ℂ_[p]⟦X⟧) b ((fun y => M *ᵥ y)^[n] (Pi.single j 1))) (by
      rw [Function.iterate_zero, id, Fintype.linearCombination_apply]; exact sum_mem fun i _ => Submodule.smul_mem _ _ (hb i)) fun n => by
      rw [Function.iterate_succ_apply']; exact A' _
    rw [Fintype.linearCombination_apply] at this
    have := Fintype.linearIndependent_iff.1 li _ this i
    rwa [iterate_mulVec_eq_pow_mulVec, mulVec_single_one] at this
  have t0 : M.trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent ⟨N, z⟩).eq_zero
  rw [hM, fs_tr] at t0
  exact fs_k1 k0 (by rw [sub_eq_zero.1 t0]; congr 1; ring)
end ProPGrothendieck.SO.A.U
