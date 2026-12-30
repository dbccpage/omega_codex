import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.InvariantFormVanishing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.LogarithmConvergence

noncomputable section
namespace ProPGrothendieck.SO.S
open Filter Topology Matrix Module Polynomial Submodule ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime]
private theorem map_spectrum_eq_natCast_of_roots {n : ℕ} {N : Matrix (Fin n) (Fin n) ℂ_[p]} (φ : ℂ_[p] →+ ℂ_[p]) (r : ∀ z ∈ N.charpoly.roots, φ z = 0 ∨ φ z = 1) : ∀ κ ∈ spectrum ℂ_[p] (toLin' N), ∃ m : ℕ, φ κ = m := fun κ m => by
  rw [spectrum_toLin', mem_spectrum_iff_isRoot_charpoly, ← mem_roots N.charpoly_monic.ne_zero] at m
  exact (r κ m).elim (⟨0, by simpa using ·⟩) fun a => ⟨1, by simpa using a⟩
theorem wp_of (vu : CommutatorFlagStatement) : WeightFunctionalExists := by
  intro p _ Y Z D χ sw so mo U o
  obtain ⟨P, pp, ug⟩ := (vu p Y Z D χ sw so mo).2.2 U o
  have sm : ∀ e, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) := fun e => (sw.2.2.2.2.2.1 e).1
  have nD := sw.2.1
  have nP := P.isNormal'
  have nd : (D ⊓ P.toSubgroup).Normal := inferInstance
  have nj : Z.j.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ g; exact ⟨_, (Z.inn g q).1⟩⟩
  choose n ρ ψ cρ kρ li w ac using fun c => k_sub (Z := Z) (polynomialsSupportedOn U (c + 1)) o (c + 1) fun f m => ⟨m.1, fun e => wp_k (continuous_action_apply₄ e) (action_apply_mem_iff o e) m, fun τ a => ⟨a, fun y n => by simp [m.2 y n]⟩⟩
  have un : ∀ c e, (∃ N, IsUnipotentLogarithm U (Z.κ e⁻¹) N) → IsNilpotent (baseChangeMatrixRep (ρ c) e - 1) := fun c e ⟨_, _, a, _⟩ => (unipotent_on_polynomialsSupportedOn o.1 (continuous_action_apply₄ _) (action_apply_mem_iff o _) a c).imp fun M b => toLin'.injective (LinearMap.ext fun x => eq_zero_of_scalarCombination_eq_zero _ (li c) (by
    rw [toLin'_pow]
    refine (map_pow_apply_of_semiconj (K := ℂ_[p]) (lgF (ψ c)) _ (pb (Z.κ e⁻¹) - 1) (fun x => ?_) M x).trans (b _ (w c ▸ ⟨x, rfl⟩))
    rw [toLin'_apply, sub_mulVec, one_mulVec, map_sub]
    have := (ac c e⁻¹ x).1
    rw [inv_inv] at this
    exact congrArg (· - _) this) |>.trans (by simp))
  have ud : ∀ c, ∀ e ∈ D ⊓ P.toSubgroup, IsNilpotent (baseChangeMatrixRep (ρ c) e - 1) := fun c e m => un c e ((ug 1).2.2.2.1 _ ⟨_, inv_mem m, rfl⟩).2
  choose m μ π aμ kμ dμ sπ eπ uu kπ using fun c => s_gm sw P (cρ c) (kρ c) rfl fun e m => isNilpotent_baseChangeMatrixRep_sub_one_iff.1 (ud c e m)
  have cv := fun c e => logarithmConverges_baseChangeMatrixRep (cρ c) (kρ c) (sm e)
  have su := fun c => baseChangeMatrixRep_conj_mem_log_span nd fun e _ => cv c e
  have eq : ∀ c e (A : ul (ρ c) (D ⊓ P.toSubgroup)), π c ⟨_, su c e _ A.2⟩ = baseChangeMatrixRep (μ c) e *ᵥ π c A := fun c e A => eπ c e A _ (by
    show _ * baseChangeMatrixRep (ρ c) e = _
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]; rfl)
  obtain ⟨s, φ, e, r⟩ := sw.2.2.2.2.2.2.2 m μ P.toOpenSubgroup fun c => ⟨aμ c, fun e x =>
    isNilpotent_baseChangeMatrixRep_sub_one_iff.1 (wp_nil _ (su c) _ (π c) (sπ c) (eq c) (un c _ (pp _ (inv_mem (inv_mem x)))) (un c _ (pp _ (inv_mem x))))⟩
  refine ⟨s, φ, e, _, Subgroup.map_mono inf_le_left, ug s, fun c => ?_⟩
  have c1 := cv c s
  have c2 := cv c s⁻¹
  have st := baseChangeMatrixRep_conj_mem_log_span nj fun e _ => cv c e
  obtain ⟨eJ, i, hJ⟩ := span_nilpotent_eq_traceFormKernel ((baseChangeMatrixRep (ρ c)).comp (D ⊓ P.toSubgroup).subtype) (fun e _ => ud c e e.2) rfl
  obtain ⟨L, gL, hL⟩ := wp_fin _ _ _ _ (wp_st _ c1 c2 st) (wp_alg (lm p (baseChangeMatrixRep (ρ c) s)) ((AddMonoidHom.mrange (Nat.castAddMonoidHom ℂ_[p])).comap φ) (ul (ρ c) (D ⊓ P.toSubgroup)) (ul (ρ c) Z.j.range) _ hJ
    (span_le.2 (by
      rintro _ ⟨e, m, rfl⟩
      refine wp_mem (cv c e) _ fun k => eJ ▸ subset_span ?_
      rw [← map_pow]
      exact ⟨sub_mem (subset_span ⟨⟨_, pow_mem m k⟩, rfl⟩) (subset_span ⟨1, map_one _⟩), ud c _ (pow_mem m k)⟩))
    (wp_st _ c1 c2 (su c)) (fun a x b y => (span_le (p := (ul (ρ c) Z.j.range).comap (LinearMap.mulRight ℂ_[p] b - LinearMap.mulLeft ℂ_[p] b))).2 (by
      rintro _ ⟨e, m, rfl⟩; exact wp_st _ (cv c e) (cv c e⁻¹) st b y) x) (uu c) (π c) (toLin' (lm p (bc (μ c s)))) (fun κ x => (map_spectrum_eq_natCast_of_roots φ (r c) κ x).imp fun _ => Eq.symm)
    (wp_pi _ c1 c2 (su c) (baseChangeMatrixRep (μ c)) (logarithmConverges_baseChangeMatrixRep (aμ c).1 (kμ c) (sm s)) (π c) (eq c)) fun a => (kπ c a).1)
  refine ⟨L, fun κ x => (gL κ x).imp fun _ => Eq.symm, ?_⟩
  rintro _ ⟨e, m, rfl⟩
  have nU : U.Normal := ⟨fun u x g => o.2 (MulAut.conj g) (show Continuous fun y => g * y * g⁻¹ by fun_prop) u x⟩
  obtain ⟨d, hd⟩ := Y.pro ⟨U, o.1⟩
  obtain ⟨b, hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ((span_le (p := span ℂ_[p] (Set.range fun q : U => lm p (bc (ρ c (Z.j q)⁻¹))))).2 (by
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    refine Set.mem_of_eq_of_mem (wp_pow (cv c _) d) (smul_mem _ _ (subset_span ⟨⟨_, inv_mem (U.pow_index_mem q)⟩, congrArg (lm p) ?_⟩))
    rw [← map_pow, ← map_pow, ← map_inv, inv_inv, ← hd]; rfl) (hL _ (subset_span ⟨e⁻¹, inv_mem m, rfl⟩)))
  refine ⟨b, fun f f1 f2 f3 => ?_⟩
  obtain ⟨x, rfl⟩ : f ∈ LinearMap.range (lgF (ψ c)) := w c ▸ ⟨logarithmCondition_mono ⟨f1, f3⟩ le_rfl c.le_succ, f2⟩
  rw [foldr_bracket_sub_smul_apply_eq_aeval (lgF (ψ c)) (fun x => (ac c e x).2 (sm _)) (fun x => wp_inv (baseChangeMatrixRep (ρ c)) c1 c2 ▸ (ac c s x).2 (sm _)), ← hb]
  refine (map_finsuppSum (lgF (ψ c) ∘ₗ (mulVecBilin ℂ_[p] ℂ_[p]).flip x) b _).trans (Finsupp.sum_congr fun q _ => (map_smul ..).trans (congrArg (_ • ·) ?_))
  exact k_j Z q.1 ▸ (ac c (Z.j q) x).2 (sm _)
end ProPGrothendieck.SO.S
