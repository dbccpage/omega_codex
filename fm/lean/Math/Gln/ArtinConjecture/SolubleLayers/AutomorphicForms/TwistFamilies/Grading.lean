import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.CyclotomicTwist
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.GradingAtTwist
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.FreeFirstCohomology
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinSoluble.X.CohomologyInFamilies
open ArtinSoluble.P Filter Topology IsLocalRing
open PadicHodge (Qp Γ)
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {d f r : ℕ}

theorem graded_of {S K T J : Type} [CommRing S] [CommRing K] [IsDomain K] [Fintype J] [DecidableEq J] [NeZero f] (red : S →+* K) (val : T → ℕ → S → Qp p)
    (ne : ∀ x F, red F ≠ 0 → ∀ᶠ n in atTop, val x n F ≠ 0) (ρ : T → ℕ → Γ p → Module.End (Qp p) (Fin d → Qp p)) (hr : f * r = Fintype.card J) (x₀)
    (good : ∃ᶠ n in atTop, ∀ ν : ZMod f, HasExps H (ρ x₀ n) ν r) {m} (k : Fin m → H × Fin d) (l : Matrix J (Fin m) S) (s t : S) (s0 : red s ≠ 0) (t0 : red t ≠ 0)
    (y : ZMod f → J → Γ p → Fin d → S) (h : ∀ x, ∀ᶠ n in atTop, ∃ (v : S →+* Qp p) (c : _), val x n = v ∧ Parts H (ρ x n) n (v t) c (fun ν j g => v ∘ y ν j g) ∧
      (∀ j, l.map v *ᵥ read k (c j) = Pi.single j (v s)) ∧ ∀ y ∈ P.Z1 H (ρ x n), l.map v *ᵥ read k y = 0 ↔ y ∈ P.B1 H (ρ x n)) :
    ∃ l : ZMod f → Matrix (Fin r) (Fin m) S, ∀ x, ∀ᶠ n in atTop, IsGraded H (ρ x n) n (.pi fun ν => ((l ν).map (val x n)).mulVecLin ∘ₗ read k) := by
  obtain ⟨E, hE⟩ : ∃ E : ZMod f → J → J → S, ∀ (v : S →+* Qp p) ν a j, v (E ν a j) = ((l.map v).mulVecLin ∘ₗ read k) (fun g => v ∘ y ν j g) a :=
    ⟨fun ν a j => (l *ᵥ read k (y ν j)) a, fun v ν a j => v.map_mulVec ..⟩
  have sum : Matrix.diagonal (fun _ => red (t * s)) = .of fun a => ∑ ν, red ∘ E ν a := Matrix.ext fun a j => by
    by_contra q
    obtain ⟨n, z, v, c, e, P, dual, ker⟩ := ((ne x₀ ((if a = j then t * s else 0) - ∑ ν, E ν a j)
      (by simpa [sub_eq_zero, apply_ite red, Matrix.diagonal_apply] using q)).and (h x₀)).exists
    simp only [e, map_sub, map_sum, hE, P.sum_eq (l := (l.map v).mulVecLin ∘ₗ read k) ker] at z
    simp [dual, Pi.single_apply, apply_ite v] at z
  obtain ⟨deg, -, det⟩ := Finset.exists_ne_zero_of_sum_ne_zero (((congrArg Matrix.det sum).trans
    (Matrix.detRowAlternating.toMultilinearMap.map_sum fun a ν => red ∘ E ν a)).symm.trans_ne (by simp [s0, t0]))
  let M : Matrix J J S := .of fun a => E (deg a) a
  have gr (x) : ∀ᶠ n in atTop, IsGradedAnyDim H n (ρ x n) deg (((M * l).map (val x n)).mulVecLin ∘ₗ read k) := by
    filter_upwards [h x, ne x s s0, ne x M.det (by rw [red.map_det]; exact det)] with n ⟨v, c, e, P, dual, ker⟩ s0 det
    rw [e] at s0 det ⊢
    rw [Matrix.map_mul, Matrix.mulVecLin_mul]
    exact P.gr (l := (l.map v).mulVecLin ∘ₗ read k) ker s0 dual (M := M.map v) (fun a j => hE v _ a j) (by rwa [v.map_det] at det)
  obtain ⟨n, ex, g⟩ := (good.and_eventually (gr x₀)).exists
  have e (ν) := (Fintype.equivFinOfCardEq (g.card ex hr ν).symm).symm
  exact ⟨fun ν i => (M * l) (e ν i), fun x => (gr x).mono fun n g => g.isGraded e fun _ _ _ => rfl⟩

theorem exists_graded (h7 : 7 ≤ p) [NeZero f] (hH : IsExt f H) (hr : f * r = H.index * d) (z : Roots p) {Λ : Type} [CommRing Λ] [CA.IsCNL Λ]
    [Finite (ResidueField Λ)] [Algebra ℤ_[p] Λ] {τ : Γ p → Matrix (Fin d) (Fin d) Λ} (hτ : IsMat (maximalIdeal Λ) H τ) {x₀ : Λ →+* Qp p}
    (h₀ : IsPt (maximalIdeal Λ) x₀) {ω : Λ} (hω : IsPrimitiveRoot (x₀ ω) (p ^ f - 1)) (good : ∃ᶠ n in atTop, ∀ ν : ZMod f, HasExps H (far z τ x₀ n) ν r) :
    ∃ (b m : ℕ) (k : Fin m → H × Fin d) (l : ZMod f → Matrix (Fin r) (Fin m) (Ser Λ)), ∀ x, IsPt (maximalIdeal Λ) x → x ω = x₀ ω → ∀ᶠ n in atTop,
      IsGraded H (far z τ x n) n (.pi fun ν => ((l ν).map (value b x (z.ζ n - 1))).mulVecLin ∘ₗ read k) := by
  have mem : (p : Λ) ∈ maximalIdeal Λ := fun ⟨u, e⟩ => (Log.norm_p_lt (p := p)).not_ge ((inv_le_one₀ Log.norm_p_pos).1 (by
    have := h₀.le ↑u⁻¹; rwa [map_units_inv, e, map_natCast, norm_inv] at this))
  obtain ⟨lg, hl, cts, add⟩ := CyclotomicTwist.exists_continuous_log_cyclotomic (p := p)
  obtain ⟨γ, hγ, n⟩ : ∃ g ∈ H, lg g ≠ 0 := by
    by_contra! e
    exact one_ne_zero ((HasWt.eps (s := (1 : Γ p))).unique (HasWt.zero.congr
      (eventually_of_mem (hH.1.mem_nhds H.one_mem) fun g hg => by rw [← PadicPeriodWeights.logEps_eq, ← hl, e g hg, PadicInt.coe_zero, map_zero])))
  have : CA.IsCNL (PowerSeries Λ) := CA.IsCNL.mk (R := MvPowerSeries Unit Λ)
  have : Finite (ResidueField (PowerSeries Λ)) := .of_surjective (fun a => residue _ (PowerSeries.C (Function.surjInv (residue_surjective (R := Λ)) a)))
    (residue_surjective.forall.2 fun F => ⟨residue Λ F.constantCoeff, Ideal.Quotient.eq.2 (CyclotomicTwist.mem_max.2 (by
      rw [map_sub, PowerSeries.constantCoeff_C]; exact Ideal.Quotient.eq.1 (Function.surjInv_eq (residue_surjective (R := Λ)) _)))⟩)
  let φ := (algebraMap _ (FractionRing (PowerSeries (ResidueField Λ)))).comp (PowerSeries.map (residue Λ))
  have k0 {F} : φ F ≠ 0 ↔ PowerSeries.map (residue Λ) F ≠ 0 := map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries (ResidueField Λ)) _)
  obtain ⟨s, c, m, k, l, s0, hc, ker⟩ := exists_basis (by omega) hH.1 (CyclotomicTwist.mem_max.2 (by rwa [map_natCast])) φ (CyclotomicTwist.isMat mem hτ cts add) hγ
    (k0.2 (by simpa only [Units.val_one, map_one, one_smul] using CyclotomicTwist.det_ne (τ := τ) mem n 1)) (k0.2 (CyclotomicTwist.det_ne mem n _))
  obtain ⟨b, e, y, h⟩ := CyclotomicTwist.exists_parts h7 hH hl z hω ω mem hτ fun j => (hc j).1
  refine ⟨b, m, k, (graded_of (T := {x // IsPt (maximalIdeal Λ) x ∧ x ω = x₀ ω}) (red Λ) (fun x n => value b x.1 (z.ζ n - 1))
    (fun x F => x.2.1.value_ne b (CyclotomicTwist.ζ_lt z) (CyclotomicTwist.ζ_lim z)) (far z τ ·.1) (hr.trans (Fintype.card_fin _).symm) ⟨x₀, h₀, rfl⟩ good k (l.map (CyclotomicTwist.inc Λ))
    (CyclotomicTwist.inc Λ s) (PowerSeries.X ^ e) (CyclotomicTwist.red_inc s ▸ k0.1 s0) (by simp [red]) y fun x => ?_).imp fun l h x a b => h ⟨x, a, b⟩⟩
  filter_upwards [h x x.2.1 x.2.2, x.2.1.value_ne b (CyclotomicTwist.ζ_lt z) (CyclotomicTwist.ζ_lim z) (F := CyclotomicTwist.inc Λ s) (CyclotomicTwist.red_inc s ▸ k0.1 s0)] with n ⟨v, ev, pt, ρ, P⟩ s0
  refine ⟨v, _, ev, by rw [v.map_pow]; exact P, fun j => funext fun a => ?_, by rw [← ρ]; exact ker _ pt (by rwa [ev] at s0)⟩
  exact ((v.comp (CyclotomicTwist.inc Λ)).map_mulVec l (read k (c j)) a).symm.trans (by
    rw [(hc j).2]; exact Pi.apply_single (fun _ => v.comp (CyclotomicTwist.inc Λ)) (fun _ => map_zero _) j s a)

end ArtinSoluble.X.CohomologyInFamilies
