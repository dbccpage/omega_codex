import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.DiscFrameStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Part07

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix Module AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.CharacterVariety ProPGrothendieck.MonodromyTensorLemmas ProPGrothendieck.MonodromyTensorLemmas.D ProPGrothendieck.MonodromyTensorLemmas.M Multiplicative
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries)
open ProPGrothendieck.MonodromyTensorLemmas.K (SelectionMatrix₃ WedgeMatrix₂ cj)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Kronecker
theorem noStableForm_holds : NoStableForm := by
  intro p hp G _ _ _ W X a y ξ δ _ hy hξ pv sl s
  have δ0 : δ ≠ 0 := fun o => not_isUnit_zero (pv 0 (by simp [o]))
  have A e : X.A ![true, true] e = K.ac ![true, true] (X.J e) := by rw [Fd.A, show (Finset.univ.filter fun x : Fin 2 => ![true, true] x = false).card = 0 by decide, pow_zero, one_smul]
  obtain ⟨c, m⟩ := exists_isLineMultiplier pv (sl_l (fun _ _ => rfl) sl) (by simpa only [A] using s)
  rw [← map_pow] at hy
  have s1 := ringAction_eq_one_of_mem_ker X (e := a ^ p) (LinearEquiv.ext fun v => let ⟨z, e⟩ := X.ok.2.2.1 (ofAdd v); by simpa [hy, e] using ((X.ok.2.2.2.1 z).2 (a ^ p)).symm)
  obtain ⟨q, q0, sq⟩ := sl
  have t := K.tn_mulVec_eq_prod_smul_tn_mulVec (a := fun j => bif ![true, true] j then X.ρ else X.d) (b := fun j => bif ![true, true] j then X.d else X.ρ) sq (M := fun _ => (X.J (a ^ p)).1 ⊗ₖ (X.J (a ^ p)).1) (N := fun _ => 1) (fun _ => X.χ y⁻¹) (Fin.forall_fin_two.2 (and_self_iff.2 fun w o => by
    obtain ⟨f, z, rfl⟩ := (X.z w).1 o
    have j := (X.j (a ^ p) z).1
    have k := (X.ke (a ^ p)).1
    rw [s1] at j k
    replace j : (X.J (a ^ p)).1 *ᵥ (f ∘ X.x) = X.χ y⁻¹ • (f ∘ X.x + f y • X.ρ) := j.trans (funext fun i => by
      simp [← map_inv, hy, -map_pow, X.hr, map_inv X.α, (IR.continuous_and_cocycle_of_mem_Zc₂ z).2, IR.twistedCocycle_inv (IR.continuous_and_cocycle_of_mem_Zc₂ z).2]; ring)
    exact (congrArg _ (K.wm_mulVec_eq_wg X.ρ _).symm).trans (by rw [mulVec_mulVec, K.kronecker_mul_wm, ← mulVec_mulVec, j, show (X.J (a ^ p)).1 *ᵥ X.ρ = X.ρ from k.trans (one_smul ..), mulVec_smul, mulVec_add, mulVec_smul, K.wm_mulVec_self, smul_zero, add_zero, K.wm_mulVec_eq_wg, one_mulVec]; rfl)))
  have u := (m.2 (a ^ p)).1
  rw [A, s1, show K.ac ![true, true] (X.J (a ^ p)) = K.tn fun _ => (X.J (a ^ p)).1 ⊗ₖ (X.J (a ^ p)).1 from Matrix.ext fun _ _ => by simp [K.ac, K.tn]] at u
  rw [K.kroneckerFamily_one₂, one_mulVec, mulVec_smul, show _ *ᵥ δ = _ from u, smul_comm, Fin.prod_const, ← map_pow, X.k] at t
  replace t := smul_left_injective _ (smul_ne_zero q0 δ0) t
  obtain ⟨π, -, p1, p2, -⟩ := P.exists_restriction_to_line X hξ
  have it (n : ℕ) : π (c (a ^ n)) = π (c a) ^ n := n.rec (by simp [m.1]) fun n i => by rw [pow_succ', (m.2 a).2, map_mul, p2, i, pow_succ']
  have dp (f : padicIntMvPowerSeries p 1) (n : ℕ) : P.d0 1 (f ^ (n + 1)) = (n + 1 : ℕ) * (P.e0 p 1 f ^ n * P.d0 1 f) := n.rec (by simp) fun n i => by rw [pow_succ, P.d0_mul₂, i, map_pow]; push_cast; simp only [Nat.succ_eq_add_one]; ring
  have := dp (π (c a)) (p - 1)
  rw [Nat.sub_add_cancel hp.out.pos, ← it, t, p1, P.d0_th_eq_dotProduct] at this
  refine (PadicInt.prime_p.dvd_or_dvd (a := (2 : ℕ)) (dvd_neg.1 ⟨MvPowerSeries.constantCoeff (π (c a)) ^ (p - 1) * MvPowerSeries.coeff (.single 0 1) (π (c a)), injective_padicInt_to_padicComplex₂ ?_⟩)).resolve_left fun o => X.U.odd
    ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 (PadicInt.norm_natCast_lt_one_iff.1 ((PadicInt.norm_lt_one_iff_dvd _).2 o)))
  have o (v : Fin 1 → ℂ_[p]) : 1 ⬝ᵥ v = v 0 := by simp [dotProduct]
  simpa [P.d0, P.e0, o, two_mul] using this
end ProPGrothendieck.BigImage₂
