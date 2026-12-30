import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.IndependenceFromDescent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.BaseChange.CrossCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.BaseChange.WeightForms

namespace AbsoluteGrothendieck.TransportRankOne.FormDescentKernel
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0
  AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem zc_eq_algebraMap (x : ℤ_[p]) : GaussFieldAbelConverse.zc p x = algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p]) := rfl

theorem h2_form_sub {h : ℕ} (c : Fin h → ℂ_[p]) (a b : Fin h → ℤ_[p]) :
    form c (a - b) = form c a - form c b := by
  simp only [form, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem h2_ab_pow {X : Ctx p} (M : Mod X) {w : X.F} (hw : w ∈ M.V) (n : ℕ) :
    M.ab (w ^ n) = n • M.ab w := by
  obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := M.ex
  have hab : ∀ i, IsHom p M.V fun y => M.ab y i := hP.2.2.1
  have h1 : M.ab 1 = 0 := by
    funext i
    have h := (hab i).2 1 M.V.one_mem 1 M.V.one_mem
    rw [one_mul] at h
    exact left_eq_add.mp h
  induction n with
  | zero => rw [pow_zero, zero_nsmul, h1]
  | succ n ih =>
    funext i
    have h2 := (hab i).2 _ (M.V.pow_mem hw n) _ hw
    simp only at h2
    rw [pow_succ, h2, ih, succ_nsmul]
    rfl

theorem h2_lift {X : Ctx p} {M M' : Mod X} (k' : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B) (hV : M.IsModPowerKernel k' M'.V)
    (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) (b : M.B) : ∃ a : M'.B, π a = ((p : ℤ_[p]) ^ k') • b := by
  obtain ⟨w, hw, hwb⟩ := latticeMap_surjective M b
  have h1 : M.ab (w ^ (p ^ k')) = ((p : ℤ_[p]) ^ k') • b := by
    rw [h2_ab_pow M hw, hwb]
    funext i
    simp [nsmul_eq_mul]
  have h2 : w ^ (p ^ k') ∈ M'.V := (hV _).2 ⟨M.V.pow_mem hw _, fun i => by
    rw [h1]
    exact ⟨b i, by simp⟩⟩
  exact ⟨M'.ab (w ^ (p ^ k')), by rw [← hπ _ h2, h1]⟩

theorem zc_prime_pow_ne_zero (k' : ℕ) : GaussFieldAbelConverse.zc p ((p : ℤ_[p]) ^ k') ≠ 0 := by
  rw [map_pow, map_natCast]
  exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem h2_desc_vec {X : Ctx p} {M M' : Mod X} (k' : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B) (hV : M.IsModPowerKernel k' M'.V)
    (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) (f : Fin M'.h → ℂ_[p])
    (hf : ∀ a : M'.B, π a = 0 → form f a = 0) : ∃ f0 : Fin M.h → ℂ_[p], pullbackFormCoords π f0 = f := by
  classical
  set t : ℤ_[p] := (p : ℤ_[p]) ^ k' with ht
  have hl : ∀ b : M.B, ∃ a : M'.B, π a = t • b := h2_lift k' π hV hπ
  let A : Fin M.h → M'.B := fun i => (hl (Pi.single i 1)).choose
  have hA : ∀ i, π (A i) = t • (Pi.single i 1 : M.B) := fun i => (hl _).choose_spec
  have heq : ∀ a a' : M'.B, π a = π a' → form f a = form f a' := fun a a' h => by
    have := hf (a - a') (by rw [map_sub, h, sub_self])
    rw [h2_form_sub] at this
    exact sub_eq_zero.1 this
  refine ⟨fun i => form f (A i) / GaussFieldAbelConverse.zc p t, ?_⟩
  funext j
  have hb : π (∑ i, (π (Pi.single j 1)) i • A i) = π (t • (Pi.single j 1 : M'.B)) := by
    rw [map_sum, map_smul]
    simp only [map_smul, hA]
    have hs : π (Pi.single j 1) = ∑ i, (π (Pi.single j 1)) i • (Pi.single i 1 : M.B) := by
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hs, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm]
  have h1 := heq _ _ hb
  rw [form_sum_lattice, form_smul_lattice, form_single_one₂] at h1
  simp only [form_smul_lattice] at h1
  show form (fun i => form f (A i) / GaussFieldAbelConverse.zc p t) (π (Pi.single j 1)) = f j
  have hz := zc_prime_pow_ne_zero (p := p) k'
  rw [← ht] at hz
  rw [show form (fun i => form f (A i) / GaussFieldAbelConverse.zc p t) (π (Pi.single j 1)) =
    ∑ i, GaussFieldAbelConverse.zc p (π (Pi.single j 1) i) * (form f (A i) / GaussFieldAbelConverse.zc p t) from rfl]
  rw [← mul_div_cancel_left₀ (f j) hz, ← h1, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end
end AbsoluteGrothendieck.TransportRankOne.FormDescentKernel
