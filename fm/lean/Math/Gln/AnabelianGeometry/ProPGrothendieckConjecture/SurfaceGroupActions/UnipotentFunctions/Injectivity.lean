import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.CommutatorIdeal
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.TraceCompatibility

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
open ProPGrothendieck.SurfaceGroupOuterActions.B (matrixBaseChangeAlgHom)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {n : Type} [Fintype n] [DecidableEq n]
def kbC (φ : n → X.Q → ℚ_[p]) : (n → ℂ_[p]) →ₗ[ℂ_[p]] X.F :=
  ⟨⟨cb φ, fun a b => funext fun q => by simp [cb, Finset.sum_add_distrib]⟩, fun a b => funext fun q => by simp [cb, Finset.mul_sum]⟩
def kbP (φ : n → X.Q → ℚ_[p]) : Matrix n n ℚ_[p] →ₗ[ℚ_[p]] (n → ℂ_[p]) → X.F :=
  ⟨⟨fun M x => kbC φ (matrixBaseChangeAlgHom M *ᵥ x), fun a b => funext fun x => by simp [add_mulVec]⟩, fun a b => funext fun x => by simp [smul_mulVec]⟩
theorem combination_matrixBaseChange_mulVec₂ (φ : n → X.Q → ℚ_[p]) (M x y) : kbC φ (matrixBaseChangeAlgHom M *ᵥ x) y = ∑ i, (∑ k, M k i * φ k y) • x i := by
  show ∑ k, φ k y • ∑ i, algebraMap _ ℂ_[p] (M k i) * x i = _
  simp only [Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [← Algebra.smul_def, smul_smul, mul_comm (φ _ _)]
theorem ker_combination_eq_bot_of_linearIndependent₂ {φ : n → X.Q → ℚ_[p]} (h : LinearIndependent ℚ_[p] φ) : LinearMap.ker (kbP φ) = ⊥ := LinearMap.ker_eq_bot'.2 fun M e => Matrix.ext fun k i =>
  Fintype.linearIndependent_iff.1 h (M · i) (funext fun y => by
    simpa [Pi.single_apply] using (combination_matrixBaseChange_mulVec₂ φ M (Pi.single i 1) y).symm.trans (congrFun (congrFun e _) y)) k
theorem unipotent_injectivity_of_AN_LI_DC : LogarithmConvergenceBounds₂ → WordsAreLogarithmCombinations₂ → StableNormalLevels → OperatorCommutesWithWords := by
  intro an li dc p _ X ν T O c w ct nt cm op o f h
  obtain ⟨N, le, oN, -, sN, -⟩ := dc p X O o
  obtain ⟨d, ρ, φ, tf, ind, sp, pl⟩ := ((an p X).2 N c oN).2.2
  replace pl := pl sN
  have ce := LinearMap.isClosedEmbedding_of_injective (ker_combination_eq_bot_of_linearIndependent₂ ind)
  have ex : ∀ {M M'}, (∀ x y, kbC φ (matrixBaseChangeAlgHom M *ᵥ x) y = kbC φ (matrixBaseChangeAlgHom M' *ᵥ x) y) → M = M' := fun h => ce.injective (funext fun x => funext (h x))
  have lim : ∀ (M : ℕ → _) (F : _ → X.F), (∀ x y, Tendsto (fun k => kbC φ (matrixBaseChangeAlgHom (M k) *ᵥ x) y) atTop (nhds (F x y))) → ∃ L, (∀ x, kbC φ (matrixBaseChangeAlgHom L *ᵥ x) = F x) ∧ Tendsto M atTop (nhds L) := fun M F h => by
    have t : Tendsto (kbP φ ∘ M) atTop (nhds F) := tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 (h x)
    obtain ⟨L, rfl⟩ := ce.isClosed_range.mem_of_tendsto t (.of_forall fun k => ⟨_, rfl⟩)
    exact ⟨L, fun _ => rfl, ce.isInducing.tendsto_nhds_iff.2 t⟩
  have lim1 : ∀ M : ℕ → _, (∀ x y, Tendsto (fun k => kbC φ (matrixBaseChangeAlgHom (M k) *ᵥ x) y) atTop (nhds (kbC φ x y))) → Tendsto M atTop (nhds 1) := fun M h => by
    obtain ⟨L, a, b⟩ := lim M _ h
    rwa [← show L = 1 from ex fun x y => by simp [a]]
  have hρ : ∀ e x y, kbC φ (matrixBaseChangeAlgHom (ρ e) *ᵥ x) y = kbC φ x (X.κ e⁻¹ y) := fun e x y => by rw [combination_matrixBaseChange_mulVec₂]; simp only [← (tf.2 _).2]; rfl
  have ms : ∀ x, kbC φ x ∈ evS X := fun x => mem_evS_of_unipotent an oN (pl x)
  choose l hl tl using fun e => lim (fun k => ((p : ℚ_[p]) ^ k)⁻¹ • (ρ (e ^ p ^ k)⁻¹ - 1)) (fun x => ActionLogarithm₂ e (kbC φ x)) fun x y => (ev_lim an e (ms x) y).congr fun k => by
    simp only [map_smul, map_sub, map_one, smul_mulVec, sub_mulVec, LinearMap.map_smul_of_tower, Pi.smul_apply, Pi.sub_apply, hρ, one_mulVec, inv_inv]
    simp [Algebra.smul_def]
  have t1 : ∀ e, Tendsto (fun k => ρ (e ^ p ^ k)) atTop (nhds 1) := fun e => lim1 _ fun x y => by simpa only [hρ, inv_pow] using tendsto_action_pow_prime_pow₂ an e⁻¹ (ms x) y
  have hj : ∀ e ∈ X.G, ∀ q, ρ (X.j q) * l e * ρ (X.j q)⁻¹ = l e := fun e g q => tendsto_nhds_unique (((tl e).const_mul _).mul_const _) ((tl e).congr fun k => by
    simp [mul_sub, sub_mul, ← map_mul, ((ct q e g).pow_right _).inv_right.eq])
  have hw : ∀ u x, wd u (kbC φ x) = kbC φ (matrixBaseChangeAlgHom (kbW l u) *ᵥ x) := fun u => by
    induction u with
    | ih1 e => exact fun x => (hl e x).symm
    | ih2 u v a b => exact fun x => show wd v (wd u _) - wd u (wd v _) = kbC φ (matrixBaseChangeAlgHom (_ * _ - _ * _) *ᵥ x) by simp only [a, b, map_mul, map_sub, ← mulVec_mulVec, sub_mulVec]
  have key := commutator_mem_of_hasTwoGeometricLetters l (ν _ ρ) ⊥ (fun u g => by
    obtain ⟨z, e⟩ := li p X N c u oN g
    refine Set.mem_of_eq_of_mem (y := z.sum fun u r => r • l u) (ex fun x y => ?_) (Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, u.2, rfl⟩))
    rw [← hw, e (kbC φ x) (pl x)]
    simp [Finsupp.sum, sum_mulVec, smul_mulVec, hl]) fun u g v a =>
      (Submodule.mem_bot _).2 <| commutator_commutator_eq_zero_of_tendsto nt cm ρ tf.1 (fun e m => ex fun x y => by simp [hρ, show X.κ e = 1 from m]) _ (hj v a) _ (fun k => inv_mem (pow_mem g _)) (tl u) (by simpa using t1 u)
  obtain ⟨x, rfl⟩ := sp f (unipotent_mono h le le_rfl)
  have o1 : ∀ x, T (kbC φ x) = kbC φ (ν _ ρ *ᵥ x) := op _ ρ φ tf
  have o2 : ∀ x, ev w (kbC φ x) = kbC φ ((∑ u ∈ w.support, w u • matrixBaseChangeAlgHom (kbW l u.1)) *ᵥ x) := fun x => by simp [ev, Finsupp.sum, hw, sum_mulVec, smul_mulVec]
  have k2 : ∀ u : {w // HasTwoGeometricLetters w}, Commute (matrixBaseChangeAlgHom (kbW l u.1)) (ν _ ρ) := fun u => sub_eq_zero.1 ((Submodule.mem_bot _).1 (key u.1 u.2))
  show ev w (T (kbC φ x)) = T (ev w (kbC φ x))
  rw [o1, o2, o2, o1, mulVec_mulVec, mulVec_mulVec, (Commute.sum_left _ _ _ fun u _ => (k2 u).smul_left (w u)).eq]
end ProPGrothendieck.SurfaceGroupOuterActions.K
