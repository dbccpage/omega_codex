import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.DecomposableVector
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.CoefficientNormalForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Part14

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.P
open Module Matrix Function MvPowerSeries AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck.CharacterVariety ProPGrothendieck.MonodromyTensorLemmas.D
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology
section
variable {R n : Type} [CommRing R] [Fintype n] {r : ℕ} {w ρ d : n → R}
theorem cramer_relation_of_we {δ : (Fin (r + 1) → n) → R} (a : IsAlternatingDecomposableInKer δ ρ d) (h : We δ w) (s i) : δ s * w i = ∑ j, w (s j) * δ (update s j i) := by
  have := h (Fin.cons i s)
  rw [Fin.sum_univ_succ, Finset.sum_congr rfl (g := fun j => -(w (s j) * δ (update s j i))) fun j _ => by
    rw [show Fin.cons i s ∘ j.succ.succAbove = update s j i ∘ j.cycleRange.symm from funext (Fin.cases (by simp) (by simp)), (a.2 _).1]
    rcases Nat.even_or_odd j with e | e <;> simp [pow_succ, e.neg_one_pow], Finset.sum_neg_distrib] at this
  simpa [add_neg_eq_zero, mul_comm, comp_def] using this
theorem we_tp_mulVec {δ : (Fin r → n) → R} (J : Matrix n n R) (h : We δ w) : We (D.tp r J *ᵥ δ) (J *ᵥ w) := fun s => by
  rw [Finset.sum_congr rfl (g := fun j => ∑ t : Fin (r + 1) → n, (∏ k, J (s k) (t k)) * ((-1) ^ j.1 * w (t j) * δ (t ∘ j.succAbove))) fun j _ => by
    rw [← (Fin.insertNthEquiv (fun _ => n) j).sum_comp, Fintype.sum_prod_type, mul_assoc, mulVec, mulVec, dotProduct, dotProduct, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun t _ => ?_)
    simp [D.tp, Fin.prod_univ_succAbove _ j, Fin.insertNthEquiv, comp_def]; ring, Finset.sum_comm]
  exact Finset.sum_eq_zero fun t _ => by rw [← Finset.mul_sum, h t, mul_zero]
omit [Fintype n] in
theorem mem_fw_iff_we {δ : (Fin r → n) → R} : w ∈ S.DecomposableVectorSpace δ ↔ We δ w := ⟨fun m => Submodule.span_induction (fun _ m => m) (by simp [We]) (fun a b _ _ u v s => by simpa [mul_add, add_mul, Finset.sum_add_distrib] using congrArg₂ (· + ·) (u s) (v s))
  (fun c a _ u s => by simpa [Finset.mul_sum, mul_assoc, mul_left_comm] using congrArg (c * ·) (u s)) m, fun m => Submodule.subset_span m⟩
theorem finrank_le_and_exists_smul_mem [IsDomain R] {S T : Submodule R (n → R)} (h : S ≤ T) : finrank R S ≤ finrank R T ∧ (finrank R T ≤ finrank R S → w ∈ T → ∃ a : R, a ≠ 0 ∧ a • w ∈ S) := by
  have f : ∀ S : Submodule R (n → R), Module.rank R S = finrank R S := fun S => (Cardinal.cast_toNat_of_lt_aleph0 (S.rank_le.trans_lt (rank_lt_aleph0 R _))).symm
  refine ⟨by simpa [f] using Submodule.rank_mono h, fun e m => by_contra fun o => ?_⟩
  have := Submodule.rank_sup_add_rank_inf_eq S (R ∙ w)
  rw [show S ⊓ _ = ⊥ from eq_bot_iff.2 fun v ⟨a, b⟩ => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 b
    simp [show c = 0 from by_contra fun t => o ⟨c, t, a⟩], rank_bot, add_zero, ← (LinearEquiv.toSpanNonzeroSingleton R _ w fun t => o ⟨1, one_ne_zero, by simp [t]⟩).rank_eq, rank_self] at this
  replace this := this.ge.trans (Submodule.rank_mono (sup_le h ((Submodule.span_singleton_le_iff_mem _ _).2 m)))
  rw [f, f] at this
  norm_cast at this; omega
theorem vecMul_J_dotProduct_neg_mu {g : ℕ} (v w : Fin g ⊕ Fin g → R) : v ᵥ* J _ _ ⬝ᵥ w = -SurfaceGroupOuterActions.mu v w := by
  simp [J, SurfaceGroupOuterActions.mu, vecMul_fromBlocks, dotProduct, vecMul_neg]; ring
end
theorem trace_restrict_decomposable {k n : Type} [Field k] [Fintype n] {r : ℕ} {δ : (Fin (r + 1) → n) → k} {ρ d : n → k} (a : IsAlternatingDecomposableInKer δ ρ d) (f : End k (n → k)) (u : ∀ v ∈ S.DecomposableVectorSpace δ, f v ∈ S.DecomposableVectorSpace δ) (s) :
    δ s * LinearMap.trace k _ (f.restrict u) = ∑ j, f (fun i => δ (update s j i)) (s j) := by
  let E : Fin (r + 1) → S.DecomposableVectorSpace δ := fun j => ⟨_, mem_fw_iff_we.2 (by convert ((a.2 s).2 j _ rfl).2 : We δ fun i => δ (update s j i))⟩
  rw [← smul_eq_mul, ← map_smul, show δ s • f.restrict u = ∑ j, (LinearMap.proj (s j) ∘ₗ f ∘ₗ (S.DecomposableVectorSpace δ).subtype).smulRight (E j) from LinearMap.ext fun v => Subtype.ext (funext fun i => by simpa [E] using cramer_relation_of_we a (mem_fw_iff_we.1 (u v v.2)) s i), map_sum]
  simp [E]
variable {p h : ℕ} [Fact p.Prime]
theorem continuous_and_injective_zC₂ : Continuous (zC p) ∧ Injective (zC p) := ⟨(continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val, (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective⟩
theorem continuous_addHom_eq_dotProduct (f : (Fin h → ℤ_[p]) →+ ℂ_[p]) (c : Continuous f) (a) : f a = (fun i => f (Pi.single i 1)) ⬝ᵥ zC p ∘ a := by
  have k : ∀ v (t : ℤ_[p]), f (t • v) = f v * zC p t := fun v t => PadicInt.denseRange_natCast.induction_on t (isClosed_eq (by fun_prop) (continuous_const.mul continuous_and_injective_zC₂.1)) (by simp [Nat.cast_smul_eq_nsmul, mul_comm, -nsmul_eq_mul]; simp [mul_comm])
  conv_lhs => rw [pi_eq_sum_univ' a, map_sum]
  simp only [k]; rfl
variable (p h) in
def e0 : padicIntMvPowerSeries p h →+* ℂ_[p] := (zC p).comp constantCoeff
def d0 (ξ : Fin h → ℂ_[p]) : padicIntMvPowerSeries p h →+ ℂ_[p] := .mk' (fun f => ξ ⬝ᵥ fun i => zC p (coeff (.single i 1) f)) (by simp [dotProduct, mul_add, Finset.sum_add_distrib])
variable (ξ : Fin h → ℂ_[p])
theorem level_zero_origin : IsPointOfLevel (e0 p h) 0 := lv_of_one_add_X_pow_eq_one (continuous_and_injective_zC₂.1.comp (WithPiTopology.continuous_constantCoeff _)) (by simp [e0])
theorem origin_groupLike (a) : e0 p h (th p a) = 1 := by simpa using level_zero_origin.2 a
theorem d0_mul₂ (f g) : d0 ξ (f * g) = e0 p h f * d0 ξ g + d0 ξ f * e0 p h g := by
  simp [d0, e0, dotProduct, coeff_mul, Finsupp.antidiagonal_single, Finset.Nat.antidiagonal_succ, Finset.mul_sum, Finset.sum_mul, mul_add, Finset.sum_add_distrib, mul_left_comm, mul_assoc]
theorem continuous_d0 : Continuous (d0 ξ) := show Continuous fun f : padicIntMvPowerSeries p h => ∑ i, ξ i * zC p (coeff (.single i 1) f) from continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_and_injective_zC₂.1.comp (WithPiTopology.continuous_coeff _ _))
theorem d0_th_eq_dotProduct (a) : d0 ξ (th p a) = ξ ⬝ᵥ zC p ∘ a := by
  refine (continuous_addHom_eq_dotProduct (.mk' (fun a => d0 ξ (th p a)) (by simp [groupElement_add, d0_mul₂, origin_groupLike, add_comm])) ((continuous_d0 ξ).comp continuous_th) a).trans (congrArg (· ⬝ᵥ _) (funext fun i => ?_))
  simp [groupElement_single_eq_one_add_X, d0, dotProduct, coeff_one, coeff_X, Finsupp.single_left_inj, apply_ite]
theorem lf_one_eq_d0 (f) : K.lf (MvPowerSeries.map (zC p)) 1 ξ f = d0 ξ f := by
  symm
  show ∑ _ : Fin h, _ = ∑ _ ∈ _, _
  refine Finset.sum_bij (fun i _ => Finsupp.single i 1) (fun i _ => by simp) (fun i _ j _ => by simp [Finsupp.single_left_inj]) (fun e m => ?_) fun i _ => by simp [Finsupp.single_apply, mul_comm]
  simpa [eq_comm] using (Finsupp.sum_eq_one_iff e).1 (by simpa [Finsupp.sum_fintype] using m)
theorem prime_and_exists_pow_mul_not_dvd : Prime (p : padicIntMvPowerSeries p h) ∧ ∀ a ≠ 0, ∃ (i : ℕ) (b : padicIntMvPowerSeries p h), a = p ^ i * b ∧ ¬ (p : padicIntMvPowerSeries p h) ∣ b := by
  have k : ∀ (c : ℤ_[p]) (a : padicIntMvPowerSeries p h), C c ∣ a ↔ ∀ e, c ∣ coeff e a := fun c a => ⟨fun ⟨b, o⟩ e => ⟨_, o ▸ coeff_C_mul _ _ _⟩, fun o => ⟨fun e => (o e).choose, ext fun e => (o e).choose_spec.trans (coeff_C_mul e (fun e => (o e).choose) c).symm⟩⟩
  have q : RingHom.ker (map (σ := Fin h) PadicInt.toZMod) = Ideal.span {(p : padicIntMvPowerSeries p h)} := Ideal.ext fun a => by
    simp only [← map_natCast (C (σ := Fin h) (R := ℤ_[p])), Ideal.mem_span_singleton, k, RingHom.mem_ker, MvPowerSeries.ext_iff, coeff_map, map_zero]
    simp only [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have := NoZeroDivisors.to_isDomain (MvPowerSeries (Fin h) (ZMod p))
  refine ⟨(Ideal.span_singleton_prime fun o => by simpa [NeZero.ne p] using congrArg constantCoeff o).1 (q ▸ RingHom.ker_isPrime _), fun a o => ⟨_, FiniteMultiplicity.exists_eq_pow_mul_and_not_dvd ?_⟩⟩
  obtain ⟨e, o⟩ := not_forall.1 (mt MvPowerSeries.ext o)
  exact (FiniteMultiplicity.of_prime_left PadicInt.prime_p o).imp fun i t u => t ((k _ a).1 (by simpa using u) e)
end ProPGrothendieck.MonodromyTensorLemmas.P
