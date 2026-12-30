import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.MeasureVanishing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.MovingPointInvolution
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Cocycles.Part07

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open Multiplicative ProPGrothendieck.MeasureValuedCocycles PadicInt ProPGrothendieck.CuspidalExtension NumberField IntermediateField
open scoped Pointwise
theorem primes_conjugate_and_cyclotomic_decomposition_onto (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K] [IsAlgClosure ℚ K] (w : Ideal (𝓞 K)) (m : w.IsMaximal) (o : (p : 𝓞 K) ∈ w) :
    (∀ w' : Ideal (𝓞 K), w'.IsMaximal → (p : 𝓞 K) ∈ w' → ∃ σ : K ≃ₐ[ℚ] K, w' = σ • w) ∧ ∀ g, ∃ d, d • w = w ∧ cy p ℚ K d = cy p ℚ K g := by
  have := IsAlgClosure.isAlgClosed ℚ (K := K)
  have k : ∀ n, ∀ w' : Ideal (𝓞 K), w'.IsMaximal → (p : 𝓞 K) ∈ w' → ∃ σ : K ≃ₐ[ℚ] K, w' = σ • w ∧ toZModPow (n + 1) (cy p ℚ K σ : ℤ_[p]) = 1 := fun n w' m' o' => by
    obtain ⟨ζ, z, -, e⟩ := w1_root (p := p) (K := ℚ) (Ω := K) (n + 1)
    have c := z.intermediateField_adjoin_isCyclotomicExtension ℚ
    have : NumberField ℚ⟮ζ⟯ := @NumberField.of_module_finite ℚ _ _ _ _ _ (adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ))
    have : IsAlgClosure ℚ⟮ζ⟯ K := ⟨‹_›, inferInstance⟩
    have u : ∀ v : Ideal (𝓞 K), v.IsMaximal → (p : 𝓞 K) ∈ v → v.comap (algebraMap (𝓞 ℚ⟮ζ⟯) _) = _ := fun v _ b =>
      have : (v.comap (algebraMap (𝓞 ℚ⟮ζ⟯) _)).LiesOver (Ideal.span {(p : ℤ)}) := (Ideal.liesOver_span_iff (Ideal.comap_isPrime _ v).ne_top (Nat.prime_iff_prime_int.1 Fact.out)).2 (by simpa using b)
      IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver p n _ (hK := c) c.zeta_spec _
    obtain ⟨σ, h⟩ := gal_trans ℚ⟮ζ⟯ K w w' ((u w m o).trans (u w' m' o').symm)
    exact ⟨σ.restrictScalars ℚ, h, (e _).1 (σ.commutes (AdjoinSimple.gen ℚ ζ))⟩
  refine ⟨fun w' a b => (k 0 w' a b).imp fun _ h => h.1, fun g => ?_⟩
  let _ : TopologicalSpace (𝓞 K) := ⊥
  have : DiscreteTopology (𝓞 K) := ⟨rfl⟩
  have := gal_cont ℚ K
  have cl : IsClosed {d : K ≃ₐ[ℚ] K | d • w = w} := by
    simp only [SetLike.ext_iff, Ideal.mem_pointwise_smul_iff_inv_smul_mem, Set.ofPred_forall]
    exact isClosed_iInter fun x => (isClosed_discrete {y | y ∈ w ↔ x ∈ w}).preimage (continuous_inv.smul continuous_const)
  obtain ⟨d, a, b⟩ := (cl.isCompact.image (Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ K))).isClosed.closure_subset (a := (cy p ℚ K g : ℤ_[p])) (Metric.mem_closure_iff.2 fun ε e => by
    obtain ⟨n, l⟩ := exists_pow_neg_lt p e
    obtain ⟨σ, h, u⟩ := k n (g⁻¹ • w) (Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingAut _ _ g⁻¹)) (map_natCast (MulSemiringAction.toRingHom _ (𝓞 K) g⁻¹) p ▸ Ideal.smul_mem_pointwise_smul g⁻¹ _ w o)
    refine ⟨cy p ℚ K (g * σ), ⟨_, show (g * σ) • w = w by rw [mul_smul, ← h, smul_inv_smul], rfl⟩, dist_eq_norm (cy p ℚ K g : ℤ_[p]) _ ▸ (((toZModPow_eq_iff_norm_sub_le₃ (n + 1) _ _).1 (by simp [u])).trans ?_).trans_lt l⟩
    exact zpow_le_zpow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) (by omega))
  exact ⟨d, a, Units.ext b⟩
theorem final_statement_holds : HigherStepsStatement := by
  intro p _ K _ _ _ X s s' w _ _ hs m o h1 _ _ h2
  obtain ⟨t1, t2⟩ := primes_conjugate_and_cyclotomic_decomposition_onto p K w m o
  obtain ⟨Λ, key⟩ := exists_filtration_pr_eq_sub X.Φ
  have := isProfiniteGroup_galoisGroup ℚ K
  have fx : ∀ e i, IsConj (X.M.S.c i (ofAdd (cy p ℚ K (X.M.π e) : ℤ_[p]))) (KernelConj X.M e (X.M.S.c i (ofAdd 1))) := fun e i => by
    obtain ⟨d, rfl, a, -⟩ := X.A.pt e
    obtain ⟨q, b⟩ := X.fix d i.castSucc
    obtain ⟨r, c⟩ := isConj_iff.1 (X.A.old i)
    have l := map_apply_ofAdd_eq_conj_of_one _ _ X.A.φ.toMonoidHom X.A.φ.continuous 1 r c.symm
    have := congrArg X.A.f b
    rw [map_mul, map_mul, map_inv, X.A.fj, X.A.fj, a, MonoidHom.id_apply, ← j_kernelConj, X.M.inj.eq_iff, ← c, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, show X.A.φ _ = _ from l _, one_mul] at this
    exact ((isConj_iff.2 ⟨_, rfl⟩).trans (isConj_iff.2 ⟨_, this.symm⟩)).trans (isConj_iff.2 ⟨_, rfl⟩).symm
  choose κ hκ using fun g => exists_affine_action_of_isConj (A := X.Φ) (KernelConj X.M (s g)).toMonoidHom (continuous_kernelConj_apply _ continuous_const continuous_id) (cy p ℚ K g) (X.xy.1 ▸ (hs g).1 ▸ fx (s g) 0 :) (X.xy.2 ▸ (hs g).1 ▸ fx (s g) 1 :)
  have en := fun g => Λ.en _ _ _ (hκ g)
  have y1 := Λ.one.ge (Y_mem_N (A := X.Φ) 0 1)
  have q : ∀ g k (a b : ℤ_[p]), ∀ f ∈ Λ.F 1, Λ.pr 1 (KernelConj X.M (s g) f) k (reduceContinuousFunction (Φ := fun t => a * t 0 + b) (by fun_prop) k) =
      Λ.pr 1 f k (reduceContinuousFunction (Φ := fun t => (cy p ℚ K g : ℤ_[p]) * a * (cy p ℚ K g : ℤ_[p]) * t 0 + (cy p ℚ K g : ℤ_[p]) * (a * κ g + b)) (by fun_prop) k) := fun g k a b f u => (en g 1 f u).2 k _ _ fun t => by
    simp [reduceContinuousFunction]; ring
  have q0 : ∀ g k, Λ.pr 1 (KernelConj X.M (s g) (X.Φ.Y 0 1)) k (reduceContinuousFunction (Φ := fun t => 1 * t 0 + 0) (by fun_prop) k) = toZModPow k ((cy p ℚ K g : ℤ_[p]) * κ g) := fun g k => by rw [q g k _ _ _ y1, pr_Y_eq_apply_const key]; simp [reduceContinuousFunction]
  have cχ : Continuous (cy p ℚ K) := cyclotomicCharacter.continuous p ℚ K
  have cκ : Continuous κ := ((Units.continuous_coe_inv.comp cχ).mul (continuous_of_isLocallyConstant_toZModPow₂ _ fun k => funext (q0 · k) ▸ (Λ.lc _ _ _).comp_continuous (continuous_kernelConj_apply _ s.continuous continuous_const))).congr
    fun g => Units.inv_mul_cancel_left _ _
  have kk : ∀ g h, κ (g * h) = cy p ℚ K g * κ h + κ g := fun g h => (cy p ℚ K (g * h)).mul_right_inj.1 (padicInt_ext_toZModPow fun k => by
    rw [← q0, map_mul s, map_mul (KernelConj X.M), MulAut.mul_apply, q g k _ _ (KernelConj X.M (s h) _) (en h 1 _ y1).1, q h k _ _ _ y1, pr_Y_eq_apply_const key]; simp [reduceContinuousFunction]; ring)
  choose δ hδ using fun g => (X.M.ex (s' g * (s g)⁻¹)).1 (by simp [hs])
  have cδ : Continuous δ := (X.M.j.continuous.isClosedEmbedding X.M.inj).isInducing.continuous_iff.2 ((s'.continuous.mul s.continuous.inv).congr fun g => (hδ g).symm)
  have dm : ∀ g h, δ (g * h) = δ g * KernelConj X.M (s g) (δ h) := fun g h => X.M.inj (by simp [hδ, j_kernelConj, mul_assoc])
  have d1 : ∀ d, d • w = w → δ d = 1 := fun d u => X.M.inj (by simp [hδ, h1 d u])
  have dh : ∀ T : Subgroup X.P, (∀ g, cy p ℚ K g = 1 → δ g ∈ T) → ∀ g, δ g ∈ T := fun T h g => (t2 g).elim fun d u => by
    rw [← inv_mul_cancel_right g d, dm, d1 d u.1, map_one, mul_one]; exact h _ (by simp [u.2])
  have d2 := dh ⁅X.Φ.N, X.Φ.N⁆.topologicalClosure fun g u => (h2 g u).elim fun n v => X.M.inj (v.2.trans (hδ g).symm) ▸ v.1
  obtain ⟨-, ar1, ar2⟩ := places_lemma_one_holds p ℚ K
  obtain ⟨d, a, b⟩ := ar1 ⟨w, m, o⟩
  have st : ∀ j g, δ g ∈ Λ.F (j + 1) := fun j => by
    induction j with
    | zero => exact fun g => Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun a b c d => Λ.anti 1 (Λ.comm 1 a b c (Λ.one.ge d))) (Λ.cl 1) (d2 g)
    | succ j ih => exact dh _ fun g u => mem_filtration_succ_of_commutator_pr_eq_zero key (ih g) (d2 g) (measure_eq_zero_of_vanishing_on_diagonal _ cχ κ cκ kk (fun g => Λ.pr _ (δ g)) (fun g => Λ.ms _ _ (ih g)) (fun k φ => (Λ.lc _ k φ).comp_continuous cδ)
        (fun g h k φ ψ e => by rw [dm, ← (en g _ _ (ih h)).2 k φ ψ e]; exact Λ.mul _ _ _ _ (ih g) _ (en g _ _ (ih h)).1) (MulAction.stabilizer _ w)
        (fun d u => d1 d u ▸ (Λ.ker _ 1 (one_mem _)).1 (one_mem _)) (fun U ψ c h => ar2 U ψ c fun v x e => (t1 v v.2.1 v.2.2).elim fun σ l => h σ x (show _ • w = w by
          rw [mul_smul, mul_smul, ← l, Ideal.inertia_le_stabilizer _ e, l, inv_smul_smul])) (Ideal.inertia_le_stabilizer _ a) b g u)
  exact ContinuousMonoidHom.ext fun g => mul_inv_eq_one.1 ((hδ g).symm.trans (by rw [Λ.sep _ fun j => Λ.anti j (st j g), map_one]))
end ProPGrothendieck.FourPuncturedLine
