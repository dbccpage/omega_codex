import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.DivisibleClassesStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.KummerCharacters.IdealClassCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Units.Part10

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.B
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
open Finset NumberField.Units IsDedekindDomain
theorem mul_trace_eq_add_sum_diag_of_basis {R V ι : Type} [Field R] [AddCommGroup V] [Module R V] [Fintype ι] (δ : V) (κ : ι → V) (T : Module.End R V) (x n : R) (C : ι → ι → R) (li : ∀ (s : R) (t : ι → R), s • δ + ∑ i, t i • κ i = 0 → s = 0 ∧ t = 0)
    (sp : LinearIndependent R (fun o : Option ι => o.elim δ κ) → ⊤ ≤ Submodule.span R (Set.range fun o : Option ι => o.elim δ κ)) (a : T δ = x • δ) (b : ∀ i, ∃ s : R, n • T (κ i) = s • δ + ∑ j, C i j • κ j) :
    n * T.trace R V = n * x + ∑ i, C i i := by
  classical
  have l : LinearIndependent R fun o : Option ι => o.elim δ κ := Fintype.linearIndependent_iff.2 fun g h o => by
    have := li (g none) (fun i => g (some i)) (by simpa [Fintype.sum_option] using h)
    cases o
    exacts [this.1, congrFun this.2 _]
  obtain ⟨B, e, e'⟩ : ∃ B : Module.Basis (Option ι) R V, δ = B none ∧ ∀ i, κ i = B (some i) := ⟨.mk l (sp l), by simp, by simp⟩
  rw [LinearMap.trace_eq_matrix_trace R B, Matrix.trace, Fintype.sum_option, mul_add, mul_sum]
  simp only [Matrix.diag, LinearMap.toMatrix_apply]
  refine congrArg₂ _ (by rw [← e, a, e]; simp) (sum_congr rfl fun i _ => (b i).elim fun s h => ?_)
  have := congrArg (B.repr · (some i)) h
  simpa [e, e', Finsupp.single_apply] using this
variable {K F : Type} [Field K] [Field F] [NumberField F] [Algebra K F] (σ : F ≃ₐ[K] F)
theorem trace_fundSystem_exponents_eq_neg (n : ℕ) (h : σ * σ ≠ 1) (C : Fin (rank F) → Fin (rank F) → ℤ) (e : ∀ i, σ (fundSystem F i) ^ n = ∏ j, (fundSystem F j : F) ^ C i j) : ∑ i, C i i = -n := by
  classical
  have z : ∀ w : InfinitePlace F, σ⁻¹ • w ≠ w := fun w f => h (by
    rw [inv_smul_eq_iff, eq_comm, ← w.mk_embedding] at f
    exact ((InfinitePlace.mem_stabilizer_mk_iff _ σ).1 f).elim (fun i => by rw [i, one_mul]) fun i => AlgEquiv.ext (ComplexEmbedding.isConj_apply_apply i))
  have := mul_trace_eq_add_sum_diag_of_basis (1 : InfinitePlace F → ℝ) (fun i w => Real.log (w (fundSystem F i))) (LinearMap.funLeft ℝ ℝ (σ⁻¹ • ·)) 1 n (fun i j => C i j) (fun s t f => by
    have f' : ∀ w : InfinitePlace F, w.mult * s + ∑ i, t i * (w.mult * Real.log (w (fundSystem F i))) = 0 := fun w => by
      simpa [mul_add, mul_sum, mul_left_comm] using congrArg (fun g => (w.mult : ℝ) * g w) f
    have := sum_eq_zero fun w (_ : w ∈ univ) => f' w
    rw [sum_add_distrib, sum_comm, ← sum_mul] at this
    simp only [← mul_sum, sum_mult_mul_log, mul_zero, sum_const_zero, add_zero, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, mul_eq_zero, Nat.cast_eq_zero, Module.finrank_pos.ne', false_or] at this
    exact ⟨this, funext (Fintype.linearIndependent_iff.1 (isMaxRank_fundSystem F) t (funext fun w => by simpa [this, dirichletUnitTheorem.logEmbedding_component] using f' w))⟩)
    (fun l => (l.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_option, Fintype.card_fin, Module.finrank_fintype_fun_eq_card]; exact Nat.sub_add_cancel Fintype.card_pos)).ge) (one_smul ℝ _).symm fun i => ⟨0, funext fun w => by
      have := congrArg (fun y => Real.log (w.1 y)) (e i)
      simp only [map_pow, map_prod, map_zpow₀, Real.log_pow] at this
      rw [Real.log_prod fun j _ => zpow_ne_zero _ (w.1.ne_zero (coe_ne_zero _))] at this
      simp only [Real.log_zpow] at this
      rw [zero_smul, zero_add, Finset.sum_apply]
      exact this⟩
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ _), Matrix.trace, sum_eq_zero fun w _ => by simp [Pi.single_eq_of_ne (z w)], mul_zero, mul_one] at this
  exact_mod_cast eq_neg_of_add_eq_zero_right this.symm
theorem exists_independent_elements_sum_diag_eq_neg {m : ℕ} (m0 : m ≠ 0) (h : σ * σ ≠ 1) (h' : ∀ v : Ideal (𝓞 F), IsPlaceOver₃ m v → σ • v ≠ v) : ∃ (ι : Type) (_ : Fintype ι) (a : ι → 𝓞 F) (n : ℕ) (C : ι → ι → ℤ), n ≠ 0 ∧ (∀ i, ∃ k, a i ∣ m ^ k) ∧
    (∀ (x : 𝓞 F) k, x ∣ m ^ k → ∃ c : ι → ℤ, (x : F) ^ n = ∏ j, (a j : F) ^ c j) ∧ (∀ c : ι → ℤ, ∏ j, (a j : F) ^ c j = 1 → c = 0) ∧ (∀ i, σ (a i) ^ n = ∏ j, (a j : F) ^ C i j) ∧ ∑ i, C i i = -n ∧
    ∀ I : Ideal (𝓞 F), I ≠ ⊥ → ∃ b, I ^ n = Ideal.span {b} := by
  classical
  have pr : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → ∃ b, I ^ classNumber F = Ideal.span {b} := fun I i => by
    have : ClassGroup.mk0 ((⟨I, mem_nonZeroDivisors_of_ne_zero i⟩ : nonZeroDivisors (Ideal (𝓞 F))) ^ classNumber F) = 1 := by rw [map_pow]; exact pow_card_eq_one
    exact ((ClassGroup.mk0_eq_one_iff (pow_mem (mem_nonZeroDivisors_of_ne_zero i) _)).1 this).1
  have c0 := classNumber_ne_zero F
  have : Fintype {v : Ideal (𝓞 F) // IsPlaceOver₃ m v} := (finite_maximal_ideals_containing m0 F).fintype
  choose π hπ using fun v : {v : Ideal (𝓞 F) // IsPlaceOver₃ m v} => pr v (ringOfIntegers_ne_bot_of_isMaximal v.2.1)
  have π0 : ∀ v, (π v : F) ≠ 0 := fun v => by simpa [hπ] using pow_ne_zero (classNumber F) (ringOfIntegers_ne_bot_of_isMaximal v.2.1)
  choose U hU using fun u : (𝓞 F)ˣ => show ∃ c : Fin (rank F) → ℤ, (u : F) ^ torsionOrder F = ∏ j, (fundSystem F j : F) ^ c j by
    obtain ⟨⟨ζ, c⟩, e, -⟩ := exist_unique_eq_mul_prod F u
    refine ⟨fun j => c j * torsionOrder F, ?_⟩
    have := congrArg (fun y : (𝓞 F)ˣ => (algebraMap (𝓞 F) F).toMonoidHom.comp (Units.coeHom _) (y ^ torsionOrder F)) e
    simp only [mul_pow, show ζ.1 ^ torsionOrder F = 1 from congrArg Subtype.val (pow_card_eq_one' (x := ζ)), one_mul, map_pow, map_prod] at this
    simpa [zpow_mul, prod_pow, NumberField.Units.coe_zpow] using this
  have hA : ∀ {x y : 𝓞 F}, Ideal.span {x} = Ideal.span {y} → ∃ c : Fin (rank F) → ℤ, (y : F) ^ torsionOrder F = x ^ torsionOrder F * ∏ j, (fundSystem F j : F) ^ c j := fun e => by
    obtain ⟨u, rfl⟩ := Ideal.span_singleton_eq_span_singleton.1 e
    exact ⟨U u, by rw [← hU, ← mul_pow]; simp⟩
  choose D hD using fun v : {v : Ideal (𝓞 F) // IsPlaceOver₃ m v} => hA (x := π ⟨_, place_smul₅ σ v.2⟩) (y := σ • π v) (by rw [← ac_span, ← hπ, ← hπ, smul_pow'])
  let u := fun i => Units.map (MulSemiringAction.toRingHom _ (𝓞 F) σ).toMonoidHom (fundSystem F i)
  have e1 : ∀ i, σ (fundSystem F i) ^ (torsionOrder F * classNumber F) = ∏ j, (fundSystem F j : F) ^ (U (u i) j * classNumber F) := fun i => by
    simp only [pow_mul, zpow_mul, zpow_natCast, prod_pow]
    exact congrArg (· ^ classNumber F) (hU (u i))
  refine ⟨_, inferInstance, Sum.elim π fun i => fundSystem F i, torsionOrder F * classNumber F, Sum.elim (fun v => Sum.elim (Pi.single ⟨_, place_smul₅ σ v.2⟩ (torsionOrder F * classNumber F : ℕ)) fun j => D v j * classNumber F)
    fun i => Sum.elim 0 fun j => U (u i) j * classNumber F, mul_ne_zero (torsionOrder_ne_zero F) c0, Sum.forall.2 ⟨fun v => ⟨_, Ideal.mem_span_singleton.1 (hπ v ▸ Ideal.pow_mem_pow v.2.2 _)⟩, fun i => ⟨0, (fundSystem F i).isUnit.dvd⟩⟩,
    fun x k e => ?_, fun c e => ?_, Sum.forall.2 ⟨fun v => ?_, fun i => by simpa [Fintype.prod_sum_type] using e1 i⟩, ?_, fun I i => pow_mul I _ _ ▸ pr _ (pow_ne_zero _ i)⟩
  · have : ∀ I : Ideal (𝓞 F), (m : 𝓞 F) ^ k ∈ I → ∃ o : _ → ℕ, Ideal.span {∏ v, π v ^ o v} = I ^ classNumber F := fun I => by
      induction I using UniqueFactorizationMonoid.induction_on_prime with
      | h₁ => simp [m0]
      | h₂ I i => exact fun _ => ⟨0, by simp [Ideal.isUnit_iff.1 i, Ideal.top_pow]⟩
      | h₃ I q _ i j =>
        intro f
        obtain ⟨o, w⟩ := j (Ideal.mul_le_right (I := q) f)
        have := Ideal.isPrime_of_prime i
        refine ⟨Pi.single ⟨q, this.isMaximal i.ne_zero, this.mem_of_pow_mem k (Ideal.mul_le_left (J := I) f)⟩ 1 + o, ?_⟩
        simp only [Pi.add_apply, pow_add, prod_mul_distrib, ← Ideal.span_singleton_mul_span_singleton, w, mul_pow]
        rw [Fintype.prod_eq_single _ fun v n => by rw [Pi.single_eq_of_ne n, pow_zero], Pi.single_eq_same, pow_one, ← hπ]
    obtain ⟨o, w⟩ := this _ (Ideal.mem_span_singleton.2 e)
    obtain ⟨c, w⟩ := hA (w.trans (Ideal.span_singleton_pow _ _))
    exact ⟨Sum.elim (fun v => (o v * torsionOrder F : ℕ)) c, by
      rw [pow_mul']
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, zpow_natCast, pow_mul, prod_pow]
      simpa using w⟩
  · rw [Fintype.prod_sum_type] at e
    have z : ∀ v, c (.inl v) = 0 := fun v => by
      let P : HeightOneSpectrum (𝓞 F) := ⟨v, v.2.1.isPrime, ringOfIntegers_ne_bot_of_isMaximal v.2.1⟩
      have := congrArg (P.valuation F) e
      simp only [map_mul, map_prod, map_zpow₀, Sum.elim_inl, Sum.elim_inr, map_one] at this
      rw [prod_eq_one (s := (univ : Finset (Fin (rank F)))) fun i _ => by
        rw [P.valuation_eq_one_iff_notMem.2 fun f => v.2.1.ne_top (Ideal.eq_top_of_isUnit_mem _ f (fundSystem F i).isUnit), one_zpow], mul_one, Fintype.prod_eq_single v fun w n => by
        rw [P.valuation_eq_one_iff_notMem.2 fun f => n (Subtype.ext (w.2.1.eq_of_le v.2.1.ne_top (v.2.1.isPrime.le_of_pow_le ((hπ w).le.trans ((Ideal.span_singleton_le_iff_mem _).2 f))))), one_zpow]] at this
      exact (zpow_eq_one_iff_right₀ zero_le ((P.valuation_lt_one_iff_mem _).2 (Ideal.pow_le_self c0 (hπ v ▸ Ideal.mem_span_singleton_self _))).ne).1 this
    have : (1 : (𝓞 F)ˣ) = 1 * ∏ i, fundSystem F i ^ c (.inr i) := coe_injective F (by
      have := map_prod ((algebraMap (𝓞 F) F).toMonoidHom.comp (Units.coeHom _)) (fun i => fundSystem F i ^ c (.inr i)) univ
      simpa [z, NumberField.Units.coe_zpow] using e.symm)
    exact funext (Sum.forall.2 ⟨z, fun i => by simpa using congrFun (fun_eq_repr F (one_mem _) this) i⟩)
  · rw [Fintype.prod_sum_type, Fintype.prod_eq_single ⟨_, place_smul₅ σ v.2⟩ fun w n => by simp [Pi.single_eq_of_ne n]]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.single_eq_same, pow_mul, zpow_mul, zpow_natCast, prod_pow, ← mul_pow]
    exact congrArg (· ^ classNumber F) (hD v)
  rw [Fintype.sum_sum_type, ← trace_fundSystem_exponents_eq_neg σ _ h _ e1]
  exact add_eq_right.2 (sum_eq_zero fun v _ => Pi.single_eq_of_ne (M := fun _ => ℤ) (fun f => h' v.1 v.2 (congrArg Subtype.val f).symm) _)
end ProPGrothendieck.RestrictedRamification.B
