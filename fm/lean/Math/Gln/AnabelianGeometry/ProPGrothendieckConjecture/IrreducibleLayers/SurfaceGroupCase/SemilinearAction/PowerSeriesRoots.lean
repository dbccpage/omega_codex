import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.PowerSeriesEvaluation
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers

noncomputable section
namespace ProPGrothendieck.IR
open MvPowerSeries MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {I J : Type}
theorem tt_ind {P : MvPowerSeries I ℤ_[p] → Prop} (c : IsClosed {f | P f}) (h0 : ∀ a, P (C a)) (h1 : ∀ f g, P f → P g → P (f + g)) (h2 : ∀ f i, P f → P (f * X i)) (f) : P f :=
  denseRange_toMvPowerSeries.induction_on f c fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => simpa using h0 a
    | add a b s t => simpa using h1 _ _ s t
    | mul_X a i s => simpa using h2 _ i s
theorem tt_C {e : MvPowerSeries I ℤ_[p] →+* MvPowerSeries J ℤ_[p]} (c : Continuous e) (a) : e (C a) = C a :=
  congrFun (PadicInt.denseRange_intCast.equalizer (c.comp continuous_C) continuous_C (funext fun n => by simp)) a
theorem tt_cc {e : MvPowerSeries I ℤ_[p] →+* MvPowerSeries J ℤ_[p]} (c : Continuous e) (h : ∀ i, constantCoeff (e (X i)) = 0) (f) : constantCoeff (e f) = constantCoeff f :=
  DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := constantCoeff.comp e) ((continuous_constantCoeff _).comp c) (continuous_constantCoeff _) (by simpa using h)) f
theorem continuous_mvPowerSeries_pderiv₂ (i : I) : Continuous (pderiv (R := ℤ_[p]) i : MvPowerSeries I ℤ_[p] → _) :=
  continuous_pi fun d => ((continuous_coeff _ (d + .single i 1)).mul continuous_const).congr fun f => (coeff_pderiv f d).symm
theorem tt_cl {T : Type} [TopologicalSpace T] (i : I) {F : T → MvPowerSeries I ℤ_[p]} (c : Continuous F) : IsClosed {t | X i ∣ F t} := by
  simp only [X_dvd_iff, Set.ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun _ => isClosed_eq ((continuous_coeff _ d).comp c) continuous_const
theorem tt_z {i : I} {F : MvPowerSeries I ℤ_[p]} (h : pderiv (R := ℤ_[p]) i F = 0) {d : I →₀ ℕ} (n : d i ≠ 0) : coeff d F = 0 := by
  have := coeff_pderiv (i := i) F (d - .single i 1)
  rw [h, map_zero, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero n))] at this
  exact (mul_eq_zero.1 this.symm).resolve_right (Nat.cast_add_one_ne_zero _)
theorem coeff_X_mul_pderiv₆ (i : I) (g : MvPowerSeries I ℤ_[p]) (d : I →₀ ℕ) : coeff d (X i * pderiv (R := ℤ_[p]) i g) = d i * coeff d g := by
  classical
  rw [X_def, coeff_monomial_mul]
  split_ifs with h
  · have k := Finsupp.single_le_iff.1 h
    rw [coeff_pderiv, tsub_add_cancel_of_le h, Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub k]; ring
  · simp [show d i = 0 by simpa [Finsupp.single_le_iff] using h]
section
variable {i : J} {f : Multiplicative ℤ_[p] →* MvPowerSeries J ℤ_[p]} (c : Continuous f) (h : f (.ofAdd 1) = 1 + X i)
include h
theorem tt_nat (n : ℕ) : f (.ofAdd n) = (1 + X i) ^ n := by rw [← h, ← map_pow, ← ofAdd_nsmul, nsmul_one]
include c
theorem tt_pow (a : ℤ_[p]) : (1 + X i) * pderiv (R := ℤ_[p]) i (f (.ofAdd a)) = C a * f (.ofAdd a) ∧ X i ∣ f (.ofAdd a) - 1 ∧
    ∀ σ : MvPowerSeries J ℤ_[p] →+* MvPowerSeries J ℤ_[p], Continuous σ → σ (X i) = X i → σ (f (.ofAdd a)) = f (.ofAdd a) := by
  have k : Continuous fun a : ℤ_[p] => f (.ofAdd a) := c.comp continuous_ofAdd
  refine ⟨PadicInt.denseRange_natCast.induction_on a (isClosed_eq (continuous_const.mul ((continuous_mvPowerSeries_pderiv₂ i).comp k)) (continuous_C.mul k)) fun n => ?_,
    PadicInt.denseRange_natCast.induction_on a (tt_cl i (k.sub continuous_const)) fun n => ?_, fun σ s e => PadicInt.denseRange_natCast.induction_on a (isClosed_eq (s.comp k) k) fun n => ?_⟩
  · rw [tt_nat h, pderiv_pow, map_add, pderiv_one, pderiv_X_self, map_natCast]
    cases n
    · simp
    · simp [pow_succ]; ring
  · rw [tt_nat h]
    convert sub_one_dvd_pow_sub_one (1 + X i : MvPowerSeries J ℤ_[p]) n using 1
    ring
  · simp [tt_nat h, e]
end
section
variable {ι φ : MvPowerSeries I ℤ_[p] →+* MvPowerSeries (Option I) ℤ_[p]} (c : Continuous ι) (e : ∀ i, ι (X i) = X (some i))
include c e
theorem tt_d0 (g) : pderiv (R := ℤ_[p]) none (ι g) = 0 := by
  refine tt_ind (P := fun g => pderiv (R := ℤ_[p]) none (ι g) = 0) (isClosed_eq ((continuous_mvPowerSeries_pderiv₂ _).comp c) continuous_const) (fun a => by rw [tt_C c, pderiv_C]) (fun f g a b => by simp [a, b]) (fun f i a => ?_) g
  rw [map_mul, Derivation.leibniz, a, e, pderiv_X_of_ne (by simp)]; simp
theorem tt_inj [Finite I] : Function.Injective ι := by
  obtain ⟨κ, k, h⟩ := exists_continuous_eval_mvPowerSeries (p := p) (J := I) (fun j : Option I => j.elim 0 X) (by rintro (_ | j) <;> simp)
  exact Function.LeftInverse.injective (g := κ) (DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := κ.comp ι) (e' := .id _) (k.comp c) continuous_id fun i => by simp [e, h]))
theorem tt_gam [Fintype I] {f : Multiplicative ℤ_[p] →* MvPowerSeries (Option I) ℤ_[p]} (cf : Continuous f) (h : f (.ofAdd 1) = 1 + X none) (c' : Continuous φ) {a : I → ℤ_[p]}
    (e' : ∀ i, φ (1 + X i) = (1 + X (some i)) * f (.ofAdd (a i))) {γ : MvPowerSeries I ℤ_[p]} (H : ∀ d : I →₀ ℕ, ∑ i, a i * (d i * coeff d γ + (d i + 1) * coeff (d + .single i 1) γ) = 0) : φ γ = ι γ := by
  classical
  have P := tt_pow cf h
  have x : ∀ i, φ (X i) = (1 + X (some i)) * f (.ofAdd (a i)) - 1 := fun i => by rw [← e']; simp
  have k : ∀ g, (1 + X none) * CompatibilityTheory.MvPowerSeries.pderiv (R := ℤ_[p]) none (φ g) = φ (∑ i, C (a i) * ((1 + X i) * CompatibilityTheory.MvPowerSeries.pderiv (R := ℤ_[p]) i g)) := fun g => by
    refine tt_ind (P := fun g => (1 + X none) * CompatibilityTheory.MvPowerSeries.pderiv (R := ℤ_[p]) none (φ g) = φ (∑ i, C (a i) * ((1 + X i) * CompatibilityTheory.MvPowerSeries.pderiv (R := ℤ_[p]) i g))) (isClosed_eq (continuous_const.mul ((continuous_mvPowerSeries_pderiv₂ _).comp c'))
      (c'.comp (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_const.mul (continuous_mvPowerSeries_pderiv₂ i))))) (fun a => by simp [tt_C c', pderiv_C]) (fun f g a b => ?_) (fun g j b => ?_) g
    · simp only [map_add φ f, map_add (CompatibilityTheory.MvPowerSeries.pderiv _ _), mul_add (_ : MvPowerSeries _ _) (CompatibilityTheory.MvPowerSeries.pderiv _ _ _), mul_add (C _), a, b, Finset.sum_add_distrib, map_add φ (Finset.sum _ _)]
    · have : ∑ i, C (a i) * ((1 + X i) * CompatibilityTheory.MvPowerSeries.pderiv (R := ℤ_[p]) i (g * X j)) = g * (C (a j) * (1 + X j)) + (∑ i, C (a i) * ((1 + X i) * CompatibilityTheory.MvPowerSeries.pderiv (R := ℤ_[p]) i g)) * X j := by
        rw [Finset.sum_mul, ← Finset.sum_ite_eq_of_mem Finset.univ j (fun i => g * (C (a i) * (1 + X i))) (by simp), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
        split_ifs <;> simp <;> ring
      rw [this, map_add φ, map_mul φ, map_mul φ, map_mul φ, map_mul φ, ← b, e', tt_C c', Derivation.leibniz, x, map_sub, Derivation.leibniz, map_add, pderiv_one, pderiv_X_of_ne (by simp)]
      simp only [smul_eq_mul]
      linear_combination (φ g * (1 + X (some j))) * (P (a j)).1
  have z : CompatibilityTheory.MvPowerSeries.pderiv (R := ℤ_[p]) none (φ γ) = 0 := by
    have := k γ
    rw [show ∑ i, C (a i) * ((1 + X i) * CompatibilityTheory.MvPowerSeries.pderiv (R := ℤ_[p]) i γ) = 0 from ext fun d => by
      simp only [map_sum, coeff_C_mul, add_mul, one_mul, map_add, coeff_X_mul_pderiv₆, coeff_pderiv, map_zero]
      exact (Finset.sum_congr rfl fun i _ => by ring).trans (H d), map_zero] at this
    exact (mul_eq_zero.1 this).resolve_left fun o => by simpa using congrArg constantCoeff o
  have w : X none ∣ φ γ - ι γ := by
    refine tt_ind (P := fun g => X none ∣ φ g - ι g) (tt_cl _ (c'.sub c)) (fun a => by simp [tt_C c, tt_C c']) (fun f g a b => ?_) (fun g j b => ?_) γ
    · convert dvd_add a b using 1; simp only [map_add]; ring
    · convert dvd_add (b.mul_right (φ (X j))) ((P (a j)).2.1.mul_left (ι g * (1 + X (some j)))) using 1
      simp only [map_mul, x, e]; ring
  refine sub_eq_zero.1 (ext fun d => ?_)
  by_cases n : d none = 0
  · exact X_dvd_iff.1 w d n
  · exact tt_z (by rw [map_sub, z, tt_d0 c e, sub_zero]) n
end
theorem eq_of_pow_eq_of_constantCoeff_eq {A B : MvPowerSeries I ℤ_[p]} {r : ℕ} (r0 : r ≠ 0) (h : A ^ r = B ^ r) (e : constantCoeff A = constantCoeff B) (n : constantCoeff B ≠ 0) : A = B := by
  have := (Commute.all A B).geom_sum₂_mul r
  rw [h, sub_self] at this
  refine sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left fun o => ?_)
  have k := congrArg constantCoeff o
  simp only [map_sum, map_mul, map_pow, e, map_zero, geom_sum₂_self] at k
  simp [r0, n] at k
end ProPGrothendieck.IR
