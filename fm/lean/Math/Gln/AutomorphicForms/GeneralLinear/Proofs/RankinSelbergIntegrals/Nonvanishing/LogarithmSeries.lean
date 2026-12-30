import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Nonvanishing.TensorLogarithm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergNonvanishing₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.ResidueCardinalityPowerLemmas

variable {k : Type} [Field k] [NumberField k]

def Lam (S : Finset (Pl k)) (γ : Sys k) (s : ℂ) : ℂ := ∑' p, ls S γ s p

def Cv (S : Finset (Pl k)) (γ : Sys k) : Prop := ∀ x : ℝ, 1 < x → Summable fun p => ‖ls S γ x p‖

theorem mid {x : ℝ} (h : 1 < x) : 1 < (1 + x) / 2 ∧ (1 + x) / 2 < x := ⟨by linarith, by linarith⟩

theorem Lam_diff (hlog : St_log) (S : Finset (Pl k)) (γ : Sys k) (h : Cv S γ) : DifferentiableOn ℂ (Lam S γ) {s | 1 < s.re} := by
  intro s hs
  have hs : 1 < s.re := hs
  have := ((hlog k S γ).2 _ (h _ (mid hs).1)).2.1
  exact (this.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds (mid hs).2)).differentiableWithinAt

theorem Lam_prod (hlog : St_log) (S : Finset (Pl k)) (γ : Sys k) (h : Cv S γ) (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (γ v) (qs v.1 s))⁻¹) (exp (Lam S γ s)) :=
  ((hlog k S γ).2 _ (h _ (mid hs).1)).2.2 s (mid hs).2

theorem summable_norm_logSeriesTerm_tensor (h1 : NumberFieldPlaces.St_q1) (hp : EulerProductPoles.PowerSumTensorRules) (S : Finset (Pl k)) (a b : Sys k) (hA : Cv S (TT a a)) (hB : Cv S (TT b b))
    (s : ℂ) (hs : 1 < s.re) : Summable fun p => ‖ls S (TT a b) s p‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_logSeriesTerm_tensor_le h1 hp S a b s) ((hA _ hs).add (hB _ hs))

theorem CvM (h1 : NumberFieldPlaces.St_q1) (hp : EulerProductPoles.PowerSumTensorRules) (S : Finset (Pl k)) (a b : Sys k) (hA : Cv S (TT a a)) (hB : Cv S (TT b b)) :
    Cv S (TT a b) := fun x hx => summable_norm_logSeriesTerm_tensor h1 hp S a b hA hB x (by simpa using hx)

def cc (a b : Sys k) (t : ℝ) : Sys k := fun v => a v + tw b (fun v => qs v (-(t * I))) v

theorem converges_tensor_combined (h1 : NumberFieldPlaces.St_q1) (hp : EulerProductPoles.PowerSumTensorRules) (S : Finset (Pl k)) (a b : Sys k) (t : ℝ) (hA : Cv S (TT a a)) (hB : Cv S (TT b b)) :
    Cv S (TT (cc a b t) (cc a b t)) := fun x hx => by
  have hM := summable_norm_logSeriesTerm_tensor h1 hp S a b hA hB (x + t * I) (by simpa using hx)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) ((((hA x hx).add (hB x hx)).add hM).add hM)
  unfold cc
  rw [ls_eq_sum_ls_TT_add_conj h1 hp]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) ?_)
  rw [RCLike.norm_conj]

theorem logSeries_tensor_twistedSum_eq (h1 : NumberFieldPlaces.St_q1) (hp : EulerProductPoles.PowerSumTensorRules) (S : Finset (Pl k)) (a b : Sys k) (t : ℝ) (hA : Cv S (TT a a)) (hB : Cv S (TT b b))
    (x : ℝ) (hx : 1 < x) : Lam S (TT (cc a b t) (cc a b t)) x =
      Lam S (TT a a) x + Lam S (TT b b) x + Lam S (TT a b) (x + t * I) + conj (Lam S (TT a b) (x + t * I)) := by
  have hM := (summable_norm_logSeriesTerm_tensor h1 hp S a b hA hB (x + t * I) (by simpa using hx)).of_norm
  have hM' : Summable fun p => conj (ls S (TT a b) (x + t * I) p) :=
    (Summable.of_norm (by simpa only [RCLike.norm_conj] using hM.norm))
  have sA := (hA x hx).of_norm
  have sB := (hB x hx).of_norm
  unfold Lam cc
  simp_rw [ls_eq_sum_ls_TT_add_conj h1 hp]
  rw [((sA.add sB).add hM).tsum_add hM', (sA.add sB).tsum_add hM, sA.tsum_add sB, conj_tsum]

def Nice (S : Finset (Pl k)) (a : Sys k) (n : ℕ) : Prop := ∀ v ∉ S, (a v).card = n ∧ ‖(a v).prod‖ = 1 ∧ ∀ z ∈ a v, ‖z‖ ≤ q v

theorem norm_normPower_imaginary (h1 : NumberFieldPlaces.St_q1) (v : Pl k) (t : ℝ) : ‖qs v (-(t * I))‖ = 1 := by
  unfold qs
  rw [GeneralLinearForms.Proofs₂.EulerProductExponential.norm_ofReal_cpow_neg (q_pos h1 v)]
  simp

theorem nice_twistedSum (h1 : NumberFieldPlaces.St_q1) (S : Finset (Pl k)) (a b : Sys k) (t : ℝ) (n m : ℕ) (ha : Nice S a n) (hb : Nice S b m) :
    Nice S (cc a b t) (n + m) := fun v hv => by
  obtain ⟨a1, a2, a3⟩ := ha v hv
  obtain ⟨b1, b2, b3⟩ := hb v hv
  unfold cc tw
  refine ⟨by simp [a1, b1], ?_, fun z hz => ?_⟩
  · rw [Multiset.prod_add, Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate, norm_mul,
      norm_mul, norm_pow, norm_normPower_imaginary h1, a2, b2]
    simp
  · rcases Multiset.mem_add.1 hz with hz | hz
    · exact a3 z hz
    · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
      rw [norm_mul, norm_normPower_imaginary h1, mul_one]
      exact b3 w hw

end GeneralLinearForms.Proofs₂.RankinSelbergNonvanishing₂
