import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.FibreSteps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Series

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison
open MvPowerSeries

namespace Analytic
variable {σ K : Type} [NormedField K] {f h : MvPowerSeries σ K} {M N : ℝ}

theorem boundedBy_mono (hf : BoundedBy M f) (hM : M ≤ N) : BoundedBy N f := fun d => (hf d).trans hM

theorem nonneg_of_boundedBy (hf : BoundedBy M f) : 0 ≤ M := (norm_nonneg _).trans (hf 0)

theorem boundedBy_zero (hM : 0 ≤ M) : BoundedBy M (0 : MvPowerSeries σ K) := fun d => by simpa

theorem boundedBy_C {c : K} (hc : ‖c‖ ≤ M) : BoundedBy M (C c : MvPowerSeries σ K) := fun d => by
  classical
  rw [coeff_C]
  split_ifs
  exacts [hc, by simpa using (norm_nonneg _).trans hc]

theorem boundedBy_one : BoundedBy 1 (1 : MvPowerSeries σ K) := by
  simpa using boundedBy_C (σ := σ) (norm_one (α := K)).le

theorem boundedBy_X (i : σ) : BoundedBy 1 (X i : MvPowerSeries σ K) := fun d => by
  classical
  rw [coeff_X]
  split_ifs <;> simp

theorem boundedBy_neg (hf : BoundedBy M f) : BoundedBy M (-f) := fun d => by simpa using hf d

theorem boundedBy_smul {c : K} (hc : ‖c‖ ≤ N) (hf : BoundedBy M f) : BoundedBy (N * M) (c • f) :=
  fun d => by
    simpa using mul_le_mul hc (hf d) (norm_nonneg _) ((norm_nonneg _).trans hc)

theorem exists_pos_boundedBy (hf : IsBounded f) : ∃ M > 0, BoundedBy M f :=
  let ⟨M, hM⟩ := hf
  ⟨max M 1, by positivity, boundedBy_mono hM (le_max_left _ _)⟩

variable [IsUltrametricDist K]

theorem boundedBy_sum {J : Type} {s : Finset J} {f : J → MvPowerSeries σ K} (hM : 0 ≤ M)
    (hf : ∀ j ∈ s, BoundedBy M (f j)) : BoundedBy M (∑ j ∈ s, f j) := fun d => by
  rw [map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM fun j hj => hf j hj d

theorem boundedBy_pderiv (hf : BoundedBy M f) (i : σ) : BoundedBy M (pderiv i f) := fun d => by
  rw [coeff_pderiv, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hf _)
  exact_mod_cast IsUltrametricDist.norm_natCast_le_one K (d i + 1)

theorem boundedBy_inv (hf : BoundedBy 1 f) (h1 : ‖constantCoeff f‖ = 1) : BoundedBy 1 f⁻¹ := by
  classical
  intro d
  induction d using WellFoundedLT.induction with | _ d ih => ?_
  rw [coeff_inv]
  split_ifs
  · simp [h1]
  rw [norm_mul, norm_neg, norm_inv, h1, inv_one, one_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
  split_ifs with hx
  · simpa using mul_le_mul (hf x.1) (ih _ hx) (norm_nonneg _) zero_le_one
  · simp

variable (σ K) in
def boundedSeries [Fintype σ] : Subalgebra K (MvPowerSeries σ K) where
  carrier := {f | IsBounded f}
  mul_mem' := fun ⟨_, hf⟩ ⟨_, hh⟩ => ⟨_, hf.mul hh⟩
  add_mem' := fun ⟨M, hf⟩ ⟨N, hh⟩ =>
    ⟨_, (boundedBy_mono hf (le_max_left M N)).add (boundedBy_mono hh (le_max_right M N))⟩
  algebraMap_mem' c := ⟨‖c‖, boundedBy_C le_rfl⟩

theorem aeval_mem {κ R A : Type} [CommRing R] [CommRing A] [Algebra R A] (S : Subalgebra R A)
    {U : κ → A} (hU : ∀ i, U i ∈ S) (P : MvPolynomial κ R) : MvPolynomial.aeval U P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simpa using add_mem hP hQ
  | mul_X P i hP => simpa using mul_mem hP (hU i)

theorem constantCoeff_subst {τ R : Type} [Finite σ] [CommRing R] {ψ : σ → MvPowerSeries τ R}
    (h0 : ∀ a, constantCoeff (ψ a) = 0) (f : MvPowerSeries σ R) :
    constantCoeff (subst ψ f) = constantCoeff f := by
  have hψ := hasSubst_of_constantCoeff_zero h0
  have := constantCoeff_subst_eq_zero hψ h0 (f := f - C (constantCoeff f)) (by simp)
  rwa [subst_sub hψ, subst_C, map_sub, constantCoeff_C, sub_eq_zero] at this

theorem subst_aeval {κ τ R : Type} [CommRing R] {ψ : σ → MvPowerSeries τ R} (hψ : HasSubst ψ)
    (U : κ → MvPowerSeries σ R) (P : MvPolynomial κ R) :
    subst ψ (MvPolynomial.aeval U P) = MvPolynomial.aeval (fun i => subst ψ (U i)) P := by
  simp only [← substAlgHom_apply hψ, MvPolynomial.comp_aeval_apply]

end Analytic
open Analytic

variable {g g' p : ℕ} [Fact p.Prime] {κ κ' : Type} {U : κ → MvPowerSeries (Fin g) ℂ_[p]}
  {U' : κ' → MvPowerSeries (Fin g) ℂ_[p]} {f h q : MvPowerSeries (Fin g) ℂ_[p]}
  {ψ : Fin g → MvPowerSeries (Fin g') ℂ_[p]}

theorem isRegularSeries_aeval (P : MvPolynomial κ ℂ_[p]) :
    IsRegularSeries U (MvPolynomial.aeval U P) :=
  ⟨P, 1, by simpa using Analytic.boundedBy_one, by simp, by simp⟩

theorem isRegularSeries_self (i : κ) : IsRegularSeries U (U i) := by
  simpa using isRegularSeries_aeval (U := U) (.X i)

theorem isRegularSeries_C (c : ℂ_[p]) : IsRegularSeries U (C c) := by
  have := isRegularSeries_aeval (U := U) (.C c)
  rwa [MvPolynomial.aeval_C] at this

theorem IsRegularSeries.add (hf : IsRegularSeries U f) (hh : IsRegularSeries U h) :
    IsRegularSeries U (f + h) := by
  obtain ⟨P, Q, b, c, e⟩ := hf
  obtain ⟨P', Q', b', c', e'⟩ := hh
  refine ⟨P * Q' + P' * Q, Q * Q', by simpa using b.mul b', by simp [c, c'], ?_⟩
  simp only [map_add, map_mul, ← e, ← e']
  ring

theorem IsRegularSeries.mul (hf : IsRegularSeries U f) (hh : IsRegularSeries U h) :
    IsRegularSeries U (f * h) := by
  obtain ⟨P, Q, b, c, e⟩ := hf
  obtain ⟨P', Q', b', c', e'⟩ := hh
  refine ⟨P * P', Q * Q', by simpa using b.mul b', by simp [c, c'], ?_⟩
  simp only [map_mul, ← e, ← e']
  ring

variable (U) in
def regularSeries : Subalgebra ℂ_[p] (MvPowerSeries (Fin g) ℂ_[p]) where
  carrier := {f | IsRegularSeries U f}
  mul_mem' := IsRegularSeries.mul
  add_mem' := IsRegularSeries.add
  algebraMap_mem' := isRegularSeries_C

@[simp] theorem mem_regularSeries : f ∈ regularSeries U ↔ IsRegularSeries U f := .rfl

theorem IsRegularSeries.neg (hf : IsRegularSeries U f) : IsRegularSeries U (-f) :=
  (regularSeries U).neg_mem hf

theorem IsRegularSeries.sub (hf : IsRegularSeries U f) (hh : IsRegularSeries U h) :
    IsRegularSeries U (f - h) := (regularSeries U).sub_mem hf hh

theorem IsRegularSeries.smul (hf : IsRegularSeries U f) (c : ℂ_[p]) : IsRegularSeries U (c • f) :=
  (regularSeries U).smul_mem hf c

theorem IsRegularSeries.sum {J : Type} {s : Finset J} {f : J → MvPowerSeries (Fin g) ℂ_[p]}
    (hf : ∀ j ∈ s, IsRegularSeries U (f j)) : IsRegularSeries U (∑ j ∈ s, f j) :=
  (regularSeries U).sum_mem hf

theorem IsRegularSeries.inv (hq : IsRegularSeries U q) (hb : BoundedBy 1 q)
    (h1 : constantCoeff q = 1) : IsRegularSeries U q⁻¹ := by
  obtain ⟨P, Q, b, c, e⟩ := hq
  refine ⟨Q, P, by simpa [e] using hb.mul b, by simp [← e, h1, c], ?_⟩
  rw [← e, ← mul_assoc, MvPowerSeries.inv_mul_cancel _ (by simp [h1]), one_mul]

theorem IsRegularSeries.of_mul (hf : IsRegularSeries U (f * q)) (hq : IsRegularSeries U q)
    (hb : BoundedBy 1 q) (h1 : constantCoeff q = 1) : IsRegularSeries U f := by
  have := hf.mul (hq.inv hb h1)
  rwa [mul_assoc, MvPowerSeries.mul_inv_cancel _ (by simp [h1]), mul_one] at this

theorem IsRegularSeries.mem (hf : IsRegularSeries U f)
    (S : Subalgebra ℂ_[p] (MvPowerSeries (Fin g) ℂ_[p])) (hU : ∀ i, U i ∈ S)
    (hS : ∀ q ∈ S, BoundedBy 1 q → constantCoeff q = 1 → q⁻¹ ∈ S) : f ∈ S := by
  obtain ⟨P, Q, b, c, e⟩ := hf
  rw [(MvPowerSeries.eq_mul_inv_iff_mul_eq (by simp [c])).2 e]
  exact mul_mem (aeval_mem S hU P) (hS _ (aeval_mem S hU Q) b c)

theorem IsRegularSeries.isBounded (hf : IsRegularSeries U f) (hU : ∀ i, IsBounded (U i)) :
    IsBounded f :=
  hf.mem (boundedSeries _ _) hU fun _ _ b c => ⟨1, Analytic.boundedBy_inv b (by simp [c])⟩

theorem IsRegularSeries.trans (hf : IsRegularSeries U' f) (hU' : ∀ i, IsRegularSeries U (U' i)) :
    IsRegularSeries U f := hf.mem (regularSeries U) hU' fun _ => IsRegularSeries.inv

protected theorem IsRegularSeries.subst (hf : IsRegularSeries U f)
    (h0 : ∀ a, constantCoeff (ψ a) = 0) (hψ : ∀ a, BoundedBy 1 (ψ a)) :
    IsRegularSeries (fun i => subst ψ (U i)) (subst ψ f) := by
  obtain ⟨P, Q, b, c, e⟩ := hf
  have hs := hasSubst_of_constantCoeff_zero h0
  refine ⟨P, Q, ?_⟩
  simp only [← Analytic.subst_aeval hs]
  exact ⟨b.subst h0 hψ, by rwa [Analytic.constantCoeff_subst h0], by rw [← e, subst_mul hs]⟩

protected theorem IsRegularSeries.pderiv (hf : IsRegularSeries U f) {a : Fin g}
    (hU : ∀ i, IsRegularSeries U (pderiv a (U i))) : IsRegularSeries U (pderiv a f) := by
  have key (P : MvPolynomial κ ℂ_[p]) : IsRegularSeries U (pderiv a (MvPolynomial.aeval U P)) := by
    induction P using MvPolynomial.induction_on with
    | C c => simpa using isRegularSeries_C (U := U) 0
    | add P Q hP hQ => simpa using hP.add hQ
    | mul_X P i hP =>
      simpa using ((isRegularSeries_aeval P).mul (hU i)).add ((isRegularSeries_self i).mul hP)
  obtain ⟨P, Q, b, c, e⟩ := id hf
  refine .of_mul ?_ (isRegularSeries_aeval Q) b c
  convert (key P).sub (hf.mul (key Q)) using 1
  rw [← e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem IsRegularSeries.isAnalyticElement (hf : IsRegularSeries U f) : IsAnalyticElement U f :=
  fun _ hε => ⟨f, hf, by simpa using Analytic.boundedBy_zero hε.le⟩

theorem isAnalyticElement_self (i : κ) : IsAnalyticElement U (U i) :=
  (isRegularSeries_self i).isAnalyticElement

theorem IsAnalyticElement.of_approx (hf : ∀ ε > 0, ∃ h, IsAnalyticElement U h ∧ BoundedBy ε (f - h)) :
    IsAnalyticElement U f := fun ε hε => by
  obtain ⟨h, hh, b⟩ := hf ε hε
  obtain ⟨k, hk, b'⟩ := hh ε hε
  exact ⟨k, hk, by simpa using b.add b'⟩

theorem IsAnalyticElement.add (hf : IsAnalyticElement U f) (hh : IsAnalyticElement U h) :
    IsAnalyticElement U (f + h) := fun ε hε => by
  obtain ⟨f', hf', b⟩ := hf ε hε
  obtain ⟨h', hh', b'⟩ := hh ε hε
  exact ⟨_, hf'.add hh', add_sub_add_comm f h f' h' ▸ b.add b'⟩

theorem IsAnalyticElement.smul (hf : IsAnalyticElement U f) (c : ℂ_[p]) :
    IsAnalyticElement U (c • f) := fun ε hε => by
  obtain ⟨f', hf', b⟩ := hf (ε / (‖c‖ + 1)) (by positivity)
  have := Analytic.boundedBy_smul (lt_add_one ‖c‖).le b
  rw [mul_div_cancel₀ _ (by positivity), smul_sub] at this
  exact ⟨_, hf'.smul c, this⟩

theorem IsAnalyticElement.neg (hf : IsAnalyticElement U f) : IsAnalyticElement U (-f) := by
  simpa using hf.smul (-1)

theorem IsAnalyticElement.sub (hf : IsAnalyticElement U f) (hh : IsAnalyticElement U h) :
    IsAnalyticElement U (f - h) := sub_eq_add_neg f h ▸ hf.add hh.neg

theorem isAnalyticElement_zero : IsAnalyticElement U 0 :=
  IsRegularSeries.isAnalyticElement (regularSeries U).zero_mem

theorem IsAnalyticElement.sum {J : Type} {s : Finset J} {f : J → MvPowerSeries (Fin g) ℂ_[p]}
    (hf : ∀ j ∈ s, IsAnalyticElement U (f j)) : IsAnalyticElement U (∑ j ∈ s, f j) :=
  Finset.sum_induction _ _ (fun _ _ => .add) isAnalyticElement_zero hf

theorem IsAnalyticElement.of_hasSum {J : Type} {t : J → MvPowerSeries (Fin g) ℂ_[p]} {M : J → ℝ}
    (ht : ∀ j, IsAnalyticElement U (t j)) (hb : ∀ j, BoundedBy (M j) (t j))
    (hM : Filter.Tendsto M .cofinite (nhds 0)) (hs : ∀ d, HasSum (fun j => coeff d (t j)) (coeff d f)) :
    IsAnalyticElement U f := .of_approx fun ε hε => by
  have fin := Filter.eventually_cofinite.1 (hM.eventually (ge_mem_nhds hε))
  refine ⟨∑ j ∈ fin.toFinset, t j, .sum fun j _ => ht j, fun d => ?_⟩
  rw [map_sub, map_sum, ← ((Finset.hasSum_iff_compl fin.toFinset).1 (hs d)).tsum_eq]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hε.le fun j =>
    (hb j d).trans (by simpa using j.2)

theorem IsAnalyticElement.isBounded (hf : IsAnalyticElement U f) (hU : ∀ i, IsBounded (U i)) :
    IsBounded f := by
  obtain ⟨h, hh, b⟩ := hf 1 one_pos
  exact sub_add_cancel f h ▸ (boundedSeries _ _).add_mem ⟨1, b⟩ (hh.isBounded hU)

theorem IsAnalyticElement.mul (hf : IsAnalyticElement U f) (hh : IsAnalyticElement U h)
    (hU : ∀ i, IsBounded (U i)) : IsAnalyticElement U (f * h) := fun ε hε => by
  obtain ⟨M, hM, bM⟩ := exists_pos_boundedBy (hh.isBounded hU)
  obtain ⟨f', hf', b⟩ := hf (ε / M) (by positivity)
  obtain ⟨N, hN, bN⟩ := exists_pos_boundedBy (hf'.isBounded hU)
  obtain ⟨h', hh', b'⟩ := hh (ε / N) (by positivity)
  refine ⟨_, hf'.mul hh', ?_⟩
  rw [show f * h - f' * h' = (f - f') * h + (h - h') * f' by ring]
  exact .add (div_mul_cancel₀ ε hM.ne' ▸ b.mul bM) (div_mul_cancel₀ ε hN.ne' ▸ b'.mul bN)

def analyticElements (hU : ∀ i, IsBounded (U i)) : Subalgebra ℂ_[p] (MvPowerSeries (Fin g) ℂ_[p]) where
  carrier := {f | IsAnalyticElement U f}
  mul_mem' hf hh := IsAnalyticElement.mul hf hh hU
  add_mem' := IsAnalyticElement.add
  algebraMap_mem' c := (isRegularSeries_C c).isAnalyticElement

@[simp] theorem mem_analyticElements {hU : ∀ i, IsBounded (U i)} :
    f ∈ analyticElements hU ↔ IsAnalyticElement U f := .rfl

theorem IsAnalyticElement.inv (hq : IsAnalyticElement U q) (hb : BoundedBy 1 q)
    (h1 : constantCoeff q = 1) : IsAnalyticElement U q⁻¹ := fun ε hε => by
  obtain ⟨k, hk, k1, b⟩ : ∃ k, IsRegularSeries U k ∧ constantCoeff k = 1 ∧
      BoundedBy (min ε 1) (q - k) := by
    obtain ⟨h, hh, b⟩ := hq (min ε 1) (by positivity)
    refine ⟨h + C (coeff 0 (q - h)), hh.add (isRegularSeries_C _), by simp [h1], ?_⟩
    rw [← sub_sub]
    exact b.sub (Analytic.boundedBy_C (b 0))
  have bk : BoundedBy 1 k := by simpa using hb.sub (boundedBy_mono b (min_le_right _ _))
  refine ⟨k⁻¹, hk.inv bk k1, ?_⟩
  convert ((Analytic.boundedBy_neg (boundedBy_mono b (min_le_left _ _))).mul
    (Analytic.boundedBy_inv hb (by simp [h1]))).mul (Analytic.boundedBy_inv bk (by simp [k1])) using 1
  · ring
  · linear_combination k⁻¹ * MvPowerSeries.mul_inv_cancel q (by simp [h1]) -
      q⁻¹ * MvPowerSeries.mul_inv_cancel k (by simp [k1])

theorem IsAnalyticElement.trans (hf : IsAnalyticElement U' f) (hU' : ∀ i, IsAnalyticElement U (U' i))
    (hU : ∀ i, IsBounded (U i)) : IsAnalyticElement U f := .of_approx fun ε hε =>
  let ⟨h, hh, b⟩ := hf ε hε
  ⟨h, hh.mem (analyticElements hU) hU' fun _ => IsAnalyticElement.inv, b⟩

protected theorem IsAnalyticElement.subst (hf : IsAnalyticElement U f)
    (h0 : ∀ a, constantCoeff (ψ a) = 0) (hψ : ∀ a, BoundedBy 1 (ψ a)) :
    IsAnalyticElement (fun i => subst ψ (U i)) (subst ψ f) := fun ε hε =>
  let ⟨h, hh, b⟩ := hf ε hε
  ⟨_, hh.subst h0 hψ, subst_sub (hasSubst_of_constantCoeff_zero h0) f h ▸ b.subst h0 hψ⟩

protected theorem IsAnalyticElement.pderiv (hf : IsAnalyticElement U f) {a : Fin g}
    (hU : ∀ i, IsRegularSeries U (pderiv a (U i))) : IsAnalyticElement U (pderiv a f) := fun ε hε =>
  let ⟨h, hh, b⟩ := hf ε hε
  ⟨_, hh.pderiv hU, map_sub (pderiv a) f h ▸ Analytic.boundedBy_pderiv b a⟩

end MainClauses.AnabelianReciprocity.ProP.Comparison
