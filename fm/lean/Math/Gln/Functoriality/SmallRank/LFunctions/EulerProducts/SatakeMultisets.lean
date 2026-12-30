import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.HeckeEigenvalueBound
import Gln.Functoriality.SmallRank.LFunctions.LandauLemma.AbsoluteConvergence
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
section
open NumberField Matrix MeasureTheory ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL SymplecticTransfer
open LocalHarmonicAnalysis.Sph (HeckeFormulaConstant es ind)
open AutomorphicComparison (Rp GLv)
section loc
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
def Eig (ρ : Rp (GLv (Fin n) v)) (y : ρ.Y) (c : ℕ → ℂ) : Prop :=
  ∀ (l : ρ.Y →ₗ[ℂ] ℂ) (T : Finset (Fin n)),
    ∫ k : IntegralGLSubgroup v (Fin n), l (ρ.π (k.1 * tμ n v (ind T)) y) ∂normalizedHaar _ Set.univ = HeckeFormulaConstant v T * c T.card * l y
theorem eig_of {ρ : Rp (GLv (Fin n) v)} {α : Fin n → ℂ} {y : ρ.Y} (hs : Smooth ρ.π) (h : HeckeM ρ α)
    (hy : ∀ k ∈ IntegralGLSubgroup v (Fin n), ρ.π k y = y) : Eig ρ y (fun k => es k α) := fun l T => hecke_eig hs h hy l T
theorem eig_uniq {ρ : Rp (GLv (Fin n) v)} {y : ρ.Y} {c c' : ℕ → ℂ} (hy : y ≠ 0) (h1 : Eig ρ y c)
    (h2 : Eig ρ y c') {k : ℕ} (hk : k ≤ n) : c k = c' k := by
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hk)
  obtain ⟨l, hl⟩ : ∃ l : Module.Dual ℂ ρ.Y, l y ≠ 0 := by
    by_contra! z; exact hy ((Module.forall_dual_apply_eq_zero_iff ℂ y).1 z)
  have := (h1 l T).symm.trans (h2 l T)
  rw [hT] at this
  have c0 : (HeckeFormulaConstant v T : ℂ) ≠ 0 := by exact_mod_cast (LocalHarmonicAnalysis.Sph.zero_lt_CT T).ne'
  exact mul_left_cancel₀ c0 (mul_right_cancel₀ hl this)
theorem multiset_eq_of_esymm_eq₂ {α α' : Fin n → ℂ} (h : ∀ k ≤ n, es k α = es k α') : ms α = ms α' := by
  have p : ∀ γ : Fin n → ℂ, ((ms γ).map fun t => Polynomial.X - Polynomial.C t).prod =
      ∑ j ∈ Finset.range (n + 1), (-1) ^ j * (Polynomial.C (es j γ) * Polynomial.X ^ (n - j)) := fun γ => by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm]
    simp only [ms, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, Finset.esymm_map_val]
    rfl
  have e := (p α).trans ((Finset.sum_congr rfl fun j hj => by
    rw [h j (by simp at hj; omega)]).trans (p α').symm)
  have := congrArg Polynomial.roots e
  simpa only [Polynomial.roots_multiset_prod_X_sub_C] using this
theorem heckeEigenvalues_conj {ρ ρ' : Rp (GLv (Fin n) v)} {e : ρ.Y →ₛₗ[starRingEnd ℂ] ρ'.Y}
    (he : ∀ g y, e (ρ.π g y) = ρ'.π g (e y)) {y : ρ.Y} {c : ℕ → ℂ} (h : Eig ρ y c) :
    Eig ρ' (e y) (fun k => conj (c k)) := fun l' T => by
  let l : ρ.Y →ₗ[ℂ] ℂ :=
    { toFun := fun x => conj (l' (e x))
      map_add' := fun a b => by simp
      map_smul' := fun a b => by simp }
  have := congrArg conj (h l T)
  rw [← integral_conj, RingHom.map_mul, RingHom.map_mul, Complex.conj_ofReal] at this
  simp only [l, LinearMap.coe_mk, AddHom.coe_mk, Complex.conj_conj] at this
  simp only [← he]; exact this
theorem conj_esymm (α : Fin n → ℂ) (k : ℕ) : conj (es k α) = es k fun i => conj (α i) := by
  simp [es, map_sum, map_prod]
end loc
section glob
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def bar (π : Cusp K (Fin n)) : Cusp K (Fin n) := ⟨T.conjFunctionSubmodule π.1, isCusp_bar π.2⟩
theorem bar_unitary {π : Cusp K (Fin n)} (u : π.Unitary) : (bar π).Unitary := by
  obtain ⟨s, h0, h⟩ := u
  exact ⟨star s, by simp [h0], cen_bar h⟩
theorem mem_bar {π : Cusp K (Fin n)} {φ} : φ ∈ (bar π).1 ↔ star φ ∈ π.1 := mem_conjSubmodule
theorem isConjugate_loc_bar (π : Cusp K (Fin n)) (v : Pl K) : Ex.IsComplexConjugateRep (π.loc v) ((bar π).loc v) := by
  have i := (LocalCoefficients.locF_holds K n (bar π) v).2.2.1 _ (Ex.isLoc_bar (π' := bar π) rfl (LocalCoefficients.locF_holds K n π v).1)
  obtain ⟨e, d, a, b, c⟩ := Ex.isComplexConjugateRep_conj (π.loc v)
  obtain ⟨f, k⟩ := i
  exact ⟨f.toLinearMap.comp e, d.comp f.symm.toLinearMap, fun y => by simp [a], fun y => by simp [b],
    fun g y => by simp [c, k]⟩
theorem sat_bar {π : Cusp K (Fin n)} {S : Finset (Pl K)} {α : Pl K → Fin n → ℂ} (h : Sat π S α) :
    ∃ γ, Sat (bar π) S γ ∧ ∀ v ∉ S, ms (γ v) = ms fun i => conj (α v i) := by
  have key : ∀ v ∉ S, ∃ γ, HeckeM ((bar π).loc v) γ ∧ ms γ = ms fun i => conj (α v i) := fun v hv => by
    obtain ⟨sm, j, y, j0, j1, j2, hy⟩ := sph_vec π v (h v hv)
    obtain ⟨e, d, a, b, c⟩ := isConjugate_loc_bar π v
    have y0 : y ≠ 0 := fun z => j0 (by rw [z, map_zero])
    have ey : e y ≠ 0 := fun z => y0 (by rw [← a y, z, map_zero])
    have g' := (LocalCoefficients.locF_holds K n (bar π) v).1.1
    have sy : ∀ k ∈ IntegralGLSubgroup v (Fin n), ((bar π).loc v).π k (e y) = e y := fun k hk => by rw [← c, hy k hk]
    obtain ⟨γ, hγ⟩ := hecke_ex g' ⟨e y, ey, sy⟩
    refine ⟨γ, hγ, multiset_eq_of_esymm_eq₂ fun k hk => ?_⟩
    have E1 := eig_of g'.1 hγ sy
    have E2 := heckeEigenvalues_conj c (eig_of sm (h v hv) hy)
    rw [eig_uniq ey E1 E2 hk, conj_esymm]
  choose! γ h1 h2 using key
  exact ⟨γ, h1, h2⟩
end glob
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
open NumberField Matrix MeasureTheory ComplexConjugate Complex
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL SymplecticTransfer
def tp {n : ℕ} (α : Fin n → ℂ) (k : ℕ) : ℂ := ∑ i, α i ^ k
def lt {P : Type} {n m : ℕ} (q : P → ℝ) (α : P → Fin n → ℂ) (β : P → Fin m → ℂ) (s : ℂ) (x : P × ℕ) : ℂ :=
  tp (α x.1) (x.2 + 1) * tp (β x.1) (x.2 + 1) * (q x.1 : ℂ) ^ (-((x.2 + 1 : ℂ) * s)) / (x.2 + 1)
theorem tp_eq_of_ms_eq {n : ℕ} {α β : Fin n → ℂ} (h : ms α = ms β) (k : ℕ) : tp α k = tp β k := by
  have := congrArg (fun M : Multiset ℂ => (M.map (· ^ k)).sum) h
  simpa [tp, ms, Multiset.map_map, Finset.sum_eq_multiset_sum, Function.comp_def] using this
theorem eulerFactor_congr_multiset {n m : ℕ} (α : Fin n → ℂ) {β β' : Fin m → ℂ} (h : ms β = ms β') (x : ℂ) : eul α β x = eul α β' x := by
  unfold eul
  refine Finset.prod_congr rfl fun i _ => ?_
  have := congrArg (fun M : Multiset ℂ => (M.map fun b => 1 - α i * b * x).prod) h
  simpa [ms, Multiset.map_map, Finset.prod_eq_multiset_prod, Function.comp_def] using this
theorem powerSum_conj {n : ℕ} (α : Fin n → ℂ) (k : ℕ) : tp (fun i => conj (α i)) k = conj (tp α k) := by
  simp [tp, map_sum]
theorem log_eul {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (X : ℂ) (h : ∀ i j, ‖α i * β j * X‖ < 1) :
    ∃ y, HasSum (fun k : ℕ => tp α (k + 1) * tp β (k + 1) * X ^ (k + 1) / (k + 1)) y ∧ cexp y = (eul α β X)⁻¹ := by
  let M : Multiset ℂ := (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin m)).val.map fun p => α p.1 * β p.2
  obtain ⟨y, h1, h2⟩ := AutomorphicComparison.log_exists_hasSum_tracePow_exp_eq_inv_prod M X fun a ha => by
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 ha
    exact h p.1 p.2
  have tr : ∀ k, DirichletSeriesPositivity.trPow M k = tp α k * tp β k := fun k => by
    simp only [DirichletSeriesPositivity.trPow, M, Multiset.map_map, Function.comp_def, tp, Finset.sum_mul_sum, mul_pow]
    rw [← Finset.sum_product', ← Finset.sum_eq_multiset_sum]
  have pr : (M.map fun a => 1 - a * X).prod = eul α β X := by
    simp only [M, Multiset.map_map, Function.comp_def, eul]
    rw [← Finset.prod_eq_multiset_prod, Finset.prod_product]
  refine ⟨y, ?_, by rw [h2, pr]⟩
  simpa [tr] using h1
theorem prod_eul {P : Type} {n m : ℕ} {q : P → ℝ} (hq : ∀ v, 0 < q v) (α : P → Fin n → ℂ) (β : P → Fin m → ℂ)
    {s : ℂ} (hs : Summable (lt q α β s)) (hb : ∀ v i j, ‖α v i * β v j * (q v : ℂ) ^ (-s)‖ < 1) :
    HasProd (fun v => (eul (α v) (β v) ((q v : ℂ) ^ (-s)))⁻¹) (cexp (∑' x, lt q α β s x)) := by
  have key : ∀ v, ∃ g, HasSum (fun k : ℕ => lt q α β s (v, k)) g ∧ cexp g = (eul (α v) (β v) ((q v : ℂ) ^ (-s)))⁻¹ :=
    fun v => by
      obtain ⟨g, h1, h2⟩ := log_eul (α v) (β v) _ (hb v)
      refine ⟨g, ?_, h2⟩
      convert h1 using 2 with k
      simp only [lt]
      rw [show (-((k + 1 : ℂ) * s)) = ((k + 1 : ℕ) : ℂ) * (-s) by push_cast; ring, cpow_nat_mul]
  choose g h1 h2 using key
  have := (hs.hasSum.prod_fiberwise h1).cexp
  convert this using 1
  ext v; exact (h2 v).symm
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
open NumberField Matrix MeasureTheory ComplexConjugate Complex
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
variable {P : Type} {n m : ℕ} {q : P → ℝ} {α : P → Fin n → ℂ} {β : P → Fin m → ℂ}
def maj (q : P → ℝ) (n m : ℕ) (a : ℝ) (x : P × ℕ) : ℝ := n * m * (q x.1 ^ (-a)) ^ (x.2 + 1)
theorem norm_powerSum_le₃ {α : Fin n → ℂ} {B : ℝ} (h : ∀ i, ‖α i‖ ≤ B) (k : ℕ) : ‖tp α k‖ ≤ n * B ^ k := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖α i ^ k‖ ≤ ∑ _i : Fin n, B ^ k :=
        Finset.sum_le_sum fun i _ => (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (h i) k)
    _ = _ := by simp
theorem lt_le (hq : ∀ v, 1 ≤ q v) {C : ℝ} (hα : ∀ v i, ‖α v i‖ ≤ q v ^ C) (hβ : ∀ v j, ‖β v j‖ ≤ q v ^ C)
    (s : ℂ) (x : P × ℕ) : ‖lt q α β s x‖ ≤ maj q n m (s.re - 2 * C) x := by
  obtain ⟨v, k⟩ := x
  have q0 : 0 < q v := zero_lt_one.trans_le (hq v)
  have k1 : (1 : ℝ) ≤ k + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  simp only [lt, maj]
  rw [norm_div, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos q0,
    show ‖((k : ℂ) + 1)‖ = k + 1 by norm_cast]
  have e1 := norm_powerSum_le₃ (hα v) (k + 1)
  have e2 := norm_powerSum_le₃ (hβ v) (k + 1)
  have r0 : 0 ≤ q v ^ (-((k + 1 : ℂ) * s)).re := (Real.rpow_pos_of_pos q0 _).le
  have pw : ∀ c : ℝ, (q v ^ c) ^ (k + 1) = q v ^ (c * (k + 1)) := fun c => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le]; push_cast; ring_nf
  calc ‖tp (α v) (k + 1)‖ * ‖tp (β v) (k + 1)‖ * q v ^ (-((k + 1 : ℂ) * s)).re / (k + 1)
      ≤ ‖tp (α v) (k + 1)‖ * ‖tp (β v) (k + 1)‖ * q v ^ (-((k + 1 : ℂ) * s)).re :=
        div_le_self (by positivity) k1
    _ ≤ (n * (q v ^ C) ^ (k + 1)) * (m * (q v ^ C) ^ (k + 1)) * q v ^ (-((k + 1 : ℂ) * s)).re := by
        gcongr
    _ = n * m * (q v ^ (-(s.re - 2 * C))) ^ (k + 1) := by
        rw [pw, pw]
        have : (-((k + 1 : ℂ) * s)).re = -((k + 1) * s.re) := by simp
        rw [this]
        have e : q v ^ (C * (k + 1)) * q v ^ (C * (k + 1)) * q v ^ (-((k + 1) * s.re)) =
            q v ^ (-(s.re - 2 * C) * (k + 1)) := by
          rw [← Real.rpow_add q0, ← Real.rpow_add q0]; ring_nf
        calc _ = n * m * (q v ^ (C * (k + 1)) * q v ^ (C * (k + 1)) * q v ^ (-((k + 1) * s.re))) := by ring
          _ = _ := by rw [e]
theorem summable_maj (hq : ∀ v, 2 ≤ q v) (hs : ∀ σ : ℝ, 1 < σ → Summable fun v => q v ^ (-σ)) {a : ℝ} (ha : 1 < a) :
    Summable (maj q n m a) := by
  have q0 : ∀ v, 0 < q v := fun v => zero_lt_two.trans_le (hq v)
  have r0 : ∀ v, 0 ≤ q v ^ (-a) := fun v => (Real.rpow_pos_of_pos (q0 v) _).le
  have r1 : ∀ v, q v ^ (-a) ≤ 1 / 2 := fun v => by
    calc q v ^ (-a) ≤ q v ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [hq v]) (by linarith)
      _ = (q v)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos (hq v)
  have g : ∀ v, HasSum (fun k : ℕ => (n * m : ℝ) * (q v ^ (-a)) ^ (k + 1)) ((n * m : ℝ) * (q v ^ (-a) * (1 - q v ^ (-a))⁻¹)) :=
    fun v => by
      have := (hasSum_geometric_of_lt_one (r0 v) ((r1 v).trans_lt (by norm_num))).mul_left (q v ^ (-a))
      simpa [pow_succ', mul_assoc] using this.mul_left (n * m : ℝ)
  have mp : ∀ x, 0 ≤ maj q n m a x := fun x => mul_nonneg (by positivity) (pow_nonneg (r0 x.1) _)
  refine (summable_prod_of_nonneg mp).2 ⟨fun v => (g v).summable, ?_⟩
  refine Summable.of_nonneg_of_le (fun v => tsum_nonneg fun k => mp _) (fun v => ?_)
    (((hs a ha).mul_left 2).mul_left (n * m : ℝ))
  rw [show (fun k => maj q n m a (v, k)) = fun k : ℕ => (n * m : ℝ) * (q v ^ (-a)) ^ (k + 1) from rfl, (g v).tsum_eq]
  have : (1 - q v ^ (-a))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith [r1 v]) two_pos]; linarith [r1 v]
  have := mul_le_mul_of_nonneg_left this (r0 v)
  have nm : (0 : ℝ) ≤ n * m := by positivity
  have := mul_le_mul_of_nonneg_left this nm
  linarith
theorem lt_sum (hq : ∀ v, 2 ≤ q v) (hs : ∀ σ : ℝ, 1 < σ → Summable fun v => q v ^ (-σ)) {C : ℝ}
    (hα : ∀ v i, ‖α v i‖ ≤ q v ^ C) (hβ : ∀ v j, ‖β v j‖ ≤ q v ^ C) {s : ℂ} (h : 2 * C + 1 < s.re) :
    Summable (lt q α β s) :=
  Summable.of_norm_bounded (summable_maj hq hs (by linarith)) (lt_le (fun v => by linarith [hq v]) hα hβ s)
theorem maj_antitone (hq : ∀ v, 1 ≤ q v) {a b : ℝ} (h : a ≤ b) (x : P × ℕ) : maj q n m b x ≤ maj q n m a x := by
  unfold maj
  have q0 : 0 < q x.1 := zero_lt_one.trans_le (hq x.1)
  have : q x.1 ^ (-b) ≤ q x.1 ^ (-a) := Real.rpow_le_rpow_of_exponent_le (hq x.1) (by linarith)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_pos_of_pos q0 _).le this _) (by positivity)
theorem lt_diff (hq : ∀ v, 2 ≤ q v) (hs : ∀ σ : ℝ, 1 < σ → Summable fun v => q v ^ (-σ)) {C : ℝ}
    (hα : ∀ v i, ‖α v i‖ ≤ q v ^ C) (hβ : ∀ v j, ‖β v j‖ ≤ q v ^ C) :
    DifferentiableOn ℂ (fun s => ∑' x, lt q α β s x) {s | 2 * C + 1 < s.re} := fun s0 hs0 => by
  obtain ⟨σ, h1, h2⟩ := exists_between (show 2 * C + 1 < s0.re from hs0)
  have q1 : ∀ v, 1 ≤ q v := fun v => by linarith [hq v]
  have o : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const continuous_re
  have := differentiableOn_tsum_of_summable_norm (summable_maj hq hs (a := σ - 2 * C) (by linarith))
    (F := fun x s => lt q α β s x) (fun x => Differentiable.differentiableOn (by
      unfold lt
      have : (q x.1 : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_two.trans_le (hq x.1)).ne'
      exact ((((differentiable_id.const_mul _).neg.const_cpow (.inl this)).const_mul _).div_const _)))
    o fun x w hw => (lt_le q1 hα hβ w x).trans (maj_antitone q1 (by have : σ < w.re := hw; linarith) x)
  exact (this.differentiableAt (o.mem_nhds h2)).differentiableWithinAt
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
