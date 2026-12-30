import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.MinimalPolynomial
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.Statement
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.MirabolicUnfolding
import Gln.Functoriality.SmallRank.LFunctions.SatoTate.IntermediateStatements
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.FormalEulerProduct
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
section
open NumberField Filter Topology Asymptotics
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
namespace fin

theorem isBigO_of_eventuallyEq_mul {Z A B u : ℂ → ℂ} {s₀ : ℂ} (hu : ContinuousAt u s₀) (hA : A =O[𝓝 s₀] B)
    (he : Z =ᶠ[𝓝 s₀] fun s => A s * u s) : Z =O[𝓝 s₀] B := by
  have h1 : u =O[𝓝 s₀] (fun _ => (1 : ℂ)) := hu.norm.isBoundedUnder_le.isBigO_one ℂ
  have h2 := hA.mul h1
  simp only [mul_one] at h2
  exact he.trans_isBigO h2

theorem zd_of (h1 : Cmp) (h4 : ZetaNoRealZeroInStrip) (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ) (hZ : IsDedekindZetaContinuation K Z)
    (hd : 2 ≤ Module.finrank ℚ K) : IsZetaDivisibleInStrip Z := by
  intro s₀ h0 h1'
  have hs1 : s₀ ≠ 1 := fun h => by simp [h] at h1'
  by_cases hz : riemannZeta s₀ = 0
  · obtain ⟨E, O, hE, hEz, hO, hO0, he⟩ := h1 K s₀ hd h0 (h4 s₀ h0 h1' hz)
    have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hid : ∀ s : ℂ, 0 < s.re → E s = s * O s * Z s := by
      refine ident hE.differentiableOn ?_ ?_
      · exact ((differentiableOn_id.mul hO).mul hZ.1.differentiableOn)
      · intro s hs
        rw [he s hs, hZ.2.1 s hs]; ring
    have hOc : ContinuousAt O s₀ := (hO.differentiableAt (ho.mem_nhds h0)).continuousAt
    have hne : s₀ * O s₀ ≠ 0 := mul_ne_zero (fun h => by simp [h] at h0) hO0
    have hc : ContinuousAt (fun s => s * O s) s₀ := continuousAt_id.mul hOc
    refine isBigO_of_eventuallyEq_mul (A := E) (u := fun s => (s * O s)⁻¹) (hc.inv₀ hne) (hEz s₀ h0 h1') ?_
    filter_upwards [ho.mem_nhds h0, hc.eventually_ne hne] with s hs hs'
    rw [hid s hs, mul_comm (s * O s) (Z s), mul_inv_cancel_right₀ hs']
  · have hc : ContinuousAt riemannZeta s₀ := (differentiableAt_riemannZeta hs1).continuousAt
    refine isBigO_of_eventuallyEq_mul (A := riemannZeta) (u := fun s => Z s / riemannZeta s)
      (hZ.1.continuous.continuousAt.div hc hz) (isBigO_refl _ _) ?_
    filter_upwards [hc.eventually_ne hz] with s hs
    field_simp

end fin

theorem zReal : ZetaNoRealZeroInStrip := by
  intro s h0 h1 hz him
  have hs : s = (s.re : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [hs] at hz
  exact fin.zeta_real_ne h0 h1 hz

theorem dedekind_of (h1 : Cmp) (h2 : DedekindZetaContinuationExists) (h3 : EntireQuotientOfZetaDivisible) (h4 : ZetaNoRealZeroInStrip) (h5 : DegreeOneFieldProperties) : DedekindConjecture.Dedekind := by
  intro K _ _
  by_cases hd : Module.finrank ℚ K = 1
  · refine ⟨fun _ => 1, differentiable_const _, fun s hs => ?_⟩
    rw [((h5 K hd).2.2.2.2.2.2 s hs).1, one_mul]
  · have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
    obtain ⟨Z, hZ⟩ := h2 K
    exact h3 K Z hZ (fin.zd_of h1 h4 K Z hZ (by omega))

end DedekindConjecture
end
end
section
open NumberField Matrix Polynomial
open scoped Classical ComplexConjugate
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (RP rationalToAdelicGL₄)
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
namespace deg1
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem gv_val_eq_map_algebraMap (v : Pl F) (γ : GL (Fin n) F) : (gv v γ).val = γ.val.map (algebraMap F (Fv F v)) := by
  ext i j; rfl
theorem norm_root (v : Pl F) (q : (𝓞 F)[X]) (hq : q.Monic) (z : Fv F v)
    (hz : (q.map ((algebraMap F (Fv F v)).comp (algebraMap (𝓞 F) F))).IsRoot z) : ‖z‖ ≤ 1 := by
  by_contra h
  have h1 : 1 < ‖z‖ := not_le.1 h
  obtain ⟨f, hf⟩ : ∃ f, f = (algebraMap F (Fv F v)).comp (algebraMap (𝓞 F) F) := ⟨_, rfl⟩
  rw [← hf] at hz
  have hc : ∀ i, ‖(q.map f).coeff i‖ ≤ 1 := fun i => by
    rw [coeff_map, hf]; exact SymplecticTransfer.norm_toCompletion_integer_le_one (v := v) (q.coeff i)
  have hlead : (q.map f).coeff q.natDegree = 1 := by rw [coeff_map, hq.coeff_natDegree, map_one]
  have e := hz
  rw [IsRoot.def, eval_eq_sum_range, hq.natDegree_map, Finset.sum_range_succ, hlead, one_mul] at e
  have e2 : z ^ q.natDegree = -∑ i ∈ Finset.range q.natDegree, (q.map f).coeff i * z ^ i :=
    eq_neg_of_add_eq_zero_right e
  have hz0 : 0 < ‖z‖ := by linarith
  have hr : ‖∑ i ∈ Finset.range q.natDegree, (q.map f).coeff i * z ^ i‖ ≤ ‖z‖ ^ q.natDegree / ‖z‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => by
      rw [norm_mul, norm_pow, le_div_iff₀ hz0]
      have h2 : ‖z‖ ^ (i + 1) ≤ ‖z‖ ^ q.natDegree := pow_le_pow_right₀ h1.le (Finset.mem_range.1 hi)
      calc _ ≤ 1 * ‖z‖ ^ i * ‖z‖ := by gcongr; exact hc i
        _ = ‖z‖ ^ (i + 1) := by ring
        _ ≤ _ := h2
  have e3 := congrArg norm e2
  rw [norm_neg, norm_pow] at e3
  rw [← e3, le_div_iff₀ hz0] at hr
  have hp : 0 < ‖z‖ ^ q.natDegree := by positivity
  nlinarith
theorem norm_root_min {K : Type} [Field K] [NumberField K] [Algebra F K] (θ : 𝓞 K) (v : Pl F) (z : Fv F v)
    (hz : z ∈ ((minpoly F (θ : K)).map (algebraMap F (Fv F v))).roots) : ‖z‖ ≤ 1 := by
  have hi : IsIntegral (𝓞 F) (θ : K) := (RingOfIntegers.isIntegral_coe θ).tower_top
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' F hi, Polynomial.map_map] at hz
  exact norm_root v _ (minpoly.monic hi) z (isRoot_of_mem_roots hz)
theorem spl_aff (v : Pl F) {γ : GL (Fin n) F} {P : F[X]} (hm : P.Monic) (hsep : P.Separable) (hn : P.natDegree = n)
    (hs : (P.map (algebraMap F (Fv F v))).Splits) (hz : ∀ z ∈ (P.map (algebraMap F (Fv F v))).roots, ‖z‖ ≤ 1)
    (a : F) {c : F} (hc : c ≠ 0) (ha : ‖algebraMap F (Fv F v) a - 1‖ < 1) (hc1 : ‖algebraMap F (Fv F v) c‖ < 1)
    (hγ : γ.val.charpoly = aff P a c) : Spl (gv v γ) := by
  have hcp0 : (gv v γ).val.charpoly = (aff P a c).map (algebraMap F (Fv F v)) := by
    rw [gv_val_eq_map_algebraMap, Matrix.charpoly_map, hγ]
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = algebraMap F (Fv F v) := ⟨_, rfl⟩
  simp only [← hσ] at hs hz ha hc1 hcp0
  have hnd : (P.map σ).roots.Nodup := nodup_roots (hsep.map)
  have hcard : Multiset.card (P.map σ).roots = n := by
    rw [← hs.natDegree_eq_card_roots, natDegree_map, hn]
  have hcp : (gv v γ).val.charpoly = ((P.map σ).roots.map fun z => X - C (σ a + σ c * z)).prod := by
    rw [hcp0, aff_splits σ hm hs a hc]
  obtain ⟨T, hT⟩ : ∃ T, T = (P.map σ).roots.toFinset := ⟨_, rfl⟩
  have hTc : T.card = n := by rw [hT, Multiset.toFinset_card_of_nodup hnd, hcard]
  have hTm : ∀ t ∈ T, t ∈ (P.map σ).roots := fun t ht => by
    rw [hT] at ht; exact Multiset.mem_toFinset.1 ht
  let e : T ≃ Fin n := T.equivFinOfCardEq hTc
  have hσc : σ c ≠ 0 := (_root_.map_ne_zero σ).2 hc
  refine ⟨fun i => σ a + σ c * (e.symm i : Fv F v), ?_, ?_, ?_⟩
  · intro i j h
    have := mul_left_cancel₀ hσc (add_left_cancel h)
    exact e.symm.injective (Subtype.ext this)
  · intro i
    have h1 : ‖((e.symm i).1)‖ ≤ 1 := hz _ (hTm _ (e.symm i).2)
    have h2 : ‖σ c * (e.symm i).1‖ < 1 := by
      rw [norm_mul]; nlinarith [norm_nonneg (σ c), norm_nonneg (e.symm i).1]
    rw [show σ a + σ c * (e.symm i).1 - 1 = (σ a - 1) + σ c * (e.symm i).1 by ring]
    exact SymplecticTransfer.norm_add_lt_of_lt_local ha h2
  · rw [hcp, Equiv.prod_comp e.symm (fun t : T => (X - C (σ a + σ c * (t : Fv F v)) : (Fv F v)[X])),
      Finset.prod_coe_sort T (fun z => (X - C (σ a + σ c * z) : (Fv F v)[X])), Finset.prod_eq_multiset_prod, hT,
      Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
def cE (w : RP F) : F →+* ℂ := (algebraMap ℝ ℂ).comp (AutomorphicRepresentationsGL.reE w)
theorem sep_aff (w : RP F) {P : F[X]} (hm : P.Monic) (a : F) {c : F} (hc : c ≠ 0) (hG : (aff P a c).Separable)
    (hbad : ∀ z ∈ (P.map (cE w)).roots, ∀ z' ∈ (P.map (cE w)).roots,
      ‖((AutomorphicRepresentationsGL.reE w a : ℝ) : ℂ) + ((AutomorphicRepresentationsGL.reE w c : ℝ) : ℂ) * z‖ = ‖((AutomorphicRepresentationsGL.reE w a : ℝ) : ℂ) + ((AutomorphicRepresentationsGL.reE w c : ℝ) : ℂ) * z'‖ →
        z' = z ∨ z' = conj z)
    {γ : GL (Fin n) F} (hγ : γ.val.charpoly = aff P a c) : Sep ((rationalToAdelicGL₄ F _ γ).1.1 w).val.charpoly := by
  have hv : ((rationalToAdelicGL₄ F _ γ).1.1 w).val = γ.val.map (AutomorphicRepresentationsGL.reE w) := by ext i j; rfl
  rw [hv, Matrix.charpoly_map, hγ]
  refine ⟨hG.map, ?_⟩
  have hs : (P.map (cE w)).Splits := IsAlgClosed.splits _
  have hr : ((aff P a c).map (AutomorphicRepresentationsGL.reE w)).aroots ℂ =
      (P.map (cE w)).roots.map fun z => ((AutomorphicRepresentationsGL.reE w a : ℝ) : ℂ) + ((AutomorphicRepresentationsGL.reE w c : ℝ) : ℂ) * z := by
    rw [aroots_def, Polynomial.map_map]
    change ((aff P a c).map (cE w)).roots = _
    rw [aff_splits (cE w) hm hs a hc]
    have e : ((P.map (cE w)).roots.map fun z => (X - C (cE w a + cE w c * z) : ℂ[X])) =
        (((P.map (cE w)).roots.map fun z => cE w a + cE w c * z).map fun y => X - C y) := by
      rw [Multiset.map_map]; rfl
    rw [e, roots_multiset_prod_X_sub_C]
    rfl
  intro y hy y' hy' hn
  rw [hr, Multiset.mem_map] at hy hy'
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨z', hz', rfl⟩ := hy'
  rcases hbad z hz z' hz' hn with h | h
  · left; rw [h]
  · right; rw [h]; simp
theorem one_bad {p : ℝ} (hp : 0 < p) {z z' : ℂ} (hne : ¬(z' = z ∨ z' = conj z)) :
    {M : ℕ | ‖(((1 + p * M : ℝ)) : ℂ) + (p : ℂ) * z‖ = ‖(((1 + p * M : ℝ)) : ℂ) + (p : ℂ) * z'‖}.Subsingleton := by
  have key : ∀ A : ℝ, ‖(A : ℂ) + (p : ℂ) * z‖ = ‖(A : ℂ) + (p : ℂ) * z'‖ →
      (A + p * z.re) ^ 2 + (p * z.im) ^ 2 = (A + p * z'.re) ^ 2 + (p * z'.im) ^ 2 := by
    intro A h
    have h2 := congrArg (· ^ 2) h
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] at h2
    nlinarith
  intro M hM M' hM'
  have e1 := key _ hM
  have e2 := key _ hM'
  by_cases hx : z.re = z'.re
  · exfalso
    apply hne
    rw [← hx] at e1
    have h3 : (p * z.im) ^ 2 = (p * z'.im) ^ 2 := by linarith
    have h4 : z.im ^ 2 = z'.im ^ 2 := by
      have : p ^ 2 ≠ 0 := by positivity
      apply mul_left_cancel₀ this
      nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h | h
    · left; exact Complex.ext hx.symm h.symm
    · right; apply Complex.ext
      · simpa using hx.symm
      · simp [h]
  · have h5 : (1 + p * M - (1 + p * M')) * (p * (z.re - z'.re)) = 0 := by nlinarith
    have h6 : p * (z.re - z'.re) ≠ 0 := mul_ne_zero hp.ne' (sub_ne_zero.2 hx)
    have h7 := (mul_eq_zero.1 h5).resolve_right h6
    have h8 : (M : ℝ) = M' := by
      have : p * ((M : ℝ) - M') = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hp.ne'
      linarith
    exact_mod_cast h8
theorem exists_M (R : Multiset ℂ) {p : ℝ} (hp : 0 < p) (Z : Set ℕ) (hZ : Z.Finite) : ∃ M : ℕ, M ∉ Z ∧ ∀ z ∈ R, ∀ z' ∈ R,
    ‖(((1 + p * M : ℝ)) : ℂ) + (p : ℂ) * z‖ = ‖(((1 + p * M : ℝ)) : ℂ) + (p : ℂ) * z'‖ → z' = z ∨ z' = conj z := by
  have hB : (⋃ z ∈ R.toFinset, ⋃ z' ∈ R.toFinset, {M : ℕ | ¬(z' = z ∨ z' = conj z) ∧
      ‖(((1 + p * M : ℝ)) : ℂ) + (p : ℂ) * z‖ = ‖(((1 + p * M : ℝ)) : ℂ) + (p : ℂ) * z'‖}).Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun z _ => Set.Finite.biUnion (Finset.finite_toSet _) fun z' _ => ?_
    by_cases hne : z' = z ∨ z' = conj z
    · simp [hne]
    · exact ((one_bad hp hne).finite).subset fun M hM => hM.2
  obtain ⟨M, hM⟩ := (hZ.union hB).exists_notMem
  refine ⟨M, fun h => hM (Or.inl h), fun z hz z' hz' h => ?_⟩
  by_contra hne
  apply hM
  right
  simp only [Set.mem_iUnion]
  exact ⟨z, Multiset.mem_toFinset.2 hz, z', Multiset.mem_toFinset.2 hz', hne, h⟩
end deg1
end DedekindConjecture
end
end
section
open Matrix Polynomial
open CellEstimates.MirabolicSeriesAndConstantTerms (rowGrp)
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.GeometricSideCompanionMatrix
variable {n : ℕ} {F : Type} [Field F]
theorem cyc_det_ne (g : Matrix (Fin n) (Fin n) F) (e : Fin n → F) (hP : Irreducible g.charpoly) (he : e ≠ 0) :
    (cyc g e).det ≠ 0 := by
  intro h
  obtain ⟨w, hw, hz⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  set q : F[X] := ∑ i : Fin n, C (w i) * X ^ (i : ℕ) with hq
  have hdeg : q.degree < g.charpoly.degree := by
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
    exact Polynomial.degree_sum_fin_lt _
  have hco : ∀ i : Fin n, q.coeff i = w i := fun i => by
    rw [hq, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (fun e => hb (Fin.ext e.symm)), mul_zero]
    · simp
  have hq0 : q ≠ 0 := fun e0 => hw (funext fun i => by rw [← hco i, e0]; simp)
  have hnd : ¬ g.charpoly ∣ q := fun d => hq0 (Polynomial.eq_zero_of_dvd_of_degree_lt d hdeg)
  obtain ⟨a, b, hab⟩ := (hP.coprime_iff_not_dvd).2 hnd
  have h1 : aeval g a * aeval g g.charpoly + aeval g b * aeval g q = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, hab, map_one]
  rw [Matrix.aeval_self_charpoly, mul_zero, zero_add] at h1
  have h2 : e ᵥ* aeval g q = 0 := by
    have : aeval g q = ∑ i : Fin n, w i • g ^ (i : ℕ) := by
      simp [hq, map_sum, Algebra.smul_def]
    rw [this]
    have hz' := hz
    funext j
    have := congrFun hz' j
    simp only [vecMul, dotProduct, cyc, of_apply, Pi.zero_apply, Matrix.sum_apply] at this ⊢
    rw [← this]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]; ring
  apply he
  have c : aeval g b * aeval g q = aeval g q * aeval g b := by rw [← map_mul, ← map_mul, mul_comm]
  rw [c] at h1
  rw [← vecMul_one e, ← h1, ← vecMul_vecMul, h2, zero_vecMul]
def cm (P : F[X]) : Matrix (Fin n) (Fin n) F :=
  of fun i => if h : i.val + 1 < n then Pi.single ⟨i.val + 1, h⟩ 1 else fun k => -P.coeff k
theorem row_top (g : Matrix (Fin n) (Fin n) F) (e : Fin n → F) :
    e ᵥ* g ^ n = -∑ k : Fin n, g.charpoly.coeff k • (e ᵥ* g ^ (k : ℕ)) := by
  have hm := Matrix.charpoly_monic g
  have hd : g.charpoly.natDegree = n := by simp
  have h0 := Matrix.aeval_self_charpoly g
  rw [hm.as_sum, hd] at h0
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul] at h0
  have h1 : g ^ n = -∑ i ∈ Finset.range n, g.charpoly.coeff i • g ^ i := eq_neg_of_add_eq_zero_left h0
  rw [h1, Fin.sum_univ_eq_sum_range (fun i => g.charpoly.coeff i • (e ᵥ* g ^ i)) n]
  funext j
  simp only [vecMul, dotProduct, Matrix.sum_apply, Finset.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.neg_apply, Matrix.neg_apply, Finset.mul_sum, mul_neg, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring
theorem cyc_mul (g : Matrix (Fin n) (Fin n) F) (e : Fin n → F) : cyc g e * g = cm g.charpoly * cyc g e := by
  ext i j
  have L : (cyc g e * g) i = e ᵥ* g ^ (i.val + 1) := by
    rw [mul_apply_eq_vecMul, pow_succ, ← vecMul_vecMul]; rfl
  have R : (cm (n := n) g.charpoly * cyc g e) i = cm (n := n) g.charpoly i ᵥ* cyc g e := mul_apply_eq_vecMul _ _ _
  have : (cyc g e * g) i = (cm (n := n) g.charpoly * cyc g e) i := by
    rw [L, R]
    by_cases h : i.val + 1 < n
    · have c1 : cm (n := n) g.charpoly i = Pi.single ⟨i.val + 1, h⟩ 1 := dif_pos h
      rw [c1, single_one_vecMul]
      rfl
    · have hi : i.val + 1 = n := by omega
      have c1 : cm (n := n) g.charpoly i = fun k : Fin n => -g.charpoly.coeff k := dif_neg h
      rw [c1, hi, row_top]
      funext j
      simp [vecMul, dotProduct, cyc, Finset.sum_apply]
  exact congrFun this j
theorem surj (hn : 0 < n) (e : Fin n → F) (he : e ≠ 0) (a b : GL (Fin n) F) (hP : Irreducible a.val.charpoly)
    (hab : b.val.charpoly = a.val.charpoly) :
    ∃ p : GL (Fin n) F, e ᵥ* p.val = e ∧ b = p⁻¹ * a * p := by
  let ca := GeneralLinearGroup.mkOfDetNeZero _ (cyc_det_ne a.val e hP he)
  let cb := GeneralLinearGroup.mkOfDetNeZero _ (cyc_det_ne b.val e (hab ▸ hP) he)
  have va : ca.val = cyc a.val e := rfl
  have vb : cb.val = cyc b.val e := rfl
  let i₀ : Fin n := ⟨0, hn⟩
  have r0 : ∀ g : Matrix (Fin n) (Fin n) F, Pi.single i₀ 1 ᵥ* cyc g e = e := fun g => by
    rw [single_one_vecMul]; funext j; simp [cyc, i₀]
  have t : ca * a * ca⁻¹ = cb * b * cb⁻¹ := by
    have e1 : (ca * a * ca⁻¹).val = cm a.val.charpoly := by
      rw [Units.val_mul, Units.val_mul, va, cyc_mul, ← va, mul_assoc, ← Units.val_mul, mul_inv_cancel]; simp
    have e2 : (cb * b * cb⁻¹).val = cm a.val.charpoly := by
      rw [Units.val_mul, Units.val_mul, vb, cyc_mul, ← vb, mul_assoc, ← Units.val_mul, mul_inv_cancel, hab]; simp
    exact Units.ext (e1.trans e2.symm)
  refine ⟨ca⁻¹ * cb, ?_, ?_⟩
  · have h1 : e ᵥ* (ca⁻¹).val = Pi.single i₀ 1 := by
      conv_lhs => rw [← r0 a.val, ← va, vecMul_vecMul, ← Units.val_mul, mul_inv_cancel]
      simp
    rw [Units.val_mul, ← vecMul_vecMul, h1, vb, r0]
  · have : b = cb⁻¹ * (cb * b * cb⁻¹) * cb := by group
    rw [this, ← t]; group
theorem inj (e : Fin n → F) (he : e ≠ 0) (a p q : GL (Fin n) F) (hP : Irreducible a.val.charpoly)
    (hp : e ᵥ* p.val = e) (hq : e ᵥ* q.val = e) (h : p⁻¹ * a * p = q⁻¹ * a * q) : p = q := by
  let r := q * p⁻¹
  have hc : a * r = r * a := by
    have h0 : q * (p⁻¹ * a * p) * q⁻¹ = a := by rw [h]; group
    have ha : r * a * r⁻¹ = a := by
      calc r * a * r⁻¹ = q * (p⁻¹ * a * p) * q⁻¹ := by simp only [r]; group
        _ = a := h0
    calc a * r = (r * a * r⁻¹) * r := by rw [ha]
      _ = r * a := by group
  have hr : e ᵥ* r.val = e := by
    have h1 : e ᵥ* (p⁻¹).val = e := by
      conv_lhs => rw [← hp, vecMul_vecMul, ← Units.val_mul, mul_inv_cancel]
      simp
    simp only [r, Units.val_mul]
    rw [← vecMul_vecMul, hq, h1]
  let c := GeneralLinearGroup.mkOfDetNeZero _ (cyc_det_ne a.val e hP he)
  have vc : c.val = cyc a.val e := rfl
  have : c * r = c := by
    apply Units.ext
    rw [Units.val_mul, vc]
    ext i j
    have hcm : Commute a.val r.val := by
      have := congrArg Units.val hc
      simpa [Commute, SemiconjBy] using this
    have : (cyc a.val e * r.val) i = cyc a.val e i := by
      rw [mul_apply_eq_vecMul]
      show (e ᵥ* a.val ^ i.val) ᵥ* r.val = e ᵥ* a.val ^ i.val
      rw [vecMul_vecMul, (hcm.pow_left i.val).eq, ← vecMul_vecMul, hr]
    exact congrFun this j
  have r1 : r = 1 := by simpa using this
  have : q = p := by simpa [r, mul_inv_eq_one] using r1
  exact this.symm
end DedekindConjecture.GeometricSideCompanionMatrix
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace DedekindConjecture
namespace deg1
variable {F : Type} [Field F] [NumberField F]
theorem isRat (h : Module.finrank ℚ F = 1) : MaassForm.IsRat F := by
  intro x
  have hb := Subalgebra.bot_eq_top_of_finrank_eq_one h
  have hx : x ∈ (⊥ : Subalgebra ℚ F) := by rw [hb]; trivial
  exact Algebra.mem_bot.1 hx
theorem places (h1 : Module.finrank ℚ F = 1) : Nonempty (Unique (AutomorphicRepresentationsGL.RP F)) ∧ IsEmpty (AutomorphicRepresentationsGL.CP F) := by
  have hc := InfinitePlace.card_add_two_mul_card_eq_rank F
  rw [h1] at hc
  have a1 : InfinitePlace.nrRealPlaces F = 1 := by omega
  have a2 : InfinitePlace.nrComplexPlaces F = 0 := by omega
  refine ⟨?_, ?_⟩
  · exact Fintype.card_eq_one_iff_nonempty_unique.1 (by rw [InfinitePlace.nrRealPlaces] at a1; convert a1)
  · exact Fintype.card_eq_zero_iff.1 (by rw [InfinitePlace.nrComplexPlaces] at a2; convert a2)
theorem qv_eq_prime_of_norm_eq_inv (h : MaassForm.IsRat F) {g : Nat.Primes → AdelicSymplecticBasics.Pl F}
    (hn : ∀ p : Nat.Primes, ‖((p : ℕ) : AdelicSymplecticBasics.Fv F (g p))‖ = ((p : ℕ) : ℝ)⁻¹) (p : Nat.Primes) :
    SymplecticTransfer.qv (g p) = (p : ℕ) := by
  have hl : ((p : ℕ) : 𝓞 F) ∈ (g p).asIdeal := (MaassForm.norm_nat_lt _ _).1 (by
    rw [hn]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt))
  have ha := ArtinSatoTate.Wt.absNorm_of_mem h p.2 (g p) hl
  simp [SymplecticTransfer.qv, ha]
end deg1
theorem deg1Main : DegreeOneFieldProperties := by
  intro F _ _ h1
  have hR := deg1.isRat h1
  obtain ⟨hu, he⟩ := deg1.places (F := F) h1
  obtain ⟨g, hb, hn⟩ := ArtinSatoTate.Wt.place_bij hR
  have hq := deg1.qv_eq_prime_of_norm_eq_inv hR hn
  refine ⟨⟨fun v => InfinitePlace.not_isComplex_iff_isReal.1 fun hv => he.elim ⟨v, hv⟩⟩, hu, he,
    IsPrincipalIdealRing.of_surjective (hR.e : ℤ →+* 𝓞 F) hR.e.surjective, fun v => ?_, ?_, fun s hs => ?_⟩
  · obtain ⟨p, rfl⟩ := hb.2 v
    exact ⟨p, p.2, hq p⟩
  · intro v v' e
    obtain ⟨p, rfl⟩ := hb.2 v
    obtain ⟨q, rfl⟩ := hb.2 v'
    have e' : SymplecticTransfer.qv (g p) = SymplecticTransfer.qv (g q) := e
    rw [hq, hq] at e'
    have : p = q := Subtype.ext (by exact_mod_cast e')
    rw [this]
  · have H : HasProd (fun v : AdelicSymplecticBasics.Pl F => (1 - (SymplecticTransfer.qv v : ℂ) ^ (-s))⁻¹) (riemannZeta s) := by
      rw [← (Equiv.ofBijective g hb).hasProd_iff]
      convert riemannZeta_eulerProduct_hasProd hs using 2 with p
      simp [hq]
    refine ⟨?_, H⟩
    have H2 := ArtinSatoTate.eulerZ F s hs
    have H3 : HasProd (fun v : AdelicSymplecticBasics.Pl F => (1 - (SymplecticTransfer.qv v : ℂ) ^ (-s))⁻¹) (dedekindZeta F s) := by
      convert H2 using 2 with v
      simp [SymplecticTransfer.qv]
    exact H3.unique H
end DedekindConjecture
end
end
section
open NumberField Matrix Polynomial
open scoped ComplexConjugate
noncomputable section
namespace DedekindConjecture
theorem deg1 : DegreeOneFieldProperties := deg1Main
namespace deg1
theorem theta_at {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {n : ℕ}
    (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) (w : AutomorphicRepresentationsGL.RP F) (θ₁ : 𝓞 K) (hθ : IntermediateField.adjoin F {(θ₁ : K)} = ⊤)
    (v : AdelicSymplecticBasics.Pl F) {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 F) ∈ v.asIdeal)
    (hs : ((minpoly F (θ₁ : K)).map (algebraMap F (AdelicSymplecticBasics.Fv F v))).Splits) :
    ∃ (θ : 𝓞 K) (γ : GL (Fin n) F), γ.val = mat b θ ∧ Irreducible γ.val.charpoly ∧ (cyc γ.val (vec b)).det ≠ 0 ∧
      Spl (gv v γ) ∧ Sep ((AutomorphicRepresentationsGL.rationalToAdelicGL₄ F _ γ).1.1 w).val.charpoly := by
  have : FiniteDimensional F K := FiniteDimensional.right ℚ F K
  have hi : IsIntegral F (θ₁ : K) := .of_finite _ _
  obtain ⟨P, hP⟩ : ∃ P, P = minpoly F (θ₁ : K) := ⟨_, rfl⟩
  rw [← hP] at hs
  have hm : P.Monic := hP ▸ minpoly.monic hi
  have hsep : P.Separable := hP ▸ (minpoly.irreducible hi).separable
  have hn : P.natDegree = n := hP ▸ natDegree_gen b hθ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hZ : {M : ℕ | (1 + (p : 𝓞 K) * (θ₁ + (M : 𝓞 K))) = 0}.Finite := by
    refine Set.Subsingleton.finite ?_
    intro M hM M' hM'
    have hM2 : (1 + (p : 𝓞 K) * (θ₁ + (M : 𝓞 K))) = 0 := hM
    have hM3 : (1 + (p : 𝓞 K) * (θ₁ + (M' : 𝓞 K))) = 0 := hM'
    have e : (p : 𝓞 K) * ((M : 𝓞 K) - M') = 0 := by linear_combination hM2 - hM3
    have h1 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have h2 := sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left h1)
    exact_mod_cast h2
  obtain ⟨M, hMZ, hM⟩ := exists_M (P.map (cE w)).roots hp0 _ hZ
  obtain ⟨θ, hθd⟩ : ∃ θ : 𝓞 K, θ = 1 + (p : 𝓞 K) * (θ₁ + (M : 𝓞 K)) := ⟨_, rfl⟩
  have h0 : θ ≠ 0 := fun h => hMZ (by rw [hθd] at h; exact h)
  obtain ⟨a, ha⟩ : ∃ a : F, a = 1 + (p : F) * M := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : F, c = p := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by rw [hc]; exact Nat.cast_ne_zero.2 hp.ne_zero
  have he : (θ : K) = algebraMap F K a + algebraMap F K c * (θ₁ : K) := by
    rw [hθd, ha, hc]; push_cast; ring
  have hmp : minpoly F (θ : K) = aff P a c := by rw [he, hP]; exact minpoly_aff hi a hc0
  have hd : (minpoly F (θ : K)).natDegree = n := by rw [hmp, aff_natDegree _ _ hc0, hn]
  obtain ⟨γ, hγ, hcp, hirr, hcyc⟩ := exists_gamma b θ h0 hd
  have hcp' : γ.val.charpoly = aff P a c := hcp.trans hmp
  have hpv : ‖(p : AdelicSymplecticBasics.Fv F v)‖ < 1 := (MaassForm.norm_nat_lt v p).2 hv
  refine ⟨θ, γ, hγ, hirr, hcyc, ?_, ?_⟩
  · refine spl_aff v hm hsep hn hs (fun z hz => ?_) a hc0 ?_ ?_ hcp'
    · rw [hP] at hz; exact norm_root_min θ₁ v z hz
    · rw [ha, map_add, map_one, add_sub_cancel_left, map_mul, map_natCast, map_natCast, norm_mul]
      nlinarith [MaassForm.norm_nat_le v M, norm_nonneg (p : AdelicSymplecticBasics.Fv F v), norm_nonneg (M : AdelicSymplecticBasics.Fv F v)]
    · rw [hc, map_natCast]; exact hpv
  · refine sep_aff w hm a hc0 ?_ (fun z hz z' hz' h => hM z hz z' hz' ?_) hcp'
    · rw [← hmp]; exact (minpoly.irreducible (.of_finite _ _)).separable
    · have e1 : AutomorphicRepresentationsGL.reE w a = 1 + (p : ℝ) * M := by rw [ha]; simp
      have e2 : AutomorphicRepresentationsGL.reE w c = (p : ℝ) := by rw [hc]; simp
      rw [e1, e2] at h
      exact h
end deg1
theorem theta : Theta := by
  intro F K _ _ _ _ _ n b w
  obtain ⟨θ₁, hθ⟩ := deg1.exists_prim F K
  have : FiniteDimensional F K := FiniteDimensional.right ℚ F K
  have hi : IsIntegral ℚ (θ₁ : K) := .of_finite _ _
  refine ⟨_, deg1.infinite_places (minpoly F (θ₁ : K)) (minpoly ℚ (θ₁ : K)) (minpoly.ne_zero hi)
    (minpoly.dvd F _ (by rw [aeval_map_algebraMap]; exact minpoly.aeval ℚ _)), ?_⟩
  rintro v ⟨⟨p, hp, hv⟩, hs⟩
  exact deg1.theta_at b w θ₁ hθ v hp hv hs
end DedekindConjecture
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal
open AutomorphicRepresentationsGL (rationalToAdelicGL₄ scA aI)
open SimpleTraceFormula (Gam AutomorphicKernel)
open RankinSelbergTheory (G AdelicRowVector IsRationalFundamentalDomain ad lr act rv ΓR)
open CellEstimates.MirabolicSeriesAndConstantTerms (rowGrp)
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.GeometricSideCompanionMatrix
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem unfold {μ : Measure (G F n)} [μ.IsHaarMeasure] {DP : Set (G F n)} (hP : IsRationalFundamentalDomain (n - 1) μ DP) {h : G F n → ℂ}
    (hi : Integrable h μ) : ∫ x in DP, ∑' p : ΓR F n (n - 1), h (p.1 * x) ∂μ = ∫ x, h x ∂μ := by
  have : SMulInvariantMeasure (ΓR F n (n - 1)) (G F n) μ := ⟨fun γ s hs => measure_preimage_mul μ (γ : G F n) s⟩
  have hm : ∀ p : ΓR F n (n - 1), AEStronglyMeasurable (fun x => h (p.1 * x)) (μ.restrict DP) := fun p =>
    (hi.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_mul_left μ p.1).quasiMeasurePreserving).restrict
  have hl : ∑' p : ΓR F n (n - 1), ∫⁻ x in DP, ‖h (p.1 * x)‖ₑ ∂μ ≠ ⊤ := by
    have := hP.lintegral_eq_tsum'' fun x => ‖h x‖ₑ
    exact (this ▸ hi.2.ne :)
  rw [integral_tsum hm hl, hP.integral_eq_tsum'' h hi]
  rfl
theorem rat_mem (c : ℝ) (x : GL (Fin n) F) : rationalToAdelicGL₄ F _ x ∈ Gam F n c := Subgroup.mem_sup_left ⟨x, rfl⟩
theorem kernel_diag_eq_tsum_conj (hn : 0 < n) {c : ℝ} (hc : 0 < c) {f : G F n → ℂ} {γ γ₁ : GL (Fin n) F}
    (hI : Iso c f γ) (hγ : γ₁.val.charpoly = γ.val.charpoly) (hirr : Irreducible γ₁.val.charpoly) (y : G F n) :
    AutomorphicKernel (Gam F n c) f y y = ∑' p : ΓR F n (n - 1), f (y⁻¹ * (p.1⁻¹ * rationalToAdelicGL₄ F _ γ₁ * p.1) * y) := by
  have : NeZero n := ⟨hn.ne'⟩
  have he : SymplecticTransfer.eA n F ≠ 0 := fun e => by
    have := congrFun e ⟨n - 1, by omega⟩
    rw [SymplecticTransfer.eA, if_pos (by simp only; omega)] at this
    exact one_ne_zero this
  have hmem : ∀ p : ΓR F n (n - 1), p.1⁻¹ * rationalToAdelicGL₄ F _ γ₁ * p.1 ∈ Gam F n c := by
    rintro ⟨_, q, -, rfl⟩
    simpa only [← map_inv, ← map_mul] using rat_mem c (q⁻¹ * γ₁ * q)
  let g : ΓR F n (n - 1) → Gam F n c := fun p => ⟨_, hmem p⟩
  have gi : Function.Injective g := by
    rintro ⟨_, p, hp, rfl⟩ ⟨_, q, hq, rfl⟩ e
    have e' : rationalToAdelicGL₄ F _ (p⁻¹ * γ₁ * p) = rationalToAdelicGL₄ F _ (q⁻¹ * γ₁ * q) := by
      simpa only [map_inv, map_mul] using congrArg Subtype.val e
    have := inj _ he γ₁ p q hirr ((RankinSelbergTheory.C2.lastBasisVector_vecMul_eq_iff hn).2 hp) ((RankinSelbergTheory.C2.lastBasisVector_vecMul_eq_iff hn).2 hq) (RankinSelbergTheory.C2.rationalGL_injective₂ e')
    subst this; rfl
  have hs : Function.support (fun δ : Gam F n c => f (y⁻¹ * δ.1 * y)) ⊆ Set.range g := by
    intro δ hδ
    obtain ⟨⟨b, j⟩, e, -⟩ := ((SimpleTraceFormula.soft F n).mem hn c hc δ.1).1 δ.2
    simp only at e
    have hδ' : f (y⁻¹ * (rationalToAdelicGL₄ F _ b * scA (aI c) ^ j) * y) ≠ 0 := by
      rw [← e]; exact hδ
    obtain ⟨rfl, hb⟩ := hI b j y hδ'
    obtain ⟨p, hp, ep⟩ := surj hn _ he γ₁ b hirr (hb.trans hγ.symm)
    refine ⟨⟨rationalToAdelicGL₄ F _ p, p, (RankinSelbergTheory.C2.lastBasisVector_vecMul_eq_iff hn).1 hp, rfl⟩, Subtype.ext ?_⟩
    simp only [g]
    rw [e, zpow_zero, mul_one, ep]
    simp only [map_mul, map_inv]
  rw [AutomorphicKernel, ← gi.tsum_eq hs]
theorem geoU : GeometricSideUnfolding := by
  intro F _ _ n c μ DP f Φ γ ξ s hn hc hμ hP hf hΦ hirr hξ hI hint
  obtain ⟨δ, hδ⟩ := RankinSelbergTheory.C2.last_surj hn hξ
  let γ₁ := δ * γ * δ⁻¹
  have cp1 : γ₁.val.charpoly = γ.val.charpoly := by
    have : γ₁.val = δ.val * γ.val * (δ.val)⁻¹ := by simp [γ₁, Matrix.coe_units_inv]
    rw [this]; exact Matrix.charpoly_units_conj δ γ.val
  let h : G F n → ℂ := fun y => f (y⁻¹ * rationalToAdelicGL₄ F _ γ₁ * y) * Φ (lr y) * (ad y : ℂ) ^ s
  have e1 : ∀ x, oG f Φ γ ξ s x = h (rationalToAdelicGL₄ F _ δ * x) := fun x => by
    have a : (rationalToAdelicGL₄ F _ δ * x)⁻¹ * rationalToAdelicGL₄ F _ γ₁ * (rationalToAdelicGL₄ F _ δ * x) = x⁻¹ * rationalToAdelicGL₄ F _ γ * x := by
      simp only [γ₁, map_mul, map_inv]; group
    simp only [oG, h]
    rw [a, RankinSelbergTheory.C2.lr_rat, hδ, RankinSelbergTheory.C2.ad_G]
  have hh : Integrable h μ := by
    have := hint.comp_mul_left (rationalToAdelicGL₄ F _ δ)⁻¹
    simpa only [e1, mul_inv_cancel_left] using this
  have e2 : ∫ x, oG f Φ γ ξ s x ∂μ = ∫ x, h x ∂μ := by
    simp_rw [e1]; exact integral_mul_left_eq_self h _
  rw [e2, ← unfold hP hh]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  rw [kernel_diag_eq_tsum_conj hn hc hI cp1 (cp1 ▸ hirr) x, ← tsum_mul_right]
  refine tsum_congr fun p => ?_
  have a1 : lr (p.1 * x) = lr x := RankinSelbergTheory.C2.lr_P hn p.1 p.2 x
  have a2 : ad (p.1 * x) = ad x := RankinSelbergTheory.C2.ad_P p.1 p.2 x
  have a3 : (p.1 * x)⁻¹ * rationalToAdelicGL₄ F _ γ₁ * (p.1 * x) = x⁻¹ * (p.1⁻¹ * rationalToAdelicGL₄ F _ γ₁ * p.1) * x := by group
  simp only [h]
  rw [a1, a2, a3]
  exact (mul_assoc _ _ _).symm
end DedekindConjecture.GeometricSideCompanionMatrix
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Polynomial
open scoped Classical
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (rationalToAdelicGL₄ scA aI)
open SimpleTraceFormula (cp SimpleSupercuspidalType Gam)
open RankinSelbergTheory (G ArchimedeanGL₃ GF ad)
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.GeometricSideCompanionMatrix
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem near_K (u : Pl F) (a : GLv (Fin n) u) : ∃ m₁ : ℕ, ∀ m ≥ m₁, ∀ g : GLv (Fin n) u,
    (∀ i j, ‖(g.val - a.val) i j‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ m) → a⁻¹ * g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n) := by
  have q1 := SymplecticTransfer.one_lt_residueCard₇ (v := u)
  have q0 : 0 < (SymplecticTransfer.qv u)⁻¹ := inv_pos.2 (by linarith)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ i j, ‖(a⁻¹).val i j‖ ≤ B :=
    ⟨∑ i, ∑ j, ‖(a⁻¹).val i j‖, fun i j => by
      refine (Finset.single_le_sum (f := fun j => ‖(a⁻¹).val i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans ?_
      exact Finset.single_le_sum (f := fun i => ∑ j, ‖(a⁻¹).val i j‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)⟩
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (max B 0) q1
  refine ⟨d + 1, fun m hm g hg => ?_⟩
  have hle : (SymplecticTransfer.qv u)⁻¹ ^ m ≤ (SymplecticTransfer.qv u)⁻¹ ^ (d + 1) :=
    pow_le_pow_of_le_one q0.le (inv_le_one_of_one_le₀ q1.le) hm
  have hk : (a⁻¹ * g).val - 1 = (a⁻¹).val * (g.val - a.val) := by
    rw [Matrix.mul_sub, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel]; rfl
  have : (a⁻¹ * g) ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL u (Fin n) 1 := by
    refine (SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos one_pos).2 fun i j => ?_
    rw [hk]
    have b0 : 0 ≤ max B 0 := le_max_right _ _
    refine (SymplecticTransfer.norm_mul_entry_le_nonarchimedean b0 (by positivity) (fun i j => (hB i j).trans (le_max_left _ _))
      (fun i j => (hg i j).trans hle) i j).trans ?_
    rw [pow_succ, pow_one, ← mul_assoc]
    refine mul_le_of_le_one_left q0.le ?_
    calc max B 0 * (SymplecticTransfer.qv u)⁻¹ ^ d ≤ (SymplecticTransfer.qv u) ^ d * (SymplecticTransfer.qv u)⁻¹ ^ d := by gcongr
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
  exact SymplecticTransfer.principalCongruenceSubgroupGL_le₄ 1 this
theorem charpoly_ne_of_near (u : Pl F) (a : Matrix (Fin n) (Fin n) (Fv F u)) (P : (Fv F u)[X]) (h : a.charpoly ≠ P) :
    ∃ m₂ : ℕ, ∀ m ≥ m₂, ∀ b : Matrix (Fin n) (Fin n) (Fv F u),
      (∀ i j, ‖(b - a) i j‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ m) → b.charpoly ≠ P := by
  have : Infinite (Fv F u) := Infinite.of_injective _ (algebraMap F (Fv F u)).injective
  obtain ⟨t, ht⟩ : ∃ t, a.charpoly.eval t ≠ P.eval t := by
    by_contra c; exact h (Polynomial.funext fun r => not_not.1 fun hr => c ⟨r, hr⟩)
  let Ψ : (Fin n → Fin n → Fv F u) → Fv F u := fun x => (scalar (Fin n) t - of x).det
  have hΨ : Continuous Ψ := (continuous_const.sub continuous_id).matrix_det
  have hΨa : Ψ a = a.charpoly.eval t := (Matrix.eval_charpoly a t).symm
  have q1 := SymplecticTransfer.one_lt_residueCard₇ (v := u)
  let a' : Fin n → Fin n → Fv F u := a
  have hc : ContinuousAt Ψ a' := hΨ.continuousAt
  have ε0 : 0 < ‖a.charpoly.eval t - P.eval t‖ := norm_pos_iff.2 (sub_ne_zero.2 ht)
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.1 hc _ ε0
  obtain ⟨m₂, hm₂⟩ := exists_pow_lt_of_lt_one δ0 (inv_lt_one_of_one_lt₀ q1)
  refine ⟨m₂, fun m hm b hb e => ?_⟩
  let b' : Fin n → Fin n → Fv F u := b
  have hd : dist b' a' < δ := (dist_pi_lt_iff δ0).2 fun i => (dist_pi_lt_iff δ0).2 fun j => by
    rw [dist_eq_norm]
    exact ((hb i j).trans (pow_le_pow_of_le_one (by have := SymplecticTransfer.residueCard_pos₃ (v := u); positivity)
      (inv_le_one_of_one_le₀ q1.le) hm)).trans_lt hm₂
  have h1 := hδ hd
  have hΨb : Ψ b' = P.eval t := by rw [← e]; exact (Matrix.eval_charpoly b t).symm
  rw [hΨb, show Ψ a' = a.charpoly.eval t from hΨa, dist_comm, dist_eq_norm] at h1
  exact lt_irrefl _ h1
theorem localMatrix_val_algebraMap (u : Pl F) (δ : GL (Fin n) F) : (gv u δ).val = δ.val.map (algebraMap F (Fv F u)) := by
  ext i j; rfl
theorem charpoly_conj_localMatrix (u : Pl F) (δ : GL (Fin n) F) (y : GLv (Fin n) u) :
    (y⁻¹ * gv u δ * y).val.charpoly = δ.val.charpoly.map (algebraMap F (Fv F u)) := by
  have : (y⁻¹ * gv u δ * y).val = (y.val)⁻¹ * (gv u δ).val * y.val := by simp [Matrix.coe_units_inv]
  rw [this, Matrix.charpoly_units_conj', localMatrix_val_algebraMap, Matrix.charpoly_map]
def lh : G F n →* Multiplicative ℝ := MonoidHom.mk' (fun g => Multiplicative.ofAdd (Real.log (ad g))) fun a b => by
  rw [RankinSelbergTheory.ad_mul, Real.log_mul (RankinSelbergTheory.ad_pos a).ne' (RankinSelbergTheory.ad_pos b).ne']; rfl
theorem log_ad (c : ℝ) (δ : GL (Fin n) F) (j : ℤ) (x : G F n) :
    Real.log (ad (x⁻¹ * (rationalToAdelicGL₄ F _ δ * scA (aI c) ^ j) * x)) = j * (n * AutomorphicRepresentationsGL.dK F * c) := by
  have h1 : lh (rationalToAdelicGL₄ F (Fin n) δ) = 1 := by
    show Multiplicative.ofAdd (Real.log (ad _)) = 1
    rw [RankinSelbergTheory.ad_rat, Real.log_one]; rfl
  have h2 : lh (x⁻¹ * (rationalToAdelicGL₄ F _ δ * scA (aI c) ^ j) * x) = lh (scA (aI c) : G F n) ^ j := by
    rw [map_mul, map_mul, map_mul, map_inv, map_zpow, h1, one_mul, mul_comm _ (lh x), mul_inv_cancel_left]
  have h3 := congrArg Multiplicative.toAdd h2
  rw [toAdd_zpow] at h3
  have h4 : Multiplicative.toAdd (lh (scA (aI c) : G F n)) = n * AutomorphicRepresentationsGL.dK F * c := by
    show Real.log (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet (scA (aI c) : G F n))) = _
    rw [AutomorphicRepresentationsGL.abDet_a, Real.log_exp, Fintype.card_fin]
  rw [h4, zsmul_eq_mul] at h3
  exact h3
theorem geoI : ConjugacyClassIsolation := by
  intro F _ _ n v t S γ f hn hS hvS hf hint
  have hs := SimpleTraceFormula.soft F n
  choose m₁ hm₁ using fun u : Pl F => near_K u (gv u γ)
  let Qv : ∀ u : Pl F, Set (GLv (Fin n) u) := fun u =>
    if u ∈ S then (fun k => gv u γ * k) '' (SymplecticTransfer.IntegralGLSubgroup u (Fin n) : Set (GLv (Fin n) u)) else SymplecticTransfer.IntegralGLSubgroup u (Fin n)
  have hQ1 : ∀ u, IsCompact (Qv u) := fun u => by
    by_cases h : u ∈ S
    · simp only [Qv, if_pos h]; exact SymplecticTransfer.integralGLSubgroup_compact.image (continuous_const.mul continuous_id)
    · simp only [Qv, if_neg h]; exact SymplecticTransfer.integralGLSubgroup_compact
  have hQf := hs.cptS S Qv hQ1 (fun u hu => by simp [Qv, hu])
  let Q : Set (G F n) := tsupport f ×ˢ {g : GF F n | ∀ u, cp u g ∈ Qv u}
  have hQ : IsCompact Q := IsCompact.prod hf hQf
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn
    (f := fun x : G F n => Real.log (ad x)) (RankinSelbergTheory.ad_cont.log fun x => (RankinSelbergTheory.ad_pos x).ne').continuousOn
  let c : ℝ := |C| + 1
  have hc : 0 < c := by positivity
  have hT := (SimpleTraceFormula.AP_holds F n hn).2.2.1 c hc Q hQ
  obtain ⟨u₀, hu₀⟩ := hS
  have key : ∀ P : Polynomial F, ∃ m₂ : ℕ, P ≠ γ.val.charpoly → ∀ m ≥ m₂, ∀ b : Matrix (Fin n) (Fin n) (Fv F u₀),
      (∀ i j, ‖(b - (gv u₀ γ).val) i j‖ ≤ (SymplecticTransfer.qv u₀)⁻¹ ^ m) → b.charpoly ≠ P.map (algebraMap F (Fv F u₀)) := fun P => by
    by_cases h : P = γ.val.charpoly
    · exact ⟨0, fun h' => (h' h).elim⟩
    · have : (gv u₀ γ).val.charpoly ≠ P.map (algebraMap F (Fv F u₀)) := by
        rw [localMatrix_val_algebraMap, Matrix.charpoly_map]
        exact fun e => h (Polynomial.map_injective _ (algebraMap F (Fv F u₀)).injective e).symm
      obtain ⟨m₂, hm⟩ := charpoly_ne_of_near u₀ _ _ this
      exact ⟨m₂, fun _ => hm⟩
  choose m₂ hm₂ using key
  refine ⟨c, hc, max (S.sup m₁) (hT.toFinset.sup fun p => m₂ p.1), fun m hm γ' j x hne => ?_⟩
  have hmS : S.sup m₁ ≤ m := (le_max_left _ _).trans hm
  have hne' : f (x⁻¹ * (rationalToAdelicGL₄ F _ γ' * scA (aI c) ^ j) * x).1 ≠ 0 ∧ FiniteCongruenceTestFunction t S m γ (x⁻¹ * (rationalToAdelicGL₄ F _ γ' * scA (aI c) ^ j) * x).2 ≠ 0 :=
    mul_ne_zero_iff.1 hne
  obtain ⟨g1, g2⟩ := hne'
  generalize hg : x⁻¹ * (rationalToAdelicGL₄ F _ γ' * scA (aI c) ^ j) * x = g at g1 g2
  obtain ⟨⟨k1, k2⟩, k3⟩ : (t.f 0 (cp v g.2) ≠ 0 ∧ (∏ u ∈ S, MatrixCongruenceIndicator (gv u γ) m (cp u g.2)) ≠ 0) ∧
      (if ∀ u ∉ insert v S, cp u g.2 ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n) then (1 : ℂ) else 0) ≠ 0 := by
    simpa only [FiniteCongruenceTestFunction, mul_ne_zero_iff] using g2
  have k1' : cp v g.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := by
    by_contra h
    refine k1 (if_neg fun h' => h (t.le ?_))
    simpa using h'
  have k3' : ∀ u ∉ insert v S, cp u g.2 ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n) := by
    by_contra h
    exact k3 (if_neg h)
  have k2' : ∀ u ∈ S, ∀ i j, ‖((cp u g.2).val - (gv u γ).val) i j‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ m := fun u hu => by
    by_contra h
    exact (Finset.prod_ne_zero_iff.1 k2 u hu) (if_neg h)
  have hgQ : g ∈ Q := by
    refine ⟨subset_tsupport _ g1, fun u => ?_⟩
    by_cases hu : u ∈ S
    · simp only [Qv, if_pos hu]
      exact ⟨_, hm₁ u m ((Finset.le_sup hu).trans hmS) _ (k2' u hu), by group⟩
    · simp only [Qv, if_neg hu]
      by_cases hv : u = v
      · subst hv; exact k1'
      · exact k3' u (by simp [hv, hu])
  have hmem : (γ'.val.charpoly, j) ∈ {p : Polynomial F × ℤ | ∃ γ : GL (Fin n) F, γ.val.charpoly = p.1 ∧
      ∃ x : G F n, x⁻¹ * (rationalToAdelicGL₄ F _ γ * scA (aI c) ^ p.2) * x ∈ Q} := ⟨γ', rfl, x, hg ▸ hgQ⟩
  have hj : j = 0 := by
    by_contra hj
    have b1 := hC g hgQ
    rw [← hg, log_ad, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hc] at b1
    have a1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    have a2 : (1 : ℝ) ≤ n * AutomorphicRepresentationsGL.dK F := by
      have : 1 ≤ n * AutomorphicRepresentationsGL.dK F := Nat.mul_pos hn AutomorphicRepresentationsGL.dK_pos
      exact_mod_cast this
    have a3 : (1 : ℝ) ≤ |(n : ℝ) * AutomorphicRepresentationsGL.dK F| := a2.trans (le_abs_self _)
    have a4 : C ≤ |C| := le_abs_self _
    have a5 : 1 ≤ |(j : ℝ)| * |(n : ℝ) * AutomorphicRepresentationsGL.dK F| := one_le_mul_of_one_le_of_one_le a1 a3
    have : c ≤ |(j : ℝ)| * (|(n : ℝ) * AutomorphicRepresentationsGL.dK F| * c) := by
      rw [← mul_assoc]; exact le_mul_of_one_le_left hc.le a5
    simp only [c] at *
    linarith
  subst hj
  refine ⟨rfl, ?_⟩
  by_contra hcp
  have hle : m₂ γ'.val.charpoly ≤ m := ((Finset.le_sup (f := fun p : Polynomial F × ℤ => m₂ p.1)
    (hT.mem_toFinset.2 hmem))).trans ((le_max_right _ _).trans hm)
  refine hm₂ _ hcp m hle _ (k2' u₀ hu₀) ?_
  rw [← hg, zpow_zero, mul_one]
  have : cp u₀ (x⁻¹ * rationalToAdelicGL₄ F _ γ' * x).2 = (cp u₀ x.2)⁻¹ * gv u₀ γ' * cp u₀ x.2 := by
    simp [gv, map_mul, map_inv]
  rw [this, charpoly_conj_localMatrix]
end DedekindConjecture.GeometricSideCompanionMatrix
end
end
section
namespace DedekindConjecture
theorem geoI : ConjugacyClassIsolation := GeometricSideCompanionMatrix.geoI
theorem geoU : GeometricSideUnfolding := GeometricSideCompanionMatrix.geoU
end DedekindConjecture
end
