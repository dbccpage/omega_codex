import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.IntermediateStatements
open MeasureTheory Filter Topology Polynomial
noncomputable section
namespace EisensteinContinuation.Q
def EntireCoefficientPolynomialFamilies : Subring (ℂ → ℂ[X]) where
  carrier := {p | ∀ i, Differentiable ℂ fun s => (p s).coeff i}
  zero_mem' i := by simp
  one_mem' i := by simp
  add_mem' a b i := by simpa using (a i).fun_add (b i)
  neg_mem' a i := by simpa using (a i).neg
  mul_mem' a b i := by
    simp only [Pi.mul_apply, coeff_mul]
    exact Differentiable.fun_sum fun j _ => (a _).mul (b _)
theorem charpoly_ent {ι : Type} [Fintype ι] [DecidableEq ι] {A : ℂ → Matrix ι ι ℂ}
    (h : ∀ i j, Differentiable ℂ fun s => A s i j) : (fun s => (A s).charpoly) ∈ EntireCoefficientPolynomialFamilies := by
  have : (fun s => (A s).charpoly) = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ → ℂ[X]) *
      ∏ i, fun s => (A s).charmatrix (σ i) i := funext fun s => by
    simp [Matrix.charpoly, Matrix.det_apply', Finset.sum_apply, Finset.prod_apply]
  rw [this]
  refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ k => ?_)
  simp only [Matrix.charmatrix_apply, coeff_sub, coeff_C]
  refine (differentiable_const _).sub ?_
  split_ifs
  · exact h _ _
  · exact differentiable_const _
theorem dual_diff {X : Type} (W : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ W] {g : ℂ → W}
    (h : ∀ x, Differentiable ℂ fun s => (g s).1 x) (ℓ : W →ₗ[ℂ] ℂ) : Differentiable ℂ fun s => ℓ (g s) := by
  have : Submodule.span ℂ (Set.range fun x => (LinearMap.proj x : (X → ℂ) →ₗ[ℂ] ℂ).comp W.subtype) = ⊤ :=
    Submodule.span_eq_top_of_ne_zero fun z hz => by
      by_contra! k
      exact hz (Subtype.ext (funext fun x => k _ ⟨x, rfl⟩))
  refine Submodule.span_induction (p := fun ℓ _ => Differentiable ℂ fun s => ℓ (g s)) ?_ ?_
    (fun a b _ _ ha hb => ha.add hb) (fun c a _ ha => ha.const_smul c) (this ▸ Submodule.mem_top (x := ℓ))
  · rintro _ ⟨x, rfl⟩; exact h x
  · exact differentiable_const _
variable {X : Type} {d : Data X}
theorem flatSection_flatSection₂ (s t : ℂ) (w) : d.flatSection s (d.flatSection t w) = d.flatSection (s + t) w := funext fun x => by
  simp only [Data.flatSection, Data.mulHeightFunction, add_mul, Complex.exp_add, mul_assoc]
theorem flatSection_zero₂ (w) : d.flatSection 0 w = w := funext fun x => by simp [Data.flatSection, Data.mulHeightFunction]
def flL (d : Data X) (s : ℂ) : (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun := d.flatSection s
  map_add' a b := funext fun x => by simp [Data.flatSection, Data.mulHeightFunction, mul_add]
  map_smul' c a := funext fun x => by simp [Data.flatSection, Data.mulHeightFunction, mul_left_comm]
theorem flatSection_mem (F : d.Facts) (s : ℂ) {w} (h : w ∈ d.𝒲) : d.flatSection s w ∈ d.𝒢 :=
  F.basic.mul_G _ (by fun_prop) _ (F.basic.W_le h)
def I (F : d.Facts) (h : d.ℋ) (s : ℂ) : d.𝒲 →ₗ[ℂ] d.𝒲 where
  toFun w := ⟨d.flatSection (-s) (d.R h (d.flatSection s w.1)), F.hecke.W h s _ w.2⟩
  map_add' a b := Subtype.ext (by
    show d.flatSection _ (d.R h (flL d s (a.1 + b.1))) = _
    rw [map_add]
    erw [F.hecke.add h _ (flatSection_mem F s a.2) _ (flatSection_mem F s b.2)]
    exact (flL d (-s)).map_add _ _)
  map_smul' c a := Subtype.ext (by
    show d.flatSection _ (d.R h (flL d s (c • a.1))) = _
    rw [map_smul, F.hecke.smul]
    exact (flL d (-s)).map_smul _ _)
theorem fl_I_eq_R_fl (F : d.Facts) (h s) (w : d.𝒲) : d.flatSection s (I F h s w).1 = d.R h (d.flatSection s w.1) := by
  show d.flatSection s (d.flatSection (-s) _) = _
  rw [flatSection_flatSection₂, add_neg_cancel, flatSection_zero₂]
theorem flatSection_pow_eq_hecke_iterate (F : d.Facts) (h s) (i : ℕ) (w : d.𝒲) :
    d.flatSection s ((I F h s ^ i) w).1 = (d.R h)^[i] (d.flatSection s w.1) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', Module.End.mul_apply, fl_I_eq_R_fl, ih, Function.iterate_succ_apply']
theorem kill (F : d.Facts) (h s) {p : ℂ[X]} {m} (hm : p.natDegree < m) (hp : aeval (I F h s) p = 0) {w}
    (hw : w ∈ d.𝒲) : ∑ i ∈ Finset.range m, p.coeff i • (d.R h)^[i] (d.flatSection s w) = 0 := by
  rw [aeval_eq_sum_range' hm] at hp
  have := congrArg (fun T : d.𝒲 →ₗ[ℂ] d.𝒲 => flL d s (T ⟨w, hw⟩).1) hp
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
    LinearMap.zero_apply, Submodule.coe_zero, map_zero] at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (flatSection_pow_eq_hecke_iterate F h s i ⟨w, hw⟩).symm
end EisensteinContinuation.Q
namespace EisensteinContinuation
open Q
theorem stQ : StQ := by
  intro X d F
  have := F.sec.fd
  have ent : ∀ h, (fun s => (I F h s).charpoly) ∈ EntireCoefficientPolynomialFamilies := fun h => by
    let b := Module.finBasis ℂ d.𝒲
    simp only [← LinearMap.charpoly_toMatrix _ b]
    refine charpoly_ent fun i j => ?_
    simp only [LinearMap.toMatrix_apply]
    refine dual_diff d.𝒲 (g := fun s => I F h s (b j)) (fun x => ?_) (b.coord i)
    exact Differentiable.mul (a := fun s : ℂ => Complex.exp (-s * d.H x)) (by fun_prop) (F.hecke.ent h _ (b j).2 x)
  have deg : ∀ h s, ((I F h s).charpoly * (I F h (-s)).charpoly).natDegree < 2 * Module.finrank ℂ d.𝒲 + 1 :=
    fun h s => by
      refine natDegree_mul_le.trans_lt ?_
      rw [LinearMap.charpoly_natDegree, LinearMap.charpoly_natDegree]; omega
  refine ⟨2 * Module.finrank ℂ d.𝒲 + 1, fun h i s => ((I F h s).charpoly * (I F h (-s)).charpoly).coeff i,
    fun h => EntireCoefficientPolynomialFamilies.mul_mem (ent h) fun i => (ent h i).comp differentiable_neg, fun h s w hw =>
      ⟨kill F h s (deg h s) (by rw [map_mul, LinearMap.aeval_self_charpoly, zero_mul]) hw,
       kill F h (-s) (deg h s) (by rw [map_mul, LinearMap.aeval_self_charpoly, mul_zero]) hw⟩,
    by omega, fun s₀ => ?_⟩
  obtain ⟨h, hh⟩ := F.hecke.inv s₀
  have k : ∀ s, (∀ w ∈ d.𝒲, d.R h (d.flatSection s w) = 0 → w = 0) → (I F h s).charpoly.coeff 0 ≠ 0 := fun s hs e => by
    have h1 : LinearMap.det (I F h s) = 0 := by rw [LinearMap.det_eq_sign_charpoly_coeff, e, mul_zero]
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot] at h1
    refine h1 (LinearMap.ker_eq_bot'.2 fun w hw => Subtype.ext (hs _ w.2 ?_))
    rw [← fl_I_eq_R_fl F, hw]; exact (flL d s).map_zero
  refine ⟨h, ?_⟩
  dsimp only
  rw [mul_coeff_zero]
  exact mul_ne_zero (k _ fun w hw e => hh w hw (.inl e)) (k _ fun w hw e => hh w hw (.inr e))
end EisensteinContinuation
