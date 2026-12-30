import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.Nonvanishing
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF Module Filter ArtinGalois.EL ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.InducedDatumApproximation ArtinGalois.Pair
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.FunctionalEquationOperations
variable {F : Type} [Field F] [NumberField F]

theorem dual_loc {φ ψ : Fam F} (h : Dual φ ψ) (v : RamanujanSelberg.Pl F) :
    ∃ U : WD (lf v) φ.n, (φ.fin v).IsDual U ∧ ∀ Φ s, (ψ.fin v).WeilDeligneLFactorInv Φ s = U.WeilDeligneLFactorInv Φ s := by
  obtain ⟨n, f1, f2, f3, f4, f5, f6⟩ := ψ
  obtain ⟨h, hf, -⟩ := h
  obtain rfl : φ.n = n := h
  exact ⟨f1 v, hf v, fun _ _ => rfl⟩

theorem dual_inf {φ ψ : Fam F} (h : Dual φ ψ) :
    (∀ w hw, ψ.re w hw = dualReal (φ.re w hw)) ∧ ∀ w hw, ψ.co w hw = dualComplex (φ.co w hw) := by
  obtain ⟨_, _, h1, h2⟩ := h
  exact ⟨h1, h2⟩

def VirtualIdentityAtInfinity {k l : ℕ} (φ : Fam F) (θ : Fin k → Fam F) (θ' : Fin l → Fam F) : Prop :=
  (∀ w hw, φ.re w hw + ∑ i, (θ' i).re w hw = ∑ i, (θ i).re w hw) ∧
    ∀ w hw, φ.co w hw + ∑ i, (θ' i).co w hw = ∑ i, (θ i).co w hw

theorem map_sum' {α β ι : Type} (g : α → β) (s : Finset ι) (T : ι → Multiset α) :
    (∑ i ∈ s, T i).map g = ∑ i ∈ s, (T i).map g := map_sum (Multiset.mapAddMonoidHom g) T s

theorem dual_real_sum {ι : Type} (s : Finset ι) (T : ι → RealParameter₄) : dualReal (∑ i ∈ s, T i) = ∑ i ∈ s, dualReal (T i) :=
  map_sum' _ s T

theorem dual_real_add (A B : RealParameter₄) : dualReal (A + B) = dualReal A + dualReal B := Multiset.map_add _ _ _

theorem VirtualIdentityAtInfinity.dual {k l : ℕ} {φ ψ : Fam F} {θ η : Fin k → Fam F} {θ' η' : Fin l → Fam F} (h : VirtualIdentityAtInfinity φ θ θ')
    (h0 : Dual φ ψ) (h1 : ∀ i, Dual (θ i) (η i)) (h2 : ∀ i, Dual (θ' i) (η' i)) : VirtualIdentityAtInfinity ψ η η' := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rw [(dual_inf h0).1, Finset.sum_congr rfl fun i _ => (dual_inf (h1 i)).1 w hw,
      Finset.sum_congr rfl fun i _ => (dual_inf (h2 i)).1 w hw, ← dual_real_sum, ← dual_real_sum, ← dual_real_add, h.1]
  · rw [(dual_inf h0).2, Finset.sum_congr rfl fun i _ => (dual_inf (h1 i)).2 w hw,
      Finset.sum_congr rfl fun i _ => (dual_inf (h2 i)).2 w hw]
    simp only [dualComplex]
    rw [← map_sum', ← map_sum', ← Multiset.map_add, h.2]

def pI (f : RealParameter₄ → ℂ) (g : ComplexParameter₅ → ℂ) (φ : Fam F) : ℂ :=
  ∏ w : InfinitePlace F, if h : w.IsReal then f (φ.re w h) else g (φ.co w (InfinitePlace.not_isReal_iff_isComplex.1 h))

theorem prod_infinite_places_virtual_sum {k l : ℕ} {φ : Fam F} {θ : Fin k → Fam F} {θ' : Fin l → Fam F} (h : VirtualIdentityAtInfinity φ θ θ') {f : RealParameter₄ → ℂ} {g : ComplexParameter₅ → ℂ}
    (f0 : f 0 = 1) (g0 : g 0 = 1) (fa : ∀ A B, f (A + B) = f A * f B) (ga : ∀ A B, g (A + B) = g A * g B) :
    pI f g φ * ∏ i, pI f g (θ' i) = ∏ i, pI f g (θ i) := by
  have fs : ∀ {ι : Type} (s : Finset ι) (T : ι → RealParameter₄), f (∑ i ∈ s, T i) = ∏ i ∈ s, f (T i) := fun s T => by
    induction s using Finset.induction_on with
    | empty => simpa using f0
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, fa, ih]
  have gs : ∀ {ι : Type} (s : Finset ι) (T : ι → ComplexParameter₅), g (∑ i ∈ s, T i) = ∏ i ∈ s, g (T i) := fun s T => by
    induction s using Finset.induction_on with
    | empty => simpa using g0
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ga, ih]
  unfold pI
  rw [Finset.prod_comm (s := (Finset.univ : Finset (Fin l))), Finset.prod_comm (s := (Finset.univ : Finset (Fin k))),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  by_cases hw : w.IsReal
  · simp only [dif_pos hw]; rw [← fs, ← fs, ← fa, h.1]
  · simp only [dif_neg hw]; rw [← gs, ← gs, ← ga, h.2]

theorem invLFactorInfinite_sum {k l : ℕ} {φ : Fam F} {θ : Fin k → Fam F} {θ' : Fin l → Fam F} (h : VirtualIdentityAtInfinity φ θ θ') (s : ℂ) :
    invLFactorInfinite φ s * ∏ i, invLFactorInfinite (θ' i) s = ∏ i, invLFactorInfinite (θ i) s :=
  prod_infinite_places_virtual_sum h (f := fun P => invLFactorReal P s) (g := fun P => invLFactorComplex P s) (by simp [invLFactorReal, SymmetricPowerDeduction.Loc.ParameterLFactorInv]) (by simp [invLFactorComplex])
    (fun A B => by simp [invLFactorReal, SymmetricPowerDeduction.Loc.ParameterLFactorInv]) fun A B => by simp [invLFactorComplex]

theorem epsilon_infinite_virtual_sum {k l : ℕ} {φ : Fam F} {θ : Fin k → Fam F} {θ' : Fin l → Fam F} (h : VirtualIdentityAtInfinity φ θ θ') :
    epsilonInfinite φ * ∏ i, epsilonInfinite (θ' i) = ∏ i, epsilonInfinite (θ i) :=
  prod_infinite_places_virtual_sum h (f := epsilonReal) (g := epsilonComplex) (by simp [epsilonReal, SymmetricPowerDeduction.Loc.parameterEpsilon]) (by simp [epsilonComplex])
    (fun A B => by simp [epsilonReal, SymmetricPowerDeduction.Loc.parameterEpsilon]) fun A B => by simp [epsilonComplex]

theorem diff_invLFactorInfinite (φ : Fam F) : Differentiable ℂ (invLFactorInfinite φ) := by
  unfold invLFactorInfinite
  refine Differentiable.fun_finset_prod fun w _ => ?_
  by_cases hw : w.IsReal
  · simpa only [dif_pos hw] using ArtinGaloisProofs.e_e22.differentiable_invLFactorReal _
  · simpa only [dif_neg hw] using ArtinGaloisProofs.e_e22.differentiable_invLFactorComplex _

theorem real_irreducible_invLFactor_ne_zero {a : SymmetricPowerDeduction.RI} {z : ℂ} (hz : 0 < z.re) : SymmetricPowerDeduction.RI.RealWeilLFactorInv a z ≠ 0 := by
  rcases a with ⟨b, t⟩ | ⟨k, t⟩
  · refine inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
    simp
    linarith [(Nat.cast_nonneg b.toNat : (0 : ℝ) ≤ b.toNat)]
  · refine inv_ne_zero ?_
    rw [Complex.Gammaℂ]
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos ?_)
    · simp [Real.pi_ne_zero]
    · simp
      linarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ (k : ℕ))]

theorem eventually_invLFactorReal_ne_zero (P : RealParameter₄) : ∀ᶠ t : ℝ in atTop, invLFactorReal P (t : ℂ) ≠ 0 := by
  induction P using Multiset.induction_on with
  | empty => simp [invLFactorReal, SymmetricPowerDeduction.Loc.ParameterLFactorInv]
  | cons c P ih =>
    filter_upwards [ih, eventually_gt_atTop (-c.2)] with t h1 h2
    simp only [invLFactorReal, SymmetricPowerDeduction.Loc.ParameterLFactorInv, Multiset.map_cons, Multiset.prod_cons]
    refine mul_ne_zero (real_irreducible_invLFactor_ne_zero ?_) h1
    simp
    linarith

theorem eventually_invLFactorComplex_ne_zero (P : ComplexParameter₅) : ∀ᶠ t : ℝ in atTop, invLFactorComplex P (t : ℂ) ≠ 0 := by
  induction P using Multiset.induction_on with
  | empty => simp [invLFactorComplex]
  | cons c P ih =>
    filter_upwards [ih, eventually_gt_atTop (-c.2.re)] with t h1 h2
    simp only [invLFactorComplex, Multiset.map_cons, Multiset.prod_cons]
    refine mul_ne_zero (inv_ne_zero ?_) h1
    rw [Complex.Gammaℂ]
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos ?_)
    · simp [Real.pi_ne_zero]
    · simp
      linarith [abs_nonneg (c.1 : ℝ)]

theorem invLFactorInfinite_pt (φ : Fam F) : ∀ᶠ t : ℝ in atTop, invLFactorInfinite φ (t : ℂ) ≠ 0 := by
  have : ∀ᶠ t : ℝ in atTop, ∀ w : InfinitePlace F, (if h : w.IsReal then invLFactorReal (φ.re w h) (t : ℂ)
      else invLFactorComplex (φ.co w (InfinitePlace.not_isReal_iff_isComplex.1 h)) (t : ℂ)) ≠ 0 := by
    refine eventually_all.2 fun w => ?_
    by_cases hw : w.IsReal
    · simpa only [dif_pos hw] using eventually_invLFactorReal_ne_zero _
    · simpa only [dif_neg hw] using eventually_invLFactorComplex_ne_zero _
  filter_upwards [this] with t ht
  exact Finset.prod_ne_zero_iff.2 fun w _ => ht w

theorem nz_den (Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W) (S : Finset (RamanujanSelberg.Pl F)) (φ' : Fam F) : NonvanishingCodiscrete fun s => den Φ S φ' s := by
  obtain ⟨t, ht⟩ := (invLFactorInfinite_pt φ').exists
  have h1 : NonvanishingCodiscrete fun s => invLFactorInfinite φ' (1 - s) :=
    nz_diff ((diff_invLFactorInfinite φ').comp (differentiable_id.const_sub 1)) (1 - (t : ℂ)) (by simpa using ht)
  filter_upwards [nz_all S (f := fun v s => (φ'.fin v).WeilDeligneLFactorInv (Φ v) (1 - s)) (fun v _ => (nz_inverse_lFactor _ _).2), h1] with s h2 h3
  exact mul_ne_zero h2 h3

theorem prod_fac_ne {α : Type} {f : α → ℂ} {a : ℂ} (h : HasProd f a) (ha : a ≠ 0) (i : α) : f i ≠ 0 := by
  intro hi
  refine ha (tendsto_nhds_unique h ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ({i} : Finset α)] with t ht
  exact (Finset.prod_eq_zero (ht (Finset.mem_singleton_self i)) hi).symm

theorem isLS_virtual_sum {Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W} {S : Finset (RamanujanSelberg.Pl F)} {k l : ℕ} {φ : Fam F} {θ : Fin k → Fam F}
    {θ' : Fin l → Fam F} {A : Fin k → ℂ → ℂ} {B : Fin l → ℂ → ℂ} (hA : ∀ i, IsPartialLFunction₃ Φ S (θ i) (A i))
    (hB : ∀ i, IsPartialLFunction₃ Φ S (θ' i) (B i))
    (h : ∀ v, v ∉ S → ∀ s, (φ.fin v).WeilDeligneLFactorInv (Φ v) s * ∏ i, ((θ' i).fin v).WeilDeligneLFactorInv (Φ v) s = ∏ i, ((θ i).fin v).WeilDeligneLFactorInv (Φ v) s) :
    IsPartialLFunction₃ Φ S φ fun s => (∏ i, A i s) / ∏ i, B i s := by
  choose a ha using hA
  choose b hb using hB
  refine ⟨(∑ i, |a i|) + ∑ i, |b i|, fun s hs => ?_⟩
  have pa : 0 ≤ ∑ i, |a i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have pb : 0 ≤ ∑ i, |b i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have A' := fun i => ha i s (by
    linarith [le_abs_self (a i), Finset.single_le_sum (f := fun i => |a i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)])
  have B' := fun i => hb i s (by
    linarith [le_abs_self (b i), Finset.single_le_sum (f := fun i => |b i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)])
  have hB0 : ∏ i, B i s ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (B' i).2
  refine ⟨?_, div_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => (A' i).2) hB0⟩
  have h1 := (hasProd_prod (s := (Finset.univ : Finset (Fin k))) fun i _ => (A' i).1).mul
    ((hasProd_prod (s := (Finset.univ : Finset (Fin l))) fun i _ => (B' i).1).inv₀ hB0)
  rw [← div_eq_mul_inv] at h1
  refine h1.congr_fun fun v => ?_
  have hne : ∀ i, ((θ' i).fin v.1).WeilDeligneLFactorInv (Φ v.1) s ≠ 0 := fun i =>
    fun e => prod_fac_ne (B' i).1 (B' i).2 v (by simp [e])
  have hp := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ (Finset.univ : Finset (Fin l))) => hne i
  rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib, inv_inv, ← h v.1 v.2 s, mul_inv, mul_assoc, inv_mul_cancel₀ hp, mul_one]

theorem nonvanishingCodiscrete_lSeries {Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W} {S : Finset (RamanujanSelberg.Pl F)} {φ : Fam F} {Λ : ℂ → ℂ}
    (hm : MeromorphicOn Λ Set.univ) (h : IsPartialLFunction₃ Φ S φ Λ) : NonvanishingCodiscrete Λ ∧ NonvanishingCodiscrete fun s => Λ (1 - s) := by
  obtain ⟨x₀, h⟩ := h
  refine ⟨nz_half hm ((x₀ + 1 : ℝ) : ℂ) ?_, nz_half (fun s _ => ?_) (((-x₀ : ℝ) : ℂ)) ?_⟩
  · filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show x₀ < ((x₀ + 1 : ℝ) : ℂ).re by simp)]
      with s hs using (h s hs).2
  · exact (hm (1 - s) trivial).comp_analyticAt (analyticAt_const.sub analyticAt_id)
  · filter_upwards [((isOpen_lt continuous_const Complex.continuous_re).preimage (continuous_const.sub continuous_id)).mem_nhds
      (show x₀ < ((1 : ℂ) - ((-x₀ : ℝ) : ℂ)).re by simp)] with s hs using (h (1 - s) hs).2

theorem num_eq (ε : EpsilonFactorFunction) (D : ∀ v : RamanujanSelberg.Pl F, Ms (lf v)) (Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W) (S : Finset (RamanujanSelberg.Pl F)) (φ : Fam F)
    (s : ℂ) : num ε D Φ S φ s = (∏ v ∈ S, G ε (φ.fin v) (Φ v) (D v).ψ s) * (epsilonInfinite φ * invLFactorInfinite φ s) := rfl

end ArtinGaloisProofs.FunctionalEquationOperations
end
