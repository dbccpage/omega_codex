import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Evaluation.Series

noncomputable section
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.Evaluation₆
open Filter Topology
open MvPowerSeries (coeff rescale X)
open scoped Nat
variable {p : ℕ} [Fact p.Prime] {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (v : Module.Basis (Fin d) ℂ E)
  (ι : ℂ →+* ℂ_[p]) {F G : E → ℂ}

def dd (w : E) (F : E → ℂ) : E → ℂ := fun z => fderiv ℂ F z w

def der : List (Fin d) → (E → ℂ) → ℂ
  | [], F => F 0
  | σ :: l, F => der l (dd (v σ) F)

def tay (F : E → ℂ) : PS p d := fun m => ι (der v m.toMultiset.toList F) / ∏ σ, ((m σ)! : ℂ_[p])

variable {v ι}

theorem analyticAt_directionalDeriv (h : AnalyticAt ℂ F 0) (w : E) : AnalyticAt ℂ (dd w F) 0 := ((ContinuousLinearMap.apply ℂ ℂ w).analyticAt _).comp h.fderiv

theorem der_congr (h : F =ᶠ[𝓝 0] G) (l) : der v l F = der v l G := by
  induction l generalizing F G with
  | nil => exact h.eq_of_nhds
  | cons σ l ih => exact ih ((h.fderiv (𝕜 := ℂ)).mono fun _ e => DFunLike.congr_fun e _)

theorem der_perm {l l' : List (Fin d)} (e : l.Perm l') (h : AnalyticAt ℂ F 0) : der v l F = der v l' F := by
  induction e generalizing F with
  | nil => rfl
  | cons _ _ ih => exact ih (analyticAt_directionalDeriv h _)
  | trans _ _ a b => exact (a h).trans (b h)
  | swap σ τ l =>
    refine der_congr (h.eventually_analyticAt.mono fun z h => ?_) l
    unfold dd
    simpa [fderiv_clm_apply h.fderiv.differentiableAt] using h.contDiffAt.isSymmSndFDerivAt_of_omega (v σ) (v τ)

theorem tay_congr (h : F =ᶠ[𝓝 0] G) : tay v ι F = tay v ι G := by unfold tay; simp only [der_congr h]; rfl

@[simp] theorem tay_zero : (tay v ι F).constantCoeff = ι (F 0) := by show tay v ι F 0 = _; simp [tay, der]

theorem partialDeriv_taylor (h : AnalyticAt ℂ F 0) (σ) : pd σ (tay v ι F) = tay v ι (dd (v σ) F) := by
  have ne (m : Fin d →₀ ℕ) : ∏ σ, ((m σ)! : ℂ_[p]) ≠ 0 := by simp [Finset.prod_eq_zero_iff, Nat.factorial_ne_zero]
  have e (m F) : tc m (tay v ι F) = ι (der v m.toMultiset.toList F) := mul_div_cancel₀ _ (ne m)
  refine MvPowerSeries.ext fun m => mul_left_cancel₀ (ne m) (?_ : tc m _ = tc m _)
  rw [← tc_add_single_eq_tc_partialDeriv, e, e, der_perm (l' := σ :: m.toMultiset.toList) (Multiset.coe_eq_coe.1 ?_) h, der]
  rw [← Multiset.cons_coe, add_comm]; simp

theorem ext_ind {α : Type} (a b : α → PS p d) (zero : ∀ x, (a x).constantCoeff = (b x).constantCoeff)
    (step : ∀ L : PS p d →ₗ[ℂ_[p]] ℂ_[p], (∀ x, L (a x) = L (b x)) → ∀ x σ, L (pd σ (a x)) = L (pd σ (b x))) (x) : a x = b x := by
  ext m
  induction m using ind_succ generalizing x with
  | zero => exact zero x
  | succ m σ ih => simpa [coeff_partialDeriv, Nat.cast_add_one_ne_zero] using step _ ih x σ

variable (E) in
def AnalyticAtZeroSubring : Subring (E → ℂ) where
  carrier := {F | AnalyticAt ℂ F 0}
  add_mem' := AnalyticAt.add
  mul_mem' := AnalyticAt.mul
  neg_mem' := AnalyticAt.neg
  one_mem' := analyticAt_const
  zero_mem' := analyticAt_const

theorem tay_add (h : AnalyticAt ℂ F 0) (k : AnalyticAt ℂ G 0) : tay v ι (F + G) = tay v ι F + tay v ι G := by
  refine ext_ind (α := AnalyticAtZeroSubring E × AnalyticAtZeroSubring E) (fun x => tay v ι (x.1.1 + x.2.1)) (fun x => tay v ι x.1 + tay v ι x.2) (by simp) ?_ (⟨F, h⟩, ⟨G, k⟩)
  rintro L ih ⟨⟨F, h : AnalyticAt ..⟩, G, k : AnalyticAt ..⟩ σ
  simp only [map_add (pd σ), partialDeriv_taylor, h, k, h.add k]
  refine (congrArg L (tay_congr ?_)).trans (ih (⟨_, analyticAt_directionalDeriv h _⟩, ⟨_, analyticAt_directionalDeriv k _⟩))
  filter_upwards [h.eventually_analyticAt, k.eventually_analyticAt] with z a b
  simp [dd, fderiv_add a.differentiableAt b.differentiableAt]

theorem tay_mul (h : AnalyticAt ℂ F 0) (k : AnalyticAt ℂ G 0) : tay v ι (F * G) = tay v ι F * tay v ι G := by
  refine ext_ind (α := AnalyticAtZeroSubring E × AnalyticAtZeroSubring E) (fun x => tay v ι (x.1.1 * x.2.1)) (fun x => tay v ι x.1 * tay v ι x.2) (by simp) ?_ (⟨F, h⟩, ⟨G, k⟩)
  rintro L ih ⟨⟨F, h : AnalyticAt ..⟩, G, k : AnalyticAt ..⟩ σ
  simp only [partialDeriv_mul₂, partialDeriv_taylor, h, k, h.mul k]
  rw [map_add, ← ih (⟨_, analyticAt_directionalDeriv h _⟩, ⟨_, k⟩), ← ih (⟨_, h⟩, ⟨_, analyticAt_directionalDeriv k _⟩), ← map_add, ← tay_add ((analyticAt_directionalDeriv h _).mul k) (h.mul (analyticAt_directionalDeriv k _))]
  refine congrArg L (tay_congr ?_)
  filter_upwards [h.eventually_analyticAt, k.eventually_analyticAt] with z a b
  simp [dd, fderiv_mul a.differentiableAt b.differentiableAt]; ring

theorem tay_eq (h : AnalyticAt ℂ F 0) {f : PS p d} (zero : ι (F 0) = f.constantCoeff)
    (e : ∀ σ, (tay v ι fun z => fderiv ℂ F z (v σ)) = pd σ f) : tay v ι F = f :=
  ext_ind (fun _ => tay v ι F) (fun _ => f) (by simpa) (fun L _ _ σ => congrArg L ((partialDeriv_taylor h σ).trans (e σ))) ()

theorem tay_const (c : ℂ) : (tay v ι fun _ => c) = .C (ι c) := tay_eq analyticAt_const (by simp) fun σ => by
  simpa [pd, Pi.add_def] using tay_add (v := v) (ι := ι) (analyticAt_const (v := 0)) (analyticAt_const (v := 0))

variable (v ι) in
def taylorRingHom₂ : AnalyticAtZeroSubring E →+* PS p d :=
  .mk' ⟨⟨fun F => tay v ι F, (tay_const 1).trans (by simp)⟩, fun F G => tay_mul F.2 G.2⟩ fun F G => tay_add F.2 G.2

theorem tay_lin (l : E →L[ℂ] ℂ) : tay v ι l = ∑ σ, ι (l (v σ)) • X σ :=
  tay_eq (l.analyticAt _) (by simp) fun σ => by simp [tay_const, pd, MvPowerSeries.pderiv_X, Pi.single_apply, MvPowerSeries.smul_eq_C_mul]

theorem tay_comp (h : AnalyticAt ℂ F 0) (A : E →L[ℂ] E) {a : Fin d → ℂ} (e : ∀ σ, A (v σ) = a σ • v σ) :
    tay v ι (F ∘ A) = rescale (fun σ => ι (a σ)) (tay v ι F) := by
  refine ext_ind (α := AnalyticAtZeroSubring E) (fun F => tay v ι (F.1 ∘ A)) (fun F => rescale (fun σ => ι (a σ)) (tay v ι F)) (fun F => ?_) ?_ ⟨F, h⟩
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_rescale]; simp
  rintro L ih ⟨F, h : AnalyticAt ..⟩ σ
  have (x : Fin d → ℂ_[p]) (f) : pd σ (rescale x f) = x σ • rescale x (pd σ f) := by
    ext m; simp [coeff_partialDeriv, pow_add, Finset.prod_mul_distrib, -Finsupp.prod_pow, Finsupp.prod_add_index']; ring
  rw [this, partialDeriv_taylor h, partialDeriv_taylor (h.comp_of_eq (A.analyticAt 0) A.map_zero), map_smul, ← ih ⟨_, analyticAt_directionalDeriv h _⟩, ← map_smul,
    MvPowerSeries.smul_eq_C_mul, ← tay_const (v := v), ← tay_mul analyticAt_const ((analyticAt_directionalDeriv h _).comp_of_eq (A.analyticAt 0) A.map_zero)]
  refine congrArg L (tay_congr (((A.continuous.tendsto' 0 0 A.map_zero).eventually h.eventually_analyticAt).mono fun z k => ?_))
  simp [dd, fderiv_comp z k.differentiableAt A.differentiableAt, e]

theorem tay_inj (h : AnalyticAt ℂ F 0) (e : tay v ι F = 0) : F =ᶠ[𝓝 0] 0 := by
  have z (n) : iteratedFDeriv ℂ n F 0 = 0 := by
    induction n generalizing F with
    | zero => ext; simpa using congrArg MvPowerSeries.constantCoeff e
    | succ n ih =>
      refine ContinuousMultilinearMap.toMultilinearMap_injective (Module.Basis.ext_multilinear (fun _ => v) fun σ => ?_)
      exact (iteratedFDeriv_succ_apply_right _).trans (DFunLike.congr_fun
        (((ContinuousLinearMap.apply ℂ ℂ (v (σ (.last n)))).iteratedFDeriv_comp_left h.fderiv.contDiffAt le_top).symm.trans
        (ih (F := dd (v (σ (.last n))) F) (analyticAt_directionalDeriv h _) (by rw [← partialDeriv_taylor h, e, map_zero]))) _)
  obtain ⟨q, r, h⟩ := h
  filter_upwards [Metric.eball_mem_nhds 0 h.r_pos] with y m
  simpa [z] using (h.hasSum_iteratedFDeriv m).tsum_eq.symm

end ArtinSoluble.C.Zeta.EisensteinKronecker.Evaluation₆
