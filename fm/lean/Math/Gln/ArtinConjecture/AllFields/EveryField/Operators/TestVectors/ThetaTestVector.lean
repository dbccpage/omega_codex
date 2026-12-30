import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.FormFamilies
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.PartialKernel.BoundedFamilyForms
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad)
open ArtinSoluble.C.Rec (Pole)
open IsLocalRing (maximalIdeal)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} [NeZero N]
  [Fact (7 ≤ p)] {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ]
  {𝔰 : Stage Q K F} {A R B 𝒟 : Type} [CommRing A] [Algebra Λ A] [CommRing R] [Ring B] [Algebra R B] [AddCommGroup 𝒟] {u : P} {τ : 𝔰.Twist Λ A} {S : Set (Pl K)} {M : ℕ}
  {C : Submodule Λ A} {j : Z2 p →+* R} {J : Subgroup (GL (Fin N) (𝒦 u))} {σ H : GL (Fin N) (𝒦 u) → B} {t : (Af K)ˣ → A → Pole p ((F u).Idx N) → B}
open PartialKernel Filter
open Finsupp (liftAddHom)

variable (X : Side p K) {la : (Af K)ˣ → A} {ℓ : A →+ R}

include X in
theorem classFn_translates {Y : Type} (h : IsClassFn S la) (φ : ((Af K)ˣ → A) → Y) : IsClassFn S fun x => φ fun y => la (x / y) :=
  ⟨by simp only [div_eq_inv_mul]; exact (uniform X h).comp fun f => φ fun y => f y⁻¹, fun _ _ => by simp only [mul_div_right_comm, h.princ],
    fun _ _ k => by simp only [mul_div_right_comm, h.unram _ _ k]⟩

theorem isLocallyConstant_div_det (h : IsClassFn S la) (x) : IsLocallyConstant fun g => la (x / dt N 𝔰 u g) :=
  h.1.comp_continuous (continuous_const.div' ((𝔰.X.inc u).continuous.comp GeneralLinearGroup.continuous_det))

variable (N u τ) in
theorem isSetMeasure_ms_twist : IsSetMeasure Λ (ms (N := N) (τ.𝔟 u) (F u) 𝔰.s (psi 𝔰 τ.ψ u)) := isSetMeasure_ms (F u) 𝔰.s (χ := psi 𝔰 τ.ψ u) (τ.unit u)

variable (ty : IsType J σ)
include ty

theorem IsType.isSchwartz_indicator₂ : IsSch .univ (Set.indicator J σ) := ⟨ty.smooth, .intro' ty.test.1 ty.test.isClopen.1 fun _ n => Set.indicator_of_notMem n _, Set.subset_univ _⟩

theorem IsType.conj {g h} (a : g ∈ J) (b : h ∈ J) (x) : σ h * Set.indicator J σ (g⁻¹ * x * h⁻¹) * σ g = Set.indicator J σ x := by
  obtain ⟨x, rfl⟩ : ∃ y, x = g * (y * h) := ⟨g⁻¹ * x * h⁻¹, by group⟩
  by_cases c : x ∈ J
  · simp [c, mul_mem a (mul_mem c b), ty.mul g a _ (mul_mem c b), ty.mul x c h b]
  · simp [c, mul_mem_cancel_left a, mul_mem_cancel_right b]

variable (cls : IsClassFn S la)
include cls

theorem muTest_eq (x a α) : muTest τ J σ la ℓ x a α = vectorValuedIntegral₂ (fun U => a * ms (τ.𝔟 u) (F u) 𝔰.s (psi 𝔰 τ.ψ u) U α) (thetaVectorIntegrand J σ ℓ fun g => la (x / dt N 𝔰 u g)) := by
  have := vint_comp_eq_vint_map_measure ((isSetMeasure_ms_twist N u τ).dist α) (isSch_wgt ℓ ty.isSchwartz_indicator₂ (isLocallyConstant_div_det (𝔰 := 𝔰) cls x)) (.mulLeft a)
  simp only [AddMonoidHom.coe_mulLeft] at this
  rw [← this, muTest]
  refine congrArg₂ vectorValuedIntegral₂ rfl ?_
  ext g b
  simp only [thetaVectorIntegrand, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, mul_assoc]; rfl

variable (ℓ) in
theorem exists_terms (x) : ∃ (ι : Type) (_ : Fintype ι) (U : ι → _) (c : ι → A) (b : ι → B), (∀ i, Kron.IsTest .univ (U i)) ∧
    ∀ μ : _ → A, μ ∅ = 0 → vectorValuedIntegral₂ μ (thetaVectorIntegrand J σ ℓ fun g => la (x / dt N 𝔰 u g)) = ∑ i, ℓ (c i * μ (U i)) • b i := by
  have s := isSch_wgt ℓ ty.isSchwartz_indicator₂ (isLocallyConstant_div_det (𝔰 := 𝔰) cls x)
  generalize (fun g => la (x / dt N 𝔰 u g)) = f at s
  choose g e using fun φ : s.finite.toFinset.erase 0 => s.finite.mem_toFinset.1 (Finset.mem_of_mem_erase φ.2)
  refine ⟨s.finite.toFinset.erase 0, inferInstance, _, f ∘ g, Set.indicator J σ ∘ g, fun φ => s.fibre (Finset.ne_of_mem_erase φ.2), fun μ z => ?_⟩
  rw [vint_eq_sum_fiber_of_mem z (s := s.finite.toFinset) (by simp), ← Finset.sum_erase (a := 0) s.finite.toFinset (by simp), ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun φ _ => (DFunLike.congr_fun (e φ) _).symm

variable (cts : ContinuousOnFG Λ ℓ)
include cts

theorem hasSum_mu [TopologicalSpace B] [DiscreteTopology B] {D : _ → A} {m : _ → A} (z : m ∅ = 0)
    (h : ∀ U, Kron.IsTest .univ U → FSum Λ (fun α => D α * ms (τ.𝔟 u) (F u) 𝔰.s (psi 𝔰 τ.ψ u) U α) (m U)) (x) :
    HasSum (fun α => muTest τ J σ la ℓ x (D α) α) (vectorValuedIntegral₂ m (thetaVectorIntegrand J σ ℓ fun g => la (x / dt N 𝔰 u g))) := by
  obtain ⟨ι, _, U, c, b, t, e⟩ := exists_terms (𝔰 := 𝔰) ℓ ty cls x
  rw [e m z]
  refine HasSum.congr_fun (hasSum_sum fun i _ => ?_) fun α => (muTest_eq ty cls x _ α).trans (e _ (mul_eq_zero_of_right _ ((isSetMeasure_ms_twist N u τ).dist α).empty))
  exact hasSum_map_of_fsum (familySum_linearMap (h _ (t i)) (.mulLeft Λ (c i))) (((smulAddHom R B).flip (b i)).comp ℓ) fun C fg => (cts C fg).imp fun n k a m => by simp [k a m]

include X in
theorem isVec_muTest (cond : Cond N 𝔰 u M la) (lin : ∀ (z : Z2 p) a, ℓ (algebraMap _ Λ (toW ((z : PadicAlgCl p) : ℂ_[p])) • a) = j z * ℓ a) (fg : C.FG) :
    IsVec τ S M C j J σ (muTest τ J σ la ℓ) := by
  have I := isSetMeasure_ms_twist N u τ
  have terms (x) : ∃ (ι : Type) (_ : Fintype ι) (c : ι → _ → A) (b : ι → B), (∀ i, TendsToZeroInFinite Λ cofinite (c i)) ∧ ∀ a α, muTest τ J σ la ℓ x a α = ∑ i, ℓ (a * c i α) • b i := by
    obtain ⟨ι, _, U, c, b, t, e⟩ := exists_terms (𝔰 := 𝔰) ℓ ty cls x
    refine ⟨ι, inferInstance, _, b, fun i => (I.tendsToZeroCofinite (t i)).const_mul (c i), fun a α => ?_⟩
    rw [muTest_eq ty cls, e _ (mul_eq_zero_of_right _ (I.dist α).empty)]; simp only [mul_left_comm a]
  choose ι _ c b nul e using terms
  have small (x i) : (∀ᶠ n : ℕ in atTop, ∀ a ∈ maximalIdeal Λ ^ n • C, ∀ α, ℓ (a * c x i α) = 0) ∧ ∀ᶠ α in cofinite, ∀ a ∈ C, ℓ (a * c x i α) = 0 := by
    obtain ⟨D, f, m, ev⟩ := (nul x i).both
    obtain ⟨n, z⟩ := cts _ (fg.mul f)
    have k {C D : Submodule Λ A} {a b} (h : a ∈ maximalIdeal Λ ^ n • C) (k : b ∈ D) : a * b ∈ maximalIdeal Λ ^ n • (C * D) :=
      Submodule.smul_induction_on h (fun r hr a h => by rw [smul_mul_assoc]; exact Submodule.smul_mem_smul hr (Submodule.mul_mem_mul h k))
        fun _ _ a b => by rw [add_mul]; exact add_mem a b
    exact ⟨(eventually_ge_atTop n).mono fun _ le a h α => z _ (k (Submodule.smul_mono_left (Ideal.pow_le_pow_right le) h) (m α)),
      (ev n).mono fun α h a m => z _ (by rw [mul_comm a, mul_comm C]; exact k h m)⟩
  have sm (x) (z : Z2 p) (a α) : muTest τ J σ la ℓ x (algebraMap _ Λ (toW ((z : PadicAlgCl p) : ℂ_[p])) • a) α = j z • muTest τ J σ la ℓ x a α := by
    simp only [e, smul_mul_assoc, lin, mul_smul, Finset.smul_sum]
  refine ⟨?_, fun g m x => by unfold muTest; simp only [mul_div_right_comm, cond g m], fun x a _ b _ => funext fun α => ?_, fun x z a _ => funext (sm x z a),
    fun x => (eventually_all.2 fun i => (small x i).1).exists.imp fun n h a m => funext fun α => by simp [e, h _ a m],
    fun x => (eventually_all.2 fun i => (small x i).2).mono fun α h a m => by simp [e, h _ a m], fun g hg h hh x a _ β => ?_⟩
  · exact classFn_translates X cls fun f (a : C) α => vectorValuedIntegral₂ (ms (τ.𝔟 u) (F u) 𝔰.s (psi 𝔰 τ.ψ u) · α) (thetaVectorIntegrand J σ ℓ fun g => f (dt N 𝔰 u g) * a)
  · simp only [Pi.add_apply, e, add_mul, map_add, add_smul, Finset.sum_add_distrib]
  let _ : TopologicalSpace B := ⊥
  have _ : DiscreteTopology B := ⟨rfl⟩
  have d := (I.dist β).map (.mulLeft a)
  have := hasSum_mu (τ := τ) ty cls cts (D := fun α => mx Λ (F u) g⁻¹ h⁻¹ α β • (τ.ψ (dt N 𝔰 u (g⁻¹ * h⁻¹)) * a))
    (m := fun U => a * ms (τ.𝔟 u) (F u) 𝔰.s (psi 𝔰 τ.ψ u) ((g⁻¹ * · * h⁻¹) ⁻¹' U) β) d.empty (fun U t => by
      have := familySum_linearMap ((I.tendsToZeroCofinite t).smul (mx Λ (F u) g⁻¹ h⁻¹ · β)).fsum (.mulLeft Λ (psi 𝔰 τ.ψ u (g⁻¹ * h⁻¹).det * a))
      simp only [mx, LinearMap.mulLeft_apply, mul_smul_comm, smul_mul_assoc] at this ⊢
      rwa [fs_smul_ms_eq_det_inv_mul_ms_preimage _ _ (χ := psi 𝔰 τ.ψ u) (τ.unit u) t, mul_mul_mul_comm, Units.mul_inv, one_mul] at this) (x * dt N 𝔰 u (g⁻¹ * h⁻¹))
  simp only [← WittRing.coe_alg, toWitt_coe₂] at sm
  simp only [mx, sm] at this
  rw [shift, inc_det, ← tsum_eq_finsum (L := .unconditional _) this.summable.finite_support_of_discreteTopology, this.tsum_eq, muTest_eq ty cls]
  refine (vint_addMonoidHom_comp d (isSchwartz_mul_left_right (isSch_wgt ℓ ty.isSchwartz_indicator₂ (isLocallyConstant_div_det cls _)) g⁻¹ h⁻¹) (LinearMap.mulLeftRight R (σ h, σ g)).toAddMonoidHom).symm.trans (congrArg _ ?_)
  ext y b
  simp only [AddMonoidHom.comp_apply, wgt_eq_smul_indicator, LinearMap.toAddMonoidHom_coe, LinearMap.mulLeftRight_apply, mul_smul_comm, smul_mul_assoc, ty.conj hg hh]
  refine congrArg (fun x => ℓ (la x * b) • _) ?_
  simp only [map_mul, div_eq_div_iff_mul_eq_mul]; ac_rfl

end ArtinAllFields.EF.Op.TestVectors₂
