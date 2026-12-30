import Gln.AnabelianGeometry.TeichmullerForms.Prym.Families.HarmonicForms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.Families
open AbcNumberFields.Torelli Filter Topology ComplexConjugate
open scoped InnerProductSpace Real

variable (S : Surf)

structure IsTestUnit (T : Set S.C) (a : S.C → ℂ) : Prop where
  smooth : ∀ P, S.SmoothAt 0 0 a P
  ne_zero : ∀ P, a P ≠ 0
  eq_one : ∀ P ∈ T, ∀ᶠ Q in 𝓝 P, a Q = 1

def logDel (a : S.C → ℂ) (P : S.C) : ℂ := S.del 0 a P / (π * a P)

def logDbar (a : S.C → ℂ) (P : S.C) : ℂ := S.delBar₂ 0 a P / (π * a P)

def unitPeriod (a η : S.C → ℂ) : ℂ := -S.int fun P => logDbar S a P * η P

structure HodgeLattice where
  V : Type
  [normed : NormedAddCommGroup V]
  [inner : InnerProductSpace ℂ V]
  [finite : FiniteDimensional ℂ V]
  form : V →ₗ[ℂ] S.C → ℂ
  mem_range : ∀ η, (∃ v, form v = η) ↔ ∀ P, S.HolAt 1 η P
  inner_eq : ∀ v w, ⟪v, w⟫_ℂ = S.int fun P => conj (form v P) * form w P
  lattice : AddSubgroup V
  principal : Principal lattice
  harmonic : (S.C → ℂ) → V
  harmonic_mem : ∀ T a, IsTestUnit S T a → harmonic a ∈ lattice
  exists_unit : ∀ T : Set S.C, T.Finite → ∀ l ∈ lattice, ∃ a, IsTestUnit S T a ∧ harmonic a = l
  period_eq : ∀ T a, IsTestUnit S T a → ∀ v, unitPeriod S a (form v) = ⟪harmonic a, v⟫_ℂ
  cup_eq : ∀ T a b, IsTestUnit S T a → IsTestUnit S T b →
    (S.int fun P => logDel S a P * logDbar S b P - logDbar S a P * logDel S b P) =
      2 * Complex.I * (⟪harmonic a, harmonic b⟫_ℂ).im
  exists_abelMap : ∀ (ι : Type) [Fintype ι] (v : ι → V), ∃ φ : S.C → ι → ℂ, ∀ P, ∃ f : ℂ → ι → ℂ,
    AnalyticAt ℂ f (S.pt P) ∧ deriv f (S.pt P) = (fun i => form (v i) P) ∧
      ∀ᶠ Q in 𝓝 P, ∃ l ∈ lattice, φ Q - f (chartAt ℂ P Q) = fun i => ⟪l, v i⟫_ℂ

attribute [instance] HodgeLattice.normed HodgeLattice.inner HodgeLattice.finite

namespace Harmonic
open Surf

variable {S} {T : Set S.C} {a : S.C → ℂ}

theorem exp_eq_one_iff (z w : ℂ) :
    Complex.exp (π * (z - conj w)) = 1 ↔ z.re = w.re ∧ ∃ m : ℤ, z.im + w.im = 2 * m := by
  have (m : ℤ) : (m : ℂ) * (2 * π * Complex.I) = π * (2 * m * Complex.I) := by ring
  simp only [Complex.exp_eq_one_iff, this, mul_right_inj' (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)]
  simp [Complex.ext_iff, sub_eq_zero]

theorem exists_harmonic (hs : S.IsSmoothEverywhere 0 0 a) (h₀ : ∀ P, a P ≠ 0) :
    ∃ l ∈ periodLattice S, IsCohomologous (logDel S a) (logDbar S a) l l := by
  have e₁ : logDel S a = fun P => (π : ℂ)⁻¹ * (S.del 0 a / a) P := funext fun P => by simp [logDel]; ring
  have e₂ : logDbar S a = fun P => (π : ℂ)⁻¹ * (S.delBar₂ 0 a / a) P := funext fun P => by simp [logDbar]; ring
  have hc := ((Abel.done.weakLaws S).2 a hs h₀).2
  obtain ⟨v, w, h⟩ := exists_isCohomologous (cl_const_mul hc (π : ℂ)⁻¹)
  have (P I) (hI : S.Joins P P I) := (exp_eq_one_iff ⟪dual I, v⟫_ℂ ⟪dual I, w⟫_ℂ).1 <| by
    rw [← h.chain_eq hI, chain_const_mul hI _ hc, mul_inv_cancel_left₀ (by simp),
      (((Abel.done.joinLaws S).2 P P I hI).2.2.2 a hs).2 h₀, div_self (h₀ P)]
  obtain rfl : v = w := sub_eq_zero.1 (eq_zero_of_re fun P I hI => by simp [(this P I hI).1])
  exact ⟨v, mem_lattice_iff.2 fun P I hI => (this P I hI).2.imp fun m hm => by rw [sy]; linarith, e₁ ▸ e₂ ▸ h⟩

theorem exists_isTestUnit (hT : T.Finite) {l : Space S} (hl : l ∈ periodLattice S) :
    ∃ a, IsTestUnit S T a ∧ IsCohomologous (logDel S a) (logDbar S a) l l := by
  obtain ⟨u, hu, h₀, -, e⟩ := (exact S _ _ (cl_const_mul (cl_form l l) π)).2 fun P I hI => by
    rw [chain_const_mul hI _ (cl_form l l), (isCohomologous_form l l).chain_eq hI, exp_eq_one_iff]
    exact ⟨rfl, (mem_lattice_iff.1 hl P I hI).imp fun m hm => by rw [← hm, sy, two_mul]⟩
  obtain ⟨f, hfT, hf⟩ := exists_smooth_extension hT (fun P Q => -(Complex.log ((u P)⁻¹ * u Q) + Complex.log (u P)))
    fun P => smoothAt_neg ((smoothAt_comp ((hu P).const_mul _) (analyticAt_clog (by simp [h₀]))).add (.const _))
  have he (P) := smoothAt_comp (hf P) analyticAt_cexp
  have ha : IsTestUnit S T fun P => u P * Complex.exp (f P) :=
    ⟨fun P => (hu P).fun_mul (he P), by simp [h₀], fun P hP => (hfT P hP).mono fun Q h => by
      rw [h, Complex.exp_neg, Complex.exp_add, Complex.exp_log (by simp [h₀]), Complex.exp_log (h₀ P)]
      field_simp [h₀]⟩
  obtain ⟨l', -, h⟩ := exists_harmonic ha.smooth ha.ne_zero
  have e' (P) : logDbar S (fun P => u P * Complex.exp (f P)) P = (π : ℂ)⁻¹ * S.delBar₂ 0 f P + -conj (form l P) := by
    have := delBar_mul₂ ((hu P).surfaceContDiffAt_of_smoothAt 1) ((he P).surfaceContDiffAt_of_smoothAt 1)
    rw [add_zero] at this
    rw [logDbar, this, delbar_exp (hf P), (div_eq_iff (h₀ P)).1 (congrFun e P)]
    field_simp [h₀]
    ring
  obtain rfl : l' = l := ext_inner_right ℂ fun v => by
    rw [← h.period_eq, ← (isCohomologous_form l l).period_eq]
    simpa only [wedge, map_zero, Pi.zero_apply, neg_zero, mul_zero, zero_sub, int_neg, delBar_const_mul, e'] using
      wedge_add_del (cl_form v 0) (fun P => .inl ((hf P).const_mul (π : ℂ)⁻¹)) (smooth_form₂ l) (cl_form l l).2.1
  exact ⟨_, ha, h⟩

theorem res_eq_zero (hT : T.Finite) {η : S.C → ℂ} (hη : S.IsMeromorphicTensor 1 η) (hhol : ∀ P ∉ T, S.HolAt 1 η P)
    (h : ∀ a, IsTestUnit S T a → unitPeriod S a η = 0) {P : S.C} (hP : P ∈ T) : S.res η P = 0 := by
  classical
  let r (Q) : ℂ := if Q = P then 2 * π * Complex.I else 0
  obtain ⟨f, hfT, hf⟩ := exists_smooth_extension hT (fun Q _ => r Q) fun _ => .const _
  have h₁ := h _ ⟨fun Q => smoothAt_comp (hf Q) analyticAt_cexp, by simp, fun Q hQ => (hfT Q hQ).mono fun R e => by
    simp only [e, r]
    split_ifs <;> simp⟩
  have h₂ := (stokes_poles (a := fun Q => f Q * η Q) hT.toFinset
    (fun Q hQ => ((hf Q).fun_mul (hhol Q (by simpa using hQ)).smoothAt).surfaceContDiffAt_of_smoothAt 1) (fun Q z => r Q * S.rd 1 0 η Q z)
    fun Q hQ => ⟨(MeromorphicAt.const _ _).mul (hη Q), 0, contDiffAt_const, by
      rw [add_zero, ← chartCoeff_const_mul₂]
      exact nhdsWithin_le_nhds (chartCoeff_congr ((hfT Q (by simpa using hQ)).mono fun R e => by simp only [e]))⟩).2
  rw [int_congr (k := fun Q => π * (logDbar S (fun R => Complex.exp (f R)) Q * η Q)), int_const_mul, neg_eq_zero.1 h₁] at h₂
  · simp only [planeResidue_const_mul (hη _)] at h₂
    simpa [r, hP, res] using h₂
  filter_upwards [hT.eventually_cofinite_notMem] with Q hQ
  refine (delBar_mul₂ ((hf Q).surfaceContDiffAt_of_smoothAt 1) ((hhol Q hQ).smoothAt.surfaceContDiffAt_of_smoothAt 1)).trans ?_
  rw [(hhol Q hQ).delBar_eq_zero_of_holAt, logDbar, delbar_exp (hf Q), mul_zero, add_zero]
  field_simp

theorem exists_local_primitive {η : S.C → ℂ} {P : S.C} (hη : S.IsMeromorphicTensorAt 1 η P) (h : S.res η P = 0) :
    ∃ g, S.IsMeromorphicTensorAt 0 g P ∧ ∀ᶠ Q in 𝓝[≠] P, S.del 0 g Q = η Q := by
  obtain ⟨m, hm, e⟩ := exists_primitive hη h
  have h : m =ᶠ[𝓝 (S.pt P)] S.rd 0 0 (m ∘ chartAt ℂ P) P :=
    (basic_tgt P).mono fun z hz => by simp only [chartCoeff_type_zero_zero, Function.comp_apply, basic_chart_loc hz]
  have hg := hm.congr (h.filter_mono nhdsWithin_le_nhds)
  refine ⟨m ∘ chartAt ℂ P, hg, eventually_nhdsNE_of_loc P ?_⟩
  filter_upwards [e, h.deriv.filter_mono nhdsWithin_le_nhds, hg.eventually_analyticAt,
    (basic_tgt P).filter_mono nhdsWithin_le_nhds] with z e h ha hz
  have := (((param_loc P).pull_del hz).trans (dz_eq_deriv_of_holomorphic ha.differentiableAt)).trans (h.symm.trans e)
  simpa [rd, pull, (param_loc P).jac_ne hz] using this

end Harmonic

open Harmonic in
theorem nonempty_hodgeLattice : Nonempty (HodgeLattice S) := by
  choose! l hl h using @exists_harmonic S
  refine ⟨{
    V := Space S
    form := form
    mem_range := fun η => ⟨fun ⟨v, e⟩ => e ▸ holAt_form v, exists_form_eq⟩
    inner_eq := fun v w => (int_conj_mul_form v w).symm
    lattice := periodLattice S
    principal := Harmonic.principal
    harmonic := @l
    harmonic_mem := fun T a ha => hl ha.smooth ha.ne_zero
    exists_unit := fun T hT v hv => (exists_isTestUnit hT hv).imp fun a ⟨ha, h'⟩ =>
      ⟨ha, ext_inner_right ℂ fun u => by rw [← h'.period_eq, (h ha.smooth ha.ne_zero).period_eq]⟩
    period_eq := fun T a ha => (h ha.smooth ha.ne_zero).period_eq
    cup_eq := fun T a b ha hb => ((h ha.smooth ha.ne_zero).wedge_eq (h hb.smooth hb.ne_zero)).trans ?_
    exists_abelMap := fun _ _ => exists_abelMap }⟩
  rw [← inner_conj_symm (@l b), Complex.sub_conj]
  push_cast
  ring

open Harmonic Surf in
theorem exists_del_eq {T : Set S.C} (hT : T.Finite) {η : S.C → ℂ} (hη : S.IsMeromorphicTensor 1 η)
    (hhol : ∀ P ∉ T, S.HolAt 1 η P) (h : ∀ a, IsTestUnit S T a → unitPeriod S a η = 0) :
    ∃ f, S.IsMeromorphicTensor 0 f ∧ S.del 0 f =ᶠ[cofinite] η := by
  classical
  choose! g hg hgη using fun P (hP : P ∈ T) => exists_local_primitive (hη P) (res_eq_zero hT hη hhol h hP)
  obtain ⟨F, hFT, hF⟩ := exists_extension hT g fun P hP => (hg P hP).eventually_holAt.mono fun _ h => h.smoothAt
  have hmer (P) (hP : P ∈ T) := (hg P hP).congr (hFT P hP).symm
  let a (P) := if P ∈ T then 0 else η P - S.del 0 F P
  let b (P) := if P ∈ T then 0 else -S.delBar₂ 0 F P
  have near (P) (hP : P ∈ T) : (∀ᶠ Q in 𝓝 P, a Q = 0) ∧ ∀ᶠ Q in 𝓝 P, b Q = 0 := by
    rw [← eventually_and]
    filter_upwards [eventually_nhdsWithin_iff.1 ((hgη P hP).and (hmer P hP).eventually_holAt),
      (hFT P hP).eventuallyEq_nhds] with Q h e
    by_cases hQ : Q = P
    · simp [a, b, hQ, hP]
    · simp [a, b, del_congr e, (h hQ).1, (h hQ).2.delBar_eq_zero_of_holAt]
  have away (P) (hP : P ∉ T) : ∀ᶠ Q in 𝓝 P, Q ∉ T := hT.isClosed.compl_mem_nhds hP
  have hcl (P) : S.SmoothAt 1 0 a P ∧ S.SmoothAt 0 1 b P ∧ S.delBar₂ 1 a P = S.del 1 b P := by
    by_cases hP : P ∈ T
    · obtain ⟨h₁, h₂⟩ := near P hP
      exact ⟨smoothAt_of_eq_zero h₁, smoothAt_of_eq_zero h₂, by rw [dbar_eq_zero_of_eventually h₁, del_eq_zero h₂]⟩
    have h₁ : (fun Q => η Q - S.del 0 F Q) =ᶠ[𝓝 P] a := (away P hP).mono fun _ h => by simp [a, h]
    have h₂ : (fun Q => -S.delBar₂ 0 F Q) =ᶠ[𝓝 P] b := (away P hP).mono fun _ h => by simp [b, h]
    refine ⟨((hhol P hP).smoothAt.sub (hF P hP).del).congr h₁, (smoothAt_neg (hF P hP).delBar_smoothAt).congr h₂, ?_⟩
    rw [← delBar_congr₂ h₁, ← del_congr h₂, delbar_sub (hhol P hP).smoothAt (hF P hP).del, del_neg,
      del_delBar_eq_laplacian ((hF P hP).surfaceContDiffAt_of_smoothAt 2), (hhol P hP).delBar_eq_zero_of_holAt, zero_sub, lap]
  obtain ⟨v, w, H⟩ := exists_isCohomologous ⟨fun P => (hcl P).1, fun P => (hcl P).2.1, funext fun P => (hcl P).2.2⟩
  have key (P I) (hI : S.Joins P P I) : ⟪dual I, v⟫_ℂ = conj ⟪dual I, w⟫_ℂ := by
    obtain ⟨u, hu, H'⟩ := exists_isTestUnit hT (dual_mem hI)
    rw [inner_conj_symm, ← sub_eq_zero, ← H'.wedge_eq H, wedge_comm, ← wedge_add_del (f := F) H'.1 _ H.1.1 H.1.2.1, ← h u hu]
    · refine congrArg _ (int_congr (hT.eventually_cofinite_notMem.mono fun Q hQ => ?_))
      simp [a, b, hQ, mul_comm]
    refine fun Q => (em' (Q ∈ T)).imp (hF Q) fun hQ => (hu.eq_one Q hQ).eventually_nhds.mono fun R e => ?_
    rw [logDel, logDbar, del_congr e, delBar_congr₂ e]
    simp [del, delBar₂, chartCoeff_type_zero_zero, dz, dzBar]
  obtain rfl : v = w := sub_eq_zero.1 (eq_zero_of_re fun P I hI => by
    rw [inner_sub_right, key P I hI, Complex.sub_re, Complex.conj_re, sub_self])
  obtain rfl : v = 0 := (smul_eq_zero_iff_right Complex.I_ne_zero).1 (eq_zero_of_re fun P I hI => by
    simp [Complex.conj_eq_iff_im.1 (key P I hI).symm])
  obtain ⟨-, f, hf, e₁, e₂⟩ := H
  have e₁ (P) : S.del 0 f P = a P := by simpa using (congrFun e₁ P).symm
  have e₂ (P) : S.delBar₂ 0 f P = b P := by simpa using (congrFun e₂ P).symm
  refine ⟨fun P => F P + f P, fun P => ?_, hT.eventually_cofinite_notMem.mono fun P hP => ?_⟩
  · by_cases hP : P ∈ T
    · exact (hmer P hP).add (holAt_of_delBar_eq_zero ((hf P).surfaceContDiffAt_of_smoothAt 1) (by simpa only [e₂] using (near P hP).2)).merAt
    refine (holAt_of_delBar_eq_zero (((hF P hP).add (hf P)).surfaceContDiffAt_of_smoothAt 1) ((away P hP).mono fun Q hQ => ?_)).merAt
    simp [delBar_add ((hF Q hQ).surfaceContDiffAt_of_smoothAt 1) ((hf Q).surfaceContDiffAt_of_smoothAt 1), e₂, b, hQ]
  · simp [del_add ((hF P hP).surfaceContDiffAt_of_smoothAt 1) ((hf P).surfaceContDiffAt_of_smoothAt 1), e₁, a, hP]

end MainClauses.AnabelianReciprocity.Forms.Prym.Families
