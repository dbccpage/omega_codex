import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.FourierExpansion
import Gln.GaussianModel.FiniteCovers.CuspForms.Classical.UpperHalfPlane

open NumberField Filter Complex CongruenceSubgroup MeasureTheory
open UpperHalfPlane hiding I
open Maass.Automorphic
open Maass.Automorphic.Series hiding co
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold Topology

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
namespace NewformCuspCoefficients
open Four
variable {κ : ArchimedeanType} {f : ℍ → ℂ} {N : ℕ}

lemma fix_slash (H : Fix κ (Gamma N) f) (γ : SL(2, ℤ)) : Fix κ (Gamma N) (f ∣[κ.k] γ) := fun δ hδ => by
  rw [← SlashAction.slash_mul, show γ * δ = γ * δ * γ⁻¹ * γ by group, SlashAction.slash_mul, H _ ((Gamma_normal N).conj_mem _ hδ _)]
lemma per (hN : 0 < N) (H : Fix κ (Gamma N) f) : act κ (act κ f (dg N 1)) (up 1) = act κ f (dg N 1) := by
  rw [← zq_T_eq_up_one, act_ratCastSL_eq_slash, act_slash κ f (δ := sl 1 N 0 1 (by simp)) (by simpa using hN.ne') (by simp [zq_T_eq_up_one, zq_sl_eq_matrix, dg, up]), H _ (by simp)]
lemma expands (hN : 0 < N) (h : f ∈ V κ) (H : Fix κ (Gamma N) f) (γ : SL(2, ℤ)) :
    Expands κ (act κ (f ∣[κ.k] γ) (dg N 1)) (co κ (act κ (f ∣[κ.k] γ) (dg N 1))) :=
  expands_co (Space.act_mem κ (by simpa using hN.ne') (Space.slash_mem κ γ h)) (per hN (fix_slash H γ))
lemma norm_slash (γ : SL(2, ℤ)) (z : ℍ) : ‖F κ (f ∣[κ.k] γ) z‖ = ‖F κ f (γ • z)‖ := by
  rw [norm_F, norm_F, ← act_ratCastSL_eq_slash, Space.norm_act κ (by simp), gl_ratCastSL]; rfl
lemma le_slash {C : ℝ} (H : IsWeightedBoundedBy κ f C) (γ : SL(2, ℤ)) : IsWeightedBoundedBy κ (f ∣[κ.k] γ) C := act_ratCastSL_eq_slash κ f γ ▸ Space.le_act κ (by simp) H
lemma fix_of {χ : DirichletCharacter ℂ N} (H : ∀ γ ∈ Gamma0 N, f ∣[κ.k] γ = χ (γ 1 1) • f) : Fix κ (Gamma1 N) f := fun γ hγ => by
  rw [H γ (Gamma1_in_Gamma0 N hγ), ((Gamma1_mem N γ).1 hγ).2.1, map_one, one_smul]
lemma fix_of' {χ : DirichletCharacter ℂ N} (H : ∀ γ ∈ Gamma0 N, f ∣[κ.k] γ = χ (γ 1 1) • f) : Fix κ (Gamma N) f := fun γ hγ =>
  fix_of H γ (by simp_all [Gamma1_mem, Gamma_mem])

lemma form_iff (hN : 0 < N) (χ : DirichletCharacter ℂ N) : IsForm κ χ f ↔ f ∈ V κ ∧ ∀ γ ∈ Gamma0 N, f ∣[κ.k] γ = χ (γ 1 1) • f := by
  have : NeZero N := ⟨hN.ne'⟩
  refine ⟨fun H => ⟨(Space.inV_iff κ).2 (and_assoc.1 ⟨?_, N, hN, fix_of' fun _ => H.slash⟩), fun _ => H.slash⟩, fun ⟨h, H⟩ => ?_⟩
  · cases κ with
    | hol w =>
      obtain ⟨⟨g, rfl⟩, -⟩ := H
      exact ⟨g.holo', FiniteCoverTheory.Rational.cusp_bounded g⟩
    | maass t => exact ⟨⟨H.1, H.2⟩, by simpa [IsWeightedBoundedBy, ArchimedeanType.k] using FiniteCoverTheory.Rational.maass_bounded H⟩
  obtain ⟨h1, ⟨C, h2⟩, -⟩ := (Space.inV_iff κ).1 h
  cases κ with
  | hol w =>
    refine ⟨⟨⟨⟨f, ?_⟩, h1, fun hc => ?_⟩, rfl⟩, fun γ hγ z => ?_⟩
    · rintro _ ⟨γ, hγ, rfl⟩
      exact fix_of H γ hγ
    · rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (by rintro _ ⟨γ, -, rfl⟩; exact ⟨γ, rfl⟩))]
      exact fun γ _ => zero_at (le_slash h2 γ)
    · exact_mod_cast (slash_iff f γ _).1 (H γ hγ) z
  | maass t =>
    refine ⟨h1.1, h1.2, fun γ hγ z => by simpa [ArchimedeanType.k] using (slash_iff f γ _).1 (H γ hγ) z,
      fun γ => ⟨0, .of_bound C (.of_forall fun z => by simpa [ArchimedeanType.k] using h2 (γ • z))⟩, fun γ z => ?_⟩
    have e := expands hN h (fix_of' H) γ
    have N0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hy := div_pos z.im_pos N0
    have s := co_of_hasSum (c := fun n => co _ _ n * (ArchimedeanType.maass t).W (|(n : ℝ)| * (z.im / N)) * ex (n * (z.re / N)))
      (fun x => by simpa only [mul_add, ex_add, ← mul_assoc] using (expands_iff.1 e).2.2 (z.re / N + x) _ hy) 0
    simp only [e.1, zero_mul, Series.co, Int.cast_zero, neg_zero, ex_zero, one_mul, F_dil hN hy, mul_add, mul_div_cancel₀ _ N0.ne'] at s
    have := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun x : ℝ => f (γ • (x +ᵥ z))) (N : ℝ)
    rw [mul_zero, mul_one] at this
    rw [← this, smul_eq_zero_of_right]
    rw [← s]; congr 1; ext x
    rw [add_comm, ← vadd_pt, pt_re_im]
    simp [F, ArchimedeanType.k, ModularForm.SL_slash_apply]

variable (κ N) in
def S : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | f ∈ V κ ∧ Fix κ (Gamma N) f}
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun γ hγ => by rw [SlashAction.add_slash, h.2 γ hγ, h'.2 γ hγ]⟩
  zero_mem' := ⟨zero_mem _, fun γ _ => SlashAction.zero_slash ..⟩
  smul_mem' c f h := ⟨Submodule.smul_mem _ c h.1, fun γ hγ => by rw [ModularForm.SL_smul_slash, h.2 γ hγ]⟩
def T (hN : 0 < N) (s : Finset ℤ) : S κ N →ₗ[ℂ] ((SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N) × s → ℂ) where
  toFun f i := co κ (act κ (f.1 ∣[κ.k] i.1.out⁻¹) (dg N 1)) i.2
  map_add' f g := by
    ext i
    rw [Submodule.coe_add, SlashAction.add_slash, act_add, co_eq (add (expands hN f.2.1 f.2.2 _) (expands hN g.2.1 g.2.2 _))]; rfl
  map_smul' c f := by
    ext i
    rw [Submodule.coe_smul, ModularForm.SL_smul_slash, act_smul _ _ _ (by simpa using hN), co_eq (smul (expands hN f.2.1 f.2.2 _) c)]; rfl

lemma finite (hN : 0 < N) : FiniteDimensional ℂ (S κ N) := by
  have : NeZero N := ⟨hN.ne'⟩
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨A, A0, hA⟩ := bound κ
  obtain ⟨B, hB⟩ := (s_bessel κ).2.1
  have B0 : 0 ≤ B := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hB 1 one_pos)) (Real.exp_pos _)
  have su := (summable_exp (y := 1 / 2 / N) (by positivity)).mul_left (A * B)
  obtain ⟨s, hs⟩ := ((tendsto_tsum_compl_atTop_zero fun n : ℤ => A * B * Real.exp (-(|(n : ℝ)| * (1 / 2 / N)))).eventually_le_const one_half_pos).exists
  refine .of_injective (T hN s) ((injective_iff_map_eq_zero _).2 fun ⟨f, h, H⟩ hT => ?_)
  have half (C : ℝ) (hC : IsWeightedBoundedBy κ f C) : IsWeightedBoundedBy κ f (C / 2) := fun z => by
    have C0 : 0 ≤ C := le_trans (by positivity) (hC z)
    obtain ⟨γ, hγ⟩ := ModularGroup.exists_one_half_le_im_smul z
    obtain ⟨δ, hδ⟩ := QuotientGroup.mk_out_eq_mul (Gamma N) γ
    have z0 (n : ℤ) (hn : n ∈ s) := congrFun hT (γ, ⟨n, hn⟩)
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, hδ, mul_inv_rev, SlashAction.slash_mul, H _ (inv_mem δ.2), Pi.zero_apply] at z0
    obtain ⟨e0, -, e⟩ := expands_iff.1 (expands hN h H γ⁻¹)
    have b n := hA _ _ C n e e0 (Space.le_act κ (by simpa using hN.ne') (le_slash hC _))
    have hy := div_pos (γ • z).im_pos N0
    have e' := e ((γ • z).re / N) _ hy
    rw [F_dil hN hy, mul_div_cancel₀ _ N0.ne', mul_div_cancel₀ _ N0.ne', pt_re_im,
      ← hasSum_subtype_iff_of_support_subset (s := {n | n ∉ s}) fun n hn hn' => hn (by simp [z0 n hn'])] at e'
    have := e'.norm_le_of_bounded ((su.subtype _).hasSum.mul_left C) fun n => by
      by_cases hn : n.1 = 0
      · simp only [Function.comp, hn, e0, zero_mul, norm_zero]; positivity
      simp only [Function.comp, norm_mul, norm_ex, mul_one, norm_real, Real.norm_eq_abs]
      refine (mul_le_mul (b n) (hB _ (by positivity)) (abs_nonneg _) (by positivity)).trans ?_
      rw [mul_comm A, mul_assoc, ← mul_assoc A]
      gcongr
    rw [norm_slash, inv_smul_smul, norm_F] at this
    exact this.trans ((mul_le_mul_of_nonneg_left hs C0).trans_eq (by ring))
  obtain ⟨-, ⟨C, hC⟩, -⟩ := (Space.inV_iff κ).1 h
  have l : IsWeightedBoundedBy κ f (⨆ z, ‖f z‖ * √z.im ^ κ.k) := le_ciSup ⟨C, Set.forall_mem_range.2 hC⟩
  have := ciSup_le (half _ l)
  ext z
  have p := zpow_pos (Real.sqrt_pos.2 z.im_pos) κ.k
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left (by linarith [l z]) p)
end NewformCuspCoefficients

theorem formSpaceCharacterization : ∀ κ, FormSpaceCharacterization₂ κ := fun κ N hN =>
  ⟨fun χ _ => NewformCuspCoefficients.form_iff hN χ, show FiniteDimensional ℂ (Submodule.span ℂ (NewformCuspCoefficients.S κ N : Set (ℍ → ℂ))) by rw [Submodule.span_eq]; exact NewformCuspCoefficients.finite hN⟩

end GeneralLinearForms.ClassicalNewforms
