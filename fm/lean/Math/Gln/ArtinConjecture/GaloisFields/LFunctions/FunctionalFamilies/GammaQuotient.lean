import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalComparison.MultiplicityIdentity
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalComparison.ArchimedeanEquality
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FunctionalEquationGammaDivision
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.Par
variable {x : LocalCorrespondence.LF} {m n l : ℕ}

theorem q_cpow_diff (x : LocalCorrespondence.LF) : Differentiable ℂ (fun s : ℂ => (x.q : ℂ) ^ (-s)) :=
  differentiable_neg.const_cpow (.inl (LocalFieldBasicFacts.q_ne x))

theorem differentiable_inverseLFactor₂ (V : WD x n) (Φ : x.W) : Differentiable ℂ (V.WeilDeligneLFactorInv Φ) := by
  rw [show V.WeilDeligneLFactorInv Φ = fun s => _ from funext (ArtinGaloisProofs.e_e22.invLFactor_eq_prod V Φ)]
  exact ArtinGaloisProofs.e_e22.diff_prod (fun l s => 1 - (x.q : ℂ) ^ (-s) * l)
    (fun l => ((q_cpow_diff x).mul_const l).const_sub 1) _

theorem detOn_top (A : Mat n) : detOn A ⊤ = A.det := by
  have h : ∀ a ∈ (⊤ : Submodule ℂ (Fin n → ℂ)), A.mulVecLin a ∈ (⊤ : Submodule ℂ (Fin n → ℂ)) := fun _ _ => trivial
  unfold detOn
  rw [dif_pos h, ← LinearMap.det_conj _ (Submodule.topEquiv : (⊤ : Submodule ℂ (Fin n → ℂ)) ≃ₗ[ℂ] Fin n → ℂ)]
  exact (congrArg LinearMap.det (LinearMap.ext fun v => rfl)).trans (LinearMap.det_toLin' A)

theorem inverse_lFactor_unramified_eq_det (V : WD x n) (hV : V.Unr) (Φ : x.W) (s : ℂ) :
    V.WeilDeligneLFactorInv Φ s = (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).det := by
  have e : V.inertiaInvariantsKerMonodromy = ⊤ := by simp [WD.inertiaInvariantsKerMonodromy, hV.1, hV.2]
  rw [WD.WeilDeligneLFactorInv, e, detOn_top]

theorem inverse_lFactor_eq_of_unramified_trace_eq (hA : ArtinGalois.EL.WDa) (V : WD x n) (U : WD x m) (hV : V.Unr) (hU : U.Unr) (h : V.tr = U.tr)
    (Φ : x.W) (s : ℂ) : V.WeilDeligneLFactorInv Φ s = U.WeilDeligneLFactorInv Φ s := by
  obtain ⟨h, g, hg⟩ := (hA x).1 n m V U h
  subst h
  simp only at hg
  rw [inverse_lFactor_unramified_eq_det V hV, inverse_lFactor_unramified_eq_det U hU]
  have e : (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ) * g.val = g.val * (1 - (x.q : ℂ) ^ (-s) • U.ρ Φ) := by
    rw [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, hg, one_mul, mul_one]
  have e' := congrArg Matrix.det e
  rw [det_mul, det_mul, mul_comm g.val.det] at e'
  exact mul_right_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero e'

theorem tr_dual {V U : WD x n} (h : V.IsDual U) (w : x.W) : U.tr w = V.tr w⁻¹ := by
  obtain ⟨B, -, hB⟩ := h
  have e : B.val * U.ρ w = (V.ρ w⁻¹)ᵀ * B.val := by
    conv_rhs => rw [← hB w]
    rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.transpose_one, one_mul]
  have e' : U.ρ w = (B⁻¹ : GL (Fin n) ℂ).val * ((V.ρ w⁻¹)ᵀ * B.val) := by
    rw [← e, ← mul_assoc, Units.inv_mul, one_mul]
  simp only [WD.tr]
  rw [e', Matrix.trace_mul_comm, mul_assoc, Units.mul_inv, mul_one, Matrix.trace_transpose]

theorem trace_tensor_apply {V : WD x n} {V' : WD x m} {U : WD x l} (h : V.IsTensorProductWD V' U) (w : x.W) : U.tr w = V.tr w * V'.tr w := by
  obtain ⟨hl, t, ht, hw⟩ := h
  have hs : Function.Surjective (TensorProduct.lift t) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← ht, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    exact ⟨a ⊗ₜ b, rfl⟩
  have hd : Module.finrank ℂ (TensorProduct ℂ (Fin n → ℂ) (Fin m → ℂ)) = Module.finrank ℂ (Fin l → ℂ) := by
    simp [hl]
  let T := LinearEquiv.ofBijective (TensorProduct.lift t)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 hs, hs⟩
  have e : (U.ρ w).mulVecLin = T.conj (TensorProduct.map (V.ρ w).mulVecLin (V'.ρ w).mulVecLin) := by
    refine LinearMap.ext fun c => ?_
    obtain ⟨d, rfl⟩ := T.surjective c
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    induction d with
    | zero => simp
    | tmul a b => exact (hw a b).2 w
    | add a b ha hb => simp only [map_add, ha, hb]
  have ht' : ∀ {k : ℕ} (M : Mat k), LinearMap.trace ℂ _ M.mulVecLin = M.trace := fun M => Matrix.trace_toLin'_eq M
  simp only [WD.tr, ← ht']
  rw [e, LinearMap.trace_conj', LinearMap.trace_tensorProduct']

theorem tr_cast {n' : ℕ} (h : n = n') (V : WD x n) : (h ▸ V : WD x n').tr = V.tr := by subst h; rfl

section glob
variable {F : Type} [Field F] [NumberField F]

theorem Dual.tr {φ φ' : Fam F} (h : Dual φ φ') (v : RamanujanSelberg.Pl F) (w : (lf v).W) :
    (φ'.fin v).tr w = (φ.fin v).tr w⁻¹ := by
  obtain ⟨h, hv, -⟩ := h
  rw [tr_dual (hv v), tr_cast]

theorem diff_invLFactorInfinite (φ : Fam F) : Differentiable ℂ (invLFactorInfinite φ) := by
  unfold invLFactorInfinite
  refine Differentiable.fun_finsetProd fun w _ => ?_
  by_cases h : w.IsReal
  · simpa only [dif_pos h] using ArtinGaloisProofs.e_e22.differentiable_invLFactorReal (φ.re w h)
  · simpa only [dif_neg h] using ArtinGaloisProofs.e_e22.differentiable_invLFactorComplex (φ.co w (InfinitePlace.not_isReal_iff_isComplex.1 h))

theorem diff_den (Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W) (S : Finset (RamanujanSelberg.Pl F)) (φ : Fam F) :
    Differentiable ℂ (den Φ S φ) := by
  have h1 : Differentiable ℂ (fun s : ℂ => 1 - s) := differentiable_id.const_sub 1
  exact (Differentiable.fun_finsetProd fun v _ => (differentiable_inverseLFactor₂ (φ.fin v) (Φ v)).comp h1).mul ((diff_invLFactorInfinite φ).comp h1)

theorem diff_num {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hP : ArtinGalois.DeligneLocalConstants.Loc) (hL : IsLocalLanglandsData a ε r)
    (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)) (Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W) (hΦ : IsGeometricFrobeniusFamily Φ) (S : Finset (RamanujanSelberg.Pl F))
    (φ : Fam F) : Differentiable ℂ (num ε D Φ S φ) := by
  refine (Differentiable.fun_finsetProd fun v _ => ?_).mul ((diff_invLFactorInfinite φ).const_mul _)
  obtain ⟨⟨b, f, -, hb⟩, -⟩ := hP.2.1 a ε r hL (lf v) (D v) _ (φ.fin v) (Φ v) (hΦ v)
  refine Differentiable.mul ?_ (differentiable_inverseLFactor₂ _ _)
  rw [funext hb]
  exact ((differentiable_id.const_mul _).neg.const_cpow (.inl (LocalFieldBasicFacts.q_ne _))).const_mul b

theorem partialLFunction_eq_and_ne_zero_of_re_large {Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W} {S : Finset (RamanujanSelberg.Pl F)} {φ ψ : Fam F} {Λ Γ : ℂ → ℂ}
    (he : ∀ v ∉ S, ∀ s, (φ.fin v).WeilDeligneLFactorInv (Φ v) s = (ψ.fin v).WeilDeligneLFactorInv (Φ v) s)
    (h1 : IsPartialLFunction₃ Φ S φ Λ) (h2 : IsPartialLFunction₃ Φ S ψ Γ) : ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → Λ s = Γ s ∧ Λ s ≠ 0 := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  refine ⟨max a b, fun s hs => ⟨?_, (ha s ((le_max_left a b).trans_lt hs)).2⟩⟩
  have e : (fun v : {v // v ∉ S} => ((φ.fin v.1).WeilDeligneLFactorInv (Φ v.1) s)⁻¹) =
      fun v : {v // v ∉ S} => ((ψ.fin v.1).WeilDeligneLFactorInv (Φ v.1) s)⁻¹ := funext fun v => by rw [he v.1 v.2]
  exact (e ▸ (ha s ((le_max_left a b).trans_lt hs)).1).unique (hb s ((le_max_right a b).trans_lt hs)).1

theorem spread {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) {x₀ : ℝ} (z : ℂ) :
    ((∀ s : ℂ, x₀ < s.re → f s = 0) → ∀ᶠ s in 𝓝[≠] z, f s = 0) ∧
    ((∀ s : ℂ, x₀ < s.re → f s ≠ 0) → ∀ᶠ s in 𝓝[≠] z, f s ≠ 0) := by
  have hop : {s : ℂ | x₀ < s.re} ∈ 𝓝[≠] ((x₀ + 1 : ℝ) : ℂ) :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))
  have key := MeromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall hf (isConnected_univ)
  constructor
  · intro h
    have h0 : meromorphicOrderAt f ((x₀ + 1 : ℝ) : ℂ) = ⊤ :=
      meromorphicOrderAt_eq_top_iff.2 (eventually_of_mem hop h)
    refine meromorphicOrderAt_eq_top_iff.1 ?_
    by_contra hz
    exact key.1 ⟨⟨z, trivial⟩, hz⟩ ⟨_, trivial⟩ h0
  · intro h
    have h0 : meromorphicOrderAt f ((x₀ + 1 : ℝ) : ℂ) ≠ ⊤ :=
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf _ trivial)).2 (eventually_of_mem hop h)
    exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf _ trivial)).1
      (key.1 ⟨⟨_, trivial⟩, h0⟩ ⟨z, trivial⟩)

theorem refl_punct : Tendsto (fun s : ℂ => 1 - s) (𝓝[≠] 0) (𝓝[≠] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact ((continuous_const.sub continuous_id).tendsto' (0 : ℂ) 1 (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simpa using hs

theorem divide {x₀ y₀ : ℝ} {Λ Λ' Γ Γ' A B A' B' : ℂ → ℂ} (hΛ : MeromorphicOn Λ Set.univ)
    (hΛ' : MeromorphicOn Λ' Set.univ) (hΓ : MeromorphicOn Γ Set.univ) (hΓ' : MeromorphicOn Γ' Set.univ)
    (h : ∀ s : ℂ, x₀ < s.re → Λ s = Γ s ∧ Λ s ≠ 0) (h' : ∀ s : ℂ, y₀ < s.re → Λ' s = Γ' s ∧ Λ' s ≠ 0)
    (dA : Differentiable ℂ A) (dB : Differentiable ℂ B) (dA' : Differentiable ℂ A') (dB' : Differentiable ℂ B')
    (e : ∀ᶠ s in codiscrete ℂ, Λ s * B s = A s * Λ' (1 - s))
    (e' : ∀ᶠ s in codiscrete ℂ, Γ s * B' s = A' s * Γ' (1 - s)) : ∀ s, A s * B' s = A' s * B s := by
  have e1 := (spread (hΛ.sub hΓ) 0).1 fun s hs => sub_eq_zero.2 (h s hs).1
  have e2 := refl_punct.eventually ((spread (hΛ'.sub hΓ') 1).1 fun s hs => sub_eq_zero.2 (h' s hs).1)
  have n1 := (spread hΛ 0).2 fun s hs => (h s hs).2
  have n2 := refl_punct.eventually ((spread hΛ' 1).2 fun s hs => (h' s hs).2)
  have le : 𝓝[≠] (0 : ℂ) ≤ codiscrete ℂ := fun t ht => by
    simpa using mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 ht 0 trivial
  have ev : ∀ᶠ s in 𝓝[≠] (0 : ℂ), A s * B' s = A' s * B s := by
    filter_upwards [e1, e2, n1, n2, le e, le e'] with s h1 h2 h3 h4 h5 h6
    simp only [Pi.sub_apply, sub_eq_zero] at h1 h2
    rw [← h1, ← h2] at h6
    apply mul_left_cancel₀ (mul_ne_zero h3 h4)
    linear_combination (A s * Λ' (1 - s)) * h6 - (A' s * Λ' (1 - s)) * h5
  intro s
  exact congrFun (AnalyticOnNhd.eq_of_frequently_eq (𝕜 := ℂ) (z₀ := 0)
    (fun z _ => (dA.mul dB').analyticAt z) (fun z _ => (dA'.mul dB).analyticAt z) ev.frequently) s

theorem funGam (hP : ArtinGalois.DeligneLocalConstants.Loc) (hA : ArtinGalois.EL.WDa) : ArtinGalois.E.FunGam := by
  intro a ε r hL F _ _ φ ψ hn hφ hψ _ χ c φ₁ φ₂ ψ₁ ψ₂ D Φ hχ hc t1 d1 t2 d2 hD hΦ
  have hbad : ∀ᶠ v in cofinite, ((φ.fin v).tr = (ψ.fin v).tr ∧ ((φ₁.fin v).Unr ∧ (ψ₁.fin v).Unr)) ∧
      ((φ₂.fin v).Unr ∧ (ψ₂.fin v).Unr) :=
    (hn.and (φ₁.unr.and ψ₁.unr)).and (φ₂.unr.and ψ₂.unr)
  rw [eventually_cofinite] at hbad
  filter_upwards [hφ φ₁ ⟨χ, c, hχ, hc, t1⟩ D Φ φ₂ hD hΦ d1, hψ ψ₁ ⟨χ, c, hχ, hc, t2⟩ D Φ ψ₂ hD hΦ d2,
    eventually_ge_atTop hbad.toFinset] with S ⟨Λ, Λ', mΛ, mΛ', iΛ, iΛ', eΛ⟩ ⟨Γ, Γ', mΓ, mΓ', iΓ, iΓ', eΓ⟩ hS
  have good : ∀ v ∉ S, ((φ.fin v).tr = (ψ.fin v).tr ∧ ((φ₁.fin v).Unr ∧ (ψ₁.fin v).Unr)) ∧
      ((φ₂.fin v).Unr ∧ (ψ₂.fin v).Unr) :=
    fun v hv => by_contra fun hb => hv (hS (hbad.mem_toFinset.2 hb))
  have te : ∀ v ∉ S, (φ₁.fin v).tr = (ψ₁.fin v).tr := fun v hv => funext fun w => by
    rw [trace_tensor_apply (t1.1 v), trace_tensor_apply (t2.1 v), (good v hv).1.1]
  have l1 : ∀ v ∉ S, ∀ s, (φ₁.fin v).WeilDeligneLFactorInv (Φ v) s = (ψ₁.fin v).WeilDeligneLFactorInv (Φ v) s := fun v hv =>
    inverse_lFactor_eq_of_unramified_trace_eq hA _ _ (good v hv).1.2.1 (good v hv).1.2.2 (te v hv) _
  have l2 : ∀ v ∉ S, ∀ s, (φ₂.fin v).WeilDeligneLFactorInv (Φ v) s = (ψ₂.fin v).WeilDeligneLFactorInv (Φ v) s := fun v hv =>
    inverse_lFactor_eq_of_unramified_trace_eq hA _ _ (good v hv).2.1 (good v hv).2.2
      (funext fun w => by rw [Dual.tr d1, Dual.tr d2, te v hv]) _
  obtain ⟨x₀, hx⟩ := partialLFunction_eq_and_ne_zero_of_re_large l1 iΛ iΓ
  obtain ⟨y₀, hy⟩ := partialLFunction_eq_and_ne_zero_of_re_large l2 iΛ' iΓ'
  exact divide mΛ mΛ' mΓ mΓ' hx hy (diff_num hP hL D Φ hΦ S φ₁) (diff_den Φ S φ₂) (diff_num hP hL D Φ hΦ S ψ₁)
    (diff_den Φ S ψ₂) eΛ eΓ

end glob
end ArtinGaloisProofs.FunctionalEquationGammaDivision

theorem ArtinGalois.LocalConstantReductions.nFunGam_holds : ArtinGalois.LocalConstantReductions.NFunGam := fun hP hLLC =>
  ArtinGaloisProofs.FunctionalEquationGammaDivision.funGam hP (ArtinGalois.EL.weilRepFirstReduction_holds hLLC)
end
