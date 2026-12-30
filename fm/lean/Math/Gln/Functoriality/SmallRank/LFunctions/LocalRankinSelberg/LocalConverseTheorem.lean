import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.WhittakerCompleteness
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.MultiplicityOne
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.Ja
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg Jac
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m k : ℕ} {ψ χ : AddChar (Fv F v) Circle}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {Λ : V →ₗ[ℂ] ℂ} {Λ' : V' →ₗ[ℂ] ℂ}
theorem continuous_whittaker_tilde {W : GG n v → ℂ} (h : Continuous W) : Continuous (tilde W) := by
  rw [show tilde W = fun g => W (Jn n _ * invTranspose g) from funext fun g => by
    rw [tilde, toGL_eq (M := (g⁻¹).valᵀ) (g := invTranspose g) rfl]]
  exact h.comp (continuous_const.mul (Units.continuous_iff.2
    ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩))
theorem psi_half {ρ : Representation ℂ (GG (m + 1) v) V} (y : V) (W : GG m v → ℂ) : PsiJ ψ 0 (Wf ρ Λ y) W =
    QuotientZetaIntegral (1 / 2) fun g => Wf ρ Λ y (emb m.le_succ g) * W g := by
  rw [psi_eq_quotientZetaIntegral_lowerUnipotentIntegral ψ m.le_succ]; congr 1
  · push_cast; ring
  · funext g; simp [IJ_zero_eq_Wf]
theorem functionalEquation_central_value {ρ : Rp (GG (m + 1) v)} {ρ' : Rp (GG m v)} {Λ ε W'} (S : WhittakerFunctionalData ρ.π ψ Λ) (C : Cu ρ.π) (L : LEpsilonFactorsOfLt ρ ρ' ψ 1 1 ε)
    (hW : W' ∈ AutomorphicRepresentationsGL.Wh ρ' ψ⁻¹) (c : Continuous W') (y) :
    intN (fun g => Wf (tρ ρ.π) (tΛ ρ.π Λ) y (emb m.le_succ g) * tilde W' g) =
      centralCharacterNegOne ρ' ^ m * ε (1 / 2) * intN fun g => Wf ρ.π Λ y (emb m.le_succ g) * W' g := by
  have w : partialLongWeylElement₂ (m + 1) m v = 1 := toGL_eq (Matrix.ext fun a b => by
    have := a.2; have := b.2
    simp only [Units.val_one, one_apply, of_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega)
  have := L.2.2 _ (S.wh.2 ⟨y, rfl⟩) _ hW _ _
    (psi_half (ψ := ψ) y W' ▸ quot_one ((((fs_of S C y).cs (S.cont y) m.lt_succ_self).mul c).la _))
    (by
      rw [show m + 1 - m - 1 = 0 by omega, w, rightTranslate_one₃, tilde_Wf, psi_half]
      exact quot_one ((((hasBoundedRootSupport_tilde S C y).cs (S.tilde_whittakerData.cont y) m.lt_succ_self).mul (continuous_whittaker_tilde c)).la _)) (1 / 2)
  simpa [psi_half, QuotientZetaIntegral, show (1 : ℂ) - 2⁻¹ - 2⁻¹ = 0 by ring, E2.normDetPow_zero] using this
variable {ρ : Representation ℂ (GG (m + 1) v) V} {ρ' : Representation ℂ (GG (m + 1) v) V'}
variable (ρ Λ ρ' Λ') in
def WhittakerAgreementSubmodule : Submodule ℂ (V × V') where
  carrier := {p | ∀ g, Wf ρ Λ p.1 (emb m.le_succ g) = Wf ρ' Λ' p.2 (emb m.le_succ g)}
  zero_mem' := by simp [Wf]
  add_mem' := fun a b g => by have := a g; have := b g; simp_all [Wf]
  smul_mem' := fun c _ a g => by have := a g; simp_all [Wf]
theorem SS_stable_under_mirabolic (w : IsWhittakerFunctionalGL ρ ψ Λ) (w' : IsWhittakerFunctionalGL ρ' ψ Λ') {p : GG (m + 1) v} (hp : eA _ _ ᵥ* p.val = eA _ _) :
    ∀ x ∈ WhittakerAgreementSubmodule Λ Λ' ρ ρ', (ρ p x.1, ρ' p x.2) ∈ WhittakerAgreementSubmodule Λ Λ' ρ ρ' := fun x hx g => by
  obtain ⟨g', u, e⟩ := mirabolic_decomposition₂ (p := emb m.le_succ g * p) (by rw [Units.val_mul, ← vecMul_vecMul, eA_vecMul_emb, hp])
  simp only [Wf, ← pi_mul, e]
  exact (wf_uni w (uniT_xk _ _) _ _).trans ((congrArg _ (hx g')).trans (wf_uni w' (uniT_xk _ _) _ _).symm)
theorem whittaker_sub_mem_equivariantSpace (s : Smooth ρ) (s' : Smooth ρ') (w : IsWhittakerFunctionalGL ρ ψ Λ) (w' : IsWhittakerFunctionalGL ρ' ψ Λ') (y y') :
    (fun g => Wf ρ Λ y (emb m.le_succ g) - Wf ρ' Λ' y' (emb m.le_succ g)) ∈ SmoothWhittakerSpace m ψ :=
  ⟨smooth_of_eventually_rightTranslate_eq (((smooth_iff.1 (smooth_comp s _ (emb_cont m.le_succ)) y).and
    (smooth_iff.1 (smooth_comp s' _ (emb_cont m.le_succ)) y')).mono fun j e => funext fun g => by
      have a : ρ (emb _ j) y = y := e.1
      have b : ρ' (emb _ j) y' = y' := e.2
      simp [rt, Wf, a, b]), fun u hu g => by
    simp only [map_mul, wf_uni w (emb_uni _ hu), wf_uni w' (emb_uni _ hu), emb_sup, mul_sub]⟩
theorem iso_of_epsilonFactors_eq {ρ ρ' : Rp (GG (m + 1) v)} {Λ Λ'} (hm : 0 < m) (S : WhittakerFunctionalData ρ.π ψ Λ) (S' : WhittakerFunctionalData ρ'.π ψ Λ') (C : Cu ρ.π) (C' : Cu ρ'.π)
    (h : ∀ 𝔤 : Fam m v, 𝔤.IsSupercuspidalFamily₂ → ∀ z, ∃ (I : Rp (GG m v)) (ε : _), centralCharacterNegOne I ≠ 0 ∧ LEpsilonFactorsOfLt ρ I ψ 1 1 ε ∧ LEpsilonFactorsOfLt ρ' I ψ 1 1 ε ∧
      ∀ l, IsWhittakerFunctionalGL (𝔤.isRightInvariantSpace_inducedFamilySpace z).rep ψ⁻¹ l → ∀ x, Wf (𝔤.isRightInvariantSpace_inducedFamilySpace z).rep l x ∈ AutomorphicRepresentationsGL.Wh I ψ⁻¹) : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' := by
  let A := WhittakerAgreementSubmodule Λ Λ' ρ.π ρ'.π
  let B := WhittakerAgreementSubmodule (tΛ ρ.π Λ) (tΛ ρ'.π Λ') (tρ ρ.π) (tρ ρ'.π)
  have cs := fun y => (fs_of S C y).cs (S.cont y) m.lt_succ_self
  have cs' := fun y => (fs_of S' C' y).cs (S'.cont y) m.lt_succ_self
  have ct := fun y => (hasBoundedRootSupport_tilde S C y).cs (S.tilde_whittakerData.cont y) m.lt_succ_self
  have ct' := fun y => (hasBoundedRootSupport_tilde S' C' y).cs (S'.tilde_whittakerData.cont y) m.lt_succ_self
  have AB : ∀ x ∈ A, tΛ ρ.π Λ x.1 = tΛ ρ'.π Λ' x.2 := fun x hx => by
    have := eq_zero_of_orthogonal_tilde_whittaker_functions S.c ((ct x.1).sub (ct' x.2)) (whittaker_sub_mem_equivariantSpace S.tilde_whittakerData.s S'.tilde_whittakerData.s S.tilde_whittakerData.w S'.tilde_whittakerData.w _ _) fun 𝔤 sc z l hl y => by
      obtain ⟨I, ε, -, a, b, c⟩ := h 𝔤 sc z
      have k := wf_cont (Λ := l) (Pi_admis 𝔤 z).1 y
      simp only [sub_mul]
      rw [integralModUnipotent_sub ((ct _).mul (continuous_whittaker_tilde k)) ((ct' _).mul (continuous_whittaker_tilde k)), functionalEquation_central_value S C a (c l hl y) k,
        functionalEquation_central_value S' C' b (c l hl y) k, funext fun g => congrArg (· * _) (hx g), sub_self]
    simpa [Wf, sub_eq_zero] using this
  have BA : ∀ x ∈ B, Λ x.1 = Λ' x.2 := fun x hx => by
    have := eq_zero_of_orthogonal_whittaker_functions S.c ((cs x.1).sub (cs' x.2)) (whittaker_sub_mem_equivariantSpace S.s S'.s S.w S'.w _ _) fun 𝔤 sc z l hl y => by
      obtain ⟨I, ε, s, a, b, c⟩ := h 𝔤 sc z
      have k := wf_cont (Λ := l) (Pi_admis 𝔤 z).1 y
      simp only [sub_mul]
      rw [integralModUnipotent_sub ((cs _).mul k) ((cs' _).mul k), sub_eq_zero]
      refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero m s) ((mono_lt S m.lt_succ_self a).ne (1 / 2))) ?_
      rw [← functionalEquation_central_value S C a (c l hl y) k, ← functionalEquation_central_value S' C' b (c l hl y) k, funext fun g => congrArg (· * _) (hx g)]
    simpa [Wf, sub_eq_zero] using this
  have e : A = B := le_antisymm (fun x hx g => by
      have := AB _ (SS_stable_under_mirabolic S.w S'.w (eA_vecMul_emb (invTranspose g)) x hx)
      rwa [← inverseTranspose_embed] at this) fun x hx g => by
    have := BA _ (SS_stable_under_mirabolic S.tilde_whittakerData.w S'.tilde_whittakerData.w (eA_vecMul_emb (invTranspose g)) x hx)
    rwa [← inverseTranspose_embed] at this
  obtain ⟨c, hc⟩ := exists_conductor ψ S.c S.c1
  obtain ⟨y1, e1⟩ := S.one
  obtain ⟨y1', e1'⟩ := S'.one
  obtain ⟨y, y', a, b⟩ := kirillov_exists_whittaker_restrict_eq hc S.s S'.s S.w S'.w e1 e1' m m.lt_succ_self
  refine iso_of ⟨S.s, S.i⟩ ⟨S'.s, S'.i⟩ A (gen_GL hm _ (fun a b p q x hx => ?_) (fun p hp => SS_stable_under_mirabolic S.w S'.w hp) fun p hp => ?_)
    (fun x hx => by simpa [Wf] using hx 1) ⟨(y, y'), b, a⟩
  · simpa only [pi_mul] using p _ (q x hx)
  · rw [e]
    refine SS_stable_under_mirabolic S.tilde_whittakerData.w S'.tilde_whittakerData.w (p := invTranspose p) ?_
    show _ ᵥ* (p⁻¹).valᵀ = _
    rw [vecMul_transpose]
    conv_lhs => rw [← hp, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
theorem whittakerFunction_mem_model_of_eq {X : Type} [AddCommGroup X] [Module ℂ X] {A B : Submodule ℂ (GG n v → X)} (e : A = B) (hA : IsRightInvariantSpace A)
    (hB : IsRightInvariantSpace B) {l} (h : IsWhittakerFunctionalGL hB.rep χ l) (x) : Wf hB.rep l x ∈ AutomorphicRepresentationsGL.Wh (AutomorphicComparison.invariantSubrepresentation A hA) χ := by
  subst e; exact ⟨l, h, x, rfl⟩
theorem gen_of {ρ : Rp (GG n v)} (h : BernsteinZelevinskyTheory.IsGenericRepresentation ψ ρ.π) : Generic ρ ψ :=
  let ⟨l, a, b⟩ := h; let ⟨y, hy⟩ := DFunLike.ne_iff.1 a
  ⟨_, ⟨l, b, y, rfl⟩, fun e => hy (by simpa using congrFun e 1)⟩
theorem sc_fin {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {σ : Rp (GLv ι v)} (g : σ.Good) (c : (glD v ι).Cusp σ.π) :
    SC (reindexToFin σ) := ⟨Fintype.card_pos, Lc.good_reidx _ g, fun a ⟨b, hb⟩ y => by
  let e := (Fintype.equivFin ι).symm
  have := (Red.cv_reidx_radGL e σ ((fun x => if x ≤ a then 1 else 0) ∘ e.symm)).trans
    (c _ trivial fun k => by simpa [hb.not_ge] using k (e a) (e b) trivial)
  rw [Function.comp_assoc, e.symm_comp_self] at this
  exact this.ge Submodule.mem_top⟩
theorem sc_gen (hc : Continuous ψ) (h1 : ψ ≠ 1) {σ : Rp (GG n v)} (h : SC σ) : Generic σ ψ :=
  gen_of (BernsteinZelevinskyTheory.w1_cusp hc h1 h.2.1 (Red.cusp_fin h.2.2)).2
end
theorem hen (J : RankinSelbergGammaMultiplicative) : HenniartLocalConverseTheorem := fun x n π π' ψ hn sc sc' G H => by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have gn := sc_gen G.1 G.2 sc
  have gn' := sc_gen G.1 G.2 sc'
  obtain ⟨Λ, S⟩ := exists_whittakerFunctionalData_of_generic G.1 G.2 sc.2.1 gn
  obtain ⟨Λ', S'⟩ := exists_whittakerFunctionalData_of_generic G.1 G.2 sc'.2.1 gn'
  have C := hasTrivialJacquetModules_of_supercuspidal sc.2.2
  have C' := hasTrivialJacquetModules_of_supercuspidal sc'.2.2
  refine iso_of_epsilonFactors_eq (by omega) S S' C C' fun 𝔤 h z => ?_
  let σ := fun i => (AutomorphicComparison.squareIntegrableRep (𝔤.δ i)).tw (z i)
  have g : ∀ i, (σ i).Good := fun i => Lc.good_tw ⟨(𝔤.δ i).smooth, (𝔤.δ i).irr⟩ _
  have c : ∀ i, (glD x.v _).Cusp (σ i).π := fun i μ a b => (coinvariantsKer_congr fun u hu => by
    show (‖u.val.det‖ : ℂ) ^ z i • (𝔤.δ i).π u = (𝔤.δ i).π u
    rw [Rad.det (mem_unipotentRadicalGL.1 hu)]; simp).trans (sq_cusp _ (h i) μ a b)
  have ne : ∀ i, Nonempty (𝔤.β.B i) := fun i => let ⟨a, e⟩ := 𝔤.β.surj i; ⟨⟨a, e⟩⟩
  have s : ∀ i, SC (reindexToFin (σ i)) := fun i => sc_fin (g i) (c i)
  have l : ∀ i, Fintype.card (𝔤.β.B i) < m + 1 := fun i =>
    Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans (Fintype.card_fin m).le)
  have ci := cont_inv G.1
  have i1 := inv_ne_one.2 G.2
  obtain ⟨L, L0, L1⟩ := BernsteinZelevinskyTheory.exists_whittakerFunctional_blockInduced ci i1 g fun i => (BernsteinZelevinskyTheory.w1_cusp ci i1 (g i) (c i)).2
  have U : U1 (parabolicProduct 𝔤.β σ).π ψ⁻¹ L := fun l' h' => BernsteinZelevinskyTheory.whittakerFunctional_blockInduced_unique ci i1 g (fun i => (BernsteinZelevinskyTheory.w1_cusp ci i1 (g i) (c i)).1) L1 h' L0
  obtain ⟨ε, a⟩ := exists_lEpsilonFactorsOfLt_cuspidal (ρ' := parabolicProduct 𝔤.β σ) S C Red.smooth_induced_rep L1 L0 U (sgn_ind g) m.lt_succ_self
  obtain ⟨ε', a'⟩ := exists_lEpsilonFactorsOfLt_cuspidal (ρ' := parabolicProduct 𝔤.β σ) S' C' Red.smooth_induced_rep L1 L0 U (sgn_ind g) m.lt_succ_self
  choose T hT using fun i => exists_whittakerFunctionalData_of_generic ci i1 (s i).2.1 (sc_gen ci i1 (s i))
  choose η b using fun i => exists_lEpsilonFactorsOfLt_cuspidal S C (hT i).s (hT i).w (hT i).ne (u1_of (hT i)) (sgn_ne (s i).2.1) (l i)
  choose η' b' using fun i => exists_lEpsilonFactorsOfLt_cuspidal S' C' (hT i).s (hT i).w (hT i).ne (u1_of (hT i)) (sgn_ne (s i).2.1) (l i)
  have p := (J x m _ 𝔤.β σ π ψ 1 1 ε (fun _ => 1) (fun _ => 1) η (by omega) m.succ_pos G
    (fun i => ⟨g i, sc_gen G.1 G.2 (s i)⟩) sc.2.1 gn).2 (.inl ⟨m.lt_succ_self, a⟩) fun i => .inl ⟨l i, b i⟩
  have p' := (J x m _ 𝔤.β σ π' ψ 1 1 ε' (fun _ => 1) (fun _ => 1) η' (by omega) m.succ_pos G
    (fun i => ⟨g i, sc_gen G.1 G.2 (s i)⟩) sc'.2.1 gn').2 (.inl ⟨m.lt_succ_self, a'⟩) fun i => .inl ⟨l i, b' i⟩
  obtain rfl : η = η' := funext fun i => H _ _ (l i) (s i) _ _ _ _ _ _ (.inl ⟨l i, b i⟩) (.inl ⟨l i, b' i⟩)
  obtain rfl : ε = ε' := funext fun s => by simpa [evq] using (p s).trans (p' s).symm
  exact ⟨_, ε, sgn_ind g, a, a', fun l hl y => whittakerFunction_mem_model_of_eq (A := ParabolicInducedSpace 𝔤.β σ 0) (B := 𝔤.InducedFamilySpace z)
    ((Lc.ind_tw 0).trans (by rw [add_zero]; rfl)) _ _ hl y⟩
end LocalHarmonicAnalysis.Ja
theorem LocalHarmonicAnalysis.henniartLocalConverseTheorem_of_gamma_multiplicativity : AutomorphicRepresentationsGL.RankinSelbergGammaMultiplicative → AutomorphicRepresentationsGL.HenniartLocalConverseTheorem := LocalHarmonicAnalysis.Ja.hen
