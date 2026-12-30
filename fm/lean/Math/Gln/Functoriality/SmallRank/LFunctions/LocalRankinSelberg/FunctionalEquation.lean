import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.CuspidalZetaIntegrals
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InducedEmbeddings
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Ja
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m k : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {Λ : V →ₗ[ℂ] ℂ} {Λ' : V' →ₗ[ℂ] ℂ}
  {ρ : Representation ℂ (GG n v) V} {ρ' : Representation ℂ (GG m v) V'}
theorem wf_cont (h : Smooth ρ) (y) : Continuous (Wf ρ Λ y) := ((orb_lc h y).comp Λ).continuous
theorem wf_uni (h : IsWhittakerFunctionalGL ρ ψ Λ) {u} (hu : UniT u) (y g) : Wf ρ Λ y (u * g) = ψ (supA u.val) * Wf ρ Λ y g := by
  rw [Wf, pi_mul, h u hu]; rfl
theorem f0_cs (S : WhittakerFunctionalData ρ ψ Λ) (f : ∀ y, HasBoundedRootSupport (Wf ρ Λ y)) (hs' : Smooth ρ') (hm : m < n) (x) : HasCompactSupportModN (f0 ρ Λ ρ' Λ' hm.le x) :=
  ((f x.1).cs (S.cont _) hm).mul (wf_cont hs' _)
theorem convergent_rankinSelberg_integrand (S : WhittakerFunctionalData ρ ψ Λ) (f : ∀ y, HasBoundedRootSupport (Wf ρ Λ y)) (hs' : Smooth ρ') (w' : IsWhittakerFunctionalGL ρ' ψ⁻¹ Λ') (hm : m < n) (x) :
    Cv (f0 ρ Λ ρ' Λ' hm.le x) := (f0_cs S f hs' hm x).cv fun u hu g => by
  rw [f0, map_mul, S.uni (emb_uni _ hu), wf_uni w' hu, emb_sup, mul_mul_mul_comm, mul_comm (ψ _ : ℂ), inv_mul_val,
    one_mul]; rfl
theorem cuspidal_zetaIntegrals_lGenerator_one (S : WhittakerFunctionalData ρ ψ Λ) (f : ∀ y, HasBoundedRootSupport (Wf ρ Λ y)) (hs' : Smooth ρ') (w' : IsWhittakerFunctionalGL ρ' ψ⁻¹ Λ') {y1'} (e' : Λ' y1' = 1)
    (hm : m < n) (c) : ∃ x0 a, (Cu ρ → U1 ρ' ψ⁻¹ Λ' → Un (LowerRankLinearRelation ψ ρ ρ' hm).r x0 1) ∧ a ≠ 0 ∧
    (∀ᶠ s in lR, QuotientZetaIntegral c (f0 ρ Λ ρ' Λ' hm.le x0) s = a) ∧
    GeneratesLFactorIdeal v (Set.range fun x => QuotientZetaIntegral c (f0 ρ Λ ρ' Λ' hm.le x)) 1 := by
  obtain ⟨c0, h⟩ := exists_conductor ψ S.c S.c1
  obtain ⟨y1, e⟩ := S.one
  obtain ⟨y0, G, K⟩ := bilinear_eq_zero_of_test_vectors_cuspidal h S.s hs' S.w w' e e' m hm le_rfl
  simp only [emb_self] at G
  obtain ⟨a, a0, ha⟩ := exists_Zt_eventually_const (convergent_rankinSelberg_integrand S f hs' w' hm (y0, y1')) G c
  refine ⟨_, a, fun C U E _ _ τ B u s z x => ?_, a0, ha, lGenerator_one_of_laurent (fun x => (f0_cs S f hs' hm x).la c) a0 ha⟩
  have l : ∀ x1 x2 x3 a b, LowerRankLinearRelation ψ ρ ρ' hm x1 x2 x3 a b 1 → B x1 = a • B x2 + b • B x3 := fun x1 x2 x3 a b r => by
    simpa using s _ _ _ _ _ _ ⟨1, rfl, r⟩
  rw [map_one]
  refine K C (u1_of S) U E τ (mkL (fun y => mkL (fun y' => B (y, y'))
    fun a b p q => l _ _ _ _ _ (.inl ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩))
    fun a b p q => LinearMap.ext fun y' => l _ (_, y') (_, y') _ _ (.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩))
    ⟨u, fun g y y' => ?_, fun w hw => ?_, fun w hw y y' => by simp [eq_one_of_Yk_of_le hw (Nat.le_succ m)],
      fun h => absurd h (lt_irrefl m)⟩ z x.1 x.2
  · simpa [mkL, emb_self] using s _ (y, y') (y, y') _ _ _ ⟨g, rfl, .inr ⟨rfl, rfl, rfl⟩⟩
  · refine isUnipotentTrivialColumns_induction (fun w => ∀ y y', B (ρ w y, y') = (ψ (supA w.val) : ℂ) • B (y, y')) (by simp)
      (fun a b ua ub p q y y' => ?_) (fun p q h t i y y' => ?_) hw
    · rw [pi_mul, p, q, superdiagonalSum_mul ua ub, AddChar.map_add_eq_mul, Circle.coe_mul, mul_smul]
    · simpa using l _ (y, y') (y, y') _ _ (.inl ⟨rfl, .inr (.inr ⟨rfl, p, q, h, t, i, rfl, rfl⟩)⟩)
theorem mem_whittakerModel_iff₂ {ρ : AutomorphicComparison.Rp (GG n v)} {Λ} (w : IsWhittakerFunctionalGL ρ.π ψ Λ) (U : U1 ρ.π ψ Λ) {W} : W ∈ AutomorphicRepresentationsGL.Wh ρ ψ ↔ ∃ y, W = Wf ρ.π Λ y :=
  ⟨fun ⟨l, a, y, e⟩ => let ⟨c, hc⟩ := U l a
    ⟨c • y, e.trans (funext fun g => by simp [hc, Wf])⟩, fun ⟨y, e⟩ => ⟨Λ, w, y, e⟩⟩
theorem hasBoundedRootSupport_tilde (S : WhittakerFunctionalData ρ ψ Λ) (C : Cu ρ) (y) : HasBoundedRootSupport (Wf (tρ ρ) (tΛ ρ Λ) y) := tilde_Wf (ρ := ρ) y ▸ (fs_of S C y).tilde_boundedRootSupport
theorem exists_lEpsilonFactorsOfLt_cuspidal {ρ : AutomorphicComparison.Rp (GG n v)} {ρ' : AutomorphicComparison.Rp (GG m v)} {Λ Λ'} (S : WhittakerFunctionalData ρ.π ψ Λ) (C : Cu ρ.π) (hs' : Smooth ρ'.π)
    (w' : IsWhittakerFunctionalGL ρ'.π ψ⁻¹ Λ') (n' : Λ' ≠ 0) (U' : U1 ρ'.π ψ⁻¹ Λ') (sg : centralCharacterNegOne ρ' ≠ 0) (hm : m < n) :
    ∃ ε, LEpsilonFactorsOfLt ρ ρ' ψ 1 1 ε := by
  obtain ⟨y1, hy⟩ := DFunLike.ne_iff.1 n'
  have e' : Λ' ((Λ' y1)⁻¹ • y1) = 1 := by rw [map_smul]; exact inv_mul_cancel₀ hy
  obtain ⟨x0, a, U, a0, ha, G⟩ := cuspidal_zetaIntegrals_lGenerator_one S (fs_of S C) hs' w' e' hm (((n : ℂ) - m) / 2)
  obtain ⟨-, -, -, -, -, Gd⟩ := cuspidal_zetaIntegrals_lGenerator_one S.tilde_whittakerData (hasBoundedRootSupport_tilde S C) (contragredient_smooth hs') (contragredient_whittaker w')
    (y1' := ρ'.π (Jn m _)⁻¹ ((Λ' y1)⁻¹ • y1)) (by rw [tΛ, LinearMap.comp_apply, Jac.pi_inv', e']) hm (((n : ℂ) - m) / 2)
  have hj : m + (n - m - 1) < n := by omega
  let fd : ρ.Y × ρ'.Y → GG m v → ℂ := fun x g => (selfDualVolume₂ ψ ^ ((n - m - 1) * m) : ℝ) *
    LowerUnipotentIntegral (n - m - 1) (tρ ρ.π) (tΛ ρ.π Λ) hm.le (tρ ρ.π (partialLongWeylElement₂ n m v) x.1) g * Wf (tρ ρ'.π) (tΛ ρ'.π Λ') x.2 g
  have red : ∀ x, ∃ x', fd x = f0 (tρ ρ.π) (tΛ ρ.π Λ) (tρ ρ'.π) (tΛ ρ'.π Λ') hm.le x' := fun x => by
    obtain ⟨z, hz⟩ := (lowerUnipotentIntegral_eq_whittakerFunction S.tilde_whittakerData hm.le hj (tρ ρ.π (partialLongWeylElement₂ n m v) x.1)).1
    exact ⟨(((selfDualVolume₂ ψ ^ ((n - m - 1) * m) : ℝ) : ℂ) • z, x.2), funext fun g => by
      simp only [fd, hz, f0, Wf, map_smul, smul_eq_mul]⟩
  obtain ⟨ε, hε⟩ := fe (c := ((n : ℂ) - m) / 2) one_ne_zero (U C U') (quotientZetaIntegral_satisfies_relations (convergent_rankinSelberg_integrand S (fs_of S C) hs' w' hm) (by
      rintro _ ⟨y, y'⟩ ⟨z, z'⟩ a b g (⟨rfl, ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, p, q, h, t, l, rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl⟩) k
      · simp only at e; simp [f0, Wf, e]; ring
      · simp only at e; simp [f0, Wf, e]; ring
      · simp only [f0, whittakerFunctionOfVector_transvection S hm.le h t l]; ring
      · simp [f0, Wf])) (Pd := 1) (Ψd := fun x => QuotientZetaIntegral _ (fd x))
    (quotientZetaIntegral_satisfies_dual_relations (fun x => let ⟨_, e⟩ := red x; e ▸ convergent_rankinSelberg_integrand S.tilde_whittakerData (hasBoundedRootSupport_tilde S C) (contragredient_smooth hs') (contragredient_whittaker w') hm _) (by
      rintro _ ⟨y, y'⟩ ⟨z, z'⟩ a b g (⟨rfl, ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, p, q, h, t, l, rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl⟩) k
      · simp only at e
        simp only [fd, e, map_add, map_smul, lowerUnipotentIntegral_smul_add_smul S.tilde_whittakerData hm.le hj, inverseTranspose_one₃, mul_one, E2.normDetPow_of_mem_integralGL _ (one_mem _)]; ring
      · simp only at e
        simp only [fd, e, Wf, map_add, map_smul, inverseTranspose_one₃, mul_one, E2.normDetPow_of_mem_integralGL _ (one_mem _), smul_eq_mul]; ring
      · have := p.2
        have := q.2
        have h' : p.val < q.val := h
        simp only [fd]
        rw [tρ_app' (ρ := ρ.π) (WhittakerFunctionals.tv _ _), ← pi_mul, weylElement_mul_inverseTranspose_transvection hm.le, pi_mul, lowerUnipotentIntegral_transvection₂ S.tilde_whittakerData hm _
          (by rw [tailReversal_val]; split_ifs <;> omega) (by rw [tailReversal_val]; split_ifs <;> omega)
          (by rw [Fin.lt_def, tailReversal_val, tailReversal_val]; split_ifs <;> omega), GelfandKazhdan.supA_tv_eq_ite_mul, GelfandKazhdan.supA_tv_eq_ite_mul, AddChar.inv_apply,
          if_congr (show (MirabolicRankinSelberg.sg hm.le p).val = (MirabolicRankinSelberg.sg hm.le q).val + 1 ↔ q.val = p.val + 1 by
            rw [tailReversal_val, tailReversal_val]; split_ifs <;> omega) rfl rfl, mul_neg, neg_neg]
        ring
      · simp only [fd]
        rw [tρ_app' (ρ := ρ.π) (emb _ _), tρ_app' (ρ := ρ'.π) g, inverseTranspose_embed, ← pi_mul, w_emb, pi_mul, IJ_apply_emb,
          show 2 * (((n : ℂ) - m) / 2) - 1 = ((n - m - 1 : ℕ) : ℂ) by
            rw [Nat.cast_sub (by omega), Nat.cast_sub hm.le]; push_cast; ring, ← neg_neg ((n - m - 1 : ℕ) : ℂ),
          ← nd_invT_eq_nd_neg, E2.nd, Complex.cpow_neg, Complex.cpow_natCast]
        simp only [Wf, pi_mul]; push_cast; ring)) a0 ha G
    fun x => let ⟨x', e⟩ := red x; Gd.2.1 _ ⟨x', congrArg _ e.symm⟩
  have sg := pow_ne_zero (n - 1) sg
  refine ⟨fun s => ε s / centralCharacterNegOne ρ' ^ (n - 1), ?_, ?_, fun W hW W' hW' e e' p q s => ?_⟩
  · convert G; ext Ψ
    simp only [S.wh, mem_whittakerModel_iff₂ w' U', Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨by rintro ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, rfl⟩; exact ⟨_, (psi_zero_eq_quotientZetaIntegral ψ hm.le y y').symm⟩,
      by rintro ⟨⟨y, y'⟩, rfl⟩; exact ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, (psi_zero_eq_quotientZetaIntegral ψ hm.le y y').symm⟩⟩
  · convert Gd; ext Ψ
    simp only [S.wh, mem_whittakerModel_iff₂ w' U', Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨by rintro ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, rfl⟩; exact ⟨_, by
        rw [tilde_Wf, tilde_Wf]; exact (psi_zero_eq_quotientZetaIntegral ψ hm.le y y').symm⟩,
      by rintro ⟨⟨y, y'⟩, rfl⟩; exact ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, by
        rw [tilde_Wf, tilde_Wf]; exact (psi_zero_eq_quotientZetaIntegral ψ hm.le y y').symm⟩⟩
  · obtain ⟨y, rfl⟩ := S.wh.1 hW
    obtain ⟨y', rfl⟩ := (mem_whittakerModel_iff₂ w' U').1 hW'
    rw [tilde_Wf, tilde_Wf, rt_Wf_eq_Wf_apply, psi_eq_quotientZetaIntegral_lowerUnipotentIntegral ψ hm.le] at q
    rw [mul_div_cancel₀ _ sg]
    exact hε (y, y') e e' (psi_zero_eq_quotientZetaIntegral ψ hm.le y y' ▸ p) q s
theorem sgn_spec {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv ι v)} {c : ℂ} [Nontrivial ρ.Y]
    (h : ∀ y, ρ.π (GeneralLinearGroup.scalar _ (-1)) y = c • y) : centralCharacterNegOne ρ ≠ 0 := fun z => by
  have : ρ.π (GeneralLinearGroup.scalar _ (-1)) = centralCharacterNegOne ρ • 1 := Classical.epsilon_spec
    (p := fun c : ℂ => ρ.π (GeneralLinearGroup.scalar _ (-1)) = c • 1) ⟨c, by ext x; simpa using h x⟩
  rw [z, zero_smul] at this
  obtain ⟨y, hy⟩ := exists_ne (0 : ρ.Y)
  exact hy (Jac.pi_eq_zero.1 (LinearMap.congr_fun this y))
theorem sgn_ind {β : Blocks n} {π : ∀ i, AutomorphicComparison.Rp (AutomorphicComparison.GLv (β.B i) v)} (g : ∀ i, (π i).Good) : centralCharacterNegOne (parabolicProduct β π) ≠ 0 := by
  have : Nontrivial (parabolicProduct β π).Y := Submodule.nontrivial_iff_ne_bot.2 (Lc.ind_ne g)
  choose c hc using fun i => GelfandKazhdan.schur (admissible_of_smooth_irreducible_GL v _ (g i).1 (g i).2) (g i).2 ((π i).π (GeneralLinearGroup.scalar _ (-1)))
    fun a x => by rw [← pi_mul, ← pi_mul, GeneralLinearGroup.scalar_commute]
  refine sgn_spec (c := ∏ i, c i) fun f => Subtype.ext (funext fun x => ?_)
  have := (Lc.mem_I.1 f.2).2 (fun i => GeneralLinearGroup.scalar _ (-1)) (GeneralLinearGroup.scalar _ (-1)) x
    ⟨fun a b h => by simp [diagonal_apply, show a ≠ b by rintro rfl; exact lt_irrefl _ h],
      fun i a b => by simp [diagonal_apply, Subtype.ext_iff]⟩
  show f.1 (x * _) = (∏ i, c i) • f.1 x
  rw [← GeneralLinearGroup.scalar_commute, this, Lc.act,
    show (fun i => (π i).π (GeneralLinearGroup.scalar _ (-1))) = fun i => c i • (1 : Module.End ℂ (π i).Y) from
      funext fun i => LinearMap.ext fun x => by simpa using hc i x, Lc.map_smul', PiTensorProduct.map_one]
  simp [det_neg]
end LocalHarmonicAnalysis.Ja
