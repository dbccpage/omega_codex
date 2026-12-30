import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.EulerFactorOrders
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg MeasureTheory Polynomial
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top Maass.Further.Relation GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.FunctionalEquationLevel GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.WhittakerRays (HasRationalZetaIntegral)
variable {p : ℕ} {H : ℂ → ℂ} {s : ℂ} {n : ℤ}

theorem ord_entire (dH : Differentiable ℂ H) {x : ℂ} (h : H x ≠ 0) (s : ℂ) : ∃ n, HasOrder H s n := by
  have m : Meromorphic H := fun z => (dH.analyticAt z).meromorphicAt
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 fun t : meromorphicOrderAt H s = ⊤ => by
    simpa [(HasOrder.zero (dH.analyticAt x) h).eq] using order_eq_top m t x
  exact ⟨n, m s, hn.symm⟩

theorem ord_conj (h : HasOrder H (1 - conj s) n) : HasOrder (fun z => conj (H (conj (1 - z)))) s n := by
  obtain ⟨g, hg, g0, e⟩ := (meromorphicOrderAt_eq_int_iff h.meromorphic).1 h.eq
  have c : ContinuousAt (fun z : ℂ => conj (1 - z)) s := by fun_prop
  rw [show 1 - conj s = conj (1 - s) by simp] at hg g0 e
  have a : AnalyticAt ℂ (fun z => (-1) ^ n * conj (g (conj (1 - z)))) s := analyticAt_const.mul <|
    analyticAt_iff_eventually_differentiableAt.2 <| (c.eventually (analyticAt_iff_eventually_differentiableAt.1 hg)).mono fun z hz =>
      DifferentiableAt.comp (g := conj ∘ g ∘ conj) (f := fun z : ℂ => 1 - z) z (by simpa using hz.conj_conj) (by fun_prop)
  have e' : ∀ᶠ z in 𝓝[≠] s, conj (H (conj (1 - z))) = (z - s) ^ n • ((-1) ^ n * conj (g (conj (1 - z)))) :=
    ((c.continuousWithinAt.tendsto_nhdsWithin (t := {conj (1 - s)}ᶜ) fun z (hz : z ∈ ({s}ᶜ : Set ℂ)) x => hz (sub_right_injective (star_injective x))).eventually e).mono fun z hz => by
      rw [hz, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_zpow, map_mul, map_zpow₀]
      simp
  have m : MeromorphicAt (fun z => conj (H (conj (1 - z)))) s :=
    (((MeromorphicAt.id s).sub (.const s s)).zpow n).smul a.meromorphicAt |>.congr (EventuallyEq.symm e')
  exact ⟨m, (meromorphicOrderAt_eq_int_iff m).2 ⟨_, a, mul_ne_zero (zpow_ne_zero _ (by simp)) (by simpa using g0), e'⟩⟩

def Reg (p : ℕ) (F : ℂ → ℂ) : Prop := ∀ s, ∀ᶠ m : ℤ in cofinite, HasOrder F (point p s m) 0

theorem Reg.mul {F G : ℂ → ℂ} (h : Reg p F) (g : Reg p G) : Reg p fun z => F z * G z :=
  fun s => ((h s).and (g s)).mono fun _ x => x.1.mul x.2

theorem Reg.of (hp : p.Prime) (dH : Differentiable ℂ H) (y : ℝ) (h : ∀ z, H z = 0 → z.im = y) : Reg p H :=
  fun s => (eventually_im_ne hp s y).mono fun _ x => .zero (dH.analyticAt _) (mt (h _) x)

theorem Reg.prod {ι : Type} {F : ι → ℂ → ℂ} (h : ∀ i, Reg p (F i)) (T : Multiset ι) : Reg p fun z => (T.map (F · z)).prod := by
  induction T using Multiset.induction_on with
  | empty => exact fun _ => .of_forall fun _ => by simpa using ord_const one_ne_zero
  | cons a T ih => simpa using (h a).mul ih

theorem im_eq_zero_of_iL_eq_zero {x : CharacterEntry} (h : iL ℝ x = 0) : x.2.im = 0 := by
  simp only [iL, dd, Module.finrank_self, ite_true, inv_eq_zero, Gammaℝ_eq_zero_iff] at h
  obtain ⟨n, h⟩ := h
  simpa using congrArg im h

theorem differentiable_inv_realLFactor (i : ℤ) : Differentiable ℂ fun z => iL ℝ (i, z) := by
  simp only [iL, dd, Module.finrank_self, ite_true]
  exact differentiable_Gammaℝ_inv.comp (by fun_prop)

theorem regular_realFactor_left (hp : p.Prime) (L : Multiset CharacterEntry) : Reg p (GaussianGammaProductLeft ℝ L) := Reg.prod (F := fun (x : CharacterEntry) s => exp ((s + x.2) ^ 2) * iL ℝ (x.1, s + x.2)) (fun x => .of hp
  (.mul (by fun_prop) ((differentiable_inv_realLFactor x.1).comp (f := (· + x.2)) (by fun_prop))) (-x.2.im) fun z h => by
    simpa [eq_neg_iff_add_eq_zero] using im_eq_zero_of_iL_eq_zero ((mul_eq_zero.1 h).resolve_left (exp_ne_zero _))) L

theorem regular_realFactor_right (hp : p.Prime) (L : Multiset CharacterEntry) : Reg p (GaussianGammaProductRight ℝ L) := Reg.prod (F := fun (x : CharacterEntry) s => exp ((s + x.2) ^ 2) * iR ℝ (x.1, s + x.2)) (fun x => .of hp
  (.mul (by fun_prop) (((differentiable_inv_realLFactor (-x.1)).comp (f := fun z => 1 - (z + x.2)) (by fun_prop)).const_mul (I ^ (-(wt ℝ x.1 : ℤ))))) (-x.2.im) fun z h => by
    have := im_eq_zero_of_iL_eq_zero ((mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (exp_ne_zero _))).resolve_left (zpow_ne_zero _ I_ne_zero))
    simp at this
    linarith) L

theorem order_eulerProduct_eq_rootMultiplicity (p : Nat.Primes) {S : Finset (Pl ℚ)} {v : Pl ℚ} (hv : v ∈ S) (hq : q v = (p : ℕ)) {P : Pl ℚ → ℂ[X]} (hP : ∀ w, P w ≠ 0) (s : ℂ) :
    ∀ᶠ m : ℤ in cofinite, HasOrder (pe S P) (point p s m) ((P v).rootMultiplicity (((p : ℕ) : ℂ) ^ (-s))) := by
  obtain ⟨e, he⟩ := rational_places_aux_one
  have h : ∀ w, q w = (e.symm w : ℕ) := fun w => by rw [← (he _).1, e.apply_symm_apply, q]
  obtain rfl : e.symm v = p := Subtype.ext (by exact_mod_cast (h v).symm.trans hq)
  refine ((eventually_all_finset S).2 fun w _ => ord_poly_point (e.symm v).2 (e.symm w).2 (hP w) s).mono fun m hm => ?_
  convert HasOrder.prod hm using 1
  · funext z; simp [pe, qs, h]
  · rw [Finset.sum_eq_single_of_mem v hv fun w _ x => ite_eq_right fun y => x (e.symm.injective (Subtype.ext y)), ite_eq_left rfl]

theorem s_refl : St_refl := by
  intro _ f S a p v hv o hf hq ho
  have hp := p.2
  obtain ⟨H, u, m, dH, pf⟩ := s_StandardEntire_St_ent.1 ℚ S a ⟨f, hf⟩
  obtain ⟨μ, hμ⟩ := s_ArchimedeanParameters_St_sd.1
  obtain ⟨A, -⟩ := s_ArchimedeanParameters_St_arR ℚ
  obtain ⟨B, hB⟩ := functional_equation_level_holds ℚ μ A hμ
  obtain ⟨M, 𝒰, -, hCS, hne, -⟩ := s_ArchimedeanParameters_St_cs ℚ f S a hf
  obtain ⟨L, hL, -⟩ := archimedean_models_model_statement ℚ ℝ μ (ℚ →+* ℂ) A 1 f M 𝒰 hμ (Or.inl rfl) hCS hne
  have hE : Eigen f := S.eventually_cofinite_notMem.mono fun v hv => ⟨a v, hf v hv⟩
  choose μ' hμ' using fun v : Pl ℚ => (s_GodementJacquet_St_lcF ℚ v).2.1
  obtain ⟨φ, hφ⟩ := s_LocalZetaFunction_eigenformClassNonempty ℚ f hE
  have loc : ∀ w, ∃ c P Q, HasScalarZetaCoefficients w (μ' w) f c ∧ Rep w f.n c P Q ∧ P ≠ 0 ∧ (w = v → ∀ z ≠ 0, o z = (Q.rootMultiplicity z⁻¹ : ℤ) - P.rootMultiplicity z⁻¹) := fun w => by
    obtain ⟨o', ho', e⟩ : ∃ o', HasRationalZetaIntegral w f o' ∧ (w = v → o' = o) :=
      (em (w = v)).elim (fun e => ⟨o, e ▸ ho, fun _ => rfl⟩) fun e => (s_WhittakerRays_St_o0 ℚ w f hE).imp fun _ h => ⟨h, fun x => (e x).elim⟩
    obtain ⟨ψ, c, hψ, hc⟩ := s_LocalZetaFunction_St_gs1 ℚ w (μ' w) f φ hφ
    have hG := s_LocalZetaFunction_St_gs2 ℚ w (μ' w) f ψ c hψ hc
    obtain ⟨P, Q, σ, hP, hQ, h, hS⟩ := s_LocalZetaFunction_seriesQuotientWithOrders ℚ w (μ' w) f o' c φ hφ ho' hG
    exact ⟨c, P, Q, hG, ⟨hQ, σ, hS⟩, hP, fun x => e x ▸ h⟩
  choose c P Q hG hR hP hO using loc
  obtain ⟨-, c₁, b, -, fe⟩ := hB f S a L μ' c P Q H u m hf hL hμ' (fun w _ => ⟨hG w, hR w, hP w⟩) dH pf
  have u0 : Reg p fun z => (u * I - z) ^ m := .of hp (by fun_prop) u fun z h => by rw [← sub_eq_zero.1 (eq_zero_of_pow_eq_zero h)]; simp
  have u1 : Reg p fun z => (z - 1 - u * I) ^ m := .of hp (by fun_prop) u fun z h => by simpa using congrArg im (sub_eq_zero.1 (eq_zero_of_pow_eq_zero h))
  refine ⟨fun s => H s / (s - 1 - u * I) ^ m, by simpa [one, Proofs₂.StandardEntireGluing.tensor_singleton_one₄] using pf.1.2.2,
    fun z => (dH.analyticAt z).meromorphicAt.div (AnalyticAt.meromorphicAt (by fun_prop)), fun s _ => ?_⟩
  filter_upwards [order_eulerProduct_eq_rootMultiplicity p hv hq hP s, order_eulerProduct_eq_rootMultiplicity p hv hq (fun w => (hR w).1) s, Reg.prod (fun i => regular_realFactor_right hp (L i)) Finset.univ.val s,
    Reg.prod (fun i => regular_realFactor_left hp (L i)) Finset.univ.val s, u0 s, u1 s, u1 (1 - conj s)] with j oP oQ oR oL o0 o1 o1'
  have h2 := pf.2.2 2 (by norm_num)
  obtain ⟨n, hn⟩ := ord_entire dH h2 (point p s j)
  obtain ⟨n', hn'⟩ := ord_entire dH h2 (point p (1 - conj s) j)
  have l := ord_congr (((oP.mul hn).mul oR).mul o0) (.of_forall fe)
  have c0 : c₁ ≠ 0 := by
    rintro rfl
    exact WithTop.top_ne_coe ((meromorphicOrderAt_eq_top_iff.2 (by simp)).symm.trans l.eq)
  have e := ord_uniq l (((((HasOrder.zero (f := fun z => c₁ * exp (b * (1 - z))) (by fun_prop) (mul_ne_zero c0 (exp_ne_zero _))).mul oQ).mul (ord_conj (by rwa [refl_point]))).mul oL).mul o1)
  refine ⟨n', ?_, by simpa [div_eq_mul_inv] using hn'.mul o1'.inv⟩
  rw [hO v rfl _ (cpow_ne hp s), ← cpow_neg]
  convert hn.mul o1.inv using 1
  exacts [rfl, by omega]

end GeneralLinearForms.Local
