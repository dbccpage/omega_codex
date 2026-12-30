import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGeneric.Statements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.TestVectors
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.CuspidalAndEisenstein
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGeneric.DualIntegral
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.FinitePart
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.FiniteTestData
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGeneric.GaugeEstimates
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.ArchimedeanInequality
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GenericDualIntegral
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL Polynomial RankinSelbergTheory.C4 RankinSelbergTheory.LocalTestVectors Ld
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0 La quot_iff)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi psi_cont psi_ne)
open AutomorphicComparison (GLv Rp)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ} {Ψ Ψd : ℂ → ℂ} {P Pd : Pl K → ℂ[X]}
theorem pack_q {X : Pl K → Type} {ok : ∀ v, X v → Prop} {Z Zd : ∀ v, X v → ℂ → ℂ} {E Ed Q0 f : ℂ → ℂ}
    {S : Finset (Pl K)} {x0 : ∀ v, X v} {ε : Pl K → ℂ → ℂ} {η : Pl K → ℂ} (hE : IsInverseEulerProduct P E) (hEd : IsInverseEulerProduct Pd Ed)
    (q0 : Differentiable ℂ Q0) (n0 : Q0 ≠ 0) (hf : Differentiable ℂ f) (lf : LfK P Q0 f)
    (mo : ∀ v, Ja.Mono v (ε v)) (h0 : ∀ v, η v ≠ 0)
    (fe : ∀ v x, ok v x → ∃ e e', Quot v (P v) (Z v x) e ∧ Quot v (Pd v) (Zd v x) e' ∧ ∀ s, e' (1 - s) = η v * ε v s * e s)
    (one : ∀ v, ∃ x, ok v x ∧ ∀ s, Z v x s = 1) (b : ∀ v ∉ S, ok v (x0 v) ∧ η v = 1 ∧ ε v = 1)
    (c : ∀ᶠ s in lR, ∀ v ∉ S, Z v (x0 v) s * (P v).eval (Xs v s) = 1 ∧ Zd v (x0 v) s * (Pd v).eval (Xs v s) = 1)
    (d : ∀ W : ∀ v, X v, (∀ v, ok v (W v)) → (∀ v ∉ S, W v = x0 v) → ∃ Q1 : ℂ → ℂ, Differentiable ℂ Q1 ∧ Q1 ≠ 0 ∧
      DualEulerFactorisation Q1 Ψ Ψd (fun v => Z v (W v)) fun v => Zd v (W v)) :
    Pack Ψ Ψd (∏ᶠ v, η v) P Pd fun s => ∏ᶠ v, ε v s := by
  classical
  choose x x1 x2 using one
  choose e e' p p' r using fun v => fe v _ (x1 v)
  let W : ∀ v, X v := fun v => if v ∈ S then x v else x0 v
  obtain ⟨Q1, q1, n1, I, z, dI, k⟩ := d W (fun v => by simp only [W]; split_ifs with h; exacts [x1 v, (b v h).1]) fun v h => if_neg h
  have e1 : ∏ᶠ v, η v = ∏ v ∈ S, η v := finprod_eq_prod_of_mulSupport_subset _ fun v h => by_contra fun l => h (b v l).2.1
  have e2 : ∀ s, ∏ᶠ v, ε v s = ∏ v ∈ S, ε v s := fun s => finprod_eq_prod_of_mulSupport_subset _ fun v h =>
    by_contra fun l => h (congrFun (b v l).2.2 s)
  have de := fun v => (quot_ent (p v)).1
  have de' := fun v => (quot_ent (p' v)).1
  have dε := fun v => mono_d (mo v)
  obtain ⟨y, -, hy⟩ := id hE
  obtain ⟨y', -, hy'⟩ := id hEd
  have ne : ∀ v, e v ≠ 0 := fun v => ne_of_fr (((quot_iff.1 (p v)).2.and (ev_lR.2 ⟨y, hy⟩)).mono fun s z => by
    rw [z.1, x2, one_mul]; exact z.2.2.1 v).frequently
  have ne' : ∀ v, e' v ≠ 0 := fun v z => ne v (funext fun s => by
    simpa [z, h0 v, (mo v).ne s] using r v s)
  refine ⟨Q0, Q1, I, f, fun s => ∏ v ∈ S, e v s, fun s => ∏ v ∈ S, e' v s, E, Ed, ⟨q0, q1, dI, hf, by fun_prop, by fun_prop,
    by simp only [e2]; fun_prop⟩, ⟨n0, n1, prod_ne de fun v _ => ne v, prod_ne de' fun v _ => ne' v⟩, hE, hEd, ?_,
    fun s => by simp only [e1, e2, r, prod_mul_distrib]⟩
  filter_upwards [eventually_eq_of_isFinitePart hE lf, ev_lR.2 ⟨z, k⟩, ev_lR.2 ⟨y, hy⟩, ev_lR.2 ⟨y', hy'⟩, c,
    (eventually_all_finset S).2 fun v _ => ((quot_iff.1 (p v)).2.and (quot_iff.1 (p' v)).2)] with s h1 h2 h3 h4 h5 h6
  refine ⟨h1, h2.1 _ (hp_mod h3.2.2 (fun v hv => ?_) fun v hv => ?_), h2.2 _
    (hp_mod (S := S) (e := fun v => e' v s) h4.2.2 (fun v hv => ?_) fun v hv => ?_)⟩
  · have := h3.2.1 v; simp only [W, if_pos hv, (h6 v hv).1]; field_simp
  · simp only [W, if_neg hv]; exact eq_inv_of_mul_eq_one_left (h5 v hv).1
  · have := h4.2.1 v; simp only [W, if_pos hv, (h6 v hv).2]; field_simp
  · simp only [W, if_neg hv]; exact eq_inv_of_mul_eq_one_left (h5 v hv).2
theorem psiE_tf_eq_shift {v : Pl K} (b) (W W' : GLv (Fin n) v → ℂ) (Φ) : PsiE W (tf b W') Φ = fun s => PsiE W W' Φ (s + b) :=
  funext fun s => congrArg intN (funext fun h => by simp only [tf]; rw [Complex.cpow_add _ _ (SymplecticTransfer.E2.norm_det_ne_zero_complex h)]; ring)
theorem eq_tw {v : Pl K} {ψ} {ρ ρ' : Rp (GLv (Fin n) v)} (a : ℂ) {P Pd ε} (L : LEpsilonFactorsOfEq ρ ρ' ψ P Pd ε) :
    LEpsilonFactorsOfEq ρ (ρ'.tw a) ψ (sh v a P) (sh v (-a) Pd) (fun s => ε (s + a)) := by
  refine ⟨lFactorGenerator_shift a (Set.ext fun Ψ => ?_) L.1, lFactorGenerator_shift (-a) (Set.ext fun Ψ => ?_) L.2.1, fun W hW W'' hW'' Φ hΦ e e' q q' s => ?_⟩
  · constructor
    · rintro ⟨W, hW, _, h', Φ, hΦ, rfl⟩
      rw [whittakerModel_twist] at h'
      obtain ⟨W', h', rfl⟩ := h'
      exact ⟨_, ⟨W, hW, W', h', Φ, hΦ, rfl⟩, (psiE_tf_eq_shift a W W' Φ).symm⟩
    · rintro ⟨_, ⟨W, hW, W', h', Φ, hΦ, rfl⟩, rfl⟩
      exact ⟨W, hW, _, by rw [whittakerModel_twist]; exact ⟨W', h', rfl⟩, Φ, hΦ, (psiE_tf_eq_shift a W W' Φ).symm⟩
  · constructor
    · rintro ⟨W, hW, _, h', Φ, hΦ, rfl⟩
      rw [whittakerModel_twist] at h'
      obtain ⟨W', h', rfl⟩ := h'
      exact ⟨_, ⟨W, hW, W', h', Φ, hΦ, rfl⟩, by rw [tilde_detTwist, psiE_tf_eq_shift]⟩
    · rintro ⟨_, ⟨W, hW, W', h', Φ, hΦ, rfl⟩, rfl⟩
      exact ⟨W, hW, _, by rw [whittakerModel_twist]; exact ⟨W', h', rfl⟩, Φ, hΦ, by rw [tilde_detTwist, psiE_tf_eq_shift]⟩
  · rw [whittakerModel_twist] at hW''
    obtain ⟨W', h', rfl⟩ := hW''
    have q1 : Quot v P (PsiE W W' Φ) (fun s => e (s + -a)) := by
      have := quot_sh (-a) q
      rw [sh_cancel] at this
      simpa only [psiE_tf_eq_shift, neg_add_cancel_right] using this
    have q2 : Quot v Pd (PsiE (tilde W) (tilde W') (hat ψ Φ)) (fun s => e' (s + -(-a))) := by
      have := quot_sh a q'
      have t : sh v a (sh v (-a) Pd) = Pd := by rw [sh_sh, add_neg_cancel, sh_zero]
      rw [t] at this
      simpa only [tilde_detTwist, psiE_tf_eq_shift, add_neg_cancel_right, neg_neg] using this
    have := L.2.2 W hW W' h' Φ hΦ _ _ q1 q2 (s + a)
    simp only [add_neg_cancel_right, neg_neg] at this
    rw [show 1 - (s + a) + a = 1 - s by ring] at this
    rw [sgn_tw, this]
structure FinitePlaceData (ρ : Cusp K (Fin n)) (W' : ∀ v : Pl K, GLv (Fin m) v → ℂ) (P Pd : Pl K → ℂ[X]) (ε : Pl K → ℂ → ℂ) where
  σ : ∀ v : Pl K, Rp (GLv (Fin m) v)
  S : Finset (Pl K)
  α : Pl K → Fin n → ℂ
  β : Pl K → Fin m → ℂ
  C : ℝ
  W : ∀ v : Pl K, GLv (Fin n) v → ℂ
  g : ∀ v, IsIrreducibleGeneric₂ (ρ.loc v) (psi v)
  wt : ∀ v, WhittakerTypeLFactors.HasWhittakerTypeFunctional (σ v) (psi v)⁻¹
  w' : ∀ v, W' v ∈ Wh (σ v) (psi v)⁻¹ ∧ W' v 1 = 1
  le : ∀ v, ∃ P0 Pd0 ε0, HasPairLAndEpsilonFactors (ρ.loc v) (σ v) (psi v) P0 Pd0 ε0 ∧
    ∀ s, ε0 s * evq v P0 s * evq v (Pd v) (1 - s) = ε v s * evq v (P v) s * evq v Pd0 (1 - s)
  mono : ∀ v, Ja.Mono v (ε v)
  z : ∀ v, (P v).eval 0 = 1 ∧ (Pd v).eval 0 = 1
  u : ∀ v ∉ S, Unram v (psi v) ∧ W v ∈ Wh (ρ.loc v) (psi v) ∧ IsCasselmanShalika (psi v) (α v) (W v) ∧ IsCasselmanShalika (psi v)⁻¹ (β v) (W' v)
  e : ∀ v ∉ S, P v = rankinSelbergEulerPolynomial (α v) (β v) ∧ Pd v = rankinSelbergEulerPolynomial (α v)⁻¹ (β v)⁻¹ ∧ ε v = 1
  b : ∀ v ∉ S, (∀ i, α v i ≠ 0) ∧ (∀ j, β v j ≠ 0) ∧ ∀ i j, ‖α v i * β v j‖ ≤ qv v ^ C ∧ ‖(α v)⁻¹ i * (β v)⁻¹ j‖ ≤ qv v ^ C
variable {ρ : Cusp K (Fin n)} {W' : ∀ v : Pl K, GLv (Fin m) v → ℂ} {ε : Pl K → ℂ → ℂ} {Q f : ℂ → ℂ}
theorem FinitePlaceData.neg (D : FinitePlaceData ρ W' P Pd ε) (v) : W' v (GeneralLinearGroup.scalar _ (-1)) = centralCharacterNegOne (D.σ v) := by
  obtain ⟨⟨Λ, -, y, e⟩, h⟩ := D.w' v
  simpa [e, RankinSelbergGammaFactors.X.sgn_spec (D.wt v)] using (congrArg (centralCharacterNegOne (D.σ v) * ·) ((congrFun e 1).symm.trans h))
theorem FinitePlaceData.sg1 (D : FinitePlaceData ρ W' P Pd ε) (v) (hv : v ∉ D.S) : centralCharacterNegOne (D.σ v) = 1 := by
  rw [← D.neg, ← (D.w' v).2, ← cs_K (D.u v hv).2.2.2 (k := GeneralLinearGroup.scalar _ (-1)) (mem_integralGL_iff_norm_det.2 ⟨fun a b => by
    by_cases e : a = b <;> simp [e], by simp⟩) 1, one_mul]
theorem FinitePlaceData.sg0 (D : FinitePlaceData ρ W' P Pd ε) (v) : centralCharacterNegOne (D.σ v) ^ (n - 1) ≠ 0 := pow_ne_zero _ (left_ne_zero_of_mul_eq_one (RankinSelbergGammaFactors.X.sgn_sq (D.wt v)))
theorem FinitePlaceData.cv (D : FinitePlaceData ρ W' P Pd ε) {v P0 Pd0 ε0 Z e'} (L : HasPairLAndEpsilonFactors (ρ.loc v) (D.σ v) (psi v) P0 Pd0 ε0)
    (G : ∀ s, ε0 s * evq v P0 s * evq v (Pd v) (1 - s) = ε v s * evq v (P v) s * evq v Pd0 (1 - s)) (q : Quot v Pd0 Z e')
    (h : ∀ s, e' (1 - s) = centralCharacterNegOne (D.σ v) ^ (n - 1) * ε0 s * evq v P0 s) :
    ∃ e'', Quot v (Pd v) Z e'' ∧ ∀ s, e'' (1 - s) = centralCharacterNegOne (D.σ v) ^ (n - 1) * ε v s * (P v).eval (Xs v s) := by
  obtain ⟨c, k, c0, h2⟩ := D.mono v
  simpa using core (P := P0) (Q1 := P v) (Q2 := 1) (D1 := Pd v) (D2 := 1) (ε := fun s => centralCharacterNegOne (D.σ v) ^ (n - 1) * ε0 s)
    (η1 := fun s => centralCharacterNegOne (D.σ v) ^ (n - 1) * ε v s) (η2 := fun _ => 1) (le_zero L).2 (fun s => by
      simp only [evq, eval_one] at G ⊢; linear_combination centralCharacterNegOne (D.σ v) ^ (n - 1) * G s) q h
    ⟨_, k, mul_ne_zero (D.sg0 v) c0, fun s => by simp only [h2, mul_assoc]⟩ ⟨1, 0, one_ne_zero, by simp⟩
theorem FinitePlaceData.adm (D : FinitePlaceData ρ W' P Pd ε) {W : ∀ v : Pl K, GLv (Fin n) v → ℂ} (a : ∀ v, W v ∈ Wh (ρ.loc v) (psi v))
    (b : ∀ v ∉ D.S, W v = D.W v) : Adm true ρ W := ⟨fun v => ψt v ▸ a v, ae_spherical_of_isCasselmanShalika (S := D.S) fun v hv => b v hv ▸ (D.u v hv).2.2.1⟩
theorem FinitePlaceData.lt (D : FinitePlaceData ρ W' P Pd ε) : ∀ᶠ s in lR, ∀ v ∉ D.S, (∀ i j, ‖D.α v i * D.β v j‖ < qv v ^ s.re) ∧
    ∀ i j, ‖(D.α v)⁻¹ i * (D.β v)⁻¹ j‖ < qv v ^ s.re := ev_lR.2 ⟨D.C, fun s hs v hv =>
  ⟨fun i j => ((D.b v hv).2.2 i j).1.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (one_lt_residueCard₇ v) hs),
    fun i j => ((D.b v hv).2.2 i j).2.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (one_lt_residueCard₇ v) hs)⟩⟩
theorem FinitePlaceData.pack {X : Pl K → Type} (D : FinitePlaceData ρ W' P Pd ε) (hQ : Differentiable ℂ Q) (Q0 : Q ≠ 0) (hf : Differentiable ℂ f)
    (lf : LfK P Q f) {Z Zd : ∀ v, X v → ℂ → ℂ} (x1 x0 : ∀ v, X v) (a2 : ∀ v s, Z v (x1 v) s = 1)
    (a3 : ∀ v, ∃ e'', Quot v (Pd v) (Zd v (x1 v)) e'' ∧ ∀ s, e'' (1 - s) = centralCharacterNegOne (D.σ v) ^ (n - 1) * ε v s * (P v).eval (Xs v s))
    (c : ∀ᶠ s in lR, ∀ v ∉ D.S, Z v (x0 v) s * (P v).eval (Xs v s) = 1 ∧ Zd v (x0 v) s * (Pd v).eval (Xs v s) = 1)
    (d : ∀ W : ∀ v, X v, (∀ v, W v = x1 v ∨ (v ∉ D.S ∧ W v = x0 v)) → (∀ v ∉ D.S, W v = x0 v) → ∃ Q1 : ℂ → ℂ,
      Differentiable ℂ Q1 ∧ Q1 ≠ 0 ∧ DualEulerFactorisation Q1 Ψ Ψd (fun v => Z v (W v)) fun v => Zd v (W v)) :
    Pack Ψ Ψd (∏ᶠ v, centralCharacterNegOne (D.σ v) ^ (n - 1)) P Pd fun s => ∏ᶠ v, ε v s := by
  obtain ⟨E, e⟩ := euler (fun v => (D.z v).1) fun v hv => ⟨(D.e v hv).1, fun i j => ((D.b v hv).2.2 i j).1⟩
  obtain ⟨E', e'⟩ := euler (fun v => (D.z v).2) fun v hv => ⟨(D.e v hv).2.1, fun i j => ((D.b v hv).2.2 i j).2⟩
  refine pack_q (ok := fun v x => x = x1 v ∨ (v ∉ D.S ∧ x = x0 v)) e e' hQ Q0 hf lf D.mono D.sg0 (fun v x o => ?_)
    (fun v => ⟨_, .inl rfl, a2 v⟩) (fun v hv => ⟨.inr ⟨hv, rfl⟩, by rw [D.sg1 v hv, one_pow], (D.e v hv).2.2⟩) c d
  rcases o with rfl | ⟨hv, rfl⟩
  · obtain ⟨e1, q1, r1⟩ := a3 v
    exact ⟨fun s => (P v).eval (Xs v s), e1, quot_iff.2 ⟨GlobalIntegralRelations.isLaurent_polynomial_eval _, .of_forall fun s => by rw [a2 v s, one_mul]⟩, q1, r1⟩
  · exact ⟨fun _ => 1, fun _ => 1, quot_iff.2 ⟨GlobalIntegralRelations.isLaurent_one, c.mono fun s h => (h v hv).1.symm⟩,
      quot_iff.2 ⟨GlobalIntegralRelations.isLaurent_one, c.mono fun s h => (h v hv).2.symm⟩, fun s => by simp [D.sg1 v hv, (D.e v hv).2.2]⟩
theorem FinitePlaceData.packJ (D : FinitePlaceData ρ W' P Pd ε) (l : m < n) (hQ : Differentiable ℂ Q) (Q0 : Q ≠ 0) (hf : Differentiable ℂ f)
    (lf : LfK P Q f) (d : ∀ W, Adm true ρ W → DualEulerFactorisation 1 Ψ Ψd (fun v => PsiJ (psi v) 0 (W v) (W' v))
      fun v => PsiJ (psi v) (n - m - 1) (SymplecticTransfer.rt (partialLongWeylElement₂ n m v) (tilde (W v))) (tilde (W' v))) :
    Pack Ψ Ψd (∏ᶠ v, centralCharacterNegOne (D.σ v) ^ (n - 1)) P Pd fun s => ∏ᶠ v, ε v s := by
  choose W1 a1 o using fun v => exists_testVector_lowerRank_of_whittakerType (j := 0) (D.g v) (D.wt v) l (psi_cont v) (psi_ne v) (D.w' v).1 (D.w' v).2
  have one : ∀ v s, PsiJ (psi v) 0 (W1 v) (W' v) s = 1 := fun v s => (congrFun psiJ_eq_zeta_integrand s).trans ((o v).zt _ s).2
  refine D.pack hQ Q0 hf lf (Z := fun v W => PsiJ (psi v) 0 W (W' v)) W1 D.W one
    (Zd := fun v W => PsiJ (psi v) (n - m - 1) (rt (partialLongWeylElement₂ n m v) (tilde W)) (tilde (W' v))) (fun v => ?_) (D.lt.mono fun s h v hv => ?_)
    fun W p q => ⟨1, differentiable_const 1, one_ne_zero, d W (D.adm (fun v => ?_) q)⟩
  · obtain ⟨P0, Pd0, ε0, L, G⟩ := D.le v
    obtain ⟨e, e', q, q', fe⟩ := feJ (D.g v) l (le_lt l L) (a1 v) (D.w' v).1
    rw [funext (one v)] at q
    exact D.cv L G q' fun s => by rw [fe, LocalTestVectors.quot_one q]
  · obtain ⟨u, -, c, c'⟩ := D.u v hv
    obtain ⟨i, i', -⟩ := D.b v hv
    rw [psiJ_eq_inv_eulerFactor (selfDualVolume_of_unramified u) u c c' l i i' (h v hv).1, isCasselmanShalika_rightTranslate (cs_tilde c i) (blockWeylElement_mem_integralGL l.le), psiJ_eq_inv_eulerFactor (selfDualVolume_of_unramified u) (unram_inv u)
      (cs_tilde c i) (cs_tilde c' i') (by omega) (fun a => inv_ne_zero (i a)) (fun a => inv_ne_zero (i' a)) (h v hv).2,
      (D.e v hv).1, (D.e v hv).2.1, rankinSelbergEulerPolynomial_eval, rankinSelbergEulerPolynomial_eval]
    exact ⟨inv_mul_cancel₀ (GlobalIntegralRelations.eul_ne (h v hv).1), inv_mul_cancel₀ (GlobalIntegralRelations.eul_ne (h v hv).2)⟩
  · rcases p v with e | ⟨hv, e⟩ <;> rw [e]
    exacts [a1 v, (D.u v hv).2.1]
theorem FinitePlaceData.packE {W' : ∀ v : Pl K, GLv (Fin n) v → ℂ} (D : FinitePlaceData ρ W' P Pd ε) (hn : 0 < n) (hQ : Differentiable ℂ Q) (Q0 : Q ≠ 0)
    (hf : Differentiable ℂ f) (lf : LfK P Q f) (d : ∀ W Φ, Adm true ρ W → AdmΦ Φ → ∃ c : ℂ, DualEulerFactorisation (fun s => (s - 1 - c) * (s - c)) Ψ Ψd
      (fun v => PsiE (W v) (W' v) (Φ v)) fun v => PsiE (tilde (W v)) (tilde (W' v)) (hat (psi v) (Φ v))) :
    Pack Ψ Ψd (∏ᶠ v, centralCharacterNegOne (D.σ v) ^ (n - 1)) P Pd fun s => ∏ᶠ v, ε v s := by
  choose W1 a1 Φ1 b1 o using fun v => exists_testVector_equalRank_of_whittakerType hn (D.g v) (D.wt v) (D.w' v).1 (D.w' v).2
  have one : ∀ v s, PsiE (W1 v) (W' v) (Φ1 v) s = 1 := fun v s => (congrFun psiE_eq_zeta s).trans ((o v).zt _ s).2
  refine D.pack hQ Q0 hf lf (X := fun v => (GLv (Fin n) v → ℂ) × ((Fin n → AdelicSymplecticBasics.Fv K v) → ℂ))
    (Z := fun v x => PsiE x.1 (W' v) x.2) (fun v => (W1 v, Φ1 v)) (fun v => (D.W v, integralVectorIndicator n v)) one
    (Zd := fun v x => PsiE (tilde x.1) (tilde (W' v)) (hat (psi v) x.2)) (fun v => ?_) (D.lt.mono fun s h v hv => ?_) fun W p q => ?_
  · obtain ⟨P0, Pd0, ε0, L, G⟩ := D.le v
    obtain ⟨e, e', q, q', fe⟩ := functional_equation_equal_rank (psi_cont v) (psi_ne v) (le_eq L) (a1 v) (D.w' v).1 (b1 v)
    rw [funext (one v)] at q
    exact D.cv L G q' fun s => by rw [fe, LocalTestVectors.quot_one q]
  · obtain ⟨u, -, c, c'⟩ := D.u v hv
    obtain ⟨i, i', -⟩ := D.b v hv
    simp only
    rw [psiE_eq_inv_eulerFactor c c' i i' (h v hv).1, hat_one u, psiE_eq_inv_eulerFactor (cs_tilde c i) (cs_tilde c' i') (fun a => inv_ne_zero (i a))
      (fun a => inv_ne_zero (i' a)) (h v hv).2, (D.e v hv).1, (D.e v hv).2.1, rankinSelbergEulerPolynomial_eval, rankinSelbergEulerPolynomial_eval]
    exact ⟨inv_mul_cancel₀ (GlobalIntegralRelations.eul_ne (h v hv).1), inv_mul_cancel₀ (GlobalIntegralRelations.eul_ne (h v hv).2)⟩
  · obtain ⟨c, hc⟩ := d (fun v => (W v).1) (fun v => (W v).2) (D.adm (fun v => by
      rcases p v with e | ⟨hv, e⟩ <;> rw [e]
      exacts [a1 v, (D.u v hv).2.1]) fun v hv => congrArg Prod.fst (q v hv)) (admΦ (fun v => by
      rcases p v with e | ⟨hv, e⟩ <;> rw [e]
      exacts [b1 v, integralIndicator_mem_schwartzBruhat₂]) fun v hv => congrArg Prod.snd (q v hv))
    exact ⟨_, by fun_prop, GlobalIntegralRelations.quad_ne c, hc⟩
end RankinSelbergTheory.GenericDualIntegral
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
open scoped Classical Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GenericDualIntegral
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL Polynomial RankinSelbergTheory.C4 RankinSelbergTheory.LocalTestVectors Ld ArchimedeanWhittakerTheory
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi psi_cont psi_ne psi_unram IsArchimedeanUnitriangular)
open AutomorphicComparison (GLv Rp)
open AutomorphicRepresentationsGL.Loc (cp)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
theorem exists_continuousOn_Zi_halfPlane {ν : Measure (ArchimedeanGL₃ K m)} {A w : ArchimedeanGL₃ K m → ℂ} {x : ℕ → ℝ} (h : IsGaugeIntegrable ν A fun r => x r) (wc : Continuous w)
    (wN : IsArchimedeanUnipotentEquivariant false w) (hb : IsPolynomiallyBounded w) : ∃ y : ℝ, ContinuousOn (ArchimedeanZetaIntegral ν A w) {s | y < s.re} := by
  obtain ⟨C, r, hC⟩ := hb
  have c0 : 0 < max C 1 := lt_max_of_lt_right one_pos
  have I := fun (σ : ℝ) (hσ : x r < σ) => (h.2 r σ (EReal.coe_lt_coe_iff.2 hσ) (fun g => ‖w g‖ / max C 1)
    (wc.norm.measurable.div_const _) (fun u hu g => by rw [wN u hu, norm_mul, LocalIntegrandEulerProduct.norm_archimedeanCharacter, one_mul]) fun g => ⟨by positivity,
      (div_le_iff₀' c0).2 ((hC g).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (add_nonneg (add_nonneg zero_le_one (norm_nonneg _)) (norm_nonneg _)) r)))⟩).const_mul (max C 1)
  have p : ∀ g : ArchimedeanGL₃ K m, 0 < adI g := fun g => RankinSelbergTheory.ad_pos _
  refine ⟨x r, (holo_int (G := fun s g => A g * w g * (adI g : ℂ) ^ s) (isOpen_lt continuous_const Complex.continuous_re)
    (fun g => ((differentiable_id.const_cpow (.inl (Complex.ofReal_ne_zero.2 (p g).ne'))).const_mul _).differentiableOn)
    (fun s _ => ((h.1.mul wc.measurable).mul (LocalIntegrandEulerProduct.cpow_cont s).measurable).aestronglyMeasurable) fun s₀ (hs : x r < s₀.re) => ?_).continuousOn⟩
  obtain ⟨a, a1, a2⟩ := exists_between hs
  refine ⟨_, (I a a1).add (I (s₀.re + 1) (by linarith)), Complex.re ⁻¹' Set.Ioo a (s₀.re + 1),
    Complex.continuous_re.continuousAt.preimage_mem_nhds (Ioo_mem_nhds a2 (by linarith)), .of_forall fun g s hs => ?_⟩
  have e : adI g ^ s.re ≤ adI g ^ a + adI g ^ (s₀.re + 1) := by
    rcases le_total (adI g) 1 with q | q
    · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge (p g) q hs.1.le) (Real.rpow_pos_of_pos (p g) _).le
    · exact le_add_of_nonneg_of_le (Real.rpow_pos_of_pos (p g) _).le (Real.rpow_le_rpow_of_exponent_le q hs.2.le)
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (p g)]
  refine (mul_le_mul_of_nonneg_left e (by positivity)).trans_eq ?_
  simp only [Pi.add_apply]; field_simp
theorem generalLinearGroup_map_neg_one₂ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : GeneralLinearGroup.map f (-1 : GL (Fin m) A) = -1 :=
  Units.ext (by simp [Matrix.map_neg])
theorem neg_cen (g : G K m) : g * rationalToAdelicGL₄ K (Fin m) (-1) = rationalToAdelicGL₄ K (Fin m) (-1) * g := by
  have k : ∀ {A : Type} [CommRing A] (f : K →+* A) (y : GL (Fin m) A),
      y * GeneralLinearGroup.map f (-1 : GL (Fin m) K) = GeneralLinearGroup.map f (-1 : GL (Fin m) K) * y := fun f y => by simp [generalLinearGroup_map_neg_one₂]
  exact Prod.ext (Prod.ext (funext fun w => k _ _) (funext fun w => k _ _)) (k _ _)
theorem sgn_glob {φ' : G K m → ℂ} {w W'} (A : AutomorphicWithWhittakerFactorisation φ' w W') (h1 : ∀ v, W' v 1 = 1) {σ : ℂ} (hw : ∀ g, w (mI K m * g) = σ * w g)
    (w0 : w ≠ 0) : ∏ᶠ v, W' v (GeneralLinearGroup.scalar _ (-1)) = σ := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 w0
  have e : PartialWhittakerCoefficient (χb K false) 1 φ' (rationalToAdelicGL₄ K (Fin m) (-1) * (x, 1)) = PartialWhittakerCoefficient (χb K false) 1 φ' (x, 1) :=
    integral_congr_ae (.of_forall fun u => by beta_reduce; rw [← mul_assoc, neg_cen, mul_assoc, A.au.inv])
  have cz : ∀ v, cp v (rationalToAdelicGL₄ K (Fin m) (-1)).2 = GeneralLinearGroup.scalar (Fin m) (-1) := fun v =>
    Eq.trans (Units.ext rfl) ((generalLinearGroup_map_neg_one₂ (AdelicSymplecticBasics.toV v)).trans (Units.ext (Matrix.ext fun a b => by
      by_cases e : a = b <;> simp [e])))
  have s2 := hw (mI K m * x)
  rw [← mul_assoc, mI, ← Prod.fst_mul, ← map_mul, neg_mul_neg, one_mul, map_one, Prod.fst_one, one_mul,
    show (rationalToAdelicGL₄ K (Fin m) (-1)).1 = mI K m from rfl, hw] at s2
  rw [A.wk] at e
  simp only [pW, Prod.fst_mul, Prod.snd_mul, mul_one, map_one, h1, finprod_one, cz] at e
  rw [show (rationalToAdelicGL₄ K (Fin m) (-1)).1 = mI K m from rfl, hw] at e
  refine mul_right_cancel₀ (show w x ≠ 0 from hx) ?_
  linear_combination σ * e + (∏ᶠ v, W' v (GeneralLinearGroup.scalar _ (-1))) * s2
def GlobalUnfoldingProperty (ρ : Cusp K (Fin n)) (ν : Measure (ArchimedeanGL₃ K m)) (A B : ArchimedeanGL₃ K m → ℂ) : Prop := ∀ φ' w W' P Pd ε (D : FinitePlaceData ρ W' P Pd ε) Q f,
  AutomorphicWithWhittakerFactorisation φ' w W' → Differentiable ℂ Q → Q ≠ 0 → Differentiable ℂ f → LfK P Q f →
    Pack (ArchimedeanZetaIntegral ν A w) (ArchimedeanZetaIntegral ν B (wt w)) (∏ᶠ v, centralCharacterNegOne (D.σ v) ^ (n - 1)) P Pd fun s => ∏ᶠ v, ε v s
variable {ρ : Cusp K (Fin n)} {ν : Measure (ArchimedeanGL₃ K m)} {A B w₀ : ArchimedeanGL₃ K m → ℂ} {x : ℕ → ℝ}
theorem finish (hB : Base ν A B w₀ x) (hP : GlobalUnfoldingProperty ρ ν A B) {φ' w W' P Pd ε} (D : FinitePlaceData ρ W' P Pd ε) (hA : AutomorphicWithWhittakerFactorisation φ' w W') (hb : IsPolynomiallyBounded w)
    {σ : ℂ} (hw : ∀ g, w (mI K m * g) = σ * w g) {a b f g Q : ℂ → ℂ} (da : Differentiable ℂ a) (db : Differentiable ℂ b)
    (df : Differentiable ℂ f) (dg : Differentiable ℂ g) (dQ : Differentiable ℂ Q) (Q0 : Q ≠ 0) (lf : LfK P Q f)
    (lg : LfK Pd (fun s => Q (1 - s)) g) (fe : ∀ s, f s * b s = a s * (∏ᶠ v, ε v s) * g (1 - s)) :
    Rel (σ ^ (n - 1)) (ArchimedeanZetaIntegral ν A w) (ArchimedeanZetaIntegral ν B (wt w)) a b := by
  by_cases w0 : w = 0
  · exact ⟨0, fun s _ => by simp [w0, ArchimedeanZetaIntegral, wt]⟩
  have fin : (Function.mulSupport fun v => centralCharacterNegOne (D.σ v)).Finite :=
    D.S.finite_toSet.subset fun v h => by_contra fun l => h (D.sg1 v l)
  have sg := sgn_glob hA (fun v => (D.w' v).2) hw w0
  simp only [D.neg] at sg
  have pk := hP φ' w W' P Pd ε D Q f hA dQ Q0 df lf
  have s0 : ∏ᶠ v, centralCharacterNegOne (D.σ v) ^ (n - 1) ≠ 0 := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := D.S) _ fun v h => by_contra fun l => h (by simp [D.sg1 v l])]
    exact prod_ne_zero_iff.2 fun v _ => D.sg0 v
  rw [← finprod_pow fin, sg] at pk s0
  have dd := hB.2.2.2 w hA.wc hA.wN
  obtain ⟨C, dC, C0, h⟩ := GlobalIntegralRelations.rel pk dd dg dQ Q0 lf lg s0 fe
  obtain ⟨y, hy⟩ := exists_continuousOn_Zi_halfPlane hB.1 hA.wc hA.wN hb
  obtain ⟨z, hz⟩ := ev_lR.1 h
  refine ⟨max y z, fun s hs => sub_eq_zero.1 (cancel dC C0 (g := fun s => a s * ArchimedeanZetaIntegral ν A w s - σ ^ (n - 1) * ArchimedeanZetaIntegral ν B (wt w) (1 - s) * b s)
    ((da.continuous.continuousOn.mul (hy.mono fun s (h : max y z < s.re) => (le_max_left y z).trans_lt h)).sub
      (((refl_d dd).const_mul _).mul db).continuous.continuousOn) (fun s h => hz s ((le_max_right y z).trans_lt h)) s hs)⟩
theorem cusp (hB : Base ν A B w₀ x) (hP : GlobalUnfoldingProperty ρ ν A B) (hn : 0 < n) (hm : 0 < m) (u : ρ.Unitary) (wc : Continuous w₀)
    (wN : IsArchimedeanUnipotentEquivariant false w₀) {π : Cusp K (Fin m)} {a b σ} (u' : π.Unitary) (hf : Fac false π w₀) (G : GammaFactorFunctionalEquation ρ π a b)
    (hw : ∀ g, w₀ (mI K m * g) = σ * w₀ g) : Rel (σ ^ (n - 1)) (ArchimedeanZetaIntegral ν A w₀) (ArchimedeanZetaIntegral ν B (wt w₀)) a b := by
  obtain ⟨D⟩ := exDat Main.facEx HeckeEigenvalueBound.crude_holds₂ hn hm u u'
  obtain ⟨P, Pd, ε, J⟩ := exJ D hn hm
  obtain ⟨f, g, Q, df, dg, dQ, Q0, lf, lg, fe⟩ := G.2.2.2.2 P Pd ε J
  choose W1 a1 b1 using fun v => (D.g' v).inv.one
  let W' : ∀ v : Pl K, GLv (Fin m) v → ℂ := fun v => if v ∈ D.S then W1 v else D.W' v
  have p : ∀ v, W' v ∈ Wh (π.loc v) (psi v)⁻¹ ∧ W' v 1 = 1 := fun v => by
    simp only [W']; split_ifs with e
    exacts [⟨a1 v, b1 v⟩, ⟨(D.w' v e).1, cs_one (D.w' v e).2⟩]
  have ad := D.adm' (fun v => (p v).1) fun v hv => if_neg hv
  obtain ⟨φ, φm, s, hwk⟩ := hf W' ad
  obtain ⟨z, -, hz⟩ := u'
  obtain ⟨C, hC⟩ := s.bd 0
  refine finish hB hP (W' := W') ⟨π.loc, D.S, D.α, D.β, D.C, D.W, D.g, fun v => (WhittakerTypeLFactors.wt_good (psi_cont v) (psi_ne v) (D.g' v).good
      (D.g' v).gen).flip, p, fun v => ⟨_, _, _, J v, fun _ => rfl⟩, D.mono hn hm J, fun v => le_zero (J v),
      fun v hv => ⟨D.u v hv, (D.w v hv).1, (D.w v hv).2, by simpa only [W', if_neg hv] using (D.w' v hv).2⟩, D.unr hn hm J,
      fun v hv => ⟨hecke_ne (D.h v hv), hecke_ne (D.h' v hv), fun i j => ⟨D.b v hv i j, D.b' v hv i j⟩⟩⟩
    ⟨s.toAu, ⟨0, LocalIntegrandEulerProduct.mg0 s⟩, ⟨z, hz φ φm⟩, hwk, wc, wN, ad.2, fun v => (D.g' v).inv.cont (p v).1, fun v u hu g => whittaker_unipotent_mul₅ (p v).1 hu g⟩
    ⟨C, 0, fun g => ?_⟩ hw G.1 G.2.1 df dg dQ Q0 lf lg fe
  simpa [hwk, pW, fun v => (p v).2] using A1.RightDerivativesBounded.norm ((A1.sm_WK_and_sem_WK (WhittakerModels.additiveCharacter_property false) s.cont s.sm s.bd 1).2 0 C hC) (g, 1)
theorem LE_twist_gl_one {v : Pl K} {ψ} {ρ : Rp (GLv (Fin n) v)} {σ : Rp (GLv (Fin 1) v)} (hn : 0 < n) (a : ℂ) {P Pd ε} (L : HasPairLAndEpsilonFactors ρ σ ψ P Pd ε) :
    HasPairLAndEpsilonFactors ρ (σ.tw a) ψ (sh v a P) (sh v (-a) Pd) fun s => ε (s + a) := by
  rcases L with ⟨l, L⟩ | ⟨l, -⟩ | ⟨rfl, L⟩
  exacts [.inl ⟨l, le_tw l a L⟩, by omega, .inr (.inr ⟨rfl, eq_tw a L⟩)]
theorem LfK_prod_shift {P : Fin m → Pl K → ℂ[X]} {Q f : Fin m → ℂ → ℂ} (h : ∀ i, LfK (P i) (Q i) (f i)) (u : Fin m → ℂ) :
    LfK (fun v => ∏ i, sh v (u i) (P i v)) (fun s => ∏ i, Q i (s + u i)) fun s => ∏ i, f i (s + u i) := by
  choose x h using h
  refine ⟨∑ i, (|x i| + |(u i).re|), fun s hs => ?_⟩
  choose a p e using fun i => h i (s + u i) (by
    have := single_le_sum (f := fun i => |x i| + |(u i).re|) (fun i _ => by positivity) (mem_univ i)
    simp only [Complex.add_re]; linarith [le_abs_self (x i), neg_abs_le (u i).re])
  refine ⟨∏ i, a i, ?_, by simp only [e, prod_mul_distrib]⟩
  simpa only [eval_prod, ← prod_inv_distrib, ← show ∀ v c P, _ = P.eval ((qv v : ℂ) ^ (-(s + c))) from
    fun (v : Pl K) c P => evalQPowNeg_shift c P s, evq] using hasProd_prod (s := univ) fun i _ => p i
theorem dprod {f : Fin m → ℂ → ℂ} (h : ∀ i, Differentiable ℂ (f i)) (u : Fin m → ℂ) : Differentiable ℂ fun s => ∏ i, f i (s + u i) :=
  Differentiable.fun_finsetProd fun i _ => (h i).comp (differentiable_id.add_const _)
theorem jac_neg (lN : Measure (ArchUnipotent K m)) {e l μ f} (h : Sect e l μ f) (g) : Jac lN f (mI K m * g) = sgP e l * Jac lN f g := by
  have e1 : mI K m = (fun _ => -1, fun _ => -1) := Prod.ext (funext fun w => generalLinearGroup_map_neg_one₂ _) (funext fun w => generalLinearGroup_map_neg_one₂ _)
  have c : ∀ y : ArchimedeanGL₃ K m, y * mI K m = mI K m * y := fun y => congrArg Prod.fst (neg_cen ((y, 1) : G K m))
  have t : ∀ {A : Type} [CommRing A], (-1 : GL (Fin m) A).val.BlockTriangular id := by
    intro A _ a b h; simp [one_apply_ne (show a ≠ b from fun e => by simp [e] at h)]
  have s : cBI e l μ (mI K m) = sgP e l := by simp [e1, cBI, sgP, AutomorphicRepresentationsGL.BadulescuRenardClassification.cB, chR, chC]
  simp only [Jac, ← mul_assoc _ (mI K m), c, mul_assoc (mI K m), h.2 _ _ (show InArchimedeanBorel (mI K m) by rw [e1]; exact ⟨fun _ => t, fun _ => t⟩), s, mul_assoc,
    integral_const_mul]
end RankinSelbergTheory.GenericDualIntegral
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GenericDualIntegral
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL Polynomial RankinSelbergTheory.C4 RankinSelbergTheory.LocalTestVectors Ld ArchimedeanWhittakerTheory
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi psi_cont psi_ne psi_unram IsArchimedeanUnitriangular)
open AutomorphicComparison (GLv Rp)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ} {ρ : Cusp K (Fin n)} {ν : Measure (ArchimedeanGL₃ K m)} {A B w₀ : ArchimedeanGL₃ K m → ℂ} {x : ℕ → ℝ}
theorem eis (hB : Base ν A B w₀ x) (hP : GlobalUnfoldingProperty ρ ν A B) (hn : 0 < n) (hm : 0 < m) (u : ρ.Unitary) {χ : Fin m → Hecke K}
    (uχ : ∀ i, UHe (χ i)) {s : Fin m → ℂ} {φ' w W'} (hA : AutomorphicWithWhittakerFactorisation φ' w W') (hb : IsPolynomiallyBounded w) {σ : ℂ} (hw : ∀ g, w (mI K m * g) = σ * w g)
    (loc : ∀ v, W' v ∈ Wh (LocalBorelInduction χ s v) (psi v)⁻¹ ∧ W' v 1 = 1)
    (cs : ∀ᶠ v in cofinite, IsCasselmanShalika (psi v)⁻¹ (fun i => ((χ i).loc v (unif v) : ℂ) * (qv v : ℂ) ^ (-s i)) (W' v))
    {a b : Fin m → ℂ → ℂ} (G : ∀ i, GammaFactorFunctionalEquation ρ (χ i).cusp (a i) (b i)) :
    Rel (σ ^ (n - 1)) (ArchimedeanZetaIntegral ν A w) (ArchimedeanZetaIntegral ν B (wt w)) (fun t => ∏ i, a i (t + s i)) fun t => ∏ i, b i (t + s i) := by
  have F := Main.facEx
  have uc := fun i => (χ i).unitary_iff.2 (uχ i)
  choose P Pd ε J using fun i => HeckeEigenvalueBound.exists_local_factor_data F hn one_pos u (uc i)
  choose f g Q df dg dQ Q0 lf lg fe using fun i => (G i).2.2.2.2 _ _ _ (J i)
  obtain ⟨α, ha⟩ := ae_hecke ρ
  choose β hβ using fun i => ae_hecke (χ i).cusp
  obtain ⟨C, hC⟩ := HeckeEigenvalueBound.crude_holds₂ K n ρ u
  have e := ((ha.and (eventually_all.2 hβ)).and (psi_unram (F := K))).and cs
  have k := fun v (hv : v ∉ e.toFinset) => not_not.1 (mt (Set.Finite.mem_toFinset e).2 hv)
  have gρ := gw F hn u
  have gχ := fun i => gw F one_pos (uc i)
  choose! W p using fun v hv => sph_cs (gρ v).good (k v hv).1.1.1 (psi_cont v) (k v hv).1.2 (gρ v).gen
  have un : ∀ v ∉ e.toFinset, ∀ i, P i v = rankinSelbergEulerPolynomial (α v) (fun _ : Fin 1 => ((χ i).loc v (unif v) : ℂ)) ∧
      Pd i v = rankinSelbergEulerPolynomial (α v)⁻¹ (fun _ : Fin 1 => ((χ i).loc v (unif v) : ℂ))⁻¹ ∧ ε i v = 1 := fun v hv i => by
    have o := (LocalCoefficients.BaseChangeRankOne.one_loc (χ i) v).hecke ((χ i).loc_cont v)
    have := le_unr hn one_pos (gρ v).good (gχ i v).good (k v hv).1.1.1 ((o fun _ => ((χ i).loc v (unif v) : ℂ)).2
      ⟨((o _).1 ((k v hv).1.1.2 i)).1, rfl⟩) (psi_cont v) (psi_ne v) (gρ v).gen (gχ i v).gen (J i v)
    exact ⟨this.1, this.2.1, this.2.2 (k v hv).1.2⟩
  have gp : ∀ v i, (reidx (Fintype.equivFinOfCardEq (AutomorphicRepresentationsGL.Lc.card_borel i)) (((χ i).cusp.loc v).tw (s i))).Good := fun v i =>
    Lc.good_reidx _ (BaseChangeAndInduction.S1.good_tw' (gχ i v).good _)
  have wp : ∀ v i, Generic (reindexToFin (reidx (Fintype.equivFinOfCardEq (AutomorphicRepresentationsGL.Lc.card_borel i)) (((χ i).cusp.loc v).tw (s i)))) (psi v) :=
    fun v i => by
      have : Unique ((borel m).B i) := (Fintype.equivFinOfCardEq (Lc.card_borel i)).unique
      exact BaseChangeAndInduction.S1.gen_one (gp v i) (psi_cont v) (psi_ne v)
  have wt' : ∀ v, WhittakerTypeLFactors.HasWhittakerTypeFunctional (LocalBorelInduction χ s v) (psi v) := fun v => WhittakerTypeLFactors.wt_ind (psi_cont v) (psi_ne v) (gp v) (wp v)
  have q0 : ∀ v : Pl K, (qv v : ℂ) ≠ 0 := fun v => MirabolicRankinSelberg.qc0
  have nb : ∀ (v : Pl K) j, ‖((χ j).loc v (unif v) : ℂ)‖ = 1 := fun v j => by rw [Hecke.loc_apply]; exact uχ j _
  have bd : ∀ (v : Pl K) j (z : ℂ) (r : ℝ), ‖z‖ ≤ qv v ^ C → r ≤ |(s j).re| → ‖z‖ * qv v ^ r ≤ qv v ^ (C + ∑ i, |(s i).re|) :=
    fun v j z r h1 h2 => by
      rw [Real.rpow_add (residueCard_pos₃ v)]
      exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ v).le (h2.trans
        (single_le_sum (f := fun i => |(s i).re|) (fun _ _ => abs_nonneg _) (mem_univ j)))) (Real.rpow_pos_of_pos (residueCard_pos₃ v) _).le
        (Real.rpow_pos_of_pos (residueCard_pos₃ v) _).le
  refine finish hB hP (P := fun v => ∏ i, sh v (s i) (P i v)) (Pd := fun v => ∏ i, sh v (-s i) (Pd i v))
    (ε := fun v t => ∏ i, ε i v (t + s i)) ⟨LocalBorelInduction χ s, e.toFinset, α, _, C + ∑ i, |(s i).re|, W, gρ, fun v => (wt' v).flip, loc,
      fun v => ?_, fun v => ?_, fun v => by simp [eval_prod, sh, eval_comp, fun i => le_zero (J i v)],
      fun v hv => ⟨(k v hv).1.2, (p v hv).1, (p v hv).2, (k v hv).2⟩, fun v hv => ⟨?_, ?_, by funext t; simp [un v hv]⟩,
      fun v hv => ⟨hecke_ne (k v hv).1.1.1, fun j => by simp [q0], fun i j => ⟨?_, ?_⟩⟩⟩ hA hb hw (dprod (fun i => (G i).1) s)
    (dprod (fun i => (G i).2.1) s) (dprod df s) (dprod dg fun i => -s i) (dprod dQ s)
    (prod_ne (fun i => (dQ i).comp (differentiable_id.add_const _)) fun i _ => GlobalIntegralRelations.shift_ne (Q0 i) _) (LfK_prod_shift lf s)
    (by convert LfK_prod_shift lg fun i => -s i using 4; ring) fun t => ?_
  · obtain ⟨P0, Pd0, ε0, L⟩ := WhittakerTypeLFactors.exists_LE hn hm (WhittakerTypeLFactors.wt_good (psi_cont v) (psi_ne v) (gρ v).good (gρ v).gen) (wt' v)
    refine ⟨P0, Pd0, ε0, L, fun t => ?_⟩
    have := gamma_factor_multiplicative hm hn (psi_cont v) (psi_ne v) (fun i => ⟨gp v i, wp v i⟩) (gρ v).good (gρ v).gen L
      (fun i => le_fin (Lc.card_borel i) _ _ (LE_twist_gl_one hn (s i) (J i v))) t
    simp only [evq, eval_prod, prod_mul_distrib] at this ⊢
    exact this
  · choose c d c0 h using fun i => Ja.mono_LE (gρ v).good (gχ i v).good (psi_cont v) (psi_ne v) (gρ v).gen (gχ i v).gen (J i v)
    refine ⟨∏ i, c i * (qv v : ℂ) ^ (-(d i * s i)), ∑ i, d i, prod_ne_zero_iff.2 fun i _ => by simp [c0, q0], fun t => ?_⟩
    rw [Int.cast_sum, sum_mul, ← sum_neg_distrib, Complex.cpow_def_of_ne_zero (q0 v), mul_sum, Complex.exp_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by
      rw [h, ← Complex.cpow_def_of_ne_zero (q0 v), mul_assoc, ← Complex.cpow_add _ _ (q0 v)]; congr 2; ring
  · refine Polynomial.funext fun y => ?_
    simp only [(un v hv _).1, eval_prod, sh, eval_comp, rankinSelbergEulerPolynomial_eval, eul, eval_mul, eval_C, eval_X, Fin.prod_univ_one, mul_assoc]
    exact prod_comm
  · refine Polynomial.funext fun y => ?_
    simp only [(un v hv _).2.1, eval_prod, sh, eval_comp, rankinSelbergEulerPolynomial_eval, eul, eval_mul, eval_C, eval_X, Fin.prod_univ_one, mul_assoc,
      Pi.inv_apply, mul_inv, Complex.cpow_neg]
    exact prod_comm
  · rw [norm_mul, norm_mul, nb, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v)]
    exact bd v j _ _ (hC v _ (k v hv).1.1.1 i).1 (neg_le_abs _)
  · rw [Pi.inv_apply, Pi.inv_apply, norm_mul, norm_inv (_ * _), norm_mul, nb, one_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v), ← Real.rpow_neg (residueCard_pos₃ v).le]
    exact bd v j _ _ (hC v _ (k v hv).1.1.1 i).2 (by simpa using le_abs_self _)
  · have r : ∀ i c, ∏ᶠ v, ε i v c = ∏ v ∈ e.toFinset, ε i v c := fun i c =>
      finprod_eq_prod_of_mulSupport_subset _ fun v h => by_contra fun l => h (by simp [un v l])
    rw [finprod_eq_prod_of_mulSupport_subset (s := e.toFinset) _ fun v h => by_contra fun l => h (by simp [un v l]), Finset.prod_comm]
    simp only [← prod_mul_distrib, fe, r, sub_add_eq_sub_sub, sub_eq_add_neg, neg_add, add_assoc]
theorem gx (GA : UniformDualIntegralLowerRank) (GE : UniformDualIntegralEqualRank) : CommonIntegralsOfBorelEisenstein := by
  intro hE hJ k _ n m ρ w₀ lN hm hmn u wc wN wJ hl
  have hn := hm.trans_le hmn
  obtain ⟨ν, A, B, x, hB, hP⟩ : ∃ ν A B x, Base ν A B w₀ x ∧ GlobalUnfoldingProperty ρ ν A B := by
    rcases hmn.lt_or_eq with l | rfl
    · obtain ⟨ν, A, B, x, a, b⟩ := GA k n m ρ w₀ hm l u wc wN wJ
      exact ⟨ν, A, B, x, a, fun φ' w W' P Pd ε D Q f h q q0 d lf => D.packJ l q q0 d lf fun W hW => b W φ' w W' hW h⟩
    · obtain ⟨ν, A, B, x, a, b⟩ := GE k m ρ w₀ hm u wc wN wJ
      exact ⟨ν, A, B, x, a, fun φ' w W' P Pd ε D Q f h q q0 d lf => D.packE hm q q0 d lf fun W Φ hW hΦ => b W φ' w W' Φ hW h hΦ⟩
  obtain ⟨c, hc⟩ := hE k m lN hm hl
  obtain ⟨c', hc'⟩ := hJ k m lN hl
  have mo : ∀ {c d : ℝ} {μ : Par k m}, c ≤ d → Cone d μ → Cone c μ := fun h z i j l =>
    ⟨fun w => h.trans ((z i j l).1 w), fun w => h.trans ((z i j l).2 w)⟩
  refine ⟨ν, A, B, x, max c c', hB.1, hB.2.1, hB.2.2.1, fun π a b σ u' hf G hw => cusp hB hP hn hm u wc wN u' hf (gam_iff.1 G) hw,
    fun e l μ χ s f a b co hH hS G => ?_⟩
  obtain ⟨φ', W', au, mg, ce, wk, loc, cs⟩ := hc e l μ χ s f (mo (le_max_left _ _) co) hH hS
  obtain ⟨jc, jN, C, r, jb⟩ := hc' e l μ f (mo (le_max_right _ _) co) hS
  refine eis hB hP hn hm u (fun i => (hH i).1) ⟨au, mg, ce, wk, jc, jN, cs.mono fun v h => ⟨cs_one h, fun k hk g => cs_K h hk g⟩,
    fun v => (loc v).2.2.1, fun v => (loc v).2.2.2⟩ ⟨C, r, fun g => le_trans ?_ (jb g).2⟩ (jac_neg lN hS)
    (fun v => ⟨(loc v).1, (loc v).2.1⟩) cs fun i => gam_iff.1 (G i)
  exact (norm_integral_le_integral_norm _).trans_eq (by simp [LocalIntegrandEulerProduct.norm_archimedeanCharacter])
theorem asmG_of_unfolding_of_gauge (U : UnfoldingModerateGrowth) (a : WhittakerGaugeLowerRank) (b : WhittakerGaugeEqualRank) (c : KernelUnfolding) : CommonIntegralsOfBorelEisenstein := gx (uniformDualIntegralLowerRank_of_unfolding_of_gauge U a) (uniformDualIntegralEqualRank_of_unfolding_of_gauge c b)
end RankinSelbergTheory.GenericDualIntegral
end
end
section
namespace RankinSelbergTheory.GenericDualIntegral
theorem asmG_of_kernelUnfolding (c : KernelUnfolding) : ArchimedeanWhittakerTheory.CommonIntegralsOfBorelEisenstein := asmG_of_unfolding_of_gauge UnfoldingMajorant.unfoldingModerateGrowth_holds HeightIntegrability.gauLt HeightIntegrability.gauEq c
end RankinSelbergTheory.GenericDualIntegral
end
