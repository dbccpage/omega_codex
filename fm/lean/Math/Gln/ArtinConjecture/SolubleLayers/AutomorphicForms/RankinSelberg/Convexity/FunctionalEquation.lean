import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.EpsilonSize
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.Operations
import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorComparison.FamilyFactors
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Conductors
noncomputable section
namespace ArtinSoluble.X.A12.ConvexityBound
open NumberField Filter Topology Complex ArtinGalois.Aut ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.BaseChangeLemmaOfInputs ArtinGaloisProofs
open LocalCorrespondence (lf WD)
variable {F : Type} [Field F] [NumberField F] {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} {f g : RamanujanSelberg.Form F} {η η' : Fam F}

theorem artinConductor_dual_le (hA : IsArtinConductorExponent) (h : LocalCorrespondence.IsLocalLanglandsData a ε r) {x n} {V U : WD x n} (d : V.IsDual U) : weilDeligneArtinConductor ε U ≤ 2 * n * weilDeligneArtinConductor ε V := by
  have one : ∀ {V U : WD x n}, V.IsDual U → ∀ w, V.ρ w = 1 → U.ρ w = 1 := fun ⟨B, _, k⟩ w e => B.isUnit.mul_left_cancel (by simpa [e] using k w)
  have dim : ∀ S : Submodule ℂ (Fin n → ℂ), (Module.finrank ℂ S : ℚ) ≤ n := fun S => by simpa using S.finrank_le
  have hV := (hA a ε r h x n V).1
  obtain ⟨L, tV⟩ := hV.1
  have tU : WeilDeligneDictionary.Through U L := ⟨tV.1, tV.2.1, fun w a b => one d w (tV.2.2 w a b)⟩
  have eU := (hA a ε r h x n U).1.2 L tU
  qify
  obtain z | pos := (weilDeligneArtinConductor ε V).eq_zero_or_pos
  · rw [← eU, ((WeilDeligneDictionary.condZero' x n U).2 (LocalParameterResInd.unr_dual d ((WeilDeligneDictionary.condZero' x n V).1 (z ▸ hV)))).2 L tU]; simp [z]
  let c (V : WD x n) (i) : ℚ := (Nat.card (WeilDeligneDictionary.ramGroup L i) : ℚ) / Nat.card (WeilDeligneDictionary.ramGroup L 0) * (n - Module.finrank ℂ (WeilDeligneDictionary.ramFix V L i))
  have c0 : ∀ V i, 0 ≤ c V i := fun V i => mul_nonneg (by positivity) (sub_nonneg.2 (dim _))
  have le : ∀ {V U : WD x n}, V.IsDual U → ∀ i, c U i ≤ n * c V i := fun {V U} d i => by
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (mul_left_comm ..).le
    by_cases t : WeilDeligneDictionary.ramFix V L i = ⊤
    · have k : ∀ A : Matrix (Fin n) (Fin n) ℂ, LinearMap.ker (A - 1).mulVecLin = ⊤ ↔ A = 1 := fun A =>
        LinearMap.ker_eq_top.trans (Matrix.toLin'.map_eq_zero_iff.trans sub_eq_zero)
      rw [t, show WeilDeligneDictionary.ramFix U L i = ⊤ from iInf₂_eq_top.2 fun w m => (k _).2 (one d w ((k _).1 (iInf₂_eq_top.1 t w m)))]; simp
    have : (Module.finrank ℂ (WeilDeligneDictionary.ramFix V L i) : ℚ) + 1 ≤ n := by norm_cast; simpa using Submodule.finrank_lt t
    exact (sub_le_self _ (by positivity)).trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have sum : ∑ᶠ i, c U i ≤ n * ∑ᶠ i, c V i := by
    by_cases fin : (Function.support (c U)).Finite
    · rw [mul_finsum]
      exact finsum_le_finsum' fin (fin.subset fun i m z => m (mul_eq_zero_of_right _
        (le_antisymm ((le (LocalParameterResInd.dual_symm d) i).trans (by rw [z, mul_zero])) (c0 ..)))) (le d)
    · rw [finsum_of_infinite_support fin]; exact mul_nonneg (by positivity) (finsum_nonneg (c0 V))
  have lV : ∑ᶠ i, c V i ≤ weilDeligneArtinConductor ε V := (le_add_of_nonneg_right (sub_nonneg.2 (Nat.cast_le.2 (Submodule.finrank_mono (show V.inertiaInvariantsKerMonodromy ≤ V.inv from inf_le_left))))).trans (hV.2 L tV).le
  have lU : weilDeligneArtinConductor ε U ≤ ∑ᶠ i, c U i + n := eU.ge.trans (add_le_add le_rfl ((sub_le_self _ (by positivity)).trans (dim _)))
  have : (1 : ℚ) ≤ weilDeligneArtinConductor ε V := by exact_mod_cast pos
  nlinarith [n.cast_nonneg (α := ℚ)]

theorem cond_le (hA : IsArtinConductorExponent) (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hK : TensorConductorInequality) (h : LocalCorrespondence.IsLocalLanglandsData a ε r) {R : ℕ} (hf : Sph f.φ) (hg : Sph g.φ) (fR : f.n ≤ R) (gR : g.n ≤ R)
    (hη : IsRankinSelbergFamily r f g η) : ∏ᶠ v, RamanujanSelberg.q v ^ weilDeligneArtinConductor ε (η.fin v) ≤ (ArtinGalois.AutomorphicAnalyticInputs.cond f * ArtinGalois.AutomorphicAnalyticInputs.cond g) ^ (R + R * (2 * R)) := by
  have le : ∀ v, weilDeligneArtinConductor ε (η.fin v) ≤ (R + R * (2 * R)) * (aExp f v + aExp g v) := fun v => by
    obtain ⟨φ, ψ, ψ', hφ, hψ, ⟨e, d, -⟩, t⟩ := hη
    have u := EpsilonGammaBounds.aW_le_of_isTen hK h (t.1 v)
    have w := artinConductor_dual_le hA h (d v)
    rw [EpsilonGammaBounds.aW_cast_eq, ← EpsilonGammaBounds.aExp_eq hT h hg hψ] at w
    grw [u, w, ← EpsilonGammaBounds.aExp_eq hT h hf hφ, ← e, ← hφ.choose, ← hψ.choose, fR, gR, mul_add, ← mul_assoc]
    gcongr <;> omega
  have z : ∀ f : RamanujanSelberg.Form F, Sph f.φ → ∀ᶠ v in cofinite, aExp f v = 0 := fun f h => (EpsilonGammaBounds.unr_ev f h).mono fun v => ((hT.conductorInfCharCompat₂ F f h).1 v).2
  obtain ⟨T, z⟩ : ∃ T : Finset _, ∀ v ∉ T, aExp f v = 0 ∧ aExp g v = 0 := ⟨(eventually_cofinite.1 ((z f hf).and (z g hg))).toFinset, by simp⟩
  have k : ∀ e : RamanujanSelberg.Pl F → ℕ, (∀ v ∉ T, e v = 0) → ∏ᶠ v, RamanujanSelberg.q v ^ e v = ∏ v ∈ T, RamanujanSelberg.q v ^ e v := fun e he =>
    finprod_eq_prod_of_mulSupport_subset _ (Function.mulSupport_subset_iff'.2 fun v m => by simp [he v m])
  have p := fun f : RamanujanSelberg.Form F => zero_le_one.trans (EpsilonGammaBounds.one_le_cF f)
  refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg (p f) (p g)) (mul_le_mul (EpsilonGammaBounds.finite_conductor_le_cond f) (EpsilonGammaBounds.finite_conductor_le_cond g) (p g) ((p f).trans (EpsilonGammaBounds.finite_conductor_le_cond f))) _)
  rw [k _ fun v m => by simpa [z v m] using le v, EpsilonGammaBounds.cF, EpsilonGammaBounds.cF, k _ (z · · |>.1), k _ (z · · |>.2), ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun v _ => pow_nonneg (zero_le_one.trans (EpsilonGammaBounds.q_one v)) _) fun v _ => ?_
  rw [← pow_add, ← pow_mul']; exact pow_le_pow_right₀ (EpsilonGammaBounds.q_one v) (le v)

theorem isRankinSelbergFamily_dual [IsCMField F] (hη : IsRankinSelbergFamily r f g η) (d : Dual η η') : IsRankinSelbergFamily r g f η' := by
  obtain ⟨φ, ψ, ψ', hφ, hψ, dψ, t⟩ := hη
  obtain ⟨φ', dφ⟩ := LocalParameterResInd.ex_dual φ
  have t := FunctionalEquationOperations.tensor_family_dual dφ (LocalParameterResInd.dual_flip dψ) d t
  exact ⟨ψ, φ, φ', hψ, hφ, dφ, fun v => LocalParameterResInd.isTensor_symm₂ (t.1 v), fun w h => absurd h (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w)),
    fun w h => (t.2.2 w h).trans (LocalParameterResInd.tensor_complex_comm ..)⟩

theorem finOrd (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (h : LocalCorrespondence.IsLocalLanglandsData a ε r) (hf : Sph f.φ) (hg : Sph g.φ) (hη : IsRankinSelbergFamily r f g η) {E} (hE : IsFin η (fun s => (s - 1) ^ δ f g) E) : FinOrd E := by
  have R := hT.rankinSelbergFinitePart₂ a ε r h F f g η hf hg hη
  have un := fun {p E'} (k : IsFin η p E') => a12_ht.fin_unique (a12_ht.exists_frobs hT) hE k (by fun_prop)
  by_cases! tw : ∃ t, ArtinGalois.AutomorphicAnalyticInputs.Tw f g t
  · obtain ⟨t, tw⟩ := tw
    obtain ⟨E', k, o, nz⟩ := R.2 t tw
    have u := un k (by fun_prop)
    obtain ⟨rfl, n⟩ : t = 0 ∧ δ f g ≠ 0 := by simpa [nz (1 + t * I) (by simp)] using u (1 + t * I)
    rw [show δ f g = 1 by simpa [δ] using n] at u
    rwa [Continuous.ext_on (dense_compl_singleton 1) hE.1.continuous k.1.continuous fun z (m : z ≠ 1) => by simpa [sub_eq_zero, m] using u z]
  · obtain ⟨E', k, o, -⟩ := R.1 tw
    rwa [show E = E' from funext fun s => by simpa [δ, ← a12_ht.tw_zero, tw] using un k (differentiable_const 1) s]

theorem exists_fin (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (h : LocalCorrespondence.IsLocalLanglandsData a ε r) (hf : Sph f.φ) (hg : Sph g.φ) (hη : IsRankinSelbergFamily r f g η) :
    ∃ p E, Differentiable ℂ p ∧ IsFin η p E ∧ ∀ s : ℂ, 1 ≤ s.re → E s ≠ 0 := by
  have R := hT.rankinSelbergFinitePart₂ a ε r h F f g η hf hg hη
  by_cases! tw : ∃ t, ArtinGalois.AutomorphicAnalyticInputs.Tw f g t
  · obtain ⟨E, k, -, nz⟩ := R.2 _ tw.choose_spec; exact ⟨_, E, by fun_prop, k, nz⟩
  · obtain ⟨E, k, -, nz⟩ := R.1 tw; exact ⟨_, E, differentiable_const 1, k, nz⟩

theorem ev_ne {P : ℂ → ℂ} (d : Differentiable ℂ P) {w} (n : P w ≠ 0) (z) : ∀ᶠ s in 𝓝[≠] z, P s ≠ 0 :=
  not_frequently.1 fun h => n (congrFun (AnalyticOnNhd.eq_of_frequently_eq (fun z _ => d.analyticAt z) analyticOnNhd_const h) w)

theorem partial_eq {p E Λ Φ S} (hp : Differentiable ℂ p) (hE : IsFin η p E) (nz : ∀ s : ℂ, 1 ≤ s.re → E s ≠ 0) (hΦ : IsGeometricFrobeniusFamily Φ) (m : MeromorphicOn Λ .univ) (l : IsPartialLFunction₃ Φ S η Λ) (z) :
    ∀ᶠ s in 𝓝[≠] z, ∏ v ∈ S, (η.fin v).WeilDeligneLFactorInv (Φ v) s ≠ 0 ∧ p s * Λ s - E s * ∏ v ∈ S, (η.fin v).WeilDeligneLFactorInv (Φ v) s = 0 := by
  have d : Differentiable ℂ fun s => ∏ v ∈ S, (η.fin v).WeilDeligneLFactorInv (Φ v) s := .fun_finsetProd fun v _ => LEpsilonFactorComparison₂.differentiable_Linv _ _
  obtain ⟨x, l⟩ := l
  obtain ⟨w, lt⟩ := exists_gt (max x 1)
  have far : ∀ᶠ s in 𝓝 (w : ℂ), ∏ v ∈ S, (η.fin v).WeilDeligneLFactorInv (Φ v) s ≠ 0 ∧ p s * Λ s - E s * ∏ v ∈ S, (η.fin v).WeilDeligneLFactorInv (Φ v) s = 0 := by
    filter_upwards [(continuous_re.tendsto w).eventually_const_lt lt] with s h
    rw [max_lt_iff] at h
    obtain ⟨y, hy, e⟩ := hE.2 Φ hΦ s h.2
    rw [hy.unique ((S.hasProd _).mul_compl (l s h.1).1), Finset.prod_inv_distrib] at e
    generalize ∏ v ∈ S, (η.fin v).WeilDeligneLFactorInv (Φ v) s = P at e
    have n : P ≠ 0 := fun z => nz s h.2.le (by simp [e, z])
    exact ⟨n, by rw [e]; field_simp; ring⟩
  have M : MeromorphicOn (fun s => p s * Λ s - E s * ∏ v ∈ S, (η.fin v).WeilDeligneLFactorInv (Φ v) s) .univ := fun z u =>
    ((hp.analyticAt z).meromorphicAt.mul (m z u)).sub ((hE.1.mul d).analyticAt z).meromorphicAt
  exact (ev_ne d far.self_of_nhds.1 z).and (meromorphicOrderAt_eq_top_iff.1 (by_contra fun n =>
    M.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ trivial (Set.mem_univ ↑w) n (meromorphicOrderAt_eq_top_iff.2 ((far.mono fun _ => And.right).filter_mono nhdsWithin_le_nhds))))

theorem eqn [IsCMField F] (hS : ArtinGalois.DeligneLocalConstants.StdEx) (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (h : LocalCorrespondence.IsLocalLanglandsData a ε r) (hf : Sph f.φ) (hg : Sph g.φ) (hη : IsRankinSelbergFamily r f g η) (d : Dual η η') {E Φ}
    (hE : IsFin η (fun s => (s - 1) ^ δ f g) E) (hΦ : IsGeometricFrobeniusFamily Φ) (z) : ∀ᶠ s : ℂ in 𝓝[≠] z, s.re < 0 → ∃ x, HasProd (fun v => ((η'.fin v).WeilDeligneLFactorInv (Φ v) (1 - s))⁻¹) x ∧
      ‖E s‖ = ‖s - 1‖ ^ δ f g * (((|discr F| : ℤ) : ℝ) ^ η.n * ∏ᶠ v, RamanujanSelberg.q v ^ weilDeligneArtinConductor ε (η.fin v)) ^ (1 / 2 - s.re) * ‖epsilonInfinite η‖ * ‖x‖ * ‖invLFactorInfinite η s / invLFactorInfinite η' (1 - s)‖ := by
  obtain ⟨D, hD⟩ := (hS F).1
  obtain ⟨one, nm⟩ := hT.epsAbs a ε r h F f g η D Φ hf hg (.inl hη) hD hΦ
  obtain ⟨S, sub, Λ, Λ', m, m', l, l', fe⟩ := ((eventually_ge_atTop (eventually_cofinite.1 one).toFinset).and (hT.rankinSelbergFunctionalEquation₂ a ε r h F f g η hf hg hη D Φ η' hD hΦ d)).exists
  obtain ⟨p, E', hp, hE', nz⟩ := exists_fin hT h hg hf (isRankinSelbergFamily_dual hη d)
  have t : Tendsto (1 - ·) (𝓝[≠] z) (𝓝[≠] (1 - z)) := ((Homeomorph.subLeft (1 : ℂ)).map_punctured_nhds_eq z).le
  have cod : 𝓝[≠] z ≤ codiscrete ℂ := fun s m => by simpa using disjoint_principal_right.1 (mem_codiscrete.1 m z)
  filter_upwards [fe.filter_mono cod, partial_eq (by fun_prop) hE (a12_ht.nonzero hT h hf hg hη hE) hΦ m l z, t.eventually (partial_eq hp hE' nz hΦ m' l' _),
    t.eventually (ev_ne (FunctionalEquationOperations.diff_invLFactorInfinite η') (FunctionalEquationOperations.invLFactorInfinite_pt η').exists.choose_spec _)] with s fe ⟨n, e⟩ ⟨n', e'⟩ ni lt
  obtain ⟨x, hx, q⟩ := hE'.2 Φ hΦ (1 - s) (by rw [sub_re, one_re]; linarith)
  refine ⟨x, hx, ?_⟩
  rw [← nm, finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v m => sub ((Set.Finite.mem_toFinset _).2 fun k => m (k.2 s))]
  simp only [← norm_pow, ← norm_mul]; congr 1
  rw [q, sub_eq_zero, mul_assoc, mul_right_inj' (left_ne_zero_of_mul (q ▸ nz (1 - s) (by simpa using lt.le)))] at e'
  rw [e', ArtinGalois.Par.num, ArtinGalois.Par.den, Finset.prod_mul_distrib] at fe
  rw [← mul_div_assoc, eq_div_iff ni]
  apply mul_left_cancel₀ (mul_ne_zero n n')
  linear_combination (s - 1) ^ δ f g * fe - (∏ v ∈ S, (η'.fin v).WeilDeligneLFactorInv (Φ v) (1 - s)) * invLFactorInfinite η' (1 - s) * e

end ArtinSoluble.X.A12.ConvexityBound
