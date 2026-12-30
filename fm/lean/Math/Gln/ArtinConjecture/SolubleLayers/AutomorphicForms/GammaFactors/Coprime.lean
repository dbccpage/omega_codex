import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.LocalDuality
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.TwistParameters
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.TwistParameter
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.Gamma
noncomputable section
namespace ArtinSoluble.X.d10
open Z Form FC Polynomial
open LocalCorrespondence (WD LF Ms IsLocalLanglandsData)
open LocalCorrespondence.LF (deg nrm)
namespace GammaFactorCoprime
variable {x : LF} {n : ℕ} {V U V' U' : WD x n} {Φ Φ' : x.W} {a a' : LocalCorrespondence.ArtinMapFamily} {ε ε' : LocalCorrespondence.EpsilonFactorFunction} {r r' : LocalCorrespondence.Rec} (D : Ms x)

def ga (ε : LocalCorrespondence.EpsilonFactorFunction) (V V' : WD x n) (Φ : x.W) (s : ℂ) : ℂ := V.eps ε Φ D.ψ s * V.WeilDeligneLFactorInv Φ s / V'.WeilDeligneLFactorInv Φ (1 - s)

theorem nonempty_model₂ (x : LF) : Nonempty (LocalCorrespondence.LocalFieldModel x) := LocalCorrespondence.Fin0.modelNonempty_holds x

theorem gammaFactor_congr (L : IsLocalLanglandsData a ε r) (L' : IsLocalLanglandsData a' ε' r') (i : V.Iso U) (d : V.IsDual V') (d' : U.IsDual U') (h : deg Φ = -1) (h' : deg Φ' = -1) (s) :
    ga D ε V V' Φ s = ga D ε' U U' Φ' s := by
  obtain ⟨M⟩ := nonempty_model₂ x
  simp only [ga, WeilDeligneDictionary.Fin1.pLE _ M _ _ _ _ h, WeilDeligneDictionary.Fin1.pLE _ M _ _ _ _ h']
  rw [LocalCorrespondence.LocalFieldBasicFacts.eps WeilDeligneDictionary.flat WeilDeligneDictionary.Fin1.pEps M _ _ _ _ _ _ (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal _ _ _ L _ M).2.1 h,
    LocalCorrespondence.LocalFieldBasicFacts.eps WeilDeligneDictionary.flat WeilDeligneDictionary.Fin1.pEps M _ _ _ _ _ _ (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal _ _ _ L' _ M).2.1 h',
    (WeilDeligneDictionary.Fin1.pDual _ M _ _ _).1 d, (WeilDeligneDictionary.Fin1.pDual _ M _ _ _).1 d', ((WeilDeligneDictionary.pIso _ M _).1 _ _).1 i]

theorem nrm_add (s t) (u : x.W) : nrm (s + t) u = nrm s u * nrm t u := by simp only [nrm, mul_add, Complex.cpow_add _ _ (q_ne x)]

theorem shift {t : ℂ} (hN : U.N = V.N) (h : ∀ u, U.ρ u = nrm t u • V.ρ u) (d : deg Φ = -1) (s) :
    U.WeilDeligneLFactorInv Φ s = V.WeilDeligneLFactorInv Φ (s + t) ∧ ∀ ε ψ, U.eps ε Φ ψ s = V.eps ε Φ ψ (s + t) := by
  have i : U.inv = V.inv := iInf_congr fun u => iInf_congr fun z => by rw [h, show nrm t u = 1 by simp [nrm, z], one_smul]
  have e : (x.q : ℂ) ^ (-s) • U.ρ Φ = (x.q : ℂ) ^ (-(s + t)) • V.ρ Φ := by rw [h, smul_smul, nrm, d, neg_add, Complex.cpow_add _ _ (q_ne x)]; simp
  have tr : U.tr * nrm s = V.tr * nrm (s + t) := funext fun u => by simp only [Pi.mul_apply, WD.tr, h, nrm_add, Matrix.trace_smul, smul_eq_mul]; ring
  simp only [WD.WeilDeligneLFactorInv, WD.eps, WD.inertiaInvariantsKerMonodromy, i, hN, neg_smul, e, tr, implies_true, and_self]

theorem gamma_unramifiedTwist_shift {t : ℂ} (hN : U.N = V.N) (h : ∀ u, U.ρ u = nrm t u • V.ρ u) (d : deg Φ = -1) (du : V.IsDual V') (ε) :
    ∃ U', U.IsDual U' ∧ ∀ s, ga D ε U U' Φ s = ga D ε V V' Φ (s + t) := by
  obtain ⟨U', hN', h'⟩ : ∃ U' : WD x n, U'.N = V'.N ∧ ∀ u, U'.ρ u = nrm (-t) u • V'.ρ u := ⟨LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ V' (-t), rfl, fun _ => rfl⟩
  refine ⟨U', du.imp fun B b => ⟨by rw [hN, hN', b.1], fun u => ?_⟩, fun s => ?_⟩
  · rw [h, h', Matrix.transpose_smul, smul_mul_assoc, smul_mul_smul, b.2, ← nrm_add]; simp [nrm]
  · rw [ga, ga, (shift hN h d s).1, (shift hN h d s).2, (shift hN' h' d _).1, ← sub_eq_add_neg, sub_sub]

theorem surj (x : LF) {y : ℂ} (h : y ≠ 0) : ∃ s : ℂ, (x.q : ℂ) ^ (-s) = y := ⟨-(y.log / Complex.log x.q), by
  rw [neg_neg, Complex.cpow_def_of_ne_zero (q_ne x), mul_div_cancel₀, Complex.exp_log h]
  rw [← Complex.natCast_log, Complex.ofReal_ne_zero]; exact (Real.log_pos (Nat.one_lt_cast.2 (one_lt_q x))).ne'⟩

theorem unram (c : x.W →* ℂˣ) (h : ∀ u, deg u = 0 → (c u : ℂ) = 1) (d : deg Φ = -1) : ∃ t : ℂ, (x.q : ℂ) ^ (-t) = c Φ ∧ ∀ u, c u = nrm t u := by
  refine (surj x (c Φ).ne_zero).imp fun t e => ⟨e, fun u => ?_⟩
  have := h (u * Φ ^ deg u) (show deg u + deg u * deg Φ = 0 by simp [d])
  rw [map_mul, map_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val, ← e, ← Complex.cpow_int_mul, mul_neg, Complex.cpow_neg] at this
  exact eq_of_mul_inv_eq_one this

theorem poly {H : ℂ[X]} {c b : ℂ} {f : ℤ} (H0 : H.eval 0 ≠ 0) (hH : ∀ s : ℂ, H.eval ((x.q : ℂ) ^ (-s)) = V.WeilDeligneLFactorInv Φ (s + c))
    (ne : ∀ s : ℂ, 1 / 2 ≤ s.re → V.WeilDeligneLFactorInv Φ s ≠ 0 ∧ V'.WeilDeligneLFactorInv Φ s ≠ 0) (b0 : b ≠ 0) (he : ∀ s, V.eps ε Φ D.ψ s = b * (x.q : ℂ) ^ (-(f * s))) :
    ∃ (Hd : ℂ[X]) (m : ℕ), IsCoprime H Hd ∧ ∀ s : ℂ, 1 / 2 ≤ (s + c).re →
      H.eval ((x.q : ℂ) ^ (-s)) * (ga D ε V V' Φ (s + c))⁻¹ * ((x.q : ℂ) ^ (-s)) ^ m = Hd.eval ((x.q : ℂ) ^ (-s)) := by
  have nz (s : ℂ) : (x.q : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.2 (.inl (q_ne x))
  obtain ⟨Hd, m, e⟩ : ∃ (Hd : ℂ[X]) (m : ℕ), ∀ s : ℂ, Hd.eval ((x.q : ℂ) ^ (-s)) = V'.WeilDeligneLFactorInv Φ (1 - (s + c)) / V.eps ε Φ D.ψ (s + c) * ((x.q : ℂ) ^ (-s)) ^ m := by
    obtain ⟨G, hG⟩ := exists_poly V' Φ (x.q ^ (c - 1))
    obtain ⟨i, j, hf⟩ : ∃ i j : ℕ, f = i - j := ⟨f.toNat, (-f).toNat, by omega⟩
    refine ⟨.C (b * x.q ^ (-(f * c)))⁻¹ * G.reverse * .X ^ j, G.natDegree + i, fun s => ?_⟩
    let _ := invertibleOfNonzero (inv_ne_zero (nz (-s)))
    rw [linv_eq_det_one_sub_frobenius, show -(1 - (s + c)) = - -s + (c - 1) by ring, Complex.cpow_add _ _ (q_ne x), ← hG, Complex.cpow_neg _ (-s), he,
      show -(f * (s + c)) = i * -s - j * -s + -(f * c) by push_cast [hf]; ring, Complex.cpow_add _ _ (q_ne x), Complex.cpow_sub _ _ (q_ne x),
      ← eval₂_id (p := G), ← eval₂_reverse_mul_pow]
    simp only [invOf_eq_inv, inv_inv, eval₂_id, Complex.cpow_nat_mul, eval_mul, eval_C, eval_pow, eval_X, pow_add, inv_pow]
    have := nz (-s); field_simp
  refine ⟨Hd, m, (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2 fun y => ?_, fun s l => ?_⟩
  · obtain rfl | y0 := eq_or_ne y 0; · exact .inl H0
    obtain ⟨s, rfl⟩ := surj x y0
    rw [coe_aeval_eq_eval, hH, e, he]
    exact (le_total (1 / 2) (s + c).re).imp (fun l => (ne _ l).1) fun l =>
      mul_ne_zero (div_ne_zero (ne _ (by rw [Complex.sub_re, Complex.one_re]; linarith)).2 (mul_ne_zero b0 (nz _))) (pow_ne_zero _ (nz _))
  · have := (ne _ l).1; rw [hH, e, ga]; field_simp

theorem lInverse_ne_zero {K : IntermediateField ℚ Qb} [NumberField K] {P : AutomorphicRepresentationsGL.Cusp K (Fin n)} (n0 : 0 < n) (u : P.Unitary) (L : IsLocalLanglandsData a ε r) {w V V' Φ}
    (i : (r _ _ (TwistParameter.irr P w)).Iso V) (du : V.IsDual V') (d : deg Φ = -1) (s : ℂ) (l : 1 / 2 ≤ s.re) : V.WeilDeligneLFactorInv Φ s ≠ 0 ∧ V'.WeilDeligneLFactorInv Φ s ≠ 0 := by
  obtain ⟨M, e, c⟩ := LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.lf w) (WeilDeligneTheory.ptV K w) (.refl _) ⟨fun _ => rfl, rfl⟩
  have sm : SymmetricPowerDeduction.Loc.Small (M.par V) := by
    rw [← ((WeilDeligneDictionary.pIso _ M _).1 _ _).1 i, (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε r L _ M).2.2]
    obtain ⟨x, c'⟩ := M; change x = _ at e; subst e; obtain rfl : c' = .refl _ := c
    exact LocalHarmonicAnalysis.cuspidal_exponents_small LocalCoefficients.wlf (LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) LocalHarmonicAnalysis.locAll.1 (WeilDeligneTheory.ptV K w) _ P n0 u
  simp only [WeilDeligneDictionary.Fin1.pLE _ M _ _ _ _ d]; rw [(WeilDeligneDictionary.Fin1.pDual _ M _ _ _).1 du]
  exact ⟨CyclicBaseChange.TateFactorOrders.parameterLFactorInv_ne_zero₂ _ fun a m => by linarith [(abs_lt.1 (sm a m)).1],
    CyclicBaseChange.TateFactorOrders.parameterLFactorInv_ne_zero₂ _ (Multiset.forall_mem_map_iff.2 fun a m => by dsimp only; linarith [(abs_lt.1 (sm a m)).2])⟩

theorem gamma_eq {π : Form} {w V V' Φ} {D : Ms (LocalCorrespondence.lf w)} (L : IsLocalLanglandsData a ε r) (h : π.IsPar w V) (du : V.IsDual V') (d : deg Φ = -1) (std : IsStdPsi w D.ψ) :
    π.gamma w = fun s => ga D ε V V' Φ (s + π.x) := by
  have key {P : (ℂ → ℂ) → Prop} {f} (h : P f) (u : ∀ g, P g → g = f) : Classical.epsilon P = f := u _ (Classical.epsilon_spec ⟨f, h⟩)
  refine key ⟨a, ε, r, V, V', Φ, D.ψ, L, h, du, d, std, fun _ => rfl⟩ ?_
  rintro g ⟨_, _, _, U, U', Φ', ψ, L', h', du', d', std', e⟩
  obtain rfl : ψ = D.ψ := ((C.Zeta.TateFactors.isStdPsi_iff (x := WeilDeligneTheory.ptV π.K w)).1 std').trans ((C.Zeta.TateFactors.isStdPsi_iff (x := WeilDeligneTheory.ptV π.K w)).1 std).symm
  exact funext fun s => (e s).trans (gammaFactor_congr D L' L (h'.unique h) du' du d' d _)

theorem exists_std {K : Type} [Field K] [NumberField K] (w : RamanujanSelberg.Pl K) {ψ} (h : IsStdPsi w ψ) (ne : ψ ≠ 1) : ∃ D : Ms (LocalCorrespondence.lf w), IsStdPsi w D.ψ :=
  ((llc.2.1.1 (LocalCorrespondence.lf w)).2.1 ψ h.1 ne).imp fun _ e => by rwa [e]

theorem par_tw {K : IntermediateField ℚ Qb} [NumberField K] {P : AutomorphicRepresentationsGL.Cusp K (Fin n)} (L : IsLocalLanglandsData a ε r) {w V} (i : (r _ _ (TwistParameter.irr P w)).Iso V) {η : AutomorphicRepresentationsGL.Hecke K}
    (un : η.Unr w) (y : ℝ) {ϖ : (LocalCorrespondence.lf w).Kˣ} (hϖ : ‖ϖ.val‖ = ((LocalCorrespondence.lf w).q : ℝ)⁻¹) : ∃ t : ℂ, ((LocalCorrespondence.lf w).q : ℂ) ^ (-(y + t)) = η.loc w ϖ ∧
      ∃ U, (r _ _ (TwistParameter.irr (P.tw (unit η y)) w)).Iso U ∧ U.N = V.N ∧ ∀ u, U.ρ u = nrm t u • V.ρ u := by
  obtain ⟨Φ, d⟩ := exists_frob (LocalCorrespondence.lf w); obtain ⟨Y, hN, hY⟩ := TwistParameter.tw P w L (unit η y)
  obtain ⟨c, hc⟩ : ∃ c : (LocalCorrespondence.lf w).W →* ℂˣ, ∀ u, c u = (unit η y).loc w (a (LocalCorrespondence.lf w) u) := ⟨((unit η y).loc w).comp (a (LocalCorrespondence.lf w)), fun _ => rfl⟩
  obtain ⟨t, e, h⟩ := unram c (fun u z => by
    have := (L.1 _).2.1 u; rw [z, zpow_zero] at this; rw [hc, unit_loc, un _ this, this]; simp) d
  refine ⟨t, by rw [neg_add, Complex.cpow_add _ _ (q_ne _), e, hc]; exact unit_frob un y L.1 d hϖ, ?_⟩
  simpa only [h] using TwistParameter.exists_iso c (iso_symm i) Y hN fun u => by rw [hc]; exact hY u

theorem field_eq {π π' : Form} (h : π.G = π'.G) : π.K = π'.K := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup π.K, ← InfiniteGalois.fixedField_fixingSubgroup π'.K]; exact congrArg _ h

set_option maxHeartbeats 800000 in
theorem twist {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {π π' : Form} {χ v φ z} (t : π.IsTwist ι χ π') (hv : v.char ≠ p) (un : ∀ i ∈ π.G, i ∈ v.I → χ i = 1)
    (fr : IsFrob π.G v φ) (hz : ι z = χ φ) {V V'} {D : Ms (LocalCorrespondence.lf (π.pl v))} (h : π.IsPar (π.pl v) V) (du : V.IsDual V') (std : IsStdPsi _ D.ψ) :
    ∃ t : ℂ, ((LocalCorrespondence.lf (π.pl v)).q : ℂ) ^ (-t) = z ∧ ∀ s : ℂ, π'.gamma (π'.pl v) s = π.gamma (π.pl v) (t + s) ∧
      (π'.euler (π'.pl v)).eval (((LocalCorrespondence.lf (π.pl v)).q : ℂ) ^ (-s)) = (π.euler (π.pl v)).eval (((LocalCorrespondence.lf (π.pl v)).q : ℂ) ^ (-(t + s))) := by
  obtain ⟨η, av⟩ : ∃ η : AutomorphicRepresentationsGL.Hecke π.K, IsPadicAvatar₂ ι η χ := by
    obtain ⟨⟨K, _⟩, e, av⟩ := t.alg; obtain rfl : K = π.K := field_eq e
    obtain ⟨η, -, -, av⟩ := av.exists_hecke; exact ⟨η, av⟩
  replace un := (av.unr_iff hv).2 un
  obtain ⟨_, hϖ⟩ := PadicHeckeCharacter.frob_recip (K := π.K) fr; generalize PadicHeckeCharacter.recip π.K v _ = ϖ at hϖ
  obtain ⟨a, ε, r, L⟩ := llc.2.2.1; obtain ⟨Φ, d⟩ := exists_frob (LocalCorrespondence.lf (π.pl v))
  obtain ⟨P, hP⟩ := π.exists_isCusp; obtain ⟨Q, hQ⟩ := π'.exists_isCusp
  obtain ⟨K, f, x, o, s, k, i⟩ := π'; obtain rfl : K = π.K := field_eq t.field
  obtain ⟨hn, eq⟩ := t.cusp hP av hQ
  obtain ⟨n, _⟩ := f; obtain rfl : π.f.n = n := hn; obtain rfl := eq_of_heq eq
  obtain ⟨c, e, U, iso, hN, hU⟩ := par_tw L ((TwistParameter.par_iff L hP).1 h) un (x - π.x) hϖ
  have h' := (TwistParameter.par_iff L hQ).2 iso
  obtain ⟨U', du', g⟩ := gamma_unramifiedTwist_shift D hN hU d du ε
  refine ⟨_, e.trans (ι.injective (hz.trans (av.frob hv un fr hϖ))).symm, fun s => ?_⟩
  rw [gamma_eq L h du d std, h.euler_spec d]; beta_reduce
  rw [show (x - π.x : ℝ) + c + s + π.x = s + x + c by push_cast; ring]
  exact ⟨(congrFun (gamma_eq L h' du' d std) s).trans (g _), (h'.euler_spec d s).trans (shift hN hU d _).1⟩

theorem euler_zero (π : Form) (w) : (π.euler w).eval 0 = 1 := by
  obtain ⟨V, h⟩ := π.exists_isPar w; obtain ⟨Φ, d⟩ := exists_frob (LocalCorrespondence.lf w); rw [h.eval_euler d]; simp

theorem eps_mono (lw : ArtinGalois.ZZ.LocWell) {π : Form} (tc : ArtinGalois.ZZ.IsOverTotallyComplexField π) {w V Φ} {D : Ms (LocalCorrespondence.lf w)} (L : IsLocalLanglandsData a ε r) (h : π.IsPar w V) (d : deg Φ = -1) (std : IsStdPsi w D.ψ) :
    ∃ (b : ℂ) (f : ℤ), b ≠ 0 ∧ ∀ s, V.eps ε Φ D.ψ s = b * ((LocalCorrespondence.lf w).q : ℂ) ^ (-(f * s)) := by
  have key {P : (ℂ → ℂ) → Prop} {f} (h : P f) (u : ∀ g, P g → g = f) : Classical.epsilon P = f := u _ (Classical.epsilon_spec ⟨f, h⟩)
  have e : ArtinGalois.ZZ.epsF π w = fun s => V.eps ε Φ D.ψ (s + π.x) := by
    refine key ⟨a, ε, r, V, Φ, D.ψ, L, h, d, std, fun _ => rfl⟩ ?_
    rintro g ⟨_, _, _, U, Φ', ψ, L', h', d', std', e⟩
    obtain rfl : ψ = D.ψ := ((C.Zeta.TateFactors.isStdPsi_iff (x := WeilDeligneTheory.ptV π.K w)).1 std').trans ((C.Zeta.TateFactors.isStdPsi_iff (x := WeilDeligneTheory.ptV π.K w)).1 std).symm
    obtain ⟨M⟩ := nonempty_model₂ (LocalCorrespondence.lf w); funext s
    rw [e, LocalCorrespondence.LocalFieldBasicFacts.eps WeilDeligneDictionary.flat WeilDeligneDictionary.Fin1.pEps M _ _ _ _ _ _ (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal _ _ _ L _ M).2.1 d,
      LocalCorrespondence.LocalFieldBasicFacts.eps WeilDeligneDictionary.flat WeilDeligneDictionary.Fin1.pEps M _ _ _ _ _ _ (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal _ _ _ L' _ M).2.1 d', ((WeilDeligneDictionary.pIso _ M _).1 _ _).1 (h'.unique h)]
  obtain ⟨_, _, _, -, -, -, -, -, -, -, c, m, c0, H⟩ := lw.1 π w tc
  refine ⟨c * ((LocalCorrespondence.lf w).q : ℂ) ^ (m * π.x : ℂ), m, mul_ne_zero c0 (Complex.cpow_ne_zero_iff.2 (.inl (q_ne _))), fun s => ?_⟩
  specialize H (s - π.x); simp only [e, sub_add_cancel] at H
  rw [H, mul_sub, neg_sub, sub_eq_add_neg, Complex.cpow_add _ _ (q_ne _), mul_assoc]

end GammaFactorCoprime

open GammaFactorCoprime in
theorem gammaFactor_coprimality_holds : ArtinGalois.ZZ.HeckePolynomialsCoprime := fun lw p _ B _ π v le hv => by
  obtain ⟨a, ε, r, L⟩ := llc.2.2.1; obtain ⟨Φ, d⟩ := exists_frob (LocalCorrespondence.lf (π.pl v))
  obtain ⟨P, hP⟩ := π.exists_isCusp; obtain ⟨V, h⟩ := π.exists_isPar (π.pl v)
  obtain ⟨V', du⟩ := (LocalCorrespondence.parameterFacts_of WeilDeligneDictionary.flat WeilDeligneDictionary.Fin1.pEps WeilDeligneDictionary.pIso WeilDeligneDictionary.Fin1.pDual WeilDeligneDictionary.Fin1.parameterTensorCompat_holds LocalCorrespondence.local_langlands_aux_statement_holds LocalCorrespondence.Fin0.modelNonempty_holds).dual _ _ V
  obtain ⟨D, std⟩ := exists_std (π.pl v) ((C.Zeta.TateFactors.isStdPsi_iff (x := WeilDeligneTheory.ptV π.K (π.pl v))).2 rfl) (WeilDeligneTheory.F.psi_good _).2
  obtain ⟨b, f, b0, he⟩ := eps_mono lw (fun g m => B.imaginary (by simpa [mul_assoc] using (Subgroup.normal_of_index_eq_two B.index).conj_mem _ (le m) g⁻¹)) L h d std
  have H0 := (euler_zero π (π.pl v)).trans_ne one_ne_zero
  obtain ⟨Hd, m, co, e⟩ := poly D H0 (h.euler_spec d) (lInverse_ne_zero π.f.pos hP.unitary L ((TwistParameter.par_iff L hP).1 h) du d) b0 he
  refine ⟨Hd, m, co, (irreducible_X.coprime_iff_not_dvd.2 (by rwa [X_dvd_iff, coeff_zero_eq_eval_zero])).symm, fun χ π' φ z t un fr hz => ?_⟩
  obtain ⟨t, rfl, tw⟩ := twist t hv un fr hz h du std
  refine ⟨Polynomial.funext fun y => ?_, 1 - t.re - π.x, fun s l => ?_⟩
  · rw [eval_comp, eval_mul, eval_C, eval_X]
    obtain rfl | y0 := eq_or_ne y 0; · rw [mul_zero, euler_zero, euler_zero]
    obtain ⟨s, rfl⟩ := surj (LocalCorrespondence.lf (π.pl v)) y0
    rw [(tw s).2, neg_add, Complex.cpow_add _ _ (q_ne _)]
  · rw [(tw s).1, gamma_eq L h du d std, ← Complex.cpow_add _ _ (q_ne _), ← neg_add]
    exact e _ (by simp only [Complex.add_re, Complex.ofReal_re]; linarith)

theorem gammaFactor_coprime (_ : ArtinGalois.DeligneLocalConstants.EpsMono) : ArtinGalois.ZZ.HeckePolynomialsCoprime := gammaFactor_coprimality_holds

theorem coprimalityOfExtra_holds : ArtinGalois.ZZ.CoprimalityOfExtra := fun h _ _ _ _ => gammaFactor_coprime h.2.2.2.1.2.1

end ArtinSoluble.X.d10
