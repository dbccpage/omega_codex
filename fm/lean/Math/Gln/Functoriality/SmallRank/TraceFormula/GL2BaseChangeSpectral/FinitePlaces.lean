import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.SelfDualFourierStatement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S
namespace FinitePlaceEulerFactors
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi psi_cont psi_ne)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs La quot_iff)
open SymplecticTransfer (qv)
open Polynomial
variable {K : Type} [Field K] [NumberField K]
theorem bounded_on_vertical_strip_of_laurent {v : Pl K} {e : ℂ → ℂ} (h : La v e) (a b : ℝ) : ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖e s‖ ≤ C := by
  obtain ⟨p, N, hp⟩ := h
  have q1 : 1 < qv v := SymplecticTransfer.one_lt_residueCard₇ v
  have q0 : 0 < qv v := by linarith
  have nx : ∀ s : ℂ, ‖Xs v s‖ = qv v ^ (-s.re) := fun s => by
    rw [Xs, show ((qv v : ℝ) : ℂ) = ((qv v : ℝ) : ℂ) from rfl, Complex.norm_cpow_eq_rpow_re_of_pos q0]
    simp
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (qv v ^ (-a))).exists_bound_of_continuousOn p.continuous.continuousOn
  refine ⟨|M| * (qv v ^ b) ^ N, fun s ha hb => ?_⟩
  have x0 : Xs v s ≠ 0 := LocalHarmonicAnalysis.MirabolicRankinSelberg.residueCardNegPow_ne_zero s
  have e1 : e s = p.eval (Xs v s) * ((Xs v s)⁻¹) ^ N := by
    rw [← hp s, inv_pow]; field_simp
  have b1 : ‖p.eval (Xs v s)‖ ≤ |M| := (hM _ (by
    rw [mem_closedBall_zero_iff, nx]
    exact Real.rpow_le_rpow_of_exponent_le q1.le (by linarith))).trans (le_abs_self _)
  have b2 : ‖(Xs v s)⁻¹‖ ≤ qv v ^ b := by
    rw [norm_inv, nx, Real.rpow_neg q0.le, inv_inv]
    exact Real.rpow_le_rpow_of_exponent_le q1.le hb
  rw [e1, norm_mul, norm_pow]
  exact mul_le_mul b1 (pow_le_pow_left₀ (norm_nonneg _) b2 N) (by positivity) (abs_nonneg _)
theorem poly_prod {ι : Type} (S : Finset ι) (E : ι → ℂ → ℂ) (c : ι → ℂ) (hc : ∀ i, (c i).re = 0)
    (hb : ∀ i (a b : ℝ), ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖E i s‖ ≤ C) : RankinSelbergTheory.Poly fun s => ∏ i ∈ S, E i (s + c i) := by
  intro a b
  choose C hC using fun i => hb i a b
  refine ⟨∏ i ∈ S, C i, 0, fun s h1 h2 => ?_⟩
  rw [pow_zero, mul_one, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hC i _ (by simpa [hc i] using h1) (by simpa [hc i] using h2)
theorem hp_tw {S : Finset (Pl K)} {P : Pl K → ℂ[X]} {Ψ E : Pl K → ℂ → ℂ} {z : Pl K → ℂ} {x : ℝ} (hz : ∀ v, (z v).re = 0)
    (h1 : ∀ v ∉ S, ∀ s : ℂ, x < s.re → Ψ v s * (P v).eval (Xs v s) = 1)
    (h2 : ∀ v, ∀ s : ℂ, x < s.re → (P v).eval (Xs v s) ≠ 0)
    (h3 : ∀ v ∈ S, ∀ s : ℂ, x < s.re → E v s = Ψ v s * (P v).eval (Xs v s))
    {s : ℂ} (hs : x < s.re) {a : ℂ} (ha : HasShiftedEulerProduct P z s a) : HasProd (fun v => Ψ v (s + z v)) ((∏ v ∈ S, E v (s + z v)) * a) := by
  have r : ∀ v, x < (s + z v).re := fun v => by simpa [hz v] using hs
  rw [mul_comm]
  refine RankinSelbergTheory.C4.hp_mod (f := fun v => ((P v).eval (Xs v (s + z v)))⁻¹) (g := fun v => Ψ v (s + z v))
    (e := fun v => E v (s + z v)) (S := S) ha (fun v hv => ?_) fun v hv => ?_
  · rw [h3 v hv _ (r v)]
    have := h2 v _ (r v)
    field_simp
  · exact eq_inv_of_mul_eq_one_left (h1 v hv _ (r v))
open RankinSelbergTheory RankinSelbergTheory.EqualRankIntegral in
theorem finitePlacesStatement_holds : FinitePlacesStatement := by
  intro K _ _ n hn σ τ W W' Φ P Pd ε z u u' hW hW' hΦ J hz
  obtain ⟨D⟩ := C4.exDat Main.facEx HeckeEigenvalueBound.crude_holds₂ hn hn u u'
  have h1 : ∀ v, W v ∈ Wh (σ.loc v) (psi v) := fun v => C4.ψt v ▸ hW.1 v
  have h2 : ∀ v, W' v ∈ Wh (τ.loc v) (psi v)⁻¹ := fun v => C4.ψf v ▸ hW'.1 v
  have e := ((hW.2.and hW'.2).and hΦ.2).and D.S.finite_toSet.compl_mem_cofinite
  have k := fun v (hv : v ∉ e.toFinset) => not_not.1 fun z => hv ((Set.Finite.mem_toFinset e).2 z)
  let D' : C4.Dat σ τ := ⟨e.toFinset, D.α, D.β, D.C, W, W', D.g, D.g', fun v h => D.u v (k v h).2,
    fun v h => D.h v (k v h).2, fun v h => D.h' v (k v h).2, fun v h => D.b v (k v h).2, fun v h => D.b' v (k v h).2,
    fun v h => ⟨h1 v, cs_of_fix (D.g v) (D.h v (k v h).2) (D.u v (k v h).2) (h1 v) (k v h).1.1.1.1 (k v h).1.1.1.2⟩,
    fun v h => ⟨h2 v, cs_of_fix (D.g' v).inv (D.h' v (k v h).2) (unram_inv (D.u v (k v h).2)) (h2 v) (k v h).1.1.2.1
      (k v h).1.1.2.2⟩⟩
  have hs : ∀ v, hat (psi v) (Φ v) ∈ SymplecticTransfer.SchwartzBruhatSpace n v := fun v => (RankinSelbergTheory.D.admΦ_hat hΦ).1 v
  choose E hE using fun v => (C4.le_eq (J v)).1.2.1 _ ⟨W v, h1 v, W' v, h2 v, Φ v, hΦ.1 v, rfl⟩
  choose E' hE' using fun v => (C4.le_eq (J v)).2.1.2.1 _ ⟨W v, h1 v, W' v, h2 v, hat (psi v) (Φ v), hs v, rfl⟩
  have FE := fun v => (C4.le_eq (J v)).2.2 _ (h1 v) _ (h2 v) _ (hΦ.1 v) (E v) (E' v) (hE v) (hE' v)
  obtain ⟨_, y, -, hy⟩ := (D.ep hn hn J).1
  obtain ⟨_, y', -, hy'⟩ := (D.ep hn hn J).2
  obtain ⟨x, hx⟩ := ev_lR.1 ((D'.unramified_zetaIntegral_mul_eval_eq_one hn J).and ((ev_lR.2 ⟨y, hy⟩).and ((ev_lR.2 ⟨y', hy'⟩).and
    ((eventually_all_finset e.toFinset).2 fun v _ => (quot_iff.1 (hE v)).2.and (quot_iff.1 (hE' v)).2))))
  have hz' : ∀ v, ((-z) v).re = 0 := fun v => by simp [hz v]
  refine ⟨fun s => ∏ v ∈ e.toFinset, E v (s + z v), fun s => ∏ v ∈ e.toFinset, E' v (s + (-z) v), x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Differentiable.fun_finsetProd fun v _ => (quot_ent (hE v)).1.comp (differentiable_id.add_const _)
  · exact poly_prod _ E z hz fun v => bounded_on_vertical_strip_of_laurent (quot_iff.1 (hE v)).1
  · exact Differentiable.fun_finsetProd fun v _ => (quot_ent (hE' v)).1.comp (differentiable_id.add_const _)
  · exact poly_prod _ E' (-z) hz' fun v => bounded_on_vertical_strip_of_laurent (quot_iff.1 (hE' v)).1
  · intro s
    have a1 : sg τ = ∏ v ∈ e.toFinset, centralCharacterNegOne (τ.loc v) ^ (n - 1) :=
      finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
        by_contra c
        have c' : v ∉ e.toFinset := c
        exact hv (by show centralCharacterNegOne (τ.loc v) ^ (n - 1) = 1; rw [sgn_sph (D.g' v).good (D.h' v (k v c').2).1, one_pow])
    have a2 : ∏ᶠ v, ε v (s + z v) = ∏ v ∈ e.toFinset, ε v (s + z v) :=
      finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
        by_contra c
        have c' : v ∉ e.toFinset := c
        exact hv (by show ε v (s + z v) = 1; rw [(D.unr hn hn J v (k v c').2).2.2]; rfl)
    show ∏ v ∈ e.toFinset, E' v (1 - s + (-z) v) = _
    rw [a1, a2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [show 1 - s + (-z) v = 1 - (s + z v) by simp only [Pi.neg_apply]; ring, FE v]
  · intro s hs'
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · refine hp_tw (Ψ := fun v => PsiE (W v) (W' v) (Φ v)) hz (fun v hv s hs => ?_) (fun v s hs => (hx s hs).2.1.2.1 v)
        (fun v hv s hs => ((hx s hs).2.2.2 v hv).1) hs' ha
      have := ((hx s hs).1 v hv).1
      rw [(k v hv).1.2]
      exact this
    · refine hp_tw (Ψ := fun v => PsiE (tilde (W v)) (tilde (W' v)) (hat (psi v) (Φ v))) hz' (fun v hv s hs => ?_)
        (fun v s hs => (hx s hs).2.2.1.2.1 v) (fun v hv s hs => ((hx s hs).2.2.2 v hv).2) hs' ha
      have := ((hx s hs).1 v hv).2
      rw [(k v hv).1.2]
      exact this
end FinitePlaceEulerFactors
end CyclicBaseChange.E.S
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S
namespace FinitePlaceEulerFactors
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal pW AeS inf fin pureTensor₃)
open RankinSelbergTheory.EqualRankIntegral (EulerProductLocalData LocalRankinSelbergIntegrand PhF eI)
open DedekindConjecture (zI)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def DetNormPower (z : Pl K → ℂ) (v : Pl K) (g : GLv (Fin n) v) : ℂ := (‖g.val.det‖ : ℂ) ^ z v
def twW (W : ∀ v : Pl K, GLv (Fin n) v → ℂ) (z : Pl K → ℂ) (v : Pl K) (g : GLv (Fin n) v) : ℂ := W v g * DetNormPower z v g
theorem aeS_PZ (z : Pl K → ℂ) : AeS (DetNormPower (n := n) z) := Eventually.of_forall fun v => ⟨by simp [DetNormPower], fun k hk g => by
  simp only [DetNormPower]; rw [Units.val_mul, Matrix.det_mul, norm_mul, SymplecticTransfer.norm_det_K hk, mul_one]⟩
variable {ψ : ∀ v : Pl K, AddChar (Fv K v) Circle} {W W' : ∀ v : Pl K, GLv (Fin n) v → ℂ}
  {Φ : ∀ v : Pl K, (Fin n → Fv K v) → ℂ}
theorem le_tw (D : EulerProductLocalData ψ W W' Φ) (z : Pl K → ℂ) : EulerProductLocalData ψ (twW W z) W' Φ where
  hn := D.hn
  cw v := (D.cw v).mul (RankinSelbergTheory.LocalIntegrandEulerProduct.pow_cont v (z v))
  cw' := D.cw'
  cΦ := D.cΦ
  nw v u hu g := by
    simp only [twW, DetNormPower]
    rw [D.nw v u hu, Units.val_mul, Matrix.det_mul, hu.det, one_mul, mul_assoc]
  nw' := D.nw'
  ae := by
    filter_upwards [D.ae, aeS_PZ (n := n) z] with v a b
    refine ⟨?_, fun k hk g => ?_⟩
    · simp only [twW]; rw [a.1, b.1, one_mul]
    · simp only [twW]; rw [a.2 k hk, b.2 k hk]
  ae' := D.ae'
  aΦ := D.aΦ
theorem psi_tw (W W' : ∀ v : Pl K, GLv (Fin n) v → ℂ) (Φ : ∀ v : Pl K, (Fin n → Fv K v) → ℂ) (z : Pl K → ℂ) (s : ℂ) (v : Pl K) :
    PsiE (twW W z v) (W' v) (Φ v) s = PsiE (W v) (W' v) (Φ v) (s + z v) := by
  simp only [PsiE]
  congr 1
  funext g
  have : (‖g.val.det‖ : ℂ) ≠ 0 := by
    have := RankinSelbergTheory.LocalIntegrandEulerProduct.norm_det_ne v g
    simpa using this
  simp only [twW, DetNormPower]
  rw [Complex.cpow_add _ _ this]
  ring
theorem prod_tw (D : EulerProductLocalData ψ W W' Φ) (z : Pl K → ℂ) (a : GF K n) :
    ∏ᶠ v, twW W z v (cp v a) = (∏ᶠ v, W v (cp v a)) * ∏ᶠ v, DetNormPower z v (cp v a) :=
  finprod_mul_distrib (RankinSelbergTheory.LocalIntegrandEulerProduct.finite_mulSupport_cp_of_aeS D.ae a) (RankinSelbergTheory.LocalIntegrandEulerProduct.finite_mulSupport_cp_of_aeS (aeS_PZ z) a)
def Ch (l : CP K → ℤ) (t : CP K → ℝ) (x : ArchimedeanGL₃ K n) : ℂ := ∏ w, chC (l w) (t w * Complex.I) (x.2 w).val.det
theorem norm_ev_det (h : GF K n) (v : Pl K) : ‖ev v (GeneralLinearGroup.det h).val‖ = ‖(cp v h).val.det‖ := by
  show ‖ev v h.val.det‖ = ‖(h.val.map (ev v)).det‖
  rw [RingHom.map_det]
  rfl
variable {χ : IdeleGroup₃ K →* ℂˣ} {l : CP K → ℤ} {t : CP K → ℝ} {z : Pl K → ℂ}
theorem char_det_eq_complexDetCharacter_mul_finprod (hT : IsTotallyComplex K) (h : IsCh χ l t z) (g : G K n) :
    (χ (adelicDet g) : ℂ) = Ch l t g.1 * ∏ᶠ v, DetNormPower z v (cp v g.2) := by
  rw [character_eq_prod_mul_finprod hT h]
  congr 1
  exact finprod_congr fun v => by rw [show (adelicDet g).2 = GeneralLinearGroup.det g.2 from rfl, norm_ev_det]; rfl
theorem continuous_complexDetCharacter (hT : IsTotallyComplex K) (h : IsCh χ l t z) : Continuous (Ch (n := n) l t) := by
  have e : Ch (n := n) l t = fun x => (χ (adelicDet ((x, 1) : G K n)) : ℂ) := funext fun x => by
    rw [char_det_eq_complexDetCharacter_mul_finprod hT h]
    simp [DetNormPower]
  rw [e]
  exact Units.continuous_val.comp (h.1.comp (AutomorphicRepresentationsGL.continuous_adelicDet.comp (continuous_id.prodMk continuous_const)))
theorem complexDetCharacter_unipotent_mul {u : ArchimedeanGL₃ K n} (hu : IsArchimedeanUnitriangular u) (x : ArchimedeanGL₃ K n) : Ch l t (u * x) = Ch l t x := by
  refine Finset.prod_congr rfl fun w _ => ?_
  show chC _ _ ((u.2 w * x.2 w).val.det) = _
  rw [Units.val_mul, Matrix.det_mul, (hu.2 w).det, one_mul]
theorem core (hT : IsTotallyComplex K) (D : EulerProductLocalData ψ W W' Φ) {μ : Measure (G K n)} {DN ν c} (E : RankinSelbergTheory.LocalIntegrandEulerProduct.IsEulerConstant μ DN ν c)
    (hχ : IsCh χ l t z) {a b : ArchimedeanGL₃ K n → ℂ} (ca : Continuous a) (cb : Continuous b)
    (hN : ∀ u, IsArchimedeanUnitriangular u → ∀ g, a (u * g) * b (u * g) = a g * b g) (P : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) (s : ℂ)
    (hi : IntegrableOn (fun x => pW a W x * pW b W' x * pureTensor₃ P (PhF Φ) (lr x) * (χ (adelicDet x) * (ad x : ℂ) ^ s)) DN μ)
    (a₀ : ℂ) (ha : HasProd (fun v => PsiE (W v) (W' v) (Φ v) (s + z v)) a₀) :
    Zad χ μ DN (pW a W) (pW b W') (pureTensor₃ P (PhF Φ)) s = c * TwistedArchimedeanZetaIntegral ν a b P l t s * a₀ := by
  have D' := le_tw D z
  set f : ArchimedeanGL₃ K n → ℂ := fun x => a x * b x * (P (eI x) * Ch l t x) * ((adI x : ℝ) : ℂ) ^ s with hf
  have key : ∀ g, pW a W g * pW b W' g * pureTensor₃ P (PhF Φ) (lr g) * (χ (adelicDet g) * (ad g : ℂ) ^ s) =
      pW f (LocalRankinSelbergIntegrand (twW W z) W' Φ s) g := fun g => by
    rw [hf, ← D'.global_integrand_eq_pureTensor_equalRank a b (fun x => P (eI x) * Ch l t x) s g, prod_tw D, char_det_eq_complexDetCharacter_mul_finprod hT hχ, pW, pW, pureTensor₃, RankinSelbergTheory.EqualRankIntegral.inf_lr]
    ring
  have hc : (∀ v, LocalRankinSelbergIntegrand (twW W z) W' Φ s v ≠ 0) → Continuous f ∧ ∀ u, IsArchimedeanUnitriangular u → ∀ g, f (u * g) = f g := fun _ =>
    ⟨((ca.mul cb).mul ((P.continuous.comp RankinSelbergTheory.EqualRankIntegral.continuous_archimedeanLastRow).mul (continuous_complexDetCharacter hT hχ))).mul (RankinSelbergTheory.LocalIntegrandEulerProduct.cpow_cont _), fun u hu x => by
      simp only [hf]
      rw [hN u hu, RankinSelbergTheory.EqualRankIntegral.archimedeanLastRow_unipotent_mul hu x D.hn, complexDetCharacter_unipotent_mul hu, RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_unipotent_mul hu]⟩
  have hp : HasProd (fun v => PsiE (twW W z v) (W' v) (Φ v) s) a₀ := by
    simpa only [psi_tw] using ha
  have ee := D'.euler' E s hc (hi.congr (ae_of_all _ fun g => key g)) a₀ hp
  have e1 : Zad χ μ DN (pW a W) (pW b W') (pureTensor₃ P (PhF Φ)) s = ∫ g in DN, pW f (LocalRankinSelbergIntegrand (twW W z) W' Φ s) g ∂μ :=
    integral_congr_ae (ae_of_all _ key)
  have e2 : ∫ x, f x ∂ν = TwistedArchimedeanZetaIntegral ν a b P l t s := integral_congr_ae (ae_of_all _ fun x => by
    simp only [hf, zI, Ch, eI]
    ring)
  rw [e1, ee, e2]
end FinitePlaceEulerFactors
end CyclicBaseChange.E.S
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S
namespace FinitePlaceEulerFactors
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal pW AeS inf fin pureTensor₃ ti FT Rap RightDerivativesBounded₂ Fix AdmΦ)
open RankinSelbergTheory.EqualRankIntegral (EulerProductLocalData LocalRankinSelbergIntegrand PhF eI)
open RankinSelbergTheory.LocalIntegrandEulerProduct (tI)
open UnitaryConverseTheorem.Cp (dualWhittaker₃)
open DedekindConjecture (zI Pure)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {χ : IdeleGroup₃ K →* ℂˣ} {l : CP K → ℤ} {t : CP K → ℝ} {z : Pl K → ℂ}
theorem int_of (hT : IsTotallyComplex K) (hχ : IsCh χ l t z) {μ : Measure (G K n)} {D : Set (G K n)} {A B : G K n → ℂ}
    {Q : AdelicRowVector K (Fin n) → ℂ} (cA : Continuous A) (cB : Continuous B) (cQ : Continuous Q) {C : ℝ} (bB : ∀ g, ‖B g‖ ≤ C) (s : ℂ)
    (hi : IntegrableOn (fun x => ‖A x‖ * ‖Q (lr x)‖ * ad x ^ s.re) D μ) :
    IntegrableOn (fun x => A x * B x * Q (lr x) * (χ (adelicDet x) * (ad x : ℂ) ^ s)) D μ := by
  refine Integrable.mono' (hi.const_mul C) ?_ (ae_of_all _ fun x => ?_)
  · exact Continuous.aestronglyMeasurable (((cA.mul cB).mul (cQ.comp RankinSelbergTheory.C2.lr_cont)).mul
      ((Units.continuous_val.comp (hχ.1.comp AutomorphicRepresentationsGL.continuous_adelicDet)).mul (RankinSelbergTheory.EqualRankIntegral.ad_cpow_cont s)))
  · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_character_eq_one₆ hT hχ, one_mul, RankinSelbergTheory.EqualRankIntegral.norm_cpow_ad]
    have h0 : 0 ≤ ‖A x‖ * ‖Q (lr x)‖ * ad x ^ s.re :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (RankinSelbergTheory.ad_pos x).le _)
    have := mul_le_mul_of_nonneg_right (bB x) h0
    calc _ = ‖B x‖ * (‖A x‖ * ‖Q (lr x)‖ * ad x ^ s.re) := by ring
      _ ≤ _ := this
theorem til_WK_eq_WK_ti (b : Bool) {ψ : G K n → ℂ} (h : RankinSelbergTheory.Au ψ) : dualWhittaker₃ (PartialWhittakerCoefficient (χb K b) 1 ψ) = PartialWhittakerCoefficient (χb K !b) 1 (ti ψ) := funext fun g => by
  rw [RankinSelbergTheory.L2.χb_not]
  exact (RankinSelbergTheory.L2.whittakerCoeff_inverseTranspose h (RankinSelbergTheory.L2.ps_χb b) g).symm
theorem til_pW_eq_pW_tilde (w : ArchimedeanGL₃ K n → ℂ) (W : ∀ v : Pl K, GLv (Fin n) v → ℂ) : dualWhittaker₃ (pW w W) = pW (archimedeanDualFunction w) fun v => tilde (W v) :=
  funext fun g => RankinSelbergTheory.LocalIntegrandEulerProduct.pW_Jg_mul_iT w W g
theorem le_dual {W W' : ∀ v : Pl K, GLv (Fin n) v → ℂ} {Φ : ∀ v : Pl K, (Fin n → Fv K v) → ℂ} (D : EulerProductLocalData psi W W' Φ) (hΦ : AdmΦ Φ) :
    EulerProductLocalData (fun v => (psi v)⁻¹) (fun v => tilde (W v)) (fun v => tilde (W' v)) (fun v => hat (psi v) (Φ v)) :=
  have hatΦ := RankinSelbergTheory.D.admΦ_hat hΦ
  ⟨D.hn, fun v => RankinSelbergTheory.LocalIntegrandEulerProduct.tilde_cont (D.cw v), fun v => RankinSelbergTheory.LocalIntegrandEulerProduct.tilde_cont (D.cw' v), fun v => (hatΦ.1 v).1.continuous,
    fun v u hu g => RankinSelbergTheory.LocalIntegrandEulerProduct.tilde_N (ψ := (psi v)⁻¹) (fun u hu g => by rw [inv_inv]; exact D.nw v u hu g) u hu g,
    fun v u hu g => by rw [inv_inv]; exact RankinSelbergTheory.LocalIntegrandEulerProduct.tilde_N (ψ := psi v) (fun u hu g => D.nw' v u hu g) u hu g,
    RankinSelbergTheory.LocalIntegrandEulerProduct.aeS_tilde D.ae, RankinSelbergTheory.LocalIntegrandEulerProduct.aeS_tilde D.ae', hatΦ.2⟩
theorem fourier_tensor_eq_tensor_fourier {Φ : ∀ v : Pl K, (Fin n → Fv K v) → ℂ} (hΦ : AdmΦ Φ) (P Pd : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ)
    (hP : ⇑Pd = fun y => (RankinSelbergTheory.D.cS K n : ℂ)⁻¹ * RankinSelbergTheory.ArchimedeanFourierTransform₂ P y) :
    FT (pureTensor₃ P (PhF Φ)) = pureTensor₃ Pd (PhF fun v => hat (psi v) (Φ v)) := funext fun y => by
  rw [RankinSelbergTheory.D.fourier_pure_tensor]
  have e := RankinSelbergTheory.D.prod_localFourier_eq_finiteAdelicFourierTransform hΦ (fin y)
  rw [show RankinSelbergTheory.D.pf (fun v => hat (psi v) (Φ v)) = PhF (fun v => hat (psi v) (Φ v)) from rfl,
    show RankinSelbergTheory.D.pf Φ = PhF Φ from rfl] at e
  have c0 := RankinSelbergTheory.D.cS_ne (K := K) n
  simp only [pureTensor₃]
  rw [e, hP]
  field_simp
end FinitePlaceEulerFactors
open FinitePlaceEulerFactors in
theorem selfDualEulerProduct_of_whittakerL1Bound (h : WhittakerL1Bound) : SelfDualEulerProduct := by
  intro K _ _ n hn hT μ D ν hμ hD hν
  obtain ⟨c, c0, E⟩ := RankinSelbergTheory.LocalIntegrandEulerProduct.euler_ex RankinSelbergTheory.Eu.euler hμ hD hν
  refine ⟨(c : ℂ), Complex.ofReal_ne_zero.2 c0.ne', ?_⟩
  intro σ τ φ φ' w w' W W' P Pd Φv χ l t z hσ hτ ⟨m, sφ, aW, eW, wc, wN⟩ ⟨m', sφ', aW', eW', wc', wN'⟩ hΦ hPd hχ
  obtain ⟨σ₀, hσ₀⟩ := h K n hn
  have Dl := RankinSelbergTheory.EqualRankIntegral.le_adm hn (RankinSelbergTheory.Main.facEx K n σ true hn hσ).1 (RankinSelbergTheory.Main.facEx K n τ false hn hτ).1 aW aW' hΦ
  have L : ∀ (b : Bool) (ψ : RankinSelbergTheory.G K n → ℂ) (Q : RankinSelbergTheory.AdelicRowVector K (Fin n) → ℂ), RankinSelbergTheory.IsSmoothBoundedCuspidal ψ → RankinSelbergTheory.Rap Q → ∀ s : ℂ, σ₀ < s.re →
      IntegrableOn (fun z => ‖RankinSelbergTheory.PartialWhittakerCoefficient (RankinSelbergTheory.χb K b) 1 ψ z‖ * ‖Q (RankinSelbergTheory.lr z)‖ * RankinSelbergTheory.ad z ^ s.re) D μ := fun b ψ Q sψ rQ s hs => by
    obtain ⟨U, Uo, Uf⟩ := sψ.lev
    obtain ⟨mm, C, hb⟩ := hσ₀ μ D U Q hμ hD Uo rQ s.re hs.le
    obtain ⟨B, hB⟩ := sψ.bd mm
    exact (hb b ψ B sψ Uf hB).1
  have bd : ∀ (b : Bool) (ψ : RankinSelbergTheory.G K n → ℂ), RankinSelbergTheory.IsSmoothBoundedCuspidal ψ → ∃ C, ∀ g, ‖RankinSelbergTheory.PartialWhittakerCoefficient (RankinSelbergTheory.χb K b) 1 ψ g‖ ≤ C := fun b ψ sψ => by
    obtain ⟨B, hB⟩ := sψ.bd 0
    exact ⟨B, fun g => RankinSelbergTheory.C2.norm_partialWhittakerCoefficient_le (RankinSelbergTheory.L2.ps_χb (K := K) b) fun u => RankinSelbergTheory.A1.RightDerivativesBounded.norm hB _⟩
  have ct : ∀ (b : Bool) (ψ : RankinSelbergTheory.G K n → ℂ), RankinSelbergTheory.IsSmoothBoundedCuspidal ψ → Continuous (RankinSelbergTheory.PartialWhittakerCoefficient (RankinSelbergTheory.χb K b) 1 ψ) := fun b ψ sψ =>
    RankinSelbergTheory.A1.continuous_partialWhittakerCoefficient (RankinSelbergTheory.L2.ps_χb (K := K) b) sψ.cont 1
  have finiteSchwartzBruhat_prod₂ : RankinSelbergTheory.D.FiniteSchwartzBruhat (RankinSelbergTheory.EqualRankIntegral.PhF Φv) := (RankinSelbergTheory.D.isLocalBruhatFamily_of_admissible hΦ).finiteSchwartzBruhat_prod₂
  have sb := RankinSelbergTheory.D.sb_of_schwartzBruhat_tensor P finiteSchwartzBruhat_prod₂
  have st := (RankinSelbergTheory.L2.inv K n φ sφ).1
  have st' := (RankinSelbergTheory.L2.inv K n φ' sφ').1
  obtain ⟨C₁, b₁⟩ := bd false φ' sφ'
  obtain ⟨C₂, b₂⟩ := bd true _ st'
  have hh : ∀ u, LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsArchimedeanUnitriangular u → ∀ g, w (u * g) * w' (u * g) = w g * w' g := fun u hu g => by
    rw [wN u hu, wN' u hu]; linear_combination (w g * w' g) * RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanCharacter_true_mul_false u
  refine ⟨σ₀, fun s hs => ⟨fun a ha => ?_, fun a ha => ?_⟩⟩
  · have i1 := int_of hT hχ (ct true φ sφ) (ct false φ' sφ') sb.1.1 b₁ s (L true φ _ sφ sb.1 s hs)
    rw [eW, eW'] at i1 ⊢
    exact core hT Dl E hχ wc wc' hh P s i1 a ha
  · have i2 := int_of hT (hasCharacterComponents_inv hχ) (ct false _ st) (ct true _ st') sb.2.1 b₂ s (L false _ _ st sb.2 s hs)
    have e1 := til_WK_eq_WK_ti true sφ.toAu
    have e2 := til_WK_eq_WK_ti false sφ'.toAu
    simp only [Bool.not_true, Bool.not_false] at e1 e2
    rw [← e1, ← e2, eW, eW', til_pW_eq_pW_tilde, til_pW_eq_pW_tilde, fourier_tensor_eq_tensor_fourier hΦ P Pd hPd] at i2
    rw [eW, eW', til_pW_eq_pW_tilde, til_pW_eq_pW_tilde, fourier_tensor_eq_tensor_fourier hΦ P Pd hPd]
    exact core hT (le_dual Dl hΦ) E (hasCharacterComponents_inv hχ) (a := archimedeanDualFunction w) (b := archimedeanDualFunction w') (wc.comp (RankinSelbergTheory.LocalIntegrandEulerProduct.continuous_archimedeanDualInvolution (K := K) (n := n))) (wc'.comp (RankinSelbergTheory.LocalIntegrandEulerProduct.continuous_archimedeanDualInvolution (K := K) (n := n))) (fun u hu g => by
      show w (RankinSelbergTheory.LocalIntegrandEulerProduct.tI (u * g)) * w' (RankinSelbergTheory.LocalIntegrandEulerProduct.tI (u * g)) = w (RankinSelbergTheory.LocalIntegrandEulerProduct.tI g) * w' (RankinSelbergTheory.LocalIntegrandEulerProduct.tI g)
      rw [RankinSelbergTheory.LocalIntegrandEulerProduct.tI_mul₂]
      exact hh _ (RankinSelbergTheory.LocalIntegrandEulerProduct.star_archimedean_unipotent hu) _) Pd s i2 a ha
end CyclicBaseChange.E.S
end
end
section
noncomputable section
namespace CyclicBaseChange.E.S
theorem fin : FinitePlacesStatement := FinitePlaceEulerFactors.finitePlacesStatement_holds
end CyclicBaseChange.E.S
end
end
