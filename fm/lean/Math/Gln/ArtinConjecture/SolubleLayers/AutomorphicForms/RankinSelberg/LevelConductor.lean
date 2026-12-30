import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Conductors
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GammaFactorShape
open Filter Topology Polynomial
namespace ArtinSoluble.X.A12
namespace LevCond
open CyclicBaseChange.L CyclicBaseChange.GammaExponentUniqueness

theorem le_order {x : WeilDeligneTheory.Pt} {P Pd : ℂ[X]} {c : ℂ} {f e : ℤ} {A} (ne : Pd ≠ 0)
    (h : HasGammaFactorShape x (fun s => c * LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs x.v s ^ f * AutomorphicRepresentationsGL.evq x.v P s / AutomorphicRepresentationsGL.evq x.v Pd (1 - s)) e A) : f ≤ e := by
  obtain ⟨C, C0, h⟩ := h
  by_contra! lt
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, f = e + (k + 1 : ℕ) := ⟨(f - e - 1).toNat, by omega⟩
  have a : Tendsto (LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs x.v) (comap Complex.re atTop) (𝓝 0) := (pow_far x 0).congr (by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs])
  have b := pow_far x 1
  have t := (((((a.pow (k + 1)).const_mul c).mul ((P.continuous.tendsto 0).comp a)).mul (b.pow Pd.natDegree)).div
    ((Pd.reverse.continuous.tendsto 0).comp b) (by simpa [← coeff_zero_eq_eval_zero])).sub ((rat_far (x := x) A).const_mul C)
  obtain ⟨s, h, n⟩ := cod_far h (t.eventually_ne (b₂ := 0) (by simpa))
  refine n (sub_eq_zero.2 ?_)
  have := invertibleOfNonzero (qp x (-(1 - s)))
  have r := eval₂_reverse_mul_pow (RingHom.id ℂ) ((SymplecticTransfer.qv x.v : ℂ) ^ (-(1 - s))) Pd
  rw [invOf_eq_inv, eval₂_id, eval₂_id] at r
  have z : LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs x.v s ≠ 0 := qp x _
  dsimp only [AutomorphicRepresentationsGL.evq] at h
  rw [← r, Complex.cpow_neg _ (1 - s), inv_inv, inv_pow, ← mul_neg, Complex.cpow_int_mul, ← LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs, zpow_add₀ z, zpow_natCast,
    ← div_div, div_inv_eq_mul] at h
  apply mul_left_cancel₀ (zpow_ne_zero e z)
  simp only [Pi.div_apply, Function.comp_apply]
  linear_combination h

theorem norm_le {x : LocalCorrespondence.LF} (y : x.K) (m : ℤ) : ‖y‖ ≤ (x.q : ℝ) ^ m ↔ Valued.v y ≤ WithZero.exp m := by
  rw [← (WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal x.v)).le_iff_le, ← NNReal.coe_le_coe,
    NumberField.FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  rfl

end LevCond

theorem CLevCond_holds : ArtinGalois.BaseChangeLemmaOfInputs.CLevCond := by
  intro I Cn aw _ n
  rcases n.eq_zero_or_pos with rfl | hn
  · refine ⟨0, fun a ε r h x σ l _ _ => ?_⟩
    obtain ⟨⟨L, t⟩, e⟩ := (aw a ε r h x 0 (r x 0 σ)).1
    simpa [WeilDeligneDictionary.artinCond, Module.finrank_zero_of_subsingleton] using (e L t).symm
  obtain ⟨C, hC⟩ := I.loc.locS n hn
  obtain ⟨D, hD⟩ := I.loc.locP n
  refine ⟨D * (C + 1), fun a ε r h x σ l gs ⟨y, y0, hy⟩ => ?_⟩
  obtain ⟨M, ψ, P, Pd, c, hc, u, gd, gen, c0, le⟩ :=
    WeilDeligneDictionary.NewVectorWeilDeligne.data I.loc.llc (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists I.loc.llc) h (Cn.2.2 a ε r h).1 σ _ hn gs (aw a ε r h x n _).1
  have G : WeilDeligneTheory.GoodPsi M.pt ψ := ⟨hc, BaseChangeAndInduction.S1.unr_ne u⟩
  have lev : CyclicBaseChange.L.cψ ψ = 0 := by
    obtain ⟨D, hD⟩ := WeilDeligneDictionary.NewVectorWeilDeligne.newVector_hypotheses_hold.goodx x M _ G
    obtain ⟨a, b⟩ := WeilDeligneDictionary.kLev x M D.ψ D.cont D.ne
    rw [CyclicBaseChange.L.cψ, ← hD, ← b, a.unique (WeilDeligneDictionary.NewVectorWeilDeligne.level0 M hD u)]; rfl
  have sz := hC M.pt ψ _ l G gd gen ⟨y, y0, fun g hg => hy (AutomorphicRepresentationsGL.Ld.gm M.c g) fun i j => by
    have : ((AutomorphicRepresentationsGL.Ld.gm M.c g).val - 1) i j = M.c ((g.val - 1) i j) := by
      rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, AutomorphicRepresentationsGL.Ld.gm_val]; simp [Matrix.one_apply]
    rw [this, ← LevCond.norm_le (x := x), M.tp.nrm, ← WeilDeligneDictionary.NewVectorWeilDeligne.q_eq M, LocalCoefficients.Loc.k]; exact hg i j⟩
  have c1 : Continuous (1 : M.pt.Kˣ →* ℂˣ) := continuous_const
  have g1 := BaseChangeAndInduction.good_chr c1
  obtain ⟨e1, -, e2⟩ := BaseChangeAndInduction.gamLE M.pt n 1 _ _ ψ hn one_pos G gd g1 gen (BaseChangeAndInduction.S1.generic_of_rank_one₂ g1 G.1 G.2)
  have d : LocalHarmonicAnalysis.LinkedSegments.dm (LocalHarmonicAnalysis.LinkedSegments.cl (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp)) = n := (LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card gd).trans (Fintype.card_fin _)
  have d1 : LocalHarmonicAnalysis.LinkedSegments.dm (LocalHarmonicAnalysis.LinkedSegments.cl (LocalCoefficients.chr M.pt 1)) = 1 := LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g1
  have p := hn.trans_eq d.symm
  have p1 := one_pos.trans_eq d1.symm
  obtain ⟨e, A, gf, -⟩ := CyclicBaseChange.L.gamF M.pt ψ _ _ G (BaseChangeAndInduction.allCuspidal_support p) (BaseChangeAndInduction.allCuspidal_support p1)
  have up := hD M.pt ψ _ _ _ e G (BaseChangeAndInduction.allCuspidal_support p) (BaseChangeAndInduction.allCuspidal_support p1) (by rw [BaseChangeAndInduction.rk_supp p, d]) (by rwa [BaseChangeAndInduction.rk_supp p1, d1]) sz
    (fun a m => ⟨1, _, g1, by rw [← BaseChangeAndInduction.ch, (BaseChangeAndInduction.cuspidal_charClass c1).supp] at m; exact (Multiset.mem_singleton.1 m).symm,
      (1 : ℂ), one_ne_zero (α := ℂ), fun g _ => one_mul (1 : ℂ)⟩) ⟨A, gf⟩
  have gf := CyclicBaseChange.GammaExponentUniqueness.gammaFactorShape_congr e2.symm gf
  rw [funext (e1 _ _ _ le)] at gf
  have := Int.ofNat_le.1 ((LevCond.le_order (by rintro rfl; simpa using (LocalHarmonicAnalysis.WhittakerTypeLFactors.LE.one le).2) gf).trans up)
  rw [lev] at this
  exact this.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by nlinarith))

end ArtinSoluble.X.A12
