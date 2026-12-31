import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.ArtinConductor
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Conductors
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Part01
import Gln.ArtinConjecture.GaloisFields.Assembly.CyclicBaseChange.Prerequisites
noncomputable section
namespace ArtinSoluble.X.ConductorStepBounds.Cond
open Filter Topology LocalCorrespondence
open ArtinGalois.AutomorphicAnalyticInputs (weilDeligneArtinConductor)

def far : Filter ℂ := comap Complex.re atTop ⊓ codiscrete ℂ

instance : far.NeBot := (atTop_basis_Ioi.comap Complex.re).inf_neBot_iff.2 fun r _ s h =>
  (𝓝[≠] (r + 1 : ℂ)).nonempty_of_mem (inter_mem (nhdsWithin_le_nhds ((isOpen_Ioi.preimage Complex.continuous_re).mem_nhds (by simp)))
    (by simpa using disjoint_principal_right.1 (mem_codiscrete.1 h _)))

def About (q : ℕ) (f : ℂ → ℂ) (a C : ℝ) : Prop :=
  ∃ m : ℝ, |m - a| ≤ C ∧ ∃ c ≠ 0, Tendsto (fun s => f s * Complex.exp ((m * Real.log q : ℝ) * s)) far (𝓝 c)

variable {q n : ℕ} {f g : ℂ → ℂ} {a b C D : ℝ} {c : ℂ}

theorem decay (h : a < 0) : Tendsto (fun s => Complex.exp (a * s)) far (𝓝 0) := Complex.tendsto_exp_nhds_zero_iff.2 <| by
  simp only [Complex.re_ofReal_mul]
  exact (tendsto_comap.mono_left inf_le_left).const_mul_atTop_of_neg h

theorem rate_le {d} (h : Tendsto (fun s => f s * Complex.exp (a * s)) far (𝓝 d)) (k : Tendsto (fun s => f s * Complex.exp (b * s)) far (𝓝 c)) (c0 : c ≠ 0) : a ≤ b :=
  le_of_not_gt fun l => c0 (tendsto_nhds_unique k (by simpa [mul_assoc, ← Complex.exp_add, sub_mul] using h.mul (decay (sub_neg.2 l))))

theorem cpow_eq (q1 : 1 < q) (s : ℂ) : (q : ℂ) ^ s = Complex.exp (Real.log q * s) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 (by omega)), Complex.natCast_log]

namespace About

theorem mul : About q f a C → About q g b D → About q (fun s => f s * g s) (a + b) (C + D) := fun ⟨m, l, c, c0, h⟩ ⟨m', l', d, d0, k⟩ =>
  ⟨m + m', by grind, _, mul_ne_zero c0 d0, (h.mul k).congr fun s => by simp only [add_mul, Complex.ofReal_add, Complex.exp_add]; ring⟩

theorem div (h : About q f a C) : About q g b D → About q (fun s => f s / g s) (a - b) (C + D) := fun ⟨m, l, c, c0, k⟩ =>
  h.mul (b := -b) ⟨-m, by grind, _, inv_ne_zero c0, (k.inv₀ c0).congr fun s => by simp only [neg_mul, Complex.ofReal_neg, Complex.exp_neg, mul_inv]⟩

theorem const (c0 : c ≠ 0) : About q (fun _ => c) 0 0 := ⟨0, by simp, c, c0, by simp⟩

theorem mono (h : About q f a C) (e : ∀ s, f s = g s) (l : C + |a - b| ≤ D) : About q g b D := funext e ▸ h.imp fun m => And.imp_left (by grind)

theorem congr (h : About q f a C) (c0 : c ≠ 0) (e : BaseChangeAndInduction.MeromorphicEq g fun s => c * f s) : About q g a C := by
  obtain ⟨m, l, d, d0, h⟩ := (const c0).mul h
  exact ⟨m, by simpa using l, d, d0, h.congr' ((EventuallyEq.filter_mono e inf_le_right).symm.mul .rfl)⟩

theorem unique (q1 : 1 < q) : About (q ^ n) f a C → About q f b D → |n * a - b| ≤ n * C + D := fun ⟨m, l, c, c0, h⟩ ⟨m', l', d, d0, k⟩ => by
  have e := (rate_le h k d0).antisymm (rate_le k h c0)
  rw [Nat.cast_pow, Real.log_pow, ← mul_assoc] at e
  obtain rfl := mul_right_cancel₀ (Real.log_pos (Nat.one_lt_cast.2 q1)).ne' e
  rw [abs_le] at *
  constructor <;> nlinarith [n.cast_nonneg (α := ℝ)]

theorem cpow (q1 : 1 < q) (c0 : c ≠ 0) (a : ℝ) : About q (fun s => c * q ^ (-(a * s))) a 0 := ⟨a, by simp, c, c0, tendsto_const_nhds.congr fun s => by
  beta_reduce
  rw [cpow_eq q1, mul_assoc, ← Complex.exp_add, Complex.ofReal_mul]; ring_nf; simp⟩

theorem euler (q1 : 1 < q) (c : ℂ) : About q (fun s => 1 - c * q ^ (-s)) 0 0 := ⟨0, by simp, 1, one_ne_zero, by
  simpa [cpow_eq q1] using ((decay (neg_neg_of_pos (Real.log_pos (Nat.one_lt_cast.2 q1)))).const_mul c).const_sub 1⟩

theorem euler' (q1 : 1 < q) (c : ℂ) : About q (fun s => 1 - c * q ^ (-(1 - s))) 0 1 := by
  obtain rfl | c0 := eq_or_ne c 0
  · exact (const one_ne_zero).mono (by simp) (by simp)
  have q0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ((cpow q1 (div_ne_zero (neg_ne_zero.2 c0) q0) (-1)).mul (euler q1 (q / c))).mono (fun s => ?_) (by simp)
  have := Complex.cpow_ne_zero_iff (y := s) |>.2 (.inl q0)
  simp [Complex.cpow_sub _ _ q0, Complex.cpow_neg]; field_simp; ring

theorem linv {x : WeilDeligneTheory.Pt} (h : ∀ c : ℂ, About q (fun s => 1 - c * x.q ^ (-f s)) 0 C) (φ : WeilDeligneTheory.Par x) : About q (fun s => SymmetricPowerDeduction.Loc.ParameterLFactorInv φ (f s)) 0 (φ.card * C) := by
  simp only [← AutomorphicRepresentationsGL.Gl.pol_L, AutomorphicRepresentationsGL.Gl.pol_ev]
  induction φ using Multiset.induction with
  | empty => exact (const one_ne_zero).mono (fun _ => rfl) (by simp)
  | cons a φ ih => exact ((h (AutomorphicRepresentationsGL.Gl.cf a)).mul ih).mono (fun s => by erw [Multiset.map_cons, Multiset.prod_cons]) (by simp; linarith)

end About

theorem card_le {x : LF} (M : LocalFieldModel x) {θ} (h : LocalLanglandsCorrespondence.IC M.pt n θ) : (WeilDeligneTheory.parameterOfCharacter M.pt θ).card ≤ n := by
  obtain ⟨V, rfl, -⟩ := (Fin1.parameterFacts_holds dic).existsRepOfCharacter x M n θ h
  obtain ⟨d, e : _ = M.ch V.tr, -⟩ := (((WeilDeligneDictionary.flat x M).2 n).1 { V with N := 0, nil := .zero, rel := by simp }).2
  rw [← e, SolubleTowers.UnramifiedConstituents.parC_chP, WeilDeligneDictionary.support_par_of_monodromy_eq_zero M _ rfl]
  exact (SolubleTowers.Cv.CvG.card_le _).trans d.le

theorem aw : ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent := A12.artinConductor_identification (WeilDeligneDictionary.conductorsS LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) (local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal)

variable {ar ε r} (L : IsLocalLanglandsData ar ε r) {x : LF} (M : LocalFieldModel x)
include L

theorem gammaDecay_approx_conductor {ψ} (good : WeilDeligneTheory.GoodPsi M.pt ψ) (V : WD x n) : About x.q (LocalLanglandsCorrespondence.gD M.pt ψ (M.ch V.tr)) (weilDeligneArtinConductor ε V) (2 * n + |(n : ℝ) * WeilDeligneTheory.nPsi M.pt ψ|) := by
  have K := Fin1.parameterFacts_holds dic
  have q1 := A12.Slope.one_lt_q x
  have ic := K.isCh x M n V
  obtain ⟨D, rfl⟩ := K.goodx x M ψ good
  obtain ⟨Φ, hΦ⟩ := K.phi x
  obtain ⟨lev, e⟩ := WeilDeligneDictionary.kLev x M D.ψ D.cont D.ne
  obtain ⟨f, c, hf, c0, hc⟩ := WeilDeligneDictionary.conductorS LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal ar ε r L x D n V Φ _ hΦ lev
  obtain rfl := (aw _ _ _ L x n V).2.symm.trans (A12.Slope.cond_eq hf)
  obtain ⟨le, -, d, d0, hd⟩ := WeilDeligneDictionary.kDet x n V Φ hΦ
  rw [← Nat.cast_sub le] at hd
  have l : Module.finrank ℂ V.inv - Module.finrank ℂ V.inertiaInvariantsKerMonodromy ≤ n := (Nat.sub_le ..).trans (by simpa using V.inv.finrank_le)
  generalize Module.finrank ℂ V.inv - _ = k at hd l
  have l' := card_le M ((LocalLanglandsCorrespondence.galA _ n 0 _ 0).1 ic).2.2.1
  refine ((((About.cpow q1 c0 (weilDeligneArtinConductor ε V + n * WeilDeligneDictionary.level D.ψ)).div (.cpow q1 d0 k)).mul
    (.linv (f := fun s => s) (C := 0) (by rw [M.q]; exact .euler q1) (WeilDeligneTheory.parameterOfCharacter M.pt (M.ch V.tr)))).div
    (.linv (f := (1 - ·)) (C := 1) (by rw [M.q]; exact .euler' q1) (WeilDeligneTheory.parameterOfCharacter M.pt (LocalLanglandsCorrespondence.dv (M.ch V.tr))))).mono (fun s => congrArg (· * _ / _) ?_) ?_
  · obtain ⟨U, hU⟩ := K.tws x n V s
    rw [LocalCoefficients.Stab.epsilon_parameter_eq_epsilon_mul_norm good ic, ← K.chn, ← hU, ← (MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal _ _ _ L x M).2.1, hU,
      div_eq_iff (mul_ne_zero d0 (Complex.cpow_ne_zero_iff.2 (.inl (Nat.cast_ne_zero.2 (by omega)))))]
    push_cast
    rw [← hc, ← hd]; rfl
  · rw [← e]
    rify at l l'
    have := k.cast_nonneg (α := ℝ)
    clear * - l l' this
    grind

theorem about_gam {y : WeilDeligneTheory.Pt} (h : M.pt = y) {ψ} (good : WeilDeligneTheory.GoodPsi y ψ) {μ : y.Kˣ →* ℂˣ} (hμ : Continuous μ) (n) : ∃ C, ∀ (A : AutomorphicTensorProduct.Isob y.k) (V : WD x n),
    h ▸ M.par V = LocalLanglandsCorrespondence.parI y A → About x.q (BaseChangeAndInduction.multisetGammaFactor (x := y) ((AutomorphicTensorProduct.isobaricSupport A y.v).map (BaseChangeAndInduction.tw (x := y) μ)) {BaseChangeAndInduction.ch 1} ψ) (weilDeligneArtinConductor ε V) C := by
  subst h
  have K := Fin1.parameterFacts_holds dic
  have ch {n} (V) := (((WeilDeligneDictionary.flat x M).2 n).1 V).2.2.1
  have pre := (LocalLanglandsCorrespondence.M.rf LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal _ ψ good).1
  have G := LocalLanglandsCorrespondence.galA M.pt 1 0 (WeilDeligneTheory.chQ _ μ) 0
  obtain ⟨X, hX, -⟩ := K.existsRepOfCharacter x M 1 _ (G.2.1 (G.2.2.2.2.1 μ 1 hμ).1).2.1
  refine ⟨2 * (1 * n : ℕ) + |((1 * n : ℕ) : ℝ) * WeilDeligneTheory.nPsi M.pt ψ| + n * weilDeligneArtinConductor ε X, fun A V (e : M.par V = _) => ?_⟩
  obtain ⟨U, ten⟩ := K.ten x _ _ X V
  obtain ⟨c, c0, gam⟩ := pre.gam (AutomorphicTensorProduct.isobaricSupport A M.pt.v, M.ch V.tr)
    ⟨BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global BaseChangeAndInduction.Main.glob A _, by rw [← ch, e]; exact LocalLanglandsCorrespondence.rect.isobaricChar_eq_sum_isobaricSupport LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal BaseChangeAndInduction.Main.glob LocalLanglandsCorrespondence.M.rs _ A⟩ _ pre.one
  refine ((gammaDecay_approx_conductor L M good U).mono (fun s => ?_) (add_le_add le_rfl ?_)).congr c0 (gam μ hμ)
  · dsimp only
    rw [((LocalLanglandsCorrespondence.galA _ n 0 _ 0).1 (K.isCh x M n V)).2.2.2.2.2.2.2, ← ch U, (WeilDeligneDictionary.Fin1.parameterTensorCompat_holds x M _ _ _ X V U).1 ten,
      ((LocalLanglandsCorrespondence.M.rs LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal _).2 _ _).2.1, ch, ch, hX, mul_comm]
  · obtain ⟨a, b, -⟩ := A12.conductorTensorOfArtin_holds aw _ _ _ L x _ _ X V U ten
    rify at a b
    exact abs_le.2 ⟨by linarith, by linarith⟩

end ArtinSoluble.X.ConductorStepBounds.Cond
