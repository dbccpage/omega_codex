import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.SmoothedCuspForms.GrowthAndCharacters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.SmoothedTwistedCuspForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def ContinuousFunctions₃ (k : Type) [Field k] [NumberField k] (m : ℕ) : Submodule ℂ (G k m → ℂ) where
  carrier := {f | Continuous f}
  add_mem' h h' := Continuous.add h h'
  zero_mem' := continuous_const
  smul_mem' c _ h := Continuous.const_smul h c

def Lo [AdeleTopologyProperties k] (hb : St_base) (h1 : ConvolutionLevelProperties) {M : (Ad k)ˣ} {α : G k m → ℝ} (hK : Ker M α) (y c : ℂ) : ContinuousFunctions₃ k m →ₗ[ℂ] (G k m → ℂ) where
  toFun f := tw c (cv α (cv α (tw y f.1)))
  map_add' f f' := by
    have a := tw_cont hb y f.2
    have a' := tw_cont hb y f'.2
    show tw c (cv α (cv α (tw y (f.1 + f'.1)))) = _
    rw [tw_add, convolution_add₂ hK a a', convolution_add₂ hK (h1 k m M α _ hK a).1 (h1 k m M α _ hK a').1, tw_add]
  map_smul' a f := by
    show tw c (cv α (cv α (tw y (a • f.1)))) = _
    rw [tw_smul, convolution_smul₂, convolution_smul₂, tw_smul]; rfl

theorem logNormDet_orthogonal_eq_zero [IsTotallyReal k] (hb : St_base) (hkk : AdelicIwasawaDecomposition₃) (o : GL (Fin m) (EE k)) (ho : transposeInverse₃ o = o) : lnd (jE o : G k m) = 0 := by
  have C := (hb.cmp k m).jE o
  refine ((hkk k m).2.1 (jE o) ⟨by rw [C.1, ho], fun v => by rw [C.2 v]; exact one_mem _⟩).2.1

theorem main : ConverseTheoremPreliminaries.St_base → St_ht → St_ht2 → AdelicIwasawaDecomposition₃ → ConverseTheoremPreliminaries.ConvolutionLevelProperties → ConvolutionGrowthAndCuspidalDecay → RapidDecayStability → DoubleSmoothingTwistedCuspForm := by
  intro hb ht ht2 hkk h1 hgd hrd k _ _ _ _ m h φ hφ M α y hP hM hK
  obtain ⟨η, hη, descentField1, -⟩ := (hb.chr k).1 ⟨m, h, φ, hφ⟩
  replace descentField1 : ∀ z g, φ (blockScalarDiagonal m z * g) = η z * φ g := descentField1
  have hl := hb.ln k
  set c : ℂ := -(y.re : ℂ) with hc
  have c0 : Continuous (tw y φ) := tw_cont hb y hφ.cont
  have H0 := h1 k m M α _ hK c0
  have H1 := h1 k m M α _ hK H0.1
  have cu0 : IsCuspidalFunction₂ (tw y φ) := cu_tw_of_cu hb y ((hb.cusp k m φ).1 hφ)
  obtain ⟨r, mg0⟩ := exists_hasModerateGrowthOfOrder_tw hb ht ht2 y hφ.cont hφ.bdd
  have mg1 := (hgd k m r M α _ h hK mg0).1
  have rd2 : IsRapidlyDecreasingOnBands (cv α (cv α (tw y φ))) := (hgd k m r M α _ h hK mg1).2 (H0.2.2.1 cu0)
  have rde : IsRapidlyDecreasingOnBands (tw c (cv α (cv α (tw y φ)))) := (hrd k m _ rd2).2.1 c
  have cen : ∀ z g, tw c (cv α (cv α (tw y φ))) (blockScalarDiagonal m z * g) =
      (η * ch hl m y * ch hl m c) z * tw c (cv α (cv α (tw y φ))) g := fun z g =>
    tw_cen hb c (cv_dia_mul (cv_dia_mul (tw_cen hb y (descentField1 z)))) g
  have hω : IsChar (η * ch hl m y * ch hl m c) := isChar_mul_ch_mul_ch_neg_re hl m y hη
  have hE := hP.1.and (eventually_norm_pv_eq_one_of_md hb hM)
  have hfin := Filter.eventually_cofinite.1 hE
  have hS : ∀ v ∉ (hfin.toFinset : Set (Pl k)), (∃ a, Sat v φ a) ∧ ‖pv v M.val‖ = 1 := fun v hv => by
    by_contra hn; exact hv (by simpa using hn)
  refine ⟨hfin.toFinset, fun v => if hv : ∃ a, Sat v φ a then
      ((hv.choose.map (· * exp (-y * Real.log (q v)))).map (· * exp (-c * Real.log (q v)))) else 0,
    η * ch hl m y * ch hl m c, hω, ?_⟩
  show ModerateHeckeVector _ _ _ (tw c (cv α (cv α (tw y φ))))
  refine ⟨⟨tw_cont hb c H1.1, ?_⟩, ⟨cu_tw_of_cu hb c (H1.2.2.1 (H0.2.2.1 cu0)), cen, fun v hv => ?_⟩,
    ⟨M, hM, tw_lev hb c H1.2.1⟩, ?_, rde⟩
  · obtain ⟨C, hC⟩ := ((hrd k m _ rde).2.2.2 h fun z g => by rw [cen, norm_mul, hω.abs, one_mul]).1
    exact ⟨C, fun g => by simpa using hC g⟩
  · obtain ⟨hv1, hv2⟩ := hS v hv
    simp only [dif_pos hv1]
    exact tw_sat hb v c (Sat_cv_of_Sat hb h1 hK H0.1 v hv2 (Sat_cv_of_Sat hb h1 hK c0 v hv2 (tw_sat hb v y hv1.choose_spec)))
  · refine fin_span {ψ : G k m → ℂ | ∃ o, transposeInverse₃ o = o ∧ ψ = fun g => φ (g * jE o)} (ContinuousFunctions₃ k m) ?_ (Lo hb h1 hK y c) hP.2.2 _ ?_
    · rintro _ ⟨o, -, rfl⟩
      exact hφ.cont.comp (continuous_id.mul continuous_const)
    · rintro _ ⟨o, ho, rfl⟩
      refine ⟨_, ⟨o, ho, rfl⟩, ?_⟩
      show _ = tw c (cv α (cv α (tw y fun g => φ (g * jE o))))
      have l0 := logNormDet_orthogonal_eq_zero hb hkk o ho
      rw [tw_mul_right_of_lnd_eq_zero hb y φ _ l0, funext fun g => H0.2.2.2.2.1 o g ho, funext fun g => H1.2.2.2.2.1 o g ho, tw_mul_right_of_lnd_eq_zero hb c _ _ l0]

end GeneralLinearForms.GodementJacquet.SmoothedTwistedCuspForms
