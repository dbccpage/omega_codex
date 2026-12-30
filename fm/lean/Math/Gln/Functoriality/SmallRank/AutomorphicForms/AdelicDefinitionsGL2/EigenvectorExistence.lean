import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Converse
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Computation
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.SimpleSupercuspidals
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
section
open NumberField IsDedekindDomain Matrix Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace GT.HeckeCosetMatrices
open AutomorphicRepresentationsGL hiding IsCusp
open AutomorphicRepresentationsGL.Loc (isLieKModule_span_standard isGK_span_prin realStandardModule_eq_span)
open SymplecticTransfer (rt IntegralGLSubgroup)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K]
theorem real_ex (hs : SmT) (π : Cusp K (Fin 2)) (w : RP K) : ∃ (ψ : AdelicGLTwo₄ K → ℂ) (m : ℤ) (lam : ℂ), ψ ∈ π.fin ∧ ψ ≠ 0 ∧
    SmoothAt (jR w) ψ ∧ (∀ (θ : ℝ) g, ψ (g * jR w (AutomorphicRepresentationsGL.CM.rot θ)) = exp (m * θ * I) * ψ g) ∧
    ∀ g, casimir (lie (jR w)) ψ g = lam * ψ g := by
  obtain ⟨ψ0, h0, n0⟩ := (LocalHarmonicAnalysis.flathAll K 2 π).ne
  obtain ⟨M, m0, m1, m2⟩ := LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors.flR π w
  obtain ⟨φ0, ⟨β, a, ε, hc, ha, -, hm⟩, -⟩ := LocalHarmonicAnalysis.Lr.G.twR LocalHarmonicAnalysis.langlandsUnitaryReal₂ m0
  have gk : IsGK (AutomorphicRepresentationsGL.realStandardModule β a ε) := realStandardModule_eq_span β a ε ▸ isLieKModule_span_standard
  obtain ⟨T, hT, hW, f, hf, t0⟩ := core' (jR w) π.1 m1 gk (m2 h0) n0 hm
  have sm := fun f hf => hs K π ℝ (jR w) _ T (LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w) gk hT f hf
  obtain ⟨f', hf', t0', m, hm'⟩ := wt_ex (jR w) gk hT hf t0 (sm f hf)
  obtain ⟨μ, hμ⟩ := casimir_scalar_on_stdR β a ε
  exact ⟨T f', m, μ, hW _ hf', t0', sm _ hf', hm',
    casimir_T (fun X f hf => (gk f hf).2.2.2 X) (fun X f hf => lie_T hT X hf) hf' (hμ _ hf')⟩
theorem hol_eq (X : M2 ℂ) (f : G2 ℂ → ℂ) :
    lieHol (.id _) X f = (1 / 2 : ℂ) • LR X f + (-I / 2) • LR (I • X) f := funext fun g => by
  show (LR X f g - I * LR (I • X) f g) / 2 = (1 / 2) * LR X f g + (-I / 2) * LR (I • X) f g
  ring
theorem cplx_ex (hs : SmT) (hc : AlgC) (π : Cusp K (Fin 2)) (w : CP K) : ∃ (ψ : AdelicGLTwo₄ K → ℂ) (lam : ℂ), ψ ∈ π.fin ∧ ψ ≠ 0 ∧
    SmoothAt (jC w) ψ ∧ ∀ g, casimir (lieHol (jC w)) ψ g = lam * ψ g := by
  obtain ⟨ψ0, h0, n0⟩ := (LocalHarmonicAnalysis.flathAll K 2 π).ne
  obtain ⟨M, m0, m1, m2⟩ := LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors.flC π w
  obtain ⟨φ0, ⟨a, ha, -, hm⟩, -⟩ := LocalHarmonicAnalysis.Lr.G.twC LocalHarmonicAnalysis.langlandsUnitaryComplex₂ m0
  have gk : IsGK (stdC a) := isGK_span_prin
  obtain ⟨T, hT, hW, f, hf, t0⟩ := core' (jC w) π.1 m1 gk (m2 h0) n0 hm
  have hd : ∀ X, ∀ f ∈ stdC a, lieHol (.id _) X f ∈ stdC a := fun X f hf => by
    rw [hol_eq]
    exact add_mem (Submodule.smul_mem _ _ ((gk f hf).2.2.2 X)) (Submodule.smul_mem _ _ ((gk f hf).2.2.2 _))
  have hT' : ∀ X, ∀ f ∈ stdC a, lieHol (jC w) X (T f) = T (lieHol (.id _) X f) := fun X f hf => by
    rw [hol_eq, map_add, map_smul, map_smul, ← lie_T hT X hf, ← lie_T hT _ hf]
    funext g
    show (lie (jC w) X (T f) g - I * lie (jC w) (I • X) (T f) g) / 2 =
      (1 / 2) * lie (jC w) X (T f) g + (-I / 2) * lie (jC w) (I • X) (T f) g
    ring
  exact ⟨T f, _, hW _ hf, t0, hs K π ℂ (jC w) _ T (LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w) gk hT f hf, casimir_T hd hT' hf (hc GT.calc a f hf).1⟩
theorem fin_ex (π : Cusp K (Fin 2)) : ∀ᶠ v : Pl K in Filter.cofinite, ∀ (ϖ : (Fv K v)ˣ) (ι : Type) [Fintype ι] (b : ι → Fv K v),
    Reps b → Unif ϖ → ∃ (ψ : AdelicGLTwo₄ K → ℂ) (a : ℂ), ψ ∈ π.fin ∧ ψ ≠ 0 ∧ (∀ k ∈ IntegralGLSubgroup v (Fin 2), rt (finitePlaceEmbeddingGL v k) ψ = ψ) ∧
      ∑ o, rt (finitePlaceEmbeddingGL v (al ϖ b o)) ψ = a • ψ := by
  have F := LocalHarmonicAnalysis.flathAll K 2 π
  filter_upwards [F.unr] with v hv ϖ ι _ b hb hϖ
  obtain ⟨ψ0, h0, n0⟩ := F.ne
  obtain ⟨ρ, g, ad, sp⟩ := F.fin v
  obtain ⟨j, j1, j2, j0⟩ : ∃ j : ρ.Y →ₗ[ℂ] (AdelicGLTwo₄ K → ℂ), (∀ y, j y ∈ π.fin) ∧
      (∀ g y, j (ρ.π g y) = rt (finitePlaceEmbeddingGL v g) (j y)) ∧ j ≠ 0 := by
    by_contra hc
    refine n0 ((Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ (sp h0)))
    rintro _ ⟨j, a, b, y, rfl⟩
    exact by_contra fun z => hc ⟨j, a, b, fun e => z (by rw [e]; rfl)⟩
  have hl : π.IsLoc v ρ := ⟨g, j, j0, fun y => (j1 y).1, j2⟩
  have inj : Function.Injective j := by
    rcases g.2.2 (LinearMap.ker j) (fun h ξ hξ => by
      rw [LinearMap.mem_ker, j2, LinearMap.mem_ker.1 hξ]; rfl) with e | e
    · exact LinearMap.ker_eq_bot.1 e
    · exact absurd (LinearMap.ker_eq_top.1 e) j0
  obtain ⟨y, a, y0, fy, ty⟩ := eig ρ hb hϖ ad (hv ρ hl)
  refine ⟨j y, a, j1 y, fun e => y0 (inj (e.trans (map_zero j).symm)), fun k hk => ?_, ?_⟩
  · rw [← j2, fy k hk]
  · have := congrArg j ty
    simpa only [TT, LinearMap.sum_apply, map_sum, map_smul, j2] using this
end GT.HeckeCosetMatrices
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt IntegralGLSubgroup)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
namespace HeckeCosetMatrices
open RealPlaceSelbergFunctional
variable {K : Type} [Field K] [NumberField K]
theorem exists_pi (K : Type) [Field K] [NumberField K] : ∃ π : Cusp K (Fin 2), π.Unitary := by
  classical
  obtain ⟨v⟩ : Nonempty (Pl K) := inferInstance
  have sf := SimpleTraceFormula.soft K 2
  have lv := sf.hasCompactOpenSubgroupBasis_local
  obtain ⟨μ, uμ⟩ : ∃ μ : Measure (GLv (Fin 2) v), SimpleTraceFormula.IsTwoSidedHaarMeasure μ := ⟨Measure.haar, sf.localHaarTwoSided v _ inferInstance⟩
  obtain ⟨⟨t⟩, h⟩ := SimpleTraceFormula.simpleSupercuspidal_types K v 2 μ two_pos
  obtain ⟨a, -, b⟩ := h t
  obtain ⟨ρ, g, i, -⟩ := a 1 one_ne_zero
  obtain ⟨-, sc, -⟩ := (b ρ g).2 1 i
  let R : ∀ w : Pl K, Rp (GLv (Fin 2) w) := Function.update (fun _ => Classical.arbitrary _) v ρ
  obtain ⟨π, -, hU, -⟩ := SimpleTraceFormula.supercuspidalGlobalises_holds K 2 1 {v} R two_pos one_pos ⟨v, by simp⟩ fun w hw => by
    rw [Finset.mem_singleton.1 hw]
    show AutomorphicRepresentationsGL.SC (R v)
    rw [show R v = ρ from Function.update_self ..]
    exact sc
  exact ⟨π, hU⟩
section
variable {𝕜 : Type} [RCLike 𝕜] {e : G K ≃ₜ* AdelicGLTwo₄ K} {j : G2 𝕜 →* G K} {j' : G2 𝕜 →* AdelicGLTwo₄ K}
theorem smoothAt_comp_pullback (hj : ∀ h, e (j h) = j' h) {ψ : AdelicGLTwo₄ K → ℂ} (sm : SmoothAt j' ψ) : SmoothAt j fun g => ψ (e g) := fun g => by
  obtain ⟨Φ, h1, h2⟩ := sm (e g)
  exact ⟨Φ, h1, fun h => by
    show ψ (e (g * j h)) = _
    rw [map_mul, hj]; exact h2 h⟩
theorem casimir_comp_pullback {d : M2 𝕜 → (G K → ℂ) → G K → ℂ} {d' : M2 𝕜 → (AdelicGLTwo₄ K → ℂ) → AdelicGLTwo₄ K → ℂ}
    (h : ∀ X ψ, d' X (pb e ψ) = pb e (d X ψ)) (ψ : AdelicGLTwo₄ K → ℂ) (g : G K) :
    casimir d (fun g => ψ (e g)) g = casimir d' ψ (e g) := by
  have := casimir_pullback h (fun g => ψ (e g)) (e g)
  rw [e.symm_apply_apply, show pb e (fun g => ψ (e g)) = ψ from funext fun x => by simp [pb]] at this
  exact this.symm
end
end HeckeCosetMatrices
open HeckeCosetMatrices RealPlaceSelbergFunctional in
theorem sanEx (hA : IsoA) (hB : IsoB) (hD : IsoD) (hS : SanDom) (hL : LocF) (hb : Bdd) (hs : SmT) (hc : AlgC) : CuspFormsExist := by
  intro F _ _
  obtain ⟨e, hE⟩ := hA F
  obtain ⟨-, hj, hR, hC, -⟩ := hB F e hE
  obtain ⟨π, hU⟩ := exists_pi F
  have cusp : ∀ ψ ∈ π.fin, ψ ≠ 0 → IsCusp fun g => ψ (e g) := fun ψ h n => hD hB hS F e ψ hE (hb F π hU ψ h n)
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [fin_ex π] with v hv ϖ hϖ
    obtain ⟨-, hu, -, ⟨hf, hr⟩, hK⟩ := hL F v
    let _ := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
    have hr' := hr
    obtain ⟨ψ, a, m, n0, fx, ev⟩ := hv ϖ _ _ hr' ((hu ϖ).2.2 hϖ)
    refine ⟨fun g => ψ (e g), a, cusp ψ m n0, fun k g => ?_, fun g => ?_⟩
    · show ψ (e (g * jFin v _)) = ψ (e g)
      rw [map_mul, hj]
      exact congrFun (fx _ ((hK _).2 ⟨k, rfl⟩)) (e g)
    · have := congrFun ev (e g)
      simp only [heckeT, heckeU, finsum_eq_sum_of_fintype, map_mul, hj]
      simpa [Fintype.sum_option, add_comm, al, rt] using this
  · intro w hw j
    obtain ⟨ψ, m, lam, hm, n0, sm, wt, cs⟩ := real_ex hs π ⟨w, hw⟩
    have hj' : ∀ h, e (j h) = jR ⟨w, hw⟩ h := hR ⟨w, hw⟩
    refine ⟨fun g => ψ (e g), m, lam, cusp ψ hm n0, smoothAt_comp_pullback hj' sm, fun θ g => ?_, fun g => ?_⟩
    · show ψ (e (g * j _)) = _ * ψ (e g)
      rw [map_mul, hj']
      exact wt θ (e g)
    · rw [casimir_comp_pullback (lie_pullback hj')]
      exact cs (e g)
  · intro w hw j
    obtain ⟨ψ, lam, hm, n0, sm, cs⟩ := cplx_ex hs hc π ⟨w, hw⟩
    have hj' : ∀ h, e (j h) = jC ⟨w, hw⟩ h := hC ⟨w, hw⟩
    refine ⟨fun g => ψ (e g), lam, cusp ψ hm n0, smoothAt_comp_pullback hj' sm, fun g => ?_⟩
    rw [casimir_comp_pullback (lieHol_pullback hj')]
    exact cs (e g)
end GT
end
end
