import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.MultiplicityOne.LocalModulus

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.MultiplicityOneLocalData
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ForcedZeros GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.SpinorDefinitions GeneralLinearForms.ClassAdmissibility
open GeneralLinearForms.Proofs₂.ClassIntegralFunctional (ell ell_apply)

theorem period_zero_eq_integral {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} (F : G k n → ℂ) : per 0 F = ∫ g, F g ∂mu0 k n := by
  unfold per mu0; simp

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → AdelicAnalysis.TrivialExtensionDatumExists → SmoothVectors₃.AllRightTranslationProperties → SmoothVectors₃.LevelEigenspaceClosed → ReductionTheory.St_sl → ConverseTheoremPreliminaries.SliceMeasureIntegration → ClassAdmissibility.ConjugateVectorParameters → ClassClosedUnderSpan → LevelIffLocalLevel → OrthogonalFormsNormalisation → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → ModulusWithGivenComponent → ForcedZeros.ExistsRepresentativeFamily → WhittakerProportionalOffPlace := by
  intro hb hc _ hps _ _ _ hm h1 h2 hdat hrt hsp _ hslz cjI clsp levj onP hq _ _ _ _ hmod hmodv kreps k _ _ _ _ v f ψ ψ' M₀ M μ U hψ hψ' Lψ Lψ' hT hy hy' hO
  obtain ⟨Mv, hMd, hθ, Lθ, Lψ'v, nz, halt, hRL⟩ := exists_local_modulus_data hb hc hps hm h1 h2 clsp levj hq hmod hmodv v f ψ ψ' M₀ M μ U hψ hψ' Lψ Lψ' hT hy hy'
  obtain ⟨S, η, A, M₁, D, t', φ₁, ψ₁, hv, hη, hM₁, hD, hB, hlast, hφ₁, hψ₁, Lφ, Lψ₁, Lφv, Lψ₁v, hSm, Wφ, Wψ, hprod, hcusp, hO₁, hT1⟩ :=
    onP k v f _ ψ' Mv hθ hψ' hMd Lθ Lψ'v nz hy' hO
  have T1 : ∀ (x : GL (Fin f.n) (v.adicCompletion k)) (c : ℂ), (∀ z, gv v z = 1 → co 1 0 (act μ ψ) (z * finitePlaceEmbedding v x) = c * co 1 0 (act μ ψ) z) →
      ∀ z, gv v z = 1 → co 1 0 φ₁ (z * finitePlaceEmbedding v x) = c * co 1 0 φ₁ z := fun x c h z hz => (hT1 x c h z hz).1
  have T2 := (hT1 1 1 (fun z _ => by simp) 1 (map_one _)).2
  obtain ⟨X, hX1, hX2, -⟩ := hdat k
  obtain ⟨η', φ', hη', hφ', hIn', hco'⟩ := cjI k f.n 1 η ((insert v S : Finset (Pl k)) : Set (Pl k)) A ψ₁ hη hψ₁
  have fin := (hslz k f.n f.pos).1
  have R := hrt k f.n
  have C := hc k f.n
  have A1 := h1 k f.n 1
  obtain ⟨L, -, hL⟩ := A1.clm 0
  obtain ⟨⟨V₀, hV₀c, hV₀⟩, hsp0⟩ := hsp k f.n η ((insert v S : Finset (Pl k)) : Set (Pl k)) {v}ᶜ A M₁ (fun u hu => (hφ₁.2.2 u hu).1)
  obtain ⟨⟨V₁, hV₁c, hV₁⟩, hsp1⟩ := hsp k f.n η ((insert v S : Finset (Pl k)) : Set (Pl k)) {v} A Mv (fun u hu => (hφ₁.2.2 u hu).1)
  let F2 : {p : GL (Fin f.n) (v.adicCompletion k) × ℂ × G k f.n // (∀ z, gv v z = 1 → co 1 0 (act μ ψ) (z * finitePlaceEmbedding v p.1) = p.2.1 * co 1 0 (act μ ψ) z) ∧ gv v p.2.2 = 1} →
    AdelicBoundedContinuous k f.n →L[ℂ] ℂ := fun p => dif L (p.1.2.2 * finitePlaceEmbedding v p.1.1, p.1.2.1, p.1.2.2)
  let F3 : {x : G k f.n // gv v x = 1} → AdelicBoundedContinuous k f.n →L[ℂ] ℂ := fun x => ell (mu0 k f.n) φ' x.1
  set V : Submodule ℂ (AdelicBoundedContinuous k f.n) := V₀ ⊓ V₁ ⊓ (⨅ i, LinearMap.ker (F2 i).toLinearMap) ⊓ (⨅ i, LinearMap.ker (F3 i).toLinearMap) with hV
  have memV : ∀ w : AdelicBoundedContinuous k f.n, w ∈ V ↔ (((In η ((insert v S : Finset (Pl k)) : Set (Pl k)) A w ∧ Lev {v}ᶜ M₁ w) ∧ (In η ((insert v S : Finset (Pl k)) : Set (Pl k)) A w ∧ Lev {v} Mv w)) ∧
      (∀ (x : GL (Fin f.n) (v.adicCompletion k)) (c : ℂ), (∀ z, gv v z = 1 → co 1 0 (act μ ψ) (z * finitePlaceEmbedding v x) = c * co 1 0 (act μ ψ) z) →
        ∀ z, gv v z = 1 → co 1 0 w (z * finitePlaceEmbedding v x) = c * co 1 0 w z)) ∧ ∀ x, gv v x = 1 → ∫ g, w (g * x) * φ' g ∂mu0 k f.n = 0 := fun w => by
    rw [hV, Submodule.mem_inf, Submodule.mem_inf, Submodule.mem_inf, hV₀, hV₁, memI, memI]
    refine and_congr (and_congr_right fun _ => ⟨fun h x c hx z hz => ?_, fun h p => ?_⟩) ⟨fun h x hx => ?_, fun h x => ?_⟩
    · have := h ⟨(x, c, z), hx, hz⟩
      rw [dif_apply, hL] at this
      exact sub_eq_zero.1 this
    · rw [dif_apply, hL]
      exact sub_eq_zero.2 (h _ _ p.2.1 _ p.2.2)
    · rw [← ell_apply R]; exact h ⟨x, hx⟩
    · show ell (mu0 k f.n) φ' x.1 w = 0
      rw [ell_apply R]; exact h x.1 x.2
  have Lφ' : Lev {v}ᶜ M₁ φ' := fun y g hy => by rw [hφ', hφ', Lψ₁ y g hy]
  have Lφ'v : Lev {v} Mv φ' := fun y g hy => by rw [hφ', hφ', Lψ₁v y g hy]
  have Wφ' : co (-1) 0 φ' (dg t') ≠ 0 := by rw [hco']; exact (_root_.map_ne_zero _).2 Wψ
  obtain ⟨J, _, κ, hR⟩ := kreps k v f.n Mv
  let d : GivenVectorRankinSelbergData k f.n f.n := ⟨X, le_rfl, v, S, η, A, M₁, Mv, D, V, φ₁, t'⟩
  have dt : d.t = t' := by funext i; rfl
  refine ⟨d, η', φ', fun x => if Qq (pv v Mv.val) (co 1 0 (act μ ψ)) (co 1 0 ψ') x then (1 : ℂ) else 0, ?_, ?_, ?_, hRL J κ hR, hcusp, ?_⟩
  · exact
    { id := hX1
      c1 := hX2
      nv := hv
      pos := f.pos
      ch := hη
      md := hM₁
      mdv := hMd
      dif := hD
      base := hB
      last := hlast
      cl := by
        show IsClosed ((V₀ ⊓ V₁ ⊓ (⨅ i, LinearMap.ker (F2 i).toLinearMap) ⊓ (⨅ i, LinearMap.ker (F3 i).toLinearMap) : Submodule ℂ (AdelicBoundedContinuous k f.n)) : Set (AdelicBoundedContinuous k f.n))
        rw [Submodule.coe_inf, Submodule.coe_inf, Submodule.coe_inf]
        exact ((hV₀c.inter hV₁c).inter (clI F2)).inter (clI F3)
      mem := fun w hw => ⟨((memV w).1 hw).1.1.1.1, ((memV w).1 hw).1.1.1.2, ((memV w).1 hw).1.1.2.2⟩
      inf := fun w hw y => by
        obtain ⟨⟨⟨⟨i1, l1⟩, -, l2⟩, h2⟩, h3⟩ := (memV w).1 hw
        have i2 := (hsp0 w).1 (jE y) (fun u _ => (C.jE y).2 u) i1
        have er : ∀ g, co 1 0 ⇑(RightTranslationOperator₂ (jE y) w) g = co 1 0 ⇑w (g * jE y) := fun g => by
          rw [← A1.rt 0 w (jE y) g]; congr 1
        refine (memV _).2 ⟨⟨⟨⟨i2, (hsp0 w).2 y l1⟩, i2, (hsp1 w).2 y l2⟩, fun x c hx z hz => ?_⟩, fun x hx => ?_⟩
        · rw [er, er, mul_assoc, ← GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂.comm1 hc ((C.jE y).2 v) x, ← mul_assoc]
          exact h2 x c hx (z * jE y) (by rw [map_mul, hz, (C.jE y).2 v, one_mul])
        · have := h3 (x * jE y) (by rw [map_mul, hx, (C.jE y).2 v, one_mul])
          simpa [R.app, mul_assoc] using this
      phi := ⟨(memV _).2 ⟨⟨⟨⟨hφ₁, Lφ⟩, hφ₁, Lφv⟩, T1⟩, fun x hx => by
        have := hO₁ x hx
        rw [TranslatedInnerProduct, period_zero_eq_integral] at this
        simpa [hφ'] using this⟩, hSm⟩
      w0 := Wφ
      prod := hprod }
  · exact
    { ch := hη'
      mem := ⟨hIn', Lφ', Lφ'v⟩
      w0 := by rw [dt]; exact Wφ'
      prod := fun u hu => by
        show ((A u).map conj).prod ≠ 0
        rw [Multiset.prod_hom]; exact (_root_.map_ne_zero _).2 (hprod u hu) }
  · intro w hw z y x hz hy
    have := fc halt ((memV w).1 hw).1.2 T2 z y x hz hy
    have e1 : (up d.h x : GL (Fin f.n) _) = x := (hm _ f.n).reductionTheoryField1.1 x
    have e2 : d.LastRowCongruence₂ x ↔ LastRowCongruentOne (pv v Mv.val) x := ⟨fun h => h rfl, fun h _ => h⟩
    rw [e1]
    simp only [e2, hco']
    exact this
  · intro w hw y hy
    rw [period_zero_eq_integral]
    exact ((memV w).1 hw).2 y (hy.2 v (fun e => hv (Finset.mem_coe.1 e)))

end GeneralLinearForms.Proofs₂.MultiplicityOneLocalData
