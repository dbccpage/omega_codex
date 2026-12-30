import Gln.AutomorphicForms.GeneralLinear.ClassAdmissibility.ConjugateVectorLocalFactor

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.ClassIntegralFunctional
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.ForcedZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

noncomputable def Iμ [AdeleTopologyProperties k] (μ : Measure (G k n)) [IsFiniteMeasure μ] : AdelicBoundedContinuous k n →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ g, f g ∂μ
      map_add' := fun f g => integral_add (f.integrable μ) (g.integrable μ)
      map_smul' := fun c f => integral_smul c _ } (μ Set.univ).toReal (fun f => f.norm_integral_le_mul_norm μ)

noncomputable def ell [AdeleTopologyProperties k] (μ : Measure (G k n)) [IsFiniteMeasure μ] (φ' : AdelicBoundedContinuous k n) (x : G k n) : AdelicBoundedContinuous k n →L[ℂ] ℂ :=
  (Iμ μ).comp (((ContinuousLinearMap.mul ℂ (AdelicBoundedContinuous k n)).flip φ').comp (RightTranslationOperator₂ x))

theorem ell_apply [AdeleTopologyProperties k] (A : RightTranslationProperties k n) (μ : Measure (G k n)) [IsFiniteMeasure μ] (φ' : AdelicBoundedContinuous k n) (x : G k n) (w : AdelicBoundedContinuous k n) :
    ell μ φ' x w = ∫ g, w (g * x) * φ' g ∂μ := by
  show ∫ g, (RightTranslationOperator₂ x w * φ') g ∂μ = _
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show (RightTranslationOperator₂ x w) g * φ' g = _
  rw [A.app]

theorem level_compl_singleton_and_level_one {v : Pl k} {S : Finset (Pl k)} {M₁ : (Ad k)ˣ} (hv : v ∉ S) (hM : IsModulus₂ S M₁) {w : G k n → ℂ} (h : Lev Set.univ M₁ w) :
    Lev {v}ᶜ M₁ w ∧ Lev {v} (1 : (Ad k)ˣ) w := by
  refine ⟨fun y g hy => h y g ⟨hy.1, fun u hu => absurd (Set.mem_univ u) hu, hy.2.2⟩, fun y g hy =>
    h y g ⟨hy.1, fun u hu => absurd (Set.mem_univ u) hu, fun u => ⟨(hy.2.2 u).1, fun a b => ?_⟩⟩⟩
  by_cases e : u = v
  · subst e
    rw [hM.2.2 u (fun e => hv (Finset.mem_coe.1 e))]
    simpa using (hy.2.2 u).2 a b
  · rw [hy.2.1 u (fun h => e h)]
    simp

theorem in_mono {η : (Ad k)ˣ →* ℂ} [AdeleTopologyProperties k] {S S' : Set (Pl k)} {A : Sys k} {w : G k n → ℂ} (hS : S ⊆ S') (h : In η S A w) : In η S' A w :=
  ⟨h.1, h.2.1, fun u hu => h.2.2 u fun e => hu (hS e)⟩

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → AdelicAnalysis.TrivialExtensionDatumExists → SmoothVectors₃.AllRightTranslationProperties → SmoothVectors₃.LevelEigenspaceClosed →
    ReductionTheory.St_sl → ConverseTheoremPreliminaries.SliceMeasureIntegration → ConjugateVectorParameters → UnramifiedRankinSelbergLocalFactor → OrthogonalTranslatesConsequence → OrthogonalTranslatesRankinSelbergData := by
  intro _ hcmp _ _ _ _ _ hmat _ _ hdat hrt hsp _ hslz cjI noF noP k _ _ _ _ f φ ψ hφ hψ horth
  obtain ⟨S, v, η, A, M₁, D, t', φ₁, ψ₁, hv, hη, hM₁, hD, hDv, hB, hBv, hlast, hφ₁, hψ₁, Lφ, Lψ, hSm, Wφ, Wψ, hprod, hcusp, hO⟩ := noP k f φ ψ hφ hψ horth
  obtain ⟨X, hX1, hX2, -⟩ := hdat k
  obtain ⟨η', φ', hη', hφ', hIn', hco'⟩ := cjI k f.n 1 η S A ψ₁ hη hψ₁
  have fin := (hslz k f.n f.pos).1
  have R := hrt k f.n
  have C := hcmp k f.n
  obtain ⟨⟨V₀, hV₀c, hV₀⟩, hsp2⟩ := hsp k f.n η (S : Set (Pl k)) Set.univ A M₁ (fun u hu => (hφ₁.2.2 u hu).1)
  set V : Submodule ℂ (AdelicBoundedContinuous k f.n) := V₀ ⊓ ⨅ x, LinearMap.ker (ell (mu0 k f.n) φ' x).toLinearMap with hV
  have memV : ∀ w, w ∈ V ↔ (In η S A w ∧ Lev Set.univ M₁ w) ∧ ∀ x, ∫ g, w (g * x) * φ' g ∂mu0 k f.n = 0 := fun w => by
    rw [hV, Submodule.mem_inf, hV₀, Submodule.mem_iInf]
    refine and_congr_right fun _ => forall_congr' fun x => ?_
    rw [LinearMap.mem_ker, ← ell_apply R]; rfl
  have sub : (S : Set (Pl k)) ⊆ ((insert v S : Finset (Pl k)) : Set (Pl k)) := fun u hu => Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hu))
  have Lφ' : Lev Set.univ M₁ φ' := fun y g hy => by rw [hφ', hφ', Lψ y g hy]
  have Wφ' : co (-1) 0 φ' (dg t') ≠ 0 := by rw [hco']; exact (_root_.map_ne_zero _).2 Wψ
  have pr' : ∀ u ∉ (S : Set (Pl k)), (cj A u).prod ≠ 0 := fun u hu => by
    show ((A u).map conj).prod ≠ 0
    rw [Multiset.prod_hom]; exact (_root_.map_ne_zero _).2 (hprod u (fun e => hu (Finset.mem_coe.2 e)))
  obtain ⟨C₀, hRL, hF⟩ := noF k f.n v S D t' η η' A (cj A) f.pos hv hD hDv hB hBv (hprod v hv) (pr' v (fun e => hv (Finset.mem_coe.1 e)))
    ⟨φ₁, hφ₁, Wφ⟩ ⟨φ', hIn', Wφ'⟩
  let d : GivenVectorRankinSelbergData k f.n f.n := ⟨X, le_rfl, v, S, η, A, M₁, 1, D, V, φ₁, t'⟩
  have dt : d.t = t' := by funext i; rfl
  refine ⟨d, η', φ', C₀, ?_, ?_, ?_, hRL, hcusp, ?_⟩
  · exact
    { id := hX1
      c1 := hX2
      nv := hv
      pos := f.pos
      ch := hη
      md := hM₁
      mdv := (show IsModulus₂ {v} (1 : (Ad k)ˣ) from ⟨by simp, fun u => by simp, fun u _ => by simp⟩)
      dif := hD
      base := hBv
      last := hlast
      cl := by
        show IsClosed ((V₀ ⊓ ⨅ x, LinearMap.ker (ell (mu0 k f.n) φ' x).toLinearMap : Submodule ℂ (AdelicBoundedContinuous k f.n)) : Set (AdelicBoundedContinuous k f.n))
        rw [Submodule.coe_inf, Submodule.coe_iInf]
        exact hV₀c.inter (isClosed_iInter fun x => (ell (mu0 k f.n) φ' x).isClosed_ker)
      mem := fun w hw => ⟨in_mono sub ((memV w).1 hw).1.1, level_compl_singleton_and_level_one hv hM₁ ((memV w).1 hw).1.2⟩
      inf := fun w hw y => by
        obtain ⟨⟨h1, h2⟩, h3⟩ := (memV w).1 hw
        refine (memV _).2 ⟨⟨(hsp2 w).1 (jE y) (fun u _ => (C.jE y).2 u) h1, (hsp2 w).2 y h2⟩, fun x => ?_⟩
        have := h3 (x * jE y)
        simpa [R.app, mul_assoc] using this
      phi := ⟨(memV _).2 ⟨⟨hφ₁, Lφ⟩, fun x => by
        have := hO x
        simpa [ip, hφ'] using this⟩, hSm⟩
      w0 := Wφ
      prod := fun u hu => hprod u fun e => hu (Finset.mem_insert_of_mem e) }
  · exact
    { ch := hη'
      mem := ⟨in_mono sub hIn', level_compl_singleton_and_level_one hv hM₁ Lφ'⟩
      w0 := by rw [dt]; exact Wφ'
      prod := fun u hu => pr' u fun e => hu (Finset.mem_insert_of_mem (Finset.mem_coe.1 e)) }
  · intro w hw z y x hz hy
    have := hF w φ' ((memV w).1 hw).1.1 hIn' z y x hz hy
    have e1 : (up d.h x : GL (Fin f.n) _) = x := (hmat _ f.n).reductionTheoryField1.1 x
    have e2 : d.LastRowCongruence₂ x ↔ ∀ i, ‖lastRow₄ x i - lastRow₄ 1 i‖ ≤ 1 := by
      show (f.n = f.n → ∀ i, ‖lastRow₄ x i - lastRow₄ 1 i‖ ≤ ‖pv v (1 : (Ad k)ˣ).val‖) ↔ _
      simp
    rw [e1]
    simp only [e2]
    exact this
  · intro w hw y
    have := ((memV w).1 hw).2 y
    unfold per
    simpa [mu0] using this

end GeneralLinearForms.Proofs₂.ClassIntegralFunctional
