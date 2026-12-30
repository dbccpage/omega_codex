import Gln.Functoriality.SmallRank.RealGroups.GodementSections.JacquetIntegralsInCone
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.Convergence
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.Density
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.SimpleRootDecay
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.QuotientMeasures
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.FiniteDifferences
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.IwasawaIntegral
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.SchwartzSlices
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeCalculus
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.IwasawaCoordinates
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GindikinKarpelevich
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.ApproximateIdentity
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeBound
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.PolynomialGrowth
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.Convergence
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.IwasawaReduction
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Main
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.JacquetIntegral
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL genericUnipotentCharacter)
open LocalHarmonicAnalysis.Lr (gM gB)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}

section loc
variable {𝕜 : Type} [RCLike 𝕜]
theorem shiftCondition_reverse {u : Fin m → ℂ} (h1 : ∀ i j, i < j → (u j).re < (u i).re) (h2 : ∀ i j, (u i).re < (u j).re + 1) :
    GodementSections.Sh (rv u) m := fun a b l hb => by
  rw [reversedSeq_of_lt u hb, reversedSeq_of_lt u (l.trans hb)]
  exact ⟨h1 _ _ (Fin.rev_lt_rev.2 l), h2 _ _⟩
theorem prod_range_reversedSeq {α : Type} [Zero α] (u : Fin m → α) (F : α → ℂ) : ∏ a ∈ Finset.range m, F (rv u a) = ∏ a, F (u a) := by
  rw [← Fin.prod_univ_eq_prod_range (fun a => F (rv u a)), ← Equiv.prod_comp Fin.revPerm fun a => F (u a)]
  simp only [reversedSeq_val, Fin.revPerm_apply]
theorem reversedSeq_pair {α β : Type} [Zero α] [Zero β] (u : Fin m → α) (v : Fin m → β) (a) :
    rv (fun i => (u i, v i)) a = (rv u a, rv v a) := by
  unfold rv; split_ifs <;> rfl
theorem ld (C : GodementSections.CF 𝕜) (hB : GodementSections.WhB) (hI : GodementSections.GaugeIntegrability₂) (hK : GodementSections.GodementStepPreservesGauge) (hT : GodementSections.GodementTranslationProperty) (hF : GodementSections.ArchimedeanLocalFunctionalEquation) (Φ i μ Φ' i' μ') (s : ℂ)
    (hμ : GodementSections.Sh μ (n + 1 + 1)) (hμ' : GodementSections.Sh μ' (n + 1))
    (hs : ∀ a < n + 1 + 1, ∀ b < n + 1, 0 < (s + μ a + μ' b).re ∧ (s + μ a + μ' b).re < 1) :
    LocalFunctionalEquationData s (∏ a ∈ Finset.range (n + 1 + 1), ∏ b ∈ Finset.range (n + 1), C.gam (i a + i' b) (s + μ a + μ' b))
      (∏ b ∈ Finset.range (n + 1), C.ch (i' b) 0 (-1)) (GodementSections.GodementTower C true Φ i μ (n + 1 + 1)) (GodementSections.GodementTower C false Φ' i' μ' (n + 1)) where
  h1 := iterated_godement_isWhittaker C hK _ _ _ _ _
  h2 := iterated_godement_isWhittaker C hK _ _ _ _ _
  mj S hS := majorant_iterated_godement C hB hI hK hT Φ i μ Φ' i' μ' s hS hμ hμ' hs
  fa := hF 𝕜 C (n + 1) Φ i μ Φ' i' μ' s hμ hμ' hs
  sg := GodementSections.ArchimedeanLocalAssembly.sg_prod_ch_neg_one_GT C hT _ _ _ _ _
  sq := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun b _ => by
      rw [← (C.qc _ _).mul _ _ (by simp) (by simp), neg_mul_neg, one_mul, (C.qc _ _).one]
end loc
section
variable (C : GodementSections.CF ℝ) (D : GodementSections.CF ℂ) (eR : ℕ ≃+ C.I) (eC : ℤ ≃+ D.I)
  (hR : ∀ i u x, C.ch (eR i) u x = chR i u x) (hC : ∀ i u x, D.ch (eC i) u x = chC i u x)
  (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (μ : Par K m)
def DD : Set (ArchimedeanGL₃ K m → ℂ) := (LinearMap.funLeft ℂ ℂ fun g => ArchimedeanAntidiagonal K m * g) '' PT m C D (fun w a => eR (rv (e w) a))
  (fun w => rv (μ.1 w)) (fun w a => eC (rv (l w) a)) fun w => rv (μ.2 w)
include hR in
theorem realCharacter_reversed_eq (w) : (fun a : Fin m => C.ch (eR (rv (e w) a)) (rv (μ.1 w) a)) = fun a => chR (e w a.rev) (μ.1 w a.rev) :=
  funext fun a => funext fun x => by rw [hR, reversedSeq_val, reversedSeq_val]
include hC in
theorem complexCharacter_reversed_eq (w) : (fun a : Fin m => D.ch (eC (rv (l w) a)) (rv (μ.2 w) a)) = fun a => chC (l w a.rev) (μ.2 w a.rev) :=
  funext fun a => funext fun x => by rw [hC, reversedSeq_val, reversedSeq_val]
variable (s1 : ∀ w, GodementSections.Sh (rv (μ.1 w)) m) (s2 : ∀ w, GodementSections.Sh (rv (μ.2 w)) m)
include hR hC s1 s2
theorem section_of_mem_godementSections (hJ : GodementSections.GodementEqJacquetIntegral) : ∀ f ∈ DD C D eR eC e l μ, Sect e l μ f := by
  rintro _ ⟨_, ⟨Φ, Ψ, x, rfl⟩, rfl⟩
  have a := fun w => (hJ ℝ C true (Φ w) (fun a => eR (rv (e w) a)) _ m (s1 w)).1
  have b := fun w => (hJ ℂ D true (Ψ w) (fun a => eC (rv (l w) a)) _ m (s2 w)).1
  simp only [realCharacter_reversed_eq C eR hR, complexCharacter_reversed_eq D eC hC] at a b
  refine ⟨(continuous_finsetProd _ fun w _ => (a w).1.comp (by fun_prop)).mul
    (continuous_finsetProd _ fun w _ => (b w).1.comp (by fun_prop)), fun β g hb => ?_⟩
  simp only [LinearMap.funLeft_apply, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, JacquetIntegralInjectivity.JI_fst_eq_Jn_real, JacquetIntegralInjectivity.JI_snd_eq_Jn_complex, mul_assoc, cBI,
    imageSectionToRestrict_of (χ := fun i => chR (e _ i) (μ.1 _ i)) (a _) _ _ (hb.1 _), imageSectionToRestrict_of (χ := fun i => chC (l _ i) (μ.2 _ i)) (b _) _ _ (hb.2 _),
    Finset.prod_mul_distrib]
  ring
theorem span_godementSections_dense (hD : Dens) {f} (hf : Sect e l μ f) (ε : ℝ) (e0 : ε > 0) :
    ∃ f₀ ∈ Submodule.span ℂ (DD C D eR eC e l μ), IsBoundedOnMaximalCompact (f + (-1 : ℂ) • f₀) ε := by
  have o1 : ∀ w, BadulescuRenardClassification.cB (fun i => chR (e w i) (μ.1 w i)) 1 = 1 := fun w => by simp [BadulescuRenardClassification.cB, chR]
  have o2 : ∀ w, BadulescuRenardClassification.cB (fun i => chC (l w i) (μ.2 w i)) 1 = 1 := fun w => by simp [BadulescuRenardClassification.cB, chC]
  obtain ⟨F, h1, h2⟩ := hD K m C D (fun w a => eR (rv (e w) a)) (fun w => rv (μ.1 w)) (fun w a => eC (rv (l w) a))
    (fun w => rv (μ.2 w)) (fun g => f (ArchimedeanAntidiagonal K m * g)) s1 s2 (hf.1.comp (continuous_const.mul continuous_id)) (fun g w => by
      rw [realCharacter_reversed_eq C eR hR]
      have := lSec_rev_comp_Jn_mul (χ := fun i => chR (e w i) (μ.1 w i)) (f := fun y => f (Function.update (ArchimedeanAntidiagonal K m * g).1 w y, (ArchimedeanAntidiagonal K m * g).2))
        (hf.1.comp (by fun_prop)) fun b y hb => by
          have q := hf.2 (Pi.mulSingle w b, 1) (Function.update (ArchimedeanAntidiagonal K m * g).1 w y, (ArchimedeanAntidiagonal K m * g).2) ⟨fun v => by
            by_cases h : v = w
            · subst h; simpa using hb
            · simpa [h] using blockTriangular_one, fun v => blockTriangular_one⟩
          simp only [cBI, Pi.one_apply, o2, Finset.prod_const_one, mul_one] at q
          rw [Fintype.prod_eq_single w (fun v h => by simpa [h] using o1 v)] at q
          simp only [Pi.mulSingle_eq_same] at q
          rw [← q]; congr 1
          refine Prod.ext (funext fun v => ?_) (one_mul _).symm
          by_cases h : v = w
          · subst h; simp
          · simp [h]
      convert this using 3
      refine Prod.ext (funext fun v => ?_) rfl
      by_cases h : v = w
      · subst h; simp [JacquetIntegralInjectivity.JI_fst_eq_Jn_real]
      · simp [h]) (fun g w => by
      rw [complexCharacter_reversed_eq D eC hC]
      have := lSec_rev_comp_Jn_mul (χ := fun i => chC (l w i) (μ.2 w i)) (f := fun y => f ((ArchimedeanAntidiagonal K m * g).1, Function.update (ArchimedeanAntidiagonal K m * g).2 w y))
        (hf.1.comp (by fun_prop)) fun b y hb => by
          have q := hf.2 (1, Pi.mulSingle w b) ((ArchimedeanAntidiagonal K m * g).1, Function.update (ArchimedeanAntidiagonal K m * g).2 w y) ⟨fun v => blockTriangular_one, fun v => by
            by_cases h : v = w
            · subst h; simpa using hb
            · simpa [h] using blockTriangular_one⟩
          simp only [cBI, Pi.one_apply, o1, Finset.prod_const_one, one_mul] at q
          rw [Fintype.prod_eq_single w (fun v h => by simpa [h] using o2 v)] at q
          simp only [Pi.mulSingle_eq_same] at q
          rw [← q]; congr 1
          refine Prod.ext (one_mul _).symm (funext fun v => ?_)
          by_cases h : v = w
          · subst h; simp
          · simp [h]
      convert this using 3
      refine Prod.ext rfl (funext fun v => ?_)
      by_cases h : v = w
      · subst h; simp [JacquetIntegralInjectivity.JI_snd_eq_Jn_complex]
      · simp [h]) ε e0
  refine ⟨_, Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ ℂ fun g => ArchimedeanAntidiagonal K m * g) h1, fun κ => ?_⟩
  have := h2 ((fun _ => ⟨_, UnitaryWhittaker.AJac0.J_K⟩, fun _ => ⟨_, UnitaryWhittaker.AJac0.J_K⟩) * κ)
  have e : kI ((fun _ => ⟨_, UnitaryWhittaker.AJac0.J_K⟩, fun _ => ⟨_, UnitaryWhittaker.AJac0.J_K⟩) * κ) = ArchimedeanAntidiagonal K m * kI κ :=
    Prod.ext (funext fun w => by simp [kI, JacquetIntegralInjectivity.JI_fst_eq_Jn_real]) (funext fun w => by simp [kI, JacquetIntegralInjectivity.JI_snd_eq_Jn_complex])
  rw [e, antidiagonal_mul_antidiagonal_mul] at this
  simpa [sub_eq_add_neg] using this
omit hR hC
theorem jacquetIntegral_eq_prod_godementTower (hJ : GodementSections.GodementEqJacquetIntegral) (lN : Measure (ArchUnipotent K m)) [lN.IsHaarMeasure] : ∀ f ∈ DD C D eR eC e l μ,
    ∃ (Φ : RP K → GodementSections.Tw ℝ) (Ψ : CP K → GodementSections.Tw ℂ) (x : ArchimedeanGL₃ K m) (c c' : ℂ), ∀ g,
    Jac lN f g = c * ProductOverInfinitePlaces (fun w => GodementSections.GodementTower C false (Φ w) (fun a => eR (rv (e w) a)) (rv (μ.1 w)) m)
      (fun w => GodementSections.GodementTower D false (Ψ w) (fun a => eC (rv (l w) a)) (rv (μ.2 w)) m) (g * x) ∧
    Jac lN f (eI K m * g) = c' * ProductOverInfinitePlaces (fun w => GodementSections.GodementTower C true (Φ w) (fun a => eR (rv (e w) a)) (rv (μ.1 w)) m)
      (fun w => GodementSections.GodementTower D true (Ψ w) (fun a => eC (rv (l w) a)) (rv (μ.2 w)) m) (g * x) := by
  rintro _ ⟨_, ⟨Φ, Ψ, x, rfl⟩, rfl⟩
  have a := fun b w => hJ ℝ C b (Φ w) (fun a => eR (rv (e w) a)) _ m (s1 w)
  have b := fun b w => hJ ℂ D b (Ψ w) (fun a => eC (rv (l w) a)) _ m (s2 w)
  obtain ⟨c, hc⟩ := jac_prod lN
  choose κ hκ using fun w => jac_sign (χ := fun a : Fin m => C.ch (eR (rv (e w) a)) (rv (μ.1 w) a)) (alternatingDiagonal_fst (K := K) w)
  choose κ' hκ' using fun w => jac_sign (χ := fun a : Fin m => D.ch (eC (rv (l w) a)) (rv (μ.2 w) a)) (alternatingDiagonal_snd (K := K) w)
  have k := hc (fun w => GodementSections.IteratedGodementSection C (Φ w) (fun a => eR (rv (e w) a)) (rv (μ.1 w)) m)
    fun w => GodementSections.IteratedGodementSection D (Ψ w) (fun a => eC (rv (l w) a)) (rv (μ.2 w)) m
  have k2 : ∀ g, Jac lN ((LinearMap.funLeft ℂ ℂ fun g => ArchimedeanAntidiagonal K m * g) fun g : ArchimedeanGL₃ K m =>
      (∏ w, GodementSections.IteratedGodementSection C (Φ w) (fun a => eR (rv (e w) a)) (rv (μ.1 w)) m (g.1 w * x.1 w)) *
        ∏ w, GodementSections.IteratedGodementSection D (Ψ w) (fun a => eC (rv (l w) a)) (rv (μ.2 w)) m (g.2 w * x.2 w)) g = _ := fun g =>
    Eq.trans (by simp only [Jac, LinearMap.funLeft_apply, ProductOverInfinitePlaces, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, mul_assoc]) (k (g * x))
  refine ⟨Φ, Ψ, x, c, c * ((∏ w, κ w) * ∏ w, κ' w), fun g => ⟨?_, ?_⟩⟩
  · rw [k2]; simp only [(a _ _).2, (b _ _).2]
  · rw [k2]
    simp only [(a _ _).2, (b _ _).2, ProductOverInfinitePlaces, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, hκ _ _ (a true _).1, hκ' _ _ (b true _).1,
      Finset.prod_mul_distrib]
    ring
end
theorem asmF (hV : Conv) : FunctionalEquationsOfLocalGodement := by
  intro hI hB hG hK hT hJ hA hF hE _ K _ _ n lN lN' ν ν' νs e l μ e' l' μ' a f a' f' s n0 i1 i2 i3 i4 hs m1 m2 ta ta' hf hf' st W w
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨⟨C, eR, hR, gR⟩, D, eC, hC, gC⟩ := hE
  have hD := GodementSectionDensity.godementTranslateDensityOfJacquet_holds hA hJ
  obtain ⟨J, hJ1⟩ := UnitaryWhittaker.jac0_holds K _ lN i1 μ m1
  obtain ⟨J', hJ2⟩ := UnitaryWhittaker.jac0_holds K _ lN' i2 μ' m2
  have t : ∀ x : ℝ, ((0 : EReal) < x ∧ (x : EReal) < 1) → (0 < x ∧ x < 1) := fun x => by
    rw [EReal.coe_pos, ← EReal.coe_one, EReal.coe_lt_coe_iff]; exact id
  have t1 := fun w i j => t _ ((st i j).1 w)
  have t2 := fun w i j => t _ ((st i j).2 w)
  have cone : ∀ {m} {μ : Par K m}, μ ∈ BlockParameterCone₂ 0 → ∀ i j, i < j → (∀ w, (μ.1 w j).re < (μ.1 w i).re) ∧
      ∀ w, (μ.2 w j).re < (μ.2 w i).re := fun h i j l => ⟨fun w => by
    have := (h i j l).1 w (by simpa only [Pi.zero_apply, UnitaryWhittaker.AJac0.st0] using l.ne)
    simpa only [cn, Pi.zero_apply, UnitaryWhittaker.AJac0.st0] using this, (h i j l).2⟩
  have s1 := fun w => shiftCondition_reverse (fun i j l => (cone m1 i j l).1 w) fun i j => by
    have := t1 w i 0; have := t1 w j 0; simp only [Complex.add_re] at *; linarith
  have s2 := fun w => shiftCondition_reverse (fun i j l => (cone m1 i j l).2 w) fun i j => by
    have := t2 w i 0; have := t2 w j 0; simp only [Complex.add_re] at *; linarith
  have s1' := fun w => shiftCondition_reverse (fun i j l => (cone m2 i j l).1 w) fun i j => by
    have := t1 w 0 i; have := t1 w 0 j; simp only [Complex.add_re] at *; linarith
  have s2' := fun w => shiftCondition_reverse (fun i j l => (cone m2 i j l).2 w) fun i j => by
    have := t2 w 0 i; have := t2 w 0 j; simp only [Complex.add_re] at *; linarith
  have ca : Continuous fun x : ArchimedeanGL₃ K (n + 1 + 1) => a (rI x) := ta.cont
  have ka : HasCompactSupport fun x : ArchimedeanGL₃ K (n + 1 + 1) => a (rI x) := ta.2
  have B := functionalEquationDefect_isBoundedSectionFunctional (ν := ν) dec.decay hV hs (e := e) (l := l) (e' := e') (l' := l') hJ1.self_of_nhds hJ2.self_of_nhds ta st
    (TateGammaProduct e l μ e' l' μ' s)
  have d1 := section_of_mem_godementSections C D eR eC hR hC e l μ s1 s2 hJ
  have d2 := section_of_mem_godementSections C D eR eC hR hC e' l' μ' s1' s2' hJ
  have z : ∀ p ∈ DD C D eR eC e l μ, ∀ p' ∈ DD C D eR eC e' l' μ',
      FunctionalEquationDefect lN lN' ν νs (fun x => a (rI x)) s (TateGammaProduct e l μ e' l' μ' s) p p' = 0 := fun p hp p' hp' => by
    obtain ⟨Φ, Ψ, x, c0, c, h⟩ := jacquetIntegral_eq_prod_godementTower C D eR eC e l μ s1 s2 hJ lN p hp
    obtain ⟨Φ', Ψ', x', c', c0', h'⟩ := jacquetIntegral_eq_prod_godementTower C D eR eC e' l' μ' s1' s2' hJ lN' p' hp'
    choose Θ hΘ using fun w => rightTranslate_godementTower C hT false (Φ' w) (fun a => eR (rv (e' w) a)) (rv (μ'.1 w)) n (x'.1 w)
    choose Θ' hΘ' using fun w => rightTranslate_godementTower D hT false (Ψ' w) (fun a => eC (rv (l' w) a)) (rv (μ'.2 w)) n (x'.2 w)
    have := functionalEquation_productOverInfinitePlaces (QuotientMeasureComparison.asmMe hI) hB hs ν ca ka
      (fun w => ld C hB hG hK hT hF (Φ w) (fun a => eR (rv (e w) a)) _ (Θ w) (fun a => eR (rv (e' w) a)) _ s (s1 w) (s1' w)
        fun a ha b hb => by rw [reversedSeq_of_lt _ ha, reversedSeq_of_lt _ hb]; exact t1 w _ _)
      (fun w => ld D hB hG hK hT hF (Ψ w) (fun a => eC (rv (l w) a)) _ (Θ' w) (fun a => eC (rv (l' w) a)) _ s (s2 w) (s2' w)
        fun a ha b hb => by rw [reversedSeq_of_lt _ ha, reversedSeq_of_lt _ hb]; exact t2 w _ _) x c c'
      (A := fun g => Jac lN (RightConvolution₃ ν (fun x => a (rI x)) p) (eI K _ * g)) (B := Jac lN' p') (fun g => by
        rw [JacquetIntegralBound.rk hJ1.self_of_nhds (d1 p hp) ca ka, RightConvolution₃]
        simp only [mul_assoc (eI K _), (h _).2]) fun g => by
        rw [(h' g).1]; simp only [← hΘ, ← hΘ']; rfl
    rw [FunctionalEquationDefect, this, sub_eq_zero, TateGammaProduct]
    congr 2 <;> refine Finset.prod_congr rfl fun w _ => ?_
    · rw [← prod_range_reversedSeq (fun i => (e w i, μ.1 w i)) fun p => ∏ j, BaseChangeAndInduction.gR (p.1 + e' w j) (p.2 + μ'.1 w j) s]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← prod_range_reversedSeq (fun i => (e' w i, μ'.1 w i)) fun q => BaseChangeAndInduction.gR (_ + q.1) (_ + q.2) s]
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [← map_add, gR, reversedSeq_pair, reversedSeq_pair, BaseChangeAndInduction.gR, BaseChangeAndInduction.gR]
      congr 2 <;> ring_nf
    · rw [← prod_range_reversedSeq (fun i => (l w i, μ.2 w i)) fun p => ∏ j, BaseChangeAndInduction.gC (p.1 + l' w j) (p.2 + μ'.2 w j) s]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← prod_range_reversedSeq (fun i => (l' w i, μ'.2 w i)) fun q => BaseChangeAndInduction.gC (_ + q.1) (_ + q.2) s]
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [← map_add, gC, reversedSeq_pair, reversedSeq_pair, BaseChangeAndInduction.gC, BaseChangeAndInduction.gC]
      congr 2 <;> ring_nf
  have hf'' := s_rk (ν := ν') (a := fun x => a' (rI x)) ta'.cont ta'.2 hf'
  exact sub_eq_zero.1 ((B.2 f hf).dens (fun p' hp' => ⟨d2 p' hp', (B.1 p' (d2 p' hp')).dens
    (fun p hp => ⟨d1 p hp, z p hp p' hp'⟩) hf (span_godementSections_dense C D eR eC hR hC e l μ s1 s2 hD hf)⟩) hf''
    (span_godementSections_dense C D eR eC hR hC e' l' μ' s1' s2' hD hf''))
end ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands
end
end
section
namespace ArchimedeanWhittakerTheory
open GodementSections
theorem localFunctionalEquation_of_godementJacquet (k : GodementStepPreservesGauge) (d : Dual) (b : EqualRankFromAdjacentRank) (g : GodementJacquetForJacquetIntegrals) (j : GodementEqJacquetIntegral) : ArchimedeanLocalFunctionalEquation :=
  ArchimedeanLocalAssembly.asmL k godementTranslationProperty_holds (EuclideanFourierIntegrals.stA iwasawaMeasureFormula_holds whB (gauge_integrable_of_iwasawaMeasureFormula iwasawaMeasureFormula_holds) godementTranslationProperty_holds d) b g j
theorem functionalEquations_of_godementJacquet (f : FunctionalEquationsOfLocalGodement) (k : GodementStepPreservesGauge) (d : Dual) (b : EqualRankFromAdjacentRank) (g : GodementJacquetForJacquetIntegrals) (j : GodementEqJacquetIntegral) : R.FEs :=
  f iwasawaMeasureFormula_holds whB (gauge_integrable_of_iwasawaMeasureFormula iwasawaMeasureFormula_holds) k godementTranslationProperty_holds j (apI j) (localFunctionalEquation_of_godementJacquet k d b g j) exC gk0
end ArchimedeanWhittakerTheory
end
section
namespace ArchimedeanWhittakerTheory
open GodementSections
theorem kerG : GodementStepPreservesGauge := GaugeTorusIntegral.kerG iwasawaMeasureFormula_holds
theorem functionalEquations_of_slice_bound (s : GodementUnfolding.SliceM) (a : JacquetIntegralImplication) (j : GodementEqJacquetIntegral) : R.FEs :=
  have d := GodementUnfolding.dual_of iwasawaMeasureFormula_holds s
  functionalEquations_of_godementJacquet (ArchimedeanLocalIntegrands.asmF UnitaryWhittaker.absolute_convergence_holds) kerG d (SchwartzFiniteDifferences₂.equalRank_functionalEquation_step iwasawaMeasureFormula_holds (gauge_integrable_of_iwasawaMeasureFormula iwasawaMeasureFormula_holds) d) (a iwasawaMeasureFormula_holds gk0 (fgs iwasawaMeasureFormula_holds)) j
end ArchimedeanWhittakerTheory
end
section
namespace ArchimedeanWhittakerTheory
open GodementSections
theorem dual : Dual := GodementUnfolding.dual_of iwasawaMeasureFormula_holds SchwartzFourierTransform.sliceM
theorem local_functional_equation₂ : ArchimedeanLocalFunctionalEquation := localFunctionalEquation_of_godementJacquet kerG dual (SchwartzFiniteDifferences₂.equalRank_functionalEquation_step iwasawaMeasureFormula_holds (gauge_integrable_of_iwasawaMeasureFormula iwasawaMeasureFormula_holds) dual) (asmJ iwasawaMeasureFormula_holds gk0 (fgs iwasawaMeasureFormula_holds)) (godementEqJacquetIntegral_of_iw_of_gk0 iwasawaMeasureFormula_holds gk0)
theorem functional_equations : R.FEs := functionalEquations_of_slice_bound SchwartzFourierTransform.sliceM asmJ (godementEqJacquetIntegral_of_iw_of_gk0 iwasawaMeasureFormula_holds gk0)
end ArchimedeanWhittakerTheory
end
