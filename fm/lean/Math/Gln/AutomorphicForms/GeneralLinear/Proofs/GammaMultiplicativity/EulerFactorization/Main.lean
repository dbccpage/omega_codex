import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.EulerFactorization.OnePlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.FactorisationAtPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.TorusLaurentExpansion GeneralLinearForms.Proofs₂.EulerProductOnePlace GeneralLinearForms.GodementJacquet.AdelicHeight

variable {k : Type} [Field k] [NumberField k] {m : ℕ} [AdeleTopologyProperties k]

theorem ind (ho : ReductionTheoryDef3) (htr : St_trans) (hmod : ReductionTheory.St_mod) (hbs : St_bas) (hcm : St_cmp) (hln : AllIdeleLogNormProperties) (hm : St_mat) (hq : ReductionTheoryDef4) (hr : St_right) (hi : LocalIwasawaDecomposition₃) (heu : St_eu1)
    (ϖ : ∀ u : Pl k, (u.adicCompletion k)ˣ) (f : ∀ u : Pl k, GL (Fin m) (u.adicCompletion k) → ℂ) (hϖ : ∀ u, Unif u (ϖ u)) (P : Finset (Pl k)) :
    ∀ Fo : G k m → ℂ, Measurable Fo → IsInvariantUnipotentTrivialColumns 0 Fo → (∀ u ∈ P, ∀ x h, Fo (h * finitePlaceEmbedding u x) = Fo h) → (∀ u ∈ P, SmN u (f u)) →
      Integrable (fun h => (∏ u ∈ P, f u (gv u h)) * Fo h) (qm k m 0) →
      ∫ h, (∏ u ∈ P, f u (gv u h)) * Fo h ∂qm k m 0 = (∏ u ∈ P, LocalTorusSeries u (ϖ u) (f u)) * ∫ h in {h | ∀ u ∈ P, NK u h}, Fo h ∂qm k m 0 := by
  have hb := hbs k
  have hc := hcm k m
  induction P using Finset.induction_on with
  | empty => intro Fo _ _ _ _ _; simp
  | insert u P hu ih =>
    intro Fo mFo zFo rFo hf hI
    have ne : ∀ w ∈ P, w ≠ u := fun w hw e => hu (e ▸ hw)
    have mN : MeasurableSet {g : G k m | NK u g} := by rw [← P_zero hm u (ϖ u)]; exact (P_clopen hi hb hc u (ϖ u) (hϖ u) 0).2.measurableSet
    have m1 : Measurable fun h : G k m => (∏ w ∈ P, f w (gv w h)) * Fo h :=
      (Finset.measurable_prod P fun w hw => (lc hb hc w (hf w (Finset.mem_insert_of_mem hw))).measurable).mul mFo
    have z1 : IsInvariantUnipotentTrivialColumns 0 fun h : G k m => (∏ w ∈ P, f w (gv w h)) * Fo h := fun y g hy => by
      show (∏ w ∈ P, f w (gv w (y * g))) * Fo (y * g) = _
      rw [zFo y g hy, Finset.prod_congr rfl fun w hw => by rw [map_mul, (hf w (Finset.mem_insert_of_mem hw)).1 _ _ (unipotent_local_component₂ hm hy)]]
    have r1 : ∀ x h, (fun h : G k m => (∏ w ∈ P, f w (gv w h)) * Fo h) (h * finitePlaceEmbedding u x) = (fun h : G k m => (∏ w ∈ P, f w (gv w h)) * Fo h) h := fun x h => by
      show (∏ w ∈ P, f w (gv w (h * finitePlaceEmbedding u x))) * Fo (h * finitePlaceEmbedding u x) = _
      rw [rFo u (Finset.mem_insert_self u P), Finset.prod_congr rfl fun w hw => by rw [map_mul, (hc.jF u x).2.2 w (ne w hw), mul_one]]
    simp only [Finset.prod_insert hu, mul_assoc] at hI ⊢
    obtain ⟨a1, a2⟩ := integral_eq_integral_compactAverage hb hc (ho k m) hm hq htr hr u (hf u (Finset.mem_insert_self u P)) m1 z1 r1 hI
    obtain ⟨b1, b2⟩ := one hi hm hmod hb (hln k) hcm heu (hf u (Finset.mem_insert_self u P)) (hϖ u) m1 z1 r1 a1
    rw [a2, b1]
    rcases b2 with b2 | b2
    · rw [b2, zero_mul, zero_mul]
    congr 1
    have ei : ∀ h : G k m, (∏ w ∈ P, f w (gv w h)) * Set.indicator {g | NK u g} Fo h = Set.indicator {g | NK u g} (fun h : G k m => (∏ w ∈ P, f w (gv w h)) * Fo h) h := fun h => by
      by_cases e : h ∈ {g : G k m | NK u g}
      · rw [Set.indicator_of_mem e, Set.indicator_of_mem e]
      · rw [Set.indicator_of_notMem e, Set.indicator_of_notMem e, mul_zero]
    have := ih (Set.indicator {g | NK u g} Fo) (mFo.indicator mN)
      (fun y g hy => by
        have e : y * g ∈ {g : G k m | NK u g} ↔ g ∈ {g : G k m | NK u g} := by
          have := P_left hm u (ϖ u) 0 y g hy
          rwa [P_zero hm u (ϖ u)] at this
        by_cases e' : g ∈ {g : G k m | NK u g}
        · rw [Set.indicator_of_mem e', Set.indicator_of_mem (e.2 e'), zFo y g hy]
        · rw [Set.indicator_of_notMem e', Set.indicator_of_notMem (fun h => e' (e.1 h))])
      (fun w hw x h => by
        have e : h * finitePlaceEmbedding w x ∈ {g : G k m | NK u g} ↔ h ∈ {g : G k m | NK u g} := by
          show NK u (h * finitePlaceEmbedding w x) ↔ NK u h
          unfold NK
          rw [map_mul, (hc.jF w x).2.2 u (ne w hw).symm, mul_one]
        by_cases e' : h ∈ {g : G k m | NK u g}
        · rw [Set.indicator_of_mem e', Set.indicator_of_mem (e.2 e'), rFo w (Finset.mem_insert_of_mem hw)]
        · rw [Set.indicator_of_notMem e', Set.indicator_of_notMem (fun h' => e' (e.1 h'))])
      (fun w hw => hf w (Finset.mem_insert_of_mem hw))
      (by simp only [ei]; exact (integrable_indicator_iff mN).2 b2)
    simp only [ei] at this
    rw [integral_indicator mN, setIntegral_indicator mN] at this
    rw [this, show {h : G k m | ∀ w ∈ insert u P, NK w h} = {h | ∀ w ∈ P, NK w h} ∩ {g | NK u g} from Set.ext fun h => by
      simp only [Finset.forall_mem_insert, Set.mem_ofPred_eq, Set.mem_inter_iff, and_comm]]

theorem main : ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_trans → ReductionTheory.St_mod → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef4 → ReductionTheory.ReductionTheoryDef5 → ReductionTheory.St_right → SymmetricFunctions.LocalIwasawaDecomposition₃ → ReductionTheory.St_eu1 → GlobalIntegralFactorisation₂ := by
  intro ho htr hmod hbs hcm hln hm hq _ hr hi heu k _ _ _ m P ϖ F Fo f hϖ hFP hf _ mFo zFo hI
  obtain rfl : F = fun h => (∏ u ∈ P, f u (gv u h)) * Fo h := funext hFP.1
  exact ind ho htr hmod hbs hcm hln hm hq hr hi heu ϖ f hϖ P Fo mFo zFo hFP.2 hf hI

end GeneralLinearForms.Proofs₂.FactorisationAtPlaces
