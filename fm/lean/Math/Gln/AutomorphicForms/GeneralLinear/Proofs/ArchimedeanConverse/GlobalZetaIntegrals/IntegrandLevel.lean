import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GlobalZetaIntegrals.SumOverClasses
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GlobalZetaIntegrals.Integrand
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerSupport.BoundedDenominators
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.TestFunctions.UnipotentProduct
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelbergUnfolding.DeterminantPowerMeasurable

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralClassDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.OpenFinitePart (arch_embedding_comm_of_infinite_part_eq_one)
open GeneralLinearForms.Proofs₂.TestFunctionConstruction (localComponent_upperBlock archComponent_upperBlock_eq)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem gr_up [IsTotallyReal k] (hb : St_base) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (hA : ∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) (τ : k →+* ℂ) (g : G k m) :
    gr τ (up m.le_succ g) = up m.le_succ (A.gI τ (glInfiniteComponent g)) := by
  rw [← hA (m + 1) τ]
  show (A.gI τ) (glInfiniteComponent (up m.le_succ g)) = _
  rw [archComponent_upperBlock_eq hb.mat]
  exact ((hb.mat (EE k) (m + 1)).map _ ((Pi.evalRingHom (fun _ : k →+* ℂ => ℝ) τ).comp A.E.toRingHom)).2.1 m m.le_succ _

theorem rankinSelberg_integrand_eq_prod [IsTotallyReal k] (hb : St_base) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (hA : ∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) (S : Finset (Pl k)) (c : ℤ) (a : Sys k)
    (sh : G k (m + 1) → ℂ) (a₁ : G k m → ℂ) (cK : k) (hsh : IsSphericalWhittakerOff c S a sh) (ha : IsWhittakerTypeWeight S cK a₁) (w : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ)
    (x : GL (Fin m) (EE k)) (z : G k m) (hz : glInfiniteComponent z = 1) :
    rs (WhittakerProduct₂ w sh) a₁ (jE x * z) = (∏ τ, w τ (up m.le_succ (A.gI τ x))) * (sh (up m.le_succ z) * a₁ z) := by
  have hc := hb.cmp k m
  have e1 : ∀ τ, gr τ (up m.le_succ (jE x * z)) = up m.le_succ (A.gI τ x) := fun τ => by
    rw [gr_up hb A hA, map_mul, (hc.jE x).1, hz, mul_one]
  have e2 : sh (up m.le_succ (jE x * z)) = sh (up m.le_succ z) := hsh.dep _ _ fun v _ => by
    rw [localComponent_upperBlock hb.mat, localComponent_upperBlock hb.mat, map_mul, (hc.jE x).2 v, one_mul]
  have e3 : a₁ (jE x * z) = a₁ z := ha.dep _ _ fun v _ => by rw [map_mul, (hc.jE x).2 v, one_mul]
  show (∏ τ, w τ (gr τ (up m.le_succ (jE x * z)))) * sh (up m.le_succ (jE x * z)) * a₁ (jE x * z) = _
  simp only [e1, e2, e3]; ring

theorem zetaIntegrand_arch_mul_finite [IsTotallyReal k] [AdeleTopologyProperties k] (hb : St_base) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (hA : ∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) (S : Finset (Pl k)) (c : ℤ) (a : Sys k)
    (sh : G k (m + 1) → ℂ) (a₁ : G k m → ℂ) (cK : k) (hsh : IsSphericalWhittakerOff c S a sh) (ha : IsWhittakerTypeWeight S cK a₁) (w : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ)
    (v κ' : G k m → ℂ) (W' : (k →+* ℂ) → GL (Fin m) ℝ → ℂ) (hF : WhittakerFactorsAtInfinity A (-c) v κ' W') (s : ℂ)
    (x : GL (Fin m) (EE k)) (z : G k m) (hz : glInfiniteComponent z = 1) :
    rs (WhittakerProduct₂ w sh) a₁ (jE x * z) * co ((-c : ℤ) : k) 0 v (jE x * z) * exp ((s - 1 / 2) * lnd (jE x * z)) =
      (sh (up m.le_succ z) * a₁ z * κ' z * exp ((s - 1 / 2) * lnd z)) * ∏ τ, archZetaIntegrand m.le_succ (w τ) (W' τ) s (A.gI τ x) := by
  have hc := hb.cmp k m
  have e1 : co ((-c : ℤ) : k) 0 v (jE x * z) = κ' z * ∏ τ, W' τ (A.gI τ x) := by
    rw [arch_embedding_comm_of_infinite_part_eq_one hc x z hz]; exact hF.2 z x hz
  have e2 : ∀ τ, archZetaIntegrand m.le_succ (w τ) (W' τ) s (A.gI τ x) =
      w τ (up m.le_succ (A.gI τ x)) * W' τ (A.gI τ x) * mp (A.gI τ x).val.det (s - 1 / 2) := fun τ => by
    unfold archZetaIntegrand
    congr 2
    push_cast; ring
  rw [rankinSelberg_integrand_eq_prod hb A hA S c a sh a₁ cK hsh ha w x z hz, e1, GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.logDet_mul₄ hb.ln]
  simp only [e2]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity.exp_mul_log_norm_det_arch_embedding hc A x (s - 1 / 2)]
  push_cast
  rw [mul_add, Complex.exp_add]
  ring

theorem exM (hc : AdelicGLComponentProperties k m) (S : Finset (Pl k)) (M M₁ : (Ad k)ˣ) :
    ∃ M₂, IsModulus₂ (S : Set (Pl k)) M₂ ∧ ∀ y : G k m, Near (S : Set (Pl k)) 0 M₂ y → Near Set.univ 0 M y ∧ Near (S : Set (Pl k)) 0 M₁ y := by
  obtain ⟨ε, M₂, hε, hMd, h⟩ := hc.nhd _ (Filter.inter_mem (hc.opn 1 M one_pos) (hc.opn 1 M₁ one_pos)) S
  refine ⟨M₂, hMd, fun y hy => ?_⟩
  obtain ⟨h1, h2⟩ := h y ⟨hy.1.trans hε.le, hy.2.1, hy.2.2⟩
  exact ⟨⟨hy.1, h1.2.1, h1.2.2⟩, ⟨hy.1, hy.2.1, h2.2.2⟩⟩

theorem at_S {S : Finset (Pl k)} {M : (Ad k)ˣ} {y : G k m} {v : Pl k} (hv : v ∈ S) (h : Near {v} 0 M y) : Near (S : Set (Pl k)) 0 M y :=
  ⟨h.1, fun u hu => h.2.1 u (fun e => hu (by rw [Set.mem_singleton_iff.1 e]; exact hv)), h.2.2⟩

theorem eq_localEmbedding_localComponent_of_near (hc : AdelicGLComponentProperties k m) {M : (Ad k)ˣ} {y : G k m} {v : Pl k} (h : Near {v} 0 M y) : y = finitePlaceEmbedding v (gv v y) :=
  hc.ext _ _ (by rw [nr0 h, (hc.jF v _).1]) (fun u => by
    by_cases e : u = v
    · subst e; rw [(hc.jF u _).2.1]
    · rw [(hc.jF v _).2.2 u e, h.2.1 u (by simpa using e)])

theorem level_univ_of_level_of_invariant (hc : AdelicGLComponentProperties k m) (S : Finset (Pl k)) (M M₁ M₂ : (Ad k)ˣ)
    (hM2 : ∀ y : G k m, Near (S : Set (Pl k)) 0 M₂ y → Near Set.univ 0 M y ∧ Near (S : Set (Pl k)) 0 M₁ y)
    (v : G k m → ℂ) (hv : Continuous v) (hl : Lev Set.univ M v) (hK : ∀ u ∉ S, ∀ x ∈ KO u m, ∀ g, v (g * finitePlaceEmbedding u x) = v g) : Lev Set.univ M₂ v :=
  hc.lev Set.univ M₂ v hv (fun u _ y g hy => by
    by_cases hu : u ∈ S
    · exact hl y g (hM2 y (at_S hu hy)).1
    · rw [eq_localEmbedding_localComponent_of_near hc hy]; exact hK u hu _ (hy.2.2 u).1 g)

theorem level_univ_restrictedWhittaker [IsTotallyReal k] (hb : St_base) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (hA : ∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) (S : Finset (Pl k)) (c : ℤ) (a : Sys k)
    (sh : G k (m + 1) → ℂ) (a₁ : G k m → ℂ) (cK : k) (hsh : IsSphericalWhittakerOff c S a sh) (ha : IsWhittakerTypeWeight S cK a₁) (w : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ) (M M₁ M₂ : (Ad k)ˣ)
    (hM2 : ∀ y : G k m, Near (S : Set (Pl k)) 0 M₂ y → Near Set.univ 0 M y ∧ Near (S : Set (Pl k)) 0 M₁ y) (hl : Lev S M₁ a₁)
    (hcont : Continuous (rs (WhittakerProduct₂ w sh) a₁)) : Lev Set.univ M₂ (rs (WhittakerProduct₂ w sh) a₁) :=
  (hb.cmp k m).lev Set.univ M₂ _ hcont (fun u _ y g hy => by
    have hc := hb.cmp k m
    have e1 : ∀ τ, gr τ (up m.le_succ (g * y)) = gr τ (up m.le_succ g) := fun τ => by
      rw [gr_up hb A hA, gr_up hb A hA, map_mul, nr0 hy, mul_one]
    have e23 : sh (up m.le_succ (g * y)) = sh (up m.le_succ g) ∧ a₁ (g * y) = a₁ g := by
      by_cases hu : u ∈ S
      · exact ⟨hsh.dep _ _ fun v hv => by
          rw [localComponent_upperBlock hb.mat, localComponent_upperBlock hb.mat, map_mul, hy.2.1 v (fun e => hv (by rw [Set.mem_singleton_iff.1 e]; exact hu)), mul_one],
          hl y g (hM2 y (at_S hu hy)).2⟩
      · refine ⟨?_, ha.dep _ _ fun v hv => by
          rw [map_mul, hy.2.1 v (fun e => hu (by rw [← Set.mem_singleton_iff.1 e]; exact hv)), mul_one]⟩
        rw [map_mul, eq_localEmbedding_localComponent_of_near hc hy, GeneralLinearForms.Proofs₂.ZetaIntegralOneSide.blockEmbedding_localEmbedding_comm]
        exact (hsh.sat u hu).1.2.1 _ (GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.blockEmbed_mem_maximalCompact u _ (hy.2.2 u).1) _
    show (∏ τ, w τ (gr τ (up m.le_succ (g * y)))) * sh (up m.le_succ (g * y)) * a₁ (g * y) =
      (∏ τ, w τ (gr τ (up m.le_succ g))) * sh (up m.le_succ g) * a₁ g
    simp only [e1, e23.1, e23.2])

end GeneralLinearForms.Proofs₂.ZetaIntegralClassDecomposition
