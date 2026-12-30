import Gln.AutomorphicForms.GeneralLinear.Proofs.LevelFunctionalEquation.LevelBoundAtPlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelBoundOnSet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LocalLevelBound GeneralLinearForms.LevelCuts GeneralLinearForms.LevelFunctionalEquation
open GeneralLinearForms.Proofs₂.BigCellGeneration (act_act)
open GeneralLinearForms.Proofs₂.MultiplicityOneLocalData (act_mem_span_translates)
open GeneralLinearForms.Proofs₂.LocalLevelNormalisedVector (near_mono)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem ind [IsTotallyReal k] [AdeleTopologyProperties k] (hB : ConverseTheoremPreliminaries.St_base) (hcl : LocalZetaFunction.ClassClosedUnderSpan) (S : Finset (Pl k)) (f : Form k) (e : k) (M₀ N : (Ad k)ˣ)
    (H : ∀ v ∈ S, ∃ ν : G k f.n →₀ ℂ, (∀ y ∈ ν.support, IsTrivialOffPlaces {v} y) ∧ ∀ φ, (φ ≠ 0 → InCuspidalClass f φ) → Lev {v} M₀ φ →
      Lev {v} N (act ν φ) ∧ ∀ y, gv v y = 1 → co e 0 (act ν φ) y = co e 0 φ y) (T : Finset (Pl k)) :
    T ⊆ S → ∃ ν : G k f.n →₀ ℂ, (∀ y ∈ ν.support, IsTrivialOffPlaces T y) ∧ ∀ φ, InCuspidalClass f φ → Lev Set.univ M₀ φ →
      (∀ w ∈ T, Lev {w} N (act ν φ)) ∧ (∀ w ∉ T, Lev {w} M₀ (act ν φ)) ∧ ∀ y, Ofs T y → co e 0 (act ν φ) y = co e 0 φ y := by
  induction T using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨Finsupp.single 1 1, fun y hy => ?_, fun φ _ l => ?_⟩
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hy)]
      exact ⟨map_one _, fun _ _ => map_one _⟩
    · have : act (Finsupp.single (1 : G k f.n) 1) φ = φ := by funext g; simp [act]
      rw [this]
      exact ⟨fun w hw => absurd hw (Finset.notMem_empty w), fun w _ y g hy => l y g ⟨hy.1, fun u hu => absurd (Set.mem_univ u) hu, hy.2.2⟩, fun _ _ => rfl⟩
  | insert v T hvT ih =>
    intro hT
    obtain ⟨ν, sν, Hν⟩ := ih ((Finset.subset_insert v T).trans hT)
    obtain ⟨ν', sν', Hν'⟩ := H v (hT (Finset.mem_insert_self v T))
    refine ⟨ν'.sum fun y c => ν.sum fun x d => Finsupp.single (y * x) (c * d), fun z hz => ?_, fun φ cφ l => ?_⟩
    · obtain ⟨y, hy, x, hx, rfl⟩ := supp ν' ν z hz
      exact on_mul (on_mono (by simp) (sν' y hy)) (on_mono (Finset.subset_insert v T) (sν x hx))
    · rw [← act_act]
      obtain ⟨a, b, c⟩ := Hν φ cφ l
      obtain ⟨a', c'⟩ := Hν' (act ν φ) (hcl k f φ _ T cφ (act_mem_span_translates T ν sν φ)) (b v hvT)
      refine ⟨fun w hw => ?_, fun w hw => ?_, fun y hy => ?_⟩
      · rcases Finset.mem_insert.1 hw with rfl | hw
        · exact a'
        · exact lev_comm hB.cmp {v} sν' (fun h => hvT (Finset.mem_singleton.1 h ▸ hw)) (a w hw)
      · rw [Finset.mem_insert, not_or] at hw
        exact lev_comm hB.cmp {v} sν' (fun h => hw.1 (Finset.mem_singleton.1 h)) (b w hw.2)
      · rw [c' y (hy v (Finset.mem_insert_self v T)), c y fun u hu => hy u (Finset.mem_insert_of_mem hu)]

theorem main : NumberFieldPlaces.St_q1 → ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.ExistsLocalLevelsAndUniformisers → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.ClassClosedUnderSpan → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.St_gs1 → LocalZetaFunction.EigenvaluesScalarOnClass → LocalLevelBound.OrderBoundsLevel → St_up → ControlledLevelTwist := by
  intro hq1 hB hlv hlc hcl hlj g1 g2 hjp hup k _ _ _ _ A S M _ hq _ f ε M₀ hε hz hM₀
  obtain ⟨ν, sν, Hν⟩ := ind hB hcl S f (ε : k) M₀ (M ^ (2 * f.n))
    (fun v hv => atv hq1 hB hlv hlc hlj g1 g2 hjp hup S M hq f ε M₀ hε hz v hv) S subset_rfl
  refine ⟨ν, sν, fun φ cφ l => ?_⟩
  obtain ⟨a, b, c⟩ := Hν φ cφ l
  refine ⟨(hB.cmp k f.n).lev _ _ _ ?_ fun w _ => ?_, c⟩
  · by_cases z : act ν φ = 0
    · rw [z]; exact continuous_const
    · obtain ⟨h, _⟩ := hcl k f φ _ S cφ (act_mem_span_translates S ν sν φ) z
      exact h.cont
  · by_cases hw : w ∈ S
    · exact a w hw
    · refine fun y g hy => b w hw y g (near_mono (fun u hu => ?_) hy)
      rw [Set.mem_singleton_iff.1 hu, hM₀.2.2 w (by simpa using hw), Units.val_pow_eq_pow_val, map_pow, norm_pow, hq.2.1.2.2 w (by simpa using hw), one_pow]

end GeneralLinearForms.Proofs₂.LevelBoundOnSet
