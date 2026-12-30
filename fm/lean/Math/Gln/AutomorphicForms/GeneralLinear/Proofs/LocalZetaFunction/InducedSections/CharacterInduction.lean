import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedModel.ParameterLists

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaParameterChoice
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.LocalZetaInductionStep

variable {k : Type} [Field k] [NumberField k]

def Good [AdeleTopologyProperties k] (v : Pl k) (c : k) (S : Finset (Pl k)) (e : ℕ → Pl k → ℂ) (ξ : ℕ → (v.adicCompletion k)ˣ →* ℂ) (n : ℕ) (β : Fin n → ℂ) : Prop :=
  ∃ (z : Fin n → ℝ) (Φ : G k n → ℂ) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (U : Subgroup (GL (Fin n) (v.adicCompletion k))),
    (∀ j, β j = (((q v) ^ (-z j) : ℝ) : ℂ)) ∧ AA c S (shiftedPowerSystem e 0 z) Φ ∧ IsInducedModelOf v (chX v ξ (List.ofFn β)) Φ F ∧ OpenCellSection v (chX v ξ (List.ofFn β)) U F ∧ ∀ y ∈ U, y ∈ KO v n

theorem qInj (v : Pl k) (hq : 1 < q v) : Function.Injective fun R : ℕ => (((q v) ^ (R : ℝ) : ℝ) : ℂ) := by
  intro a b h
  have h0 : (((q v) ^ (a : ℝ) : ℝ) : ℂ) = (((q v) ^ (b : ℝ) : ℝ) : ℂ) := h
  have h1 : (q v) ^ (a : ℝ) = (q v) ^ (b : ℝ) := by exact_mod_cast h0
  have := (Real.rpow_right_inj (by linarith : 0 < q v) (by linarith : q v ≠ 1)).1 h1
  exact_mod_cast this

theorem infGe (v : Pl k) (hq : 1 < q v) (R₁ : ℕ) (P : ℂ → Prop) (h : ∀ R : ℕ, R₁ ≤ R → P (((q v) ^ (R : ℝ) : ℝ) : ℂ)) : {t | P t}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (((q v) ^ ((R₁ + m : ℕ) : ℝ) : ℝ) : ℂ)) ?_ fun m => h _ (Nat.le_add_right _ _)
  intro a b hab
  have := qInj v hq hab
  omega

theorem ofFnSnoc {n : ℕ} (x : Fin n → ℂ) (t : ℂ) : List.ofFn (Fin.snoc x t : Fin (n + 1) → ℂ) = List.ofFn x ++ [t] := by
  rw [List.ofFn_succ_last]; simp [Fin.snoc_castSucc, Fin.snoc_last]

theorem iterated_induction_data (hlineX : EisensteinSums.RightLineEisensteinSumExists) (heisM : EisensteinSums.EisensteinSumMajorant) (haaT : GLOneCharacterIsAutomorphic) (hmd1 : RankOneOpenCellModel) (hmdS : EisensteinSeriesIsModel) (hctS : SectionKeepsOpenCellType) (hht : GodementJacquet.St_ht) (hq1 : NumberFieldPlaces.St_q1) [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (c : k) (S : Finset (Pl k))
    (θ : ℕ → (Ad k)ˣ →* ℂ) (e : ℕ → Pl k → ℂ) (ξ : ℕ → (v.adicCompletion k)ˣ →* ℂ) (hvS : v ∈ S) (hUn : IsUnramifiedCharacterOff c (S : Set (Pl k))) (hT : ThX v S θ e ξ) (n : ℕ) : ItD (n + 1) {β | Good v c S e ξ (n + 1) β} := by
  have hq : 1 < q v := by have := (hq1 k).1 v; linarith
  induction n with
  | zero =>
    refine ⟨Set.univ, ⟨Fin.elim0, trivial⟩, fun x _ => ?_⟩
    refine infGe v hq 0 _ fun R _ => ?_
    obtain ⟨Φ, F, U, h1, h2, h3, h4⟩ := hmd1 k v c S θ e ξ (-(R : ℝ)) hvS hT
    rw [neg_neg] at h2 h3
    refine ⟨fun _ => -(R : ℝ), Φ, F, U, fun j => ?_, h1, ?_, ?_, h4⟩
    · rw [neg_neg]
      have : j = Fin.last 0 := by ext; have := j.isLt; simp
      rw [this, Fin.snoc_last]
    · rw [ofFnSnoc]; simpa using h2
    · rw [ofFnSnoc]; simpa using h3
  | succ n ih =>
    refine ⟨_, ih, fun x hx => ?_⟩
    obtain ⟨z, Φ, F, U, hz, hAA, hM, hCT, hU⟩ := hx
    have hL : (List.ofFn x).length = n + 1 := by simp
    obtain ⟨M, b₀, R₁, hlt, hR⟩ := stepM hlineX heisM haaT hmdS hht v c S θ e ξ hvS hUn hT (n + 1) _ _ hL Φ F hAA hM
    have ht0 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
    refine infGe v hq R₁ _ fun R hRR => ?_
    obtain ⟨h1, h2⟩ := hR R hRR
    obtain ⟨U', hU', hCT'⟩ := hctS k v (n + 1) R (pv v M.val) ξ (List.ofFn x) U F hL ht0 hlt.le hU hCT
    have e1 : aZ (shiftedPowerSystem e 0 z) (fun u => {e (n + 1) u}) R = shiftedPowerSystem e 0 (Fin.snoc z (-(R : ℝ)) : Fin (n + 1 + 1) → ℝ) := by
      have := system_step_eq_snoc e 0 0 z R
      simpa using this
    rw [e1] at h1
    refine ⟨Fin.snoc z (-(R : ℝ)), _, sectionMulLastRowEntry v (n + 1) F R (pv v M.val) (ξ (n + 1)), U', fun j => ?_, h1, ?_, ?_, hU'⟩
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [Fin.snoc_last, Fin.snoc_last, neg_neg]
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hz j'
    · rw [ofFnSnoc]; exact h2
    · rw [ofFnSnoc]; exact hCT'

theorem main : EisensteinSums.RightLineEisensteinSumExists → EisensteinSums.EisensteinSumMajorant → GLOneCharacterIsAutomorphic → RankOneOpenCellModel → EisensteinSeriesIsModel → SectionKeepsOpenCellType → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → GodementJacquet.St_ht → ExistsModelsOnParameterSet := by
  intro hlineX heisM haaT hmd1 hmdS hctS _ _ hq1 _ _ _ _ _ _ _ hht k _ _ _ _ v n c S θ e ξ hn hvS hUn hT
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hq : 0 < q v := by have := (hq1 k).1 v; linarith
  refine ⟨{β | Good v c S e ξ (m + 1) β}, ?_, iterated_induction_data hlineX heisM haaT hmd1 hmdS hctS hht hq1 v c S θ e ξ hvS hUn hT m, ?_⟩
  · rintro β ⟨z, -, -, -, hz, -⟩ j
    rw [hz j]
    exact_mod_cast (Real.rpow_pos_of_pos hq _).ne'
  · rintro β ⟨z, Φ, F, U, hz, hAA, hM, hCT, -⟩
    exact ⟨z, Φ, F, U, hz, hAA, hM, hCT⟩

end GeneralLinearForms.Proofs₂.LocalZetaParameterChoice
