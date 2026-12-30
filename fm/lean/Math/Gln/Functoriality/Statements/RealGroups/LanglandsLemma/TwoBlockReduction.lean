import Gln.Functoriality.Statements.RealGroups.LanglandsLemma.Defs
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.OrthogonalProjection
import Gln.Functoriality.Statements.RealGroups.StandardModules.InductionInStages
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.StandardModuleCoefficients
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.GindikinKarpelevich
import Gln.Functoriality.Statements.RealGroups.LanglandsLemma.ReductionDefs
import Gln.Functoriality.Statements.RepresentationTheory.SimpleModules.JacobsonDensity
import Gln.Functoriality.Statements.RealGroups.LanglandsLemma.AnalyticCore
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.LanglandsLemmaReduction
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr
open LocalHarmonicAnalysis.Lr.P (InducedFromLeviSubmodule tn E ind_eq)
open SymmetricPowerDeduction (RI)
open InducedModule.InductionInStages (FourierConditionSubmodule₂ lft_CQ standardModule_eq_principalSeries_inf realInducingCharacter_one sets)
def tb (j l : ℕ) (x : Fin (j + l)) : Fin 2 := if x.val < j then 0 else 1
theorem tb0 {j l : ℕ} {x : Fin (j + l)} : tb j l x = 0 ↔ x.val < j := by
  unfold tb; split_ifs with h <;> simp [h]
theorem tb1 {j l : ℕ} {x : Fin (j + l)} : tb j l x = 1 ↔ j ≤ x.val := by
  unfold tb; split_ifs with h <;> simp <;> omega
def two (j l : ℕ) (hj : 0 < j) (hl : 0 < l) : SymplecticTransfer.Blocks (j + l) where
  r := 2
  blk := tb j l
  mono := fun x y h => by
    have h' : x.val ≤ y.val := h
    unfold tb
    split_ifs <;> first | exact le_rfl | omega
  surj := fun i => by
    exact (Fin.forall_fin_two (p := fun i => ∃ x, tb j l x = i)).2 ⟨⟨⟨0, by omega⟩, tb0.2 hj⟩, ⟨⟨j, by omega⟩, tb1.2 le_rfl⟩⟩ i
theorem two_lt {j l} (a b : Fin (j + l)) : tb j l b < tb j l a ↔ b.val < j ∧ j ≤ a.val := by
  unfold tb
  split_ifs <;> simp_all
theorem two_c0 (j l : ℕ) (inst : Fintype {x : Fin (j + l) // tb j l x = 0}) : Fintype.card {x : Fin (j + l) // tb j l x = 0} = j := by
  have : Fin j ≃ {x : Fin (j + l) // tb j l x = 0} := Equiv.ofBijective (fun t => ⟨Fin.castAdd l t, tb0.2 t.2⟩)
    ⟨fun a b h => Fin.ext (by simpa using congrArg (fun z => z.1.val) h), fun ⟨x, hx⟩ =>
      ⟨⟨x.val, tb0.1 hx⟩, Subtype.ext (Fin.ext rfl)⟩⟩
  exact (Fintype.card_congr this).symm.trans (Fintype.card_fin _)
theorem two_c1 (j l : ℕ) (inst : Fintype {x : Fin (j + l) // tb j l x = 1}) : Fintype.card {x : Fin (j + l) // tb j l x = 1} = l := by
  have : Fin l ≃ {x : Fin (j + l) // tb j l x = 1} := Equiv.ofBijective (fun t => ⟨Fin.natAdd j t, tb1.2 (by simp)⟩)
    ⟨fun a b h => Fin.ext (by simpa using congrArg (fun z => z.1.val) h), fun ⟨x, hx⟩ =>
      ⟨⟨x.val - j, by have := tb1.1 hx; omega⟩, Subtype.ext (Fin.ext (by have := tb1.1 hx; simp; omega))⟩⟩
  exact (Fintype.card_congr this).symm.trans (Fintype.card_fin _)
theorem anti_list {r r' : ℕ} {a : Fin r → RI × ℝ} {a' : Fin r' → RI × ℝ} {ε : Fin r → ℕ} {ε' : Fin r' → ℕ}
    (e : List.ofFn (fun i => (a i, ε i)) = List.ofFn (fun i => (a' i, ε' i)))
    (h : Antitone fun i => (a i).2) : Antitone fun i => (a' i).2 := by
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (List.ofFn_inj'.1 e)
  have e := eq_of_heq e
  obtain rfl : a = a' := funext fun i => congrArg Prod.fst (congrFun e i)
  exact h
theorem fl2 {X : Type} (g : Fin 2 → List X) : (List.ofFn g).flatten = g 0 ++ g 1 := by
  simp [List.ofFn_succ]
theorem standardModule_induction_in_stages_position {n : ℕ} {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i) {γ : ∀ i, SymplecticTransfer.Blocks (m i)}
    {γ' : SymplecticTransfer.Blocks n} {s : Fin γ'.r ≃ Σ i, Fin (γ i).r}
    (h1 : ∀ i a, s (γ'.blk (o i a).1) = ⟨i, (γ i).blk a⟩)
    (a : ∀ i, Fin (γ i).r → RI × ℝ) (ε : ∀ i, Fin (γ i).r → ℕ) :
    InducedFromLeviSubmodule o (tn fun i => realStandardModule (γ i) (a i) (ε i)) = realStandardModule γ' (fun t => a (s t).1 (s t).2) fun t => ε (s t).1 (s t).2 := by
  rw [← ind_eq, stage' o (χ := realInducingCharacter γ' (fun t => a (s t).1 (s t).2) fun t => ε (s t).1 (s t).2)
    (C := fun i => FourierConditionSubmodule₂ (m i) (Qb (γ i) (a i))) (P := fun i => realStandardModule (γ i) (a i) (ε i)) (realInducingCharacter_one _ _ _)
    (fun i => lft_CQ _ _) (fun i => by rw [standardModule_eq_principalSeries_inf]; simp only [InducedModule.InductionInStages.ch o h1]), realStandardModule_eq_span]
  exact congrArg _ (Set.ext fun f => and_congr_right fun hf => sets o h1 a f hf.1)
abbrev BlockDatum := Σ k : ℕ, Σ γ : SymplecticTransfer.Blocks k, (Fin γ.r → RI × ℝ) × (Fin γ.r → ℕ)
theorem uniqueMaximal_standardModule_of_two_blocks (core : InducedModule.LanglandsLemma.Core) (ev : EvOn) (tu : TensorUniqueMaximalStable) (um : UmO) (D : Fin 2 → BlockDatum) (hj : 0 < (D 0).1) (hl : 0 < (D 1).1)
    (hc : ∀ i, Card (D i).2.1 (D i).2.2.1)
    (β : SymplecticTransfer.Blocks ((D 0).1 + (D 1).1)) (a : Fin β.r → RI × ℝ) (ε : Fin β.r → ℕ) (hC : Card β a)
    (an : Antitone fun i => (a i).2)
    (e : (List.ofFn fun t => (a t, ε t)) = (List.ofFn fun t => ((D 0).2.2.1 t, (D 0).2.2.2 t)) ++
      (List.ofFn fun t => ((D 1).2.2.1 t, (D 1).2.2.2 t)))
    (hs : ∀ s t, ((D 1).2.2.1 t).2 < ((D 0).2.2.1 s).2)
    (u0 : HasUniqueMaximalSubmodule (realStandardModule (D 0).2.1 (D 0).2.2.1 (D 0).2.2.2)) (s1 : Simp (realStandardModule (D 1).2.1 (D 1).2.2.1 (D 1).2.2.2)) :
    HasUniqueMaximalSubmodule (realStandardModule β a ε) := by
  let β₀ := two _ _ hj hl
  let m : Fin β₀.r → ℕ := fun i => (D i).1
  let i0 : Fin β₀.r := (0 : Fin 2)
  let i1 : Fin β₀.r := (1 : Fin 2)
  have hd : ∀ i : Fin β₀.r, Fintype.card (β₀.B i) = m i := by
    exact Fin.forall_fin_two.2 ⟨two_c0 _ _ _, two_c1 _ _ _⟩
  let o : ∀ i, Fin (m i) ≃o β₀.B i := fun i => monoEquivOfFin _ (hd i)
  let γ : ∀ i, SymplecticTransfer.Blocks (m i) := fun i => (D i).2.1
  let A : ∀ i, Fin (γ i).r → RI × ℝ := fun i => (D i).2.2.1
  let Ee : ∀ i, Fin (γ i).r → ℕ := fun i => (D i).2.2.2
  obtain ⟨γ', s, h1, h2⟩ := AutomorphicRepresentationsGL.Lc.refine β₀ o γ
  let a' : Fin γ'.r → RI × ℝ := fun t => A (s t).1 (s t).2
  let ε' : Fin γ'.r → ℕ := fun t => Ee (s t).1 (s t).2
  have cC : Card γ' a' := fun t => by
    obtain ⟨f, -⟩ := AutomorphicRepresentationsGL.Lc.ex_f h1 t
    exact (Fintype.card_congr f).trans (hc _ _)
  have st := standardModule_induction_in_stages_position o h1 A Ee
  have e' : List.ofFn (fun t => (a' t, ε' t)) = List.ofFn fun t => (a t, ε t) := by
    rw [e]
    exact (InducedModule.StandardModuleBlocks.ofFn_sig s (fun t t' h => (h2 t t').1 h) (fun i u => (A i u, Ee i u))).trans (fl2 _)
  obtain ⟨S, Ad⟩ := LocalHarmonicAnalysis.Lr.admissible_real LocalHarmonicAnalysis.Lr.ext LocalHarmonicAnalysis.Lr.inv _ γ' a' ε' cC (anti_list e'.symm an)
  rw [← st] at Ad
  let M : ∀ i, Submodule ℂ (GLFunction (m i) ℝ) := fun i => realStandardModule (γ i) (A i) (Ee i)
  have gkM : ∀ i, IsGK (M i) := fun i => by
    change IsGK (realStandardModule (γ i) (A i) (Ee i))
    rw [realStandardModule_eq_span]
    exact isLieKModule_span_standard
  have leM : ∀ i, M i ≤ PrincipalSeriesSubmodule₂ fun b => realInducingCharacter γ' a' ε' (o i b).1 := fun i => by
    have : (fun b => realInducingCharacter γ' a' ε' (o i b).1) = realInducingCharacter (γ i) (A i) (Ee i) := funext (InducedModule.InductionInStages.ch o h1 A Ee i)
    rw [this]
    exact CM.std_le _ _ _
  have brk : Brk (fun x => (a' (γ'.blk x)).2) (D 0).1 := ⟨Nat.le_add_right _ _, fun x y hx hy => by
    have p0 : β₀.blk x = i0 := tb0.2 hx
    have p1 : β₀.blk y = i1 := tb1.2 hy
    obtain ⟨b, rfl⟩ : ∃ b, x = (o i0 b).1 := ⟨(o i0).symm ⟨x, p0⟩, by simp⟩
    obtain ⟨d, rfl⟩ : ∃ d, y = (o i1 d).1 := ⟨(o i1).symm ⟨y, p1⟩, by simp⟩
    have e1 := InducedModule.InductionInStages.hA o h1 A i0 b
    have e2 := InducedModule.InductionInStages.hA o h1 A i1 d
    change (A (s (γ'.blk (o i1 d).1)).1 (s (γ'.blk (o i1 d).1)).2).2 < (A (s (γ'.blk (o i0 b).1)).1 (s (γ'.blk (o i0 b).1)).2).2
    rw [e1, e2]
    exact hs _ _⟩
  have umo : HasUniqueMaximalStable (tn M) {b | ∃ i, ∃ a ∈ gkOperators (M i), b = inVar i a} :=
    tu β₀.r (fun i => GL (Fin (m i)) ℝ) M (fun i => gkOperators (M i)) i0 ((um ℝ _ _ (M i0) (leM i0) (gkM i0)).1 u0)
      (Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => ((um ℝ _ _ (M i1) (leM i1) (gkM i1)).2.1 s1).1⟩)
  have fin := core ℝ _ β₀ m o (D 0).1 _ _ S M (fun x y => two_lt x y) Ad brk gkM leM
    (fun u hu => ev ℝ _ β₀ m o M gkM u hu) umo
  rw [InducedModule.StandardModuleBlocks.std_congr β γ' a a' ε ε' hC cC e'.symm, ← st]
  exact fin
end InducedModule.LanglandsLemmaReduction
namespace InducedModule.LanglandsLemma
theorem red : Red := fun core ev tu um j l γ₁ a₁ ε₁ γ₂ a₂ ε₂ β a ε c₁ c₂ c an e hs hj hl u₁ s₂ =>
  InducedModule.LanglandsLemmaReduction.uniqueMaximal_standardModule_of_two_blocks core ev tu um ![⟨j, γ₁, a₁, ε₁⟩, ⟨l, γ₂, a₂, ε₂⟩] hj hl
    (Fin.forall_fin_two.2 ⟨c₁, c₂⟩) β a ε c an e hs u₁ s₂
end InducedModule.LanglandsLemma
end
end
section
open Matrix Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.LanglandsLemmaReduction
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr
open LocalHarmonicAnalysis.Lr.P (InducedFromLeviSubmodule tn E ind_eq)
open SymmetricPowerDeduction (RI)
theorem nu_eq {n : ℕ} (β β' : SymplecticTransfer.Blocks n) (a : Fin β.r → RI × ℝ) (a' : Fin β'.r → RI × ℝ)
    (ε : Fin β.r → ℕ) (ε' : Fin β'.r → ℕ) (h : Card β a) (h' : Card β' a')
    (e : List.ofFn (fun i => (a i, ε i)) = List.ofFn (fun i => (a' i, ε' i))) :
    (fun x => (a (β.blk x)).2) = fun x => (a' (β'.blk x)).2 := by
  obtain ⟨r, f, hf, sf⟩ := β
  obtain ⟨r', g, hg, sg⟩ := β'
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (List.ofFn_inj'.1 e)
  have e := eq_of_heq e
  obtain rfl : a = a' := funext fun i => congrArg Prod.fst (congrFun e i)
  obtain rfl : f = g := InducedModule.StandardModuleBlocks.blk_ext f g hf hg fun i => by
    have h1 := h i; have h2 := h' i
    simp only [SymplecticTransfer.Blocks.B, Fintype.card_subtype] at h1 h2
    rw [h1, h2]
  rfl
theorem limD (core : InducedModule.LanglandsLemma.LanglandsLemmaAnalyticCore₂) (ev : EvOn) (um : UmO) (D : Fin 2 → BlockDatum) (hj : 0 < (D 0).1) (hl : 0 < (D 1).1)
    (hc : ∀ i, Card (D i).2.1 (D i).2.2.1)
    (β : SymplecticTransfer.Blocks ((D 0).1 + (D 1).1)) (a : Fin β.r → RI × ℝ) (ε : Fin β.r → ℕ) (hC : Card β a)
    (an : Antitone fun i => (a i).2)
    (e : (List.ofFn fun t => (a t, ε t)) = (List.ofFn fun t => ((D 0).2.2.1 t, (D 0).2.2.2 t)) ++
      (List.ofFn fun t => ((D 1).2.2.1 t, (D 1).2.2.2 t)))
    (hs : ∀ s t, ((D 1).2.2.1 t).2 < ((D 0).2.2.1 s).2)
    (s0 : Simp (realStandardModule (D 0).2.1 (D 0).2.2.1 (D 0).2.2.2)) (s1 : Simp (realStandardModule (D 1).2.1 (D 1).2.2.1 (D 1).2.2.2)) :
    ∀ N < realStandardModule β a ε, IsGK N → ∀ f ∈ N, ∀ f₀ ∈ realStandardModule β a ε,
      Tendsto (fun t : ℝ => t ^ (LocalHarmonicAnalysis.Lr.L.sj (D 0).1 (fun x => (a (β.blk x)).2) -
        LocalHarmonicAnalysis.Lr.L.sj (D 0).1 fun x : Fin ((D 0).1 + (D 1).1) => (rhoB ((D 0).1 + (D 1).1) x).re) *
        ‖pr f₀ f (LocalHarmonicAnalysis.Lr.L.at' ℝ ((D 0).1 + (D 1).1) (D 0).1 t)⁻¹‖) (𝓝[>] 0) (𝓝 0) := by
  let β₀ := two _ _ hj hl
  let m : Fin β₀.r → ℕ := fun i => (D i).1
  let i0 : Fin β₀.r := (0 : Fin 2)
  let i1 : Fin β₀.r := (1 : Fin 2)
  have hd : ∀ i : Fin β₀.r, Fintype.card (β₀.B i) = m i := by
    exact Fin.forall_fin_two.2 ⟨two_c0 _ _ _, two_c1 _ _ _⟩
  let o : ∀ i, Fin (m i) ≃o β₀.B i := fun i => monoEquivOfFin _ (hd i)
  let γ : ∀ i, SymplecticTransfer.Blocks (m i) := fun i => (D i).2.1
  let A : ∀ i, Fin (γ i).r → RI × ℝ := fun i => (D i).2.2.1
  let Ee : ∀ i, Fin (γ i).r → ℕ := fun i => (D i).2.2.2
  obtain ⟨γ', s, h1, h2⟩ := AutomorphicRepresentationsGL.Lc.refine β₀ o γ
  let a' : Fin γ'.r → RI × ℝ := fun t => A (s t).1 (s t).2
  let ε' : Fin γ'.r → ℕ := fun t => Ee (s t).1 (s t).2
  have cC : Card γ' a' := fun t => by
    obtain ⟨f, -⟩ := AutomorphicRepresentationsGL.Lc.ex_f h1 t
    exact (Fintype.card_congr f).trans (hc _ _)
  have st := standardModule_induction_in_stages_position o h1 A Ee
  have e' : List.ofFn (fun t => (a' t, ε' t)) = List.ofFn fun t => (a t, ε t) := by
    rw [e]
    exact (InducedModule.StandardModuleBlocks.ofFn_sig s (fun t t' h => (h2 t t').1 h) (fun i u => (A i u, Ee i u))).trans (fl2 _)
  obtain ⟨S, Ad⟩ := LocalHarmonicAnalysis.Lr.admissible_real LocalHarmonicAnalysis.Lr.ext LocalHarmonicAnalysis.Lr.inv _ γ' a' ε' cC (anti_list e'.symm an)
  rw [← st] at Ad
  let M : ∀ i, Submodule ℂ (GLFunction (m i) ℝ) := fun i => realStandardModule (γ i) (A i) (Ee i)
  have gkM : ∀ i, IsGK (M i) := fun i => by
    change IsGK (realStandardModule (γ i) (A i) (Ee i))
    rw [realStandardModule_eq_span]
    exact isLieKModule_span_standard
  have leM : ∀ i, M i ≤ PrincipalSeriesSubmodule₂ fun b => realInducingCharacter γ' a' ε' (o i b).1 := fun i => by
    have : (fun b => realInducingCharacter γ' a' ε' (o i b).1) = realInducingCharacter (γ i) (A i) (Ee i) := funext (InducedModule.InductionInStages.ch o h1 A Ee i)
    rw [this]
    exact CM.std_le _ _ _
  have brk : Brk (fun x => (a' (γ'.blk x)).2) (D 0).1 := ⟨Nat.le_add_right _ _, fun x y hx hy => by
    have p0 : β₀.blk x = i0 := tb0.2 hx
    have p1 : β₀.blk y = i1 := tb1.2 hy
    obtain ⟨b, rfl⟩ : ∃ b, x = (o i0 b).1 := ⟨(o i0).symm ⟨x, p0⟩, by simp⟩
    obtain ⟨d, rfl⟩ : ∃ d, y = (o i1 d).1 := ⟨(o i1).symm ⟨y, p1⟩, by simp⟩
    have e1 := InducedModule.InductionInStages.hA o h1 A i0 b
    have e2 := InducedModule.InductionInStages.hA o h1 A i1 d
    change (A (s (γ'.blk (o i1 d).1)).1 (s (γ'.blk (o i1 d).1)).2).2 < (A (s (γ'.blk (o i0 b).1)).1 (s (γ'.blk (o i0 b).1)).2).2
    rw [e1, e2]
    exact hs _ _⟩
  have sM : ∀ i : Fin β₀.r, Simp (M i) := Fin.forall_fin_two.2 ⟨s0, s1⟩
  have simT : IsSimpleUnderOperators (tn M) {b | ∃ i, ∃ a ∈ gkOperators (M i), b = inVar i a} :=
    tensor_simple_holds β₀.r (fun i => GL (Fin (m i)) ℝ) M (fun i => gkOperators (M i))
      fun i => ((um ℝ _ _ (M i) (leM i) (gkM i)).2.1 (sM i)).1
  have fin := core ℝ _ β₀ m o (D 0).1 _ _ S M (fun x y => two_lt x y) Ad brk gkM leM
    (fun u hu => ev ℝ _ β₀ m o M gkM u hu) simT
  have dk1 : dk ℝ = 1 := by simp [dk]
  rw [InducedModule.StandardModuleBlocks.std_congr β γ' a a' ε ε' hC cC e'.symm, ← st, nu_eq β γ' a a' ε ε' hC cC e'.symm]
  simpa only [dk1, Nat.cast_one, one_mul] using fin
end InducedModule.LanglandsLemmaReduction
namespace InducedModule.LanglandsLemma
theorem twoBlockReduction₂ : TwoBlockReduction := fun core ev tu um j l γ₁ a₁ ε₁ γ₂ a₂ ε₂ β a ε c₁ c₂ c an e hs hj hl s₁ s₂ =>
  InducedModule.LanglandsLemmaReduction.limD core ev um ![⟨j, γ₁, a₁, ε₁⟩, ⟨l, γ₂, a₂, ε₂⟩] hj hl
    (Fin.forall_fin_two.2 ⟨c₁, c₂⟩) β a ε c an e hs s₁ s₂
end InducedModule.LanglandsLemma
end
end
section
open Matrix MeasureTheory Finset Topology Filter
open scoped ComplexConjugate Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.LanglandsLemma
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L InducedModule.ArchimedeanSimplicity
open LocalHarmonicAnalysis.Lr.P (InducedFromLeviSubmodule tn E tn_induction prod_mem_tn Id_E rt_mem_inducedFromLevi)
variable {𝕜 : Type} [RCLike 𝕜] {n j : ℕ} {χ : Fin n → 𝕜 → ℂ}
theorem isGK_sSup_proper_submodules {P : Submodule ℂ (GLFunction n 𝕜)} (g : IsGK P) : IsGK (sSup {N | N < P ∧ IsGK N}) := fun f hf => by
  have le : sSup {N | N < P ∧ IsGK N} ≤ P := sSup_le fun N h => h.1.le
  refine ⟨(g f (le hf)).1, (g f (le hf)).2.1, fun k hk => ?_, fun X => ?_⟩
  · exact (sSup_le fun N h x hx => le_sSup h ((h.2 x hx).2.2.1 k hk) :
      sSup {N | N < P ∧ IsGK N} ≤ (sSup {N | N < P ∧ IsGK N}).comap (Loc.rtL k)) hf
  · obtain ⟨a, ha⟩ := exists_linearMap_eq_leftDeriv (fun f hf => (g f hf).1) X
    have := (sSup_le fun N h x hx => le_sSup h (show a x ∈ N from ha x (h.1.le hx) ▸ (h.2 x hx).2.2.2 X) :
      sSup {N | N < P ∧ IsGK N} ≤ (sSup {N | N < P ∧ IsGK N}).comap a) hf
    rw [Submodule.mem_comap, ha f (le hf)] at this; exact this
theorem core : Core := by
  intro 𝕜 _ n β m o j χ ν S M hβ A b g le on ⟨_, R, lt, mx⟩
  let μ : Measure (LocalHarmonicAnalysis.Lr.LowerLeftBlockIndex n j → 𝕜) := Measure.addHaar
  let W : Submodule ℂ (GLFunction n 𝕜) := InducedFromLeviSubmodule o (tn M) ⊓ ⨅ k ∈ MaximalCompactInterLevi 𝕜 n j, R.comap (E o ∘ₗ Loc.rtL k)
  have mW : ∀ w, w ∈ W ↔ w ∈ InducedFromLeviSubmodule o (tn M) ∧ ∀ k ∈ MaximalCompactInterLevi 𝕜 n j, E o (rt k w) ∈ R := fun w => by
    simp only [W, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]; rfl
  have sW : ∀ f ∈ W, ∀ k ∈ MaximalCompactInterLevi 𝕜 n j, rt k f ∈ W := fun f a k hk => (mW _).2 ⟨rt_mem_inducedFromLevi a.1 hk.1, fun c hc => by
    rw [← Loc.rightTranslate_mul_eq]; exact ((mW f).1 a).2 _ (mul_mem hc hk)⟩
  obtain ⟨u, hu, nu⟩ := SetLike.exists_of_lt lt
  obtain ⟨f₁, h₁, rfl⟩ := on u hu
  obtain ⟨w₁, hw, pw⟩ := pjM (j := j) (inf_le_left.trans A.le) sW (fc A h₁) (A.le h₁).2.1
  have h' := sub_mem h₁ hw.1
  obtain ⟨k, hk, nz⟩ : ∃ k ∈ MaximalCompactInterLevi 𝕜 n j, (f₁ - w₁) k ≠ 0 := by
    by_contra! z
    have : E o (f₁ - w₁) = 0 := funext fun l => by
      obtain ⟨t, k, hk, ht, e⟩ := iwasawa_decomposition₂ (lev o l)
      have : k ∈ MaximalParabolicSubgroup 𝕜 n j := by
        rw [show k = t⁻¹ * lev o l by rw [e]; simp]
        exact mul_mem (inv_mem fun a c h1 h2 => ht (show c < a from Fin.lt_def.2 (by omega))) (inP_j hβ (lev_P o l))
      rw [P.E_ap, e, fe A h' t k ht, z k ⟨hk, this⟩]; simp
    rw [map_sub, sub_eq_zero] at this
    have r := ((mW _).1 hw).2 1 (one_mem _)
    rw [rt1] at r
    exact nu (this ▸ r)
  obtain ⟨v, hv, x⟩ := cx A.qc (A.le h')
  have x' : ExtendsConj χ (rt k (f₁ - w₁)) (rt k v) := ⟨L.continuous_of_smoothG₄ (smoothG_rightTranslate hv.1 k), ((isGK_principalSeries _ v hv).2.2.1 k hk.1).2.2,
    fun c hc => x.k _ (mul_mem hc hk.1)⟩
  have h0 := rt_mem_inducedFromLevi h' hk.1
  obtain ⟨f, hf, fz⟩ := exists_intertwining_integral_ne_zero LocalHarmonicAnalysis.Lr.ext mon LocalHarmonicAnalysis.Lr.gk psi μ A b h0 x' (by simpa [rt] using nz)
  have I : ∀ f ∈ InducedFromLeviSubmodule o (tn M), Integrable (fun X => inn f (rt k v) X 1) μ := fun f hf =>
    let ⟨C, db⟩ := exists_dominating_bound LocalHarmonicAnalysis.Lr.ext A b h0 x' hf
    (lim LocalHarmonicAnalysis.Lr.ext mon LocalHarmonicAnalysis.Lr.gk μ A.anti b (fc A hf) x'.c db 1).1
  let Z : Submodule ℂ (GLFunction n 𝕜) :=
    { carrier := {f | f ∈ InducedFromLeviSubmodule o (tn M) ∧ ∫ X, inn f (rt k v) X 1 ∂μ = 0}
      zero_mem' := ⟨zero_mem _, by simp [inn]⟩
      add_mem' := fun {f f'} a a' => ⟨add_mem a.1 a'.1, by
        have : ∀ X : LocalHarmonicAnalysis.Lr.LowerLeftBlockIndex n j → 𝕜, inn (f + f') (rt k v) X 1 = inn f (rt k v) X 1 + inn f' (rt k v) X 1 := fun X => by
          simp only [inn_eq_bM_rt, rt1, bM_symm _ (rt k v)]
          exact blockPairing_add_right x'.c (L.continuous_of_smoothG₄ (smoothG_rightTranslate a.1.1 _)) (L.continuous_of_smoothG₄ (smoothG_rightTranslate a'.1.1 _))
        simp only [this]
        rw [integral_add (I _ a.1) (I _ a'.1), a.2, a'.2, add_zero]⟩
      smul_mem' := fun t f a => ⟨Submodule.smul_mem _ t a.1, by
        have : ∀ X : LocalHarmonicAnalysis.Lr.LowerLeftBlockIndex n j → 𝕜, inn (t • f) (rt k v) X 1 = t * inn f (rt k v) X 1 := fun X => by
          simp only [inn_eq_bM_rt, rt1, bM_symm _ (rt k v)]
          exact blockPairing_smul_right _ _ _
        simp only [this]
        rw [integral_const_mul, a.2, mul_zero]⟩ }
  have lZ : sSup {N | N < InducedFromLeviSubmodule o (tn M) ∧ IsGK N} ≤ Z := sSup_le fun N h f hf => ⟨h.1.le hf, by
    obtain ⟨Ω, o1, o2, o3⟩ := key hβ A b g le on μ h.1 h.2
    obtain ⟨w, a, a1, a2⟩ := o3 f hf
    rw [a2 _ h0 _ x', ← inv_inv k, ← bM_rt_left _ _ (inv_mem hk)]
    exact (pw _ (sW _ ((mW w).2 ⟨a, fun c hc => mx Ω o1 o2 (a1 c hc)⟩) _ (inv_mem hk)) v x.k).1⟩
  exact ⟨_, lt_of_le_of_ne (sSup_le fun N h => h.1.le) fun e => fz (lZ (e.symm ▸ hf)).2, isGK_sSup_proper_submodules A.gk,
    fun N a c => le_sSup ⟨a, c⟩⟩
theorem langlandsLemmaAnalyticCore : LanglandsLemmaAnalyticCore₂ := by
  intro 𝕜 _ n β m o j χ ν S M hβ A b g le on s N lt gN f hf f₀ h0
  let μ : Measure (LocalHarmonicAnalysis.Lr.LowerLeftBlockIndex n j → 𝕜) := Measure.addHaar
  obtain ⟨Ω, o1, o2, o3⟩ := key hβ A b g le on μ lt gN
  obtain rfl : Ω = ⊥ := (s.2.2.1 Ω o1.le o2).resolve_right o1.ne
  obtain ⟨w, a, a1, a2⟩ := o3 f hf
  obtain ⟨v, hv, x⟩ := cx A.qc (A.le h0)
  have hP := lt.le hf
  have z := a2 _ h0 _ x
  have e := a1 1 (one_mem _)
  rw [rt1, Submodule.mem_bot] at e
  rw [blockPairing_eq_leviPairing (o := o) hβ (fc A a) x.c, e, bL_zero_left] at z
  obtain ⟨C, db⟩ := exists_dominating_bound LocalHarmonicAnalysis.Lr.ext A b h0 x hP
  obtain ⟨c1, c0, hc⟩ := big (𝕜 := 𝕜) _ j μ inferInstance
  have L := ((lim LocalHarmonicAnalysis.Lr.ext mon LocalHarmonicAnalysis.Lr.gk μ A.anti b (fc A hP) x.c db 1).2.norm).const_mul c1
  rw [z, norm_zero, mul_zero] at L
  refine L.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have := form (fun F a b => (hc F a b).2) (fc A hP) x.c (inDualPrincipalSeries_of_eqv_inv A.qc (fe A hP) x.e) ht (fun y => x.e _ y (at_tri ht)) 1
  rw [← coefficient_inv_eq_integral_compact LocalHarmonicAnalysis.Lr.inv A x hP, mul_one] at this
  rw [this, norm_mul, norm_mul, nrm A b ht, Complex.norm_real, Real.norm_of_nonneg c0.le, mul_comm c1 (t ^ _), mul_assoc,
    ← mul_assoc, ← Real.rpow_add ht, ← mul_add, sub_add_sub_cancel, sub_self, mul_zero, Real.rpow_zero, one_mul]
end InducedModule.LanglandsLemma
theorem InducedModule.asLqs : InducedModule.LanglandsLemmaImplication := InducedModule.LanglandsLemma.red InducedModule.LanglandsLemma.core
theorem InducedModule.langlands_lemma_of_two_block_reduction : InducedModule.EvOn → InducedModule.TensorUniqueMaximalStable → InducedModule.UmO → InducedModule.SubmoduleCoefficientsNoLeadingTerm := InducedModule.LanglandsLemma.twoBlockReduction₂ InducedModule.LanglandsLemma.langlandsLemmaAnalyticCore
end
end
