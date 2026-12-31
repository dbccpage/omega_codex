import Gln.Functoriality.Statements.Statements.LanglandsQuotients.InfinitePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InductionInStages
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.InductionInStages
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
open SymmetricPowerDeduction (RI)
open LocalHarmonicAnalysis.Lr.P (tn ind_eq)
theorem principalSeries_in_stages {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i)
    (χ : Fin n → 𝕜 → ℂ) (h1 : ∀ a, χ a 1 = 1) : LocalHarmonicAnalysis.Lr.P.InducedFromLeviSubmodule o (tn fun i => PrincipalSeriesSubmodule₂ fun a => χ (o i a).1) = PrincipalSeriesSubmodule₂ χ := by
  have := stage' o (χ := χ) (C := fun _ => ⊤) (P := fun i => PrincipalSeriesSubmodule₂ fun a => χ (o i a).1) h1
    (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩) (fun i => by simp)
  rw [ind_eq] at this
  exact this.trans (le_antisymm (Submodule.span_le.2 fun f h => h.1)
    fun f h => Submodule.subset_span ⟨h, fun _ _ => trivial⟩)
def FourierConditionSubmodule₂ (k : ℕ) (Q : Fin k → Fin k → ℕ → Prop) : Submodule ℂ (GL (Fin k) ℝ → ℂ) where
  carrier := {f | SmoothG f ∧ ∀ a b c, a < b → Q a b c → Four a b c f}
  zero_mem' := ⟨smoothG_const 0, fun _ _ _ _ _ _ _ _ _ _ => by simp⟩
  add_mem' := fun h h' => ⟨smoothG_add₂ h.1 h'.1, fun a b c e q r hr m g hm => by
    simp only [Pi.add_apply, add_mul]
    rw [intervalIntegral.integral_add (four_int h.1 hr m g) (four_int h'.1 hr m g), h.2 a b c e q r hr m g hm,
      h'.2 a b c e q r hr m g hm, add_zero]⟩
  smul_mem' := fun z _ h => ⟨smoothG_smul z h.1, fun a b c e q r hr m g hm => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc z, intervalIntegral.integral_const_mul, h.2 a b c e q r hr m g hm,
      mul_zero]⟩
theorem lft_CQ (k : ℕ) (Q : Fin k → Fin k → ℕ → Prop) : IsLeftDefinedSpace (FourierConditionSubmodule₂ k Q) := fun _ h =>
  ⟨fun x => ⟨smoothG_rightTranslate h.1 x, fun a b c e q r hr m g hm => by
    simpa only [rt, mul_assoc] using h.2 a b c e q r hr m _ hm⟩,
  fun s => ⟨smoothG_mul (smoothG_nuCpow s) h.1, fun a b c e q r hr m g hm => by
    have this (θ : ℝ) : nuCpow s (r θ) = 1 := by simp [nuCpow, nu, rot_val e.ne (hr _), rot_det e.ne]
    simp only [Pi.mul_apply, map_mul, this, one_mul, mul_assoc (nuCpow s g), intervalIntegral.integral_const_mul,
      h.2 a b c e q r hr m g hm, mul_zero]⟩⟩
theorem standardModule_eq_principalSeries_inf {k : ℕ} (β : SymplecticTransfer.Blocks k) (a : Fin β.r → RI × ℝ) (ε : Fin β.r → ℕ) :
    realStandardModule β a ε = PrincipalSeriesSubmodule₂ (realInducingCharacter β a ε) ⊓ FourierConditionSubmodule₂ k (Qb β a) := by
  rw [realStandardModule_eq_span]
  exact le_antisymm (Submodule.span_le.2 fun f h => ⟨h.1, h.1.1, h.2⟩)
    fun f h => Submodule.subset_span ⟨h.1, h.2.2⟩
theorem realInducingCharacter_one {k : ℕ} (β : SymplecticTransfer.Blocks k) (a : Fin β.r → RI × ℝ) (ε : Fin β.r → ℕ) (x : Fin k) : realInducingCharacter β a ε x 1 = 1 := by
  unfold realInducingCharacter
  rcases a (β.blk x) with ⟨c | c, y⟩ <;> simp only [] <;> try split_ifs
  all_goals simp [chR]
section
variable {n : ℕ} {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i) {γ : ∀ i, SymplecticTransfer.Blocks (m i)}
  {γ' : SymplecticTransfer.Blocks n} {s : Fin γ'.r ≃ Σ i, Fin (γ i).r}
  (h1 : ∀ i a, s (γ'.blk (o i a).1) = ⟨i, (γ i).blk a⟩)
include h1
theorem bi {i j} {b : Fin (m i)} {d : Fin (m j)} (e : γ'.blk (o i b).1 = γ'.blk (o j d).1) : i = j := by
  have := h1 i b
  rw [e, h1 j d] at this
  exact (congrArg Sigma.fst this).symm
theorem bb {i} {b d : Fin (m i)} : γ'.blk (o i b).1 = γ'.blk (o i d).1 ↔ (γ i).blk b = (γ i).blk d :=
  ⟨fun e => by
    have := h1 i b
    rw [e, h1 i d] at this
    exact (sigma_mk_injective this).symm, fun e => s.injective (by rw [h1, h1, e])⟩
theorem hA {X : Type} (a : ∀ i, Fin (γ i).r → X) (i) (b : Fin (m i)) :
    a (s (γ'.blk (o i b).1)).1 (s (γ'.blk (o i b).1)).2 = a i ((γ i).blk b) := by rw [h1]
theorem ch (a : ∀ i, Fin (γ i).r → RI × ℝ) (ε : ∀ i, Fin (γ i).r → ℕ) (i) (b : Fin (m i)) :
    realInducingCharacter γ' (fun t => a (s t).1 (s t).2) (fun t => ε (s t).1 (s t).2) (o i b).1 = realInducingCharacter (γ i) (a i) (ε i) b := by
  have q : (∃ c, (o i b).1 < c ∧ γ'.blk c = γ'.blk (o i b).1) ↔ ∃ c, b < c ∧ (γ i).blk c = (γ i).blk b :=
    ⟨fun ⟨c, p, e⟩ => by
      obtain ⟨j, d, rfl⟩ := ex_o o c
      obtain rfl := bi o h1 e
      exact ⟨d, (o j).lt_iff_lt.1 p, (bb o h1).1 e⟩,
    fun ⟨d, p, e⟩ => ⟨(o i d).1, (o i).strictMono p, (bb o h1).2 e⟩⟩
  simp only [realInducingCharacter, hA o h1 a i b, hA o h1 ε i b, q]
theorem sets (a : ∀ i, Fin (γ i).r → RI × ℝ) (f : GL (Fin n) ℝ → ℂ) (hf : SmoothG f) :
    (∀ i g, sl o i g f ∈ FourierConditionSubmodule₂ (m i) (Qb (γ i) (a i))) ↔
      ∀ x y c, x < y → Qb γ' (fun t => a (s t).1 (s t).2) x y c → Four x y c f := by
  refine ⟨fun h x y k ab q R hR t g ht => ?_, fun h i g => ⟨smoothG_blockSlice o hf i g, fun x y k ab q r hr t z ht => ?_⟩⟩
  · obtain ⟨i, x, rfl⟩ := ex_o o x
    obtain ⟨j, y, rfl⟩ := ex_o o y
    obtain ⟨q, c, w, e, rfl⟩ := q
    obtain rfl := bi o h1 q
    have ab' : x < y := (o i).lt_iff_lt.1 ab
    choose r hr using ex_rot ab'.ne
    have := (h i g).2 x y _ ab' ⟨(bb o h1).1 q, c, w, (hA o h1 a i x).symm.trans e, rfl⟩ r hr t 1 ht
    simpa only [sl, mul_one, ← fun θ => Units.ext ((rot_val ab.ne (hR θ)).trans
      (rot_val ab.ne (rot_lev o (hr θ))).symm)] using this
  · obtain ⟨q, c, w, e, rfl⟩ := q
    have := h _ _ _ ((o i).strictMono ab) ⟨(bb o h1).2 q, c, w, (hA o h1 a i x).trans e, rfl⟩ _
      (fun θ => rot_lev o (hr θ)) t (AutomorphicRepresentationsGL.BadulescuRenardClassification.lev o (Pi.mulSingle i z) * g) ht
    simpa only [sl, Pi.mulSingle_mul, map_mul, mul_assoc] using this
end
theorem stdStage {n : ℕ} (β : SymplecticTransfer.Blocks n) (m : Fin β.r → ℕ) (o : ∀ i, Fin (m i) ≃o β.B i) (γ : ∀ i, SymplecticTransfer.Blocks (m i))
    (a : ∀ i, Fin (γ i).r → RI × ℝ) (ε : ∀ i, Fin (γ i).r → ℕ) (hc : ∀ i, InducedModule.Card (γ i) (a i)) :
    ∃ (γ' : SymplecticTransfer.Blocks n) (s : Fin γ'.r ≃ Σ i, Fin (γ i).r),
      InducedModule.Card γ' (fun t => a (s t).1 (s t).2) ∧
      (∀ t t', t < t' → (s t).1 < (s t').1 ∨ ((s t).1 = (s t').1 ∧ (s t).2.val < (s t').2.val)) ∧
      LocalHarmonicAnalysis.Lr.P.InducedFromLeviSubmodule o (tn fun i => realStandardModule (γ i) (a i) (ε i)) =
        realStandardModule γ' (fun t => a (s t).1 (s t).2) fun t => ε (s t).1 (s t).2 := by
  obtain ⟨γ', s, h1, h2⟩ := AutomorphicRepresentationsGL.Lc.refine β o γ
  refine ⟨γ', s, fun t => ?_, fun t t' h => (h2 t t').1 h, ?_⟩
  · obtain ⟨f, -⟩ := AutomorphicRepresentationsGL.Lc.ex_f h1 t
    exact (Fintype.card_congr f).trans (hc _ _)
  · rw [← ind_eq, stage' o (χ := realInducingCharacter γ' (fun t => a (s t).1 (s t).2) fun t => ε (s t).1 (s t).2)
      (C := fun i => FourierConditionSubmodule₂ (m i) (Qb (γ i) (a i))) (P := fun i => realStandardModule (γ i) (a i) (ε i)) (realInducingCharacter_one _ _ _)
      (fun i => lft_CQ _ _) (fun i => by rw [standardModule_eq_principalSeries_inf]; simp only [ch o h1]), realStandardModule_eq_span]
    exact congrArg _ (Set.ext fun f => and_congr_right fun hf => sets o h1 a f hf.1)
end InducedModule.InductionInStages
namespace InducedModule
theorem induction_in_stages : InductionInStages₂ :=
  ⟨fun _ _ _ _ _ o χ h => InductionInStages.principalSeries_in_stages o χ h, fun _ β m o γ a ε hc => InductionInStages.stdStage β m o γ a ε hc⟩
end InducedModule
