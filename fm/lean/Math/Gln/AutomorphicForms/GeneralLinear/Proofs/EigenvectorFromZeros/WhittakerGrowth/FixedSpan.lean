import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerGrowth.WhittakerAction
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.Admissibility

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CoefficientGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.IwahoriForms

variable {k : Type} [Field k] [NumberField k] {J : ℕ}

def FixedSpanSubmodule (u : Pl k) (M' : (Ad k)ˣ) (φ : G k (J + 1) → ℂ) : Submodule ℂ (G k (J + 1) → ℂ) where
  carrier := {ψ | ψ ∈ spn {u} φ ∧ K1F u M' ψ}
  add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, fun x hx hq y => by
    show a _ + b _ = a _ + b _
    rw [ha.2.1 x hx hq, hb.2.1 x hx hq], fun y g hy => by
    show a _ + b _ = a _ + b _
    rw [ha.2.2 y g hy, hb.2.2 y g hy]⟩
  zero_mem' := ⟨zero_mem _, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  smul_mem' := fun c a ha => ⟨Submodule.smul_mem _ c ha.1, fun x hx hq y => by
    show c • a _ = c • a _
    rw [ha.2.1 x hx hq], fun y g hy => by
    show c • a _ = c • a _
    rw [ha.2.2 y g hy]⟩

theorem col_residueLift_mem_maximalCompact (K : AdelicBasicFacts) (u : Pl k) (c : Fin J → 𝓞 k ⧸ u.asIdeal) : (col J (lf u c) : GL (Fin (J + 1)) (u.adicCompletion k)) ∈ KO u (J + 1) := by
  refine ⟨col J fun a => ⟨lf u c a, HeightOneSpectrum.coe_mem_adicCompletionIntegers _ _⟩, ?_⟩
  rw [((K.mat _ (J + 1)).map _ (u.adicCompletionIntegers k).subtype).1]
  rfl

theorem tp0 (K : AdelicBasicFacts) (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) (ψ : G k (J + 1) → ℂ)
    (hP : ∀ x ∈ KO u (J + 1), IsUnipotentFromRow J x → ∀ y, ψ (y * finitePlaceEmbedding u x) = ψ y) : IwahoriHeckeOperator₇ u ϖ 0 ψ = nt u J 0 • ψ := by
  have A := K.mat (u.adicCompletion k) (J + 1)
  have A' := K.mat (u.adicCompletion k) J
  have d0 : (blockScalarDiagonal 0 ϖ : GL (Fin J) (u.adicCompletion k)) = 1 := by
    apply Units.ext; simp [blockScalarDiagonal]
  have h1 : ∀ κ : KO u J, κ • ((1 : GL (Fin J) (u.adicCompletion k)) : GL (Fin J) (u.adicCompletion k) ⧸ KO u J) =
      ((1 : GL (Fin J) (u.adicCompletion k)) : GL (Fin J) (u.adicCompletion k) ⧸ KO u J) := fun κ => by
    show (((κ : GL (Fin J) (u.adicCompletion k)) * 1 : GL (Fin J) (u.adicCompletion k)) : GL (Fin J) (u.adicCompletion k) ⧸ KO u J) = _
    rw [QuotientGroup.eq]
    simp
  have ho : MulAction.orbit (KO u J) ((blockScalarDiagonal 0 ϖ : GL (Fin J) _) : _ ⧸ KO u J) =
      {((1 : GL (Fin J) (u.adicCompletion k)) : GL (Fin J) (u.adicCompletion k) ⧸ KO u J)} := by
    rw [d0]
    refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
    rintro x ⟨κ, rfl⟩
    exact h1 κ
  obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (KO u J) (1 : GL (Fin J) (u.adicCompletion k))
  funext g
  unfold IwahoriHeckeOperator₇
  rw [ho]
  simp only [finsum_mem_singleton]
  have h2 : ∀ c : Fin J → 𝓞 k ⧸ u.asIdeal, ψ (g * finitePlaceEmbedding u (col J (lf u c) * up J.le_succ
      (((1 : GL (Fin J) (u.adicCompletion k)) : GL (Fin J) (u.adicCompletion k) ⧸ KO u J)).out)) = ψ g := by
    intro c
    refine hP _ (mul_mem (col_residueLift_mem_maximalCompact K u c) (GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.blockEmbed_mem_maximalCompact u _ (by rw [hκ, one_mul]; exact κ.2))) ?_ g
    refine (A.qs J).2.1 _ _ (fun a b _ hab => (A.col J (lf u c) 0).1.1 a b hab) ?_
    exact ((A.up J J.le_succ _).2.1 J le_rfl).2 (A'.z0 _).2.2.2.2.1
  simp only [h2]
  have : Finite (𝓞 k ⧸ u.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ u.ne_bot
  have := Fintype.ofFinite (Fin J → 𝓞 k ⧸ u.asIdeal)
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, GeneralLinearForms.Proofs₂.WhittakerGrowthAction.card_res]
  simp [nt]

theorem normalisingFactor_ne_zero_span (K : AdelicBasicFacts) (u : Pl k) (J i : ℕ) : nt u J i ≠ 0 := by
  have hq := GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.q_pos K u
  unfold nt
  refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)
  · exact_mod_cast hq.ne'
  · exact_mod_cast (Real.sqrt_pos.2 hq).ne'

theorem class_of_mem_span_of_ne_zero [TrivialFieldCondition k] [AdeleTopologyProperties k] (hA : ClassAdmissibility.ClassFiniteTranslateCombination) (f : Form k) (u : Pl k) (φ ψ : G k f.n → ℂ) (hφ : InCuspidalClass f φ) (hψ : ψ ∈ spn {u} φ)
    (h0 : ψ ≠ 0) : InCuspidalClass f ψ := by
  obtain ⟨ν, hν, rfl⟩ := GeneralLinearForms.Proofs₂.ClassAdmissibilityAction.exists_eq_act_of_mem_spn hψ
  exact hA k f φ {u} ν hφ hν h0

theorem mem_span_singleton_place_trans {n : ℕ} (u : Pl k) (φ ψ χ : G k n → ℂ) (hψ : ψ ∈ spn {u} φ) (hχ : χ ∈ spn {u} ψ) : χ ∈ spn {u} φ := by
  obtain ⟨ν, hν, rfl⟩ := GeneralLinearForms.Proofs₂.ClassAdmissibilityAction.exists_eq_act_of_mem_spn hχ
  exact GeneralLinearForms.Proofs₂.AdjointIdempotent.act_mem_spn hν hψ

def IsBoundedContinuous₂ {n : ℕ} (ψ : G k n → ℂ) : Prop := ∃ β : AdelicBoundedContinuous k n, ⇑β = ψ

theorem isBoundedContinuous_of_zero_or_cuspForm {n : ℕ} {ψ : G k n → ℂ} (h : ψ = 0 ∨ IsCuspForm ψ) : IsBoundedContinuous₂ ψ := by
  rcases h with rfl | h
  · exact ⟨0, rfl⟩
  · obtain ⟨C, hC⟩ := h.bdd
    exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup ψ h.cont C hC, rfl⟩

theorem co_add [AdeleTopologyProperties k] (K : AdelicBasicFacts) {n : ℕ} (c : k) {a b : G k n → ℂ} (ha : IsBoundedContinuous₂ a) (hb : IsBoundedContinuous₂ b) : co c 0 (a + b) = co c 0 a + co c 0 b := by
  obtain ⟨α, rfl⟩ := ha
  obtain ⟨β, rfl⟩ := hb
  obtain ⟨L, -, hL⟩ := (K.co1 k n c).clm 0
  rw [← hL α, ← hL β, ← BoundedContinuousFunction.coe_add, ← hL, map_add, BoundedContinuousFunction.coe_add]

theorem co_smul [AdeleTopologyProperties k] (K : AdelicBasicFacts) {n : ℕ} (c : k) (z : ℂ) {a : G k n → ℂ} (ha : IsBoundedContinuous₂ a) : co c 0 (z • a) = z • co c 0 a := by
  obtain ⟨α, rfl⟩ := ha
  obtain ⟨L, -, hL⟩ := (K.co1 k n c).clm 0
  have e : z • (⇑α : G k n → ℂ) = ⇑(z • α) := rfl
  rw [← hL α, e, ← hL, map_smul]
  rfl

end GeneralLinearForms.Proofs₂.CoefficientGrowth
