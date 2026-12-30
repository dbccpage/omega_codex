import Gln.AutomorphicForms.GeneralLinear.RankinSelbergExplicitLevels.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.Decomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelCutSupportValue
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.TestMeasureCutFunctionValue (on_mul on_inv supportedOn_blockEmbed_of_supportedOn dec)
open GeneralLinearForms.Proofs₂.TestVectorFinitePlaces (archComponent_eq_one_of_near_zero₃ near_on near_one)
open GeneralLinearForms.Proofs₂.ConverseTestMeasure (whittakerType_act lev_le cS_spec)
open GeneralLinearForms.Proofs₂.TestMeasureCompactSupport (cS_eq cS_l cS_r)

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] {m : ℕ}

theorem val (B : St_base) {S : Finset (Pl k)} {M : (Ad k)ˣ} {X χ M₁ μc M' U} (mx : LevelCuts.CompactMultiplicativeCharacter (m := m) S M X χ M₁) (cut : IsCut S M₁ μc M' U)
    {Λ : G k (m + 1) → ℂ} (hT : IsPartialWhittakerType 1 S 0 Λ) (hL : Lev S M Λ) {h : G k m} (hh : IsTrivialOffPlaces S h) :
    (act μc Λ (uh h) ≠ 0 → ∃ b, ∃ η ∈ U, IsUnipotentFromRow 0 b ∧ uh h = b * η) ∧
    ∀ b, ∀ η ∈ U, IsUnipotentFromRow 0 b → uh h = b * η → ∃ n a : G k m, Uni n ∧ h = n * a ∧ Near S 0 M₁ a ∧ act μc Λ (uh h) = psi (sup 0 n) * Λ 1 := by
  have q : IsUnipotentFromRow m (uh h : G k (m + 1)) := (((B.mat _ (m + 1)).up m m.le_succ h).2.1 m le_rfl).2 ((B.mat _ m).z0 h).2.2.2.2.1
  have c := ((cut.2.2.2.2 Λ (lev_le mx.md.2 hL)).2 (uh h) 1 (supportedOn_blockEmbed_of_supportedOn hh) q (fun u _ => map_one _)).2 hT
  simp only [mul_one] at c
  refine ⟨fun h0 => ?_, fun b η hη hb e => ?_⟩
  · by_contra hn
    exact h0 (c.2 fun b η hη hb e => hn ⟨b, η, hη, hb, e⟩)
  · obtain ⟨n, a, h1, h2, h3, h4⟩ := dec B mx.ps1 hb (cut.2.2.1 η hη) e
    refine ⟨n, a, h1, h2, h3, ?_⟩
    have ob : IsTrivialOffPlaces S b := by
      have : b = uh h * η⁻¹ := by rw [e, mul_inv_cancel_right]
      rw [this]; exact on_mul (supportedOn_blockEmbed_of_supportedOn hh) (on_inv (near_on (cut.2.2.1 η hη)))
    have t := hT b 1 (((B.mat _ _).z0 b).2.1.1 (((B.mat _ _).z0 b).1.2 hb)) ob
    rw [mul_one, map_one, one_mul] at t
    rw [c.1 b η hη hb e, t, h4]

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.St_f1 → SymmetricFunctions.LocalIwasawaDecomposition₃ → LevelCuts.St_muD := by
  intro B _ _ k _ _ _ _ m S M X χ M₁ μc M' U μX hu mx cut mean Λ hT hL
  have hc := B.cmp k m
  have hΦ : ∀ x ∈ X, ∀ g, act μX (act μc Λ) (g * uh x) = χ x * act μX (act μc Λ) g :=
    mean.2.2 _ (cut.2.2.2.2 Λ (lev_le mx.md.2 hL)).1
  have PT : IsPartialWhittakerType 1 S 0 (act μX (act μc Λ)) := whittakerType_act (whittakerType_act hT _) _
  refine ⟨⟨fun g h hgh => by rw [cS_eq hc S hgh], fun y g hy hS => ?_, ⟨M₁, mx.md.1, fun y g hy => ?_⟩, ⟨X, mx.cpt, fun g hg => ?_⟩⟩, fun h1 => ?_, fun h hh hg => ?_⟩
  · rw [cS_l hc S hS, map_mul, PT _ _ (((B.mat (Ad k) (m + 1)).up m m.le_succ y).2.2.1 0 (((B.mat _ _).z0 y).2.1.1 hy)) (supportedOn_blockEmbed_of_supportedOn hS),
      ((B.mat (Ad k) (m + 1)).up m m.le_succ y).2.2.2.1 0]
  · beta_reduce
    rw [cS_r hc S (near_on hy), map_mul, hΦ _ (mx.lev _ hy).1, (mx.lev _ hy).2, one_mul]
  · obtain ⟨y, hy, hy0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    obtain ⟨x, hx, rfl, -⟩ := mean.1 y hy
    have hS : IsTrivialOffPlaces S (EisensteinSums.cS S g) := ⟨(cS_spec hc S g).1, fun v hv => by rw [(cS_spec hc S g).2, if_neg (by simpa using hv)]⟩
    have V := val B mx cut hT hL (on_mul hS (mx.on x hx))
    rw [map_mul] at V
    obtain ⟨b, η, hη, hb, e⟩ := V.1 (right_ne_zero_of_mul hy0)
    obtain ⟨n, a, n1, n2, n3, -⟩ := V.2 b η hη hb e
    refine ⟨n, a * x⁻¹, X.mul_mem (mx.lev _ n3).1 (X.inv_mem hx), n1, fun v hv => ?_⟩
    rw [← mul_assoc, ← n2, mul_inv_cancel_right, (cS_spec hc S g).2, if_pos hv]
  · have T : ∀ y ∈ μX.support, μX y * act μc Λ (1 * y) ≠ 0 → μX y * act μc Λ (1 * y) = Λ 1 := by
      intro y hy hy0
      obtain ⟨x, hx, rfl, ex⟩ := mean.1 y hy
      have V := val B mx cut hT hL (mx.on x hx)
      rw [one_mul] at hy0 ⊢
      obtain ⟨b, η, hη, hb, e⟩ := V.1 (right_ne_zero_of_mul hy0)
      obtain ⟨n, a, n1, n2, n3, n4⟩ := V.2 b η hη hb e
      have hn : n ∈ X := by
        have : n = x * a⁻¹ := by rw [n2, mul_inv_cancel_right]
        rw [this]; exact X.mul_mem hx (X.inv_mem (mx.lev _ n3).1)
      rw [ex, n4, n2, mx.mul n hn a (mx.lev _ n3).1, (mx.lev _ n3).2, mul_one, mx.uni n hn n1, ← mul_assoc, mul_comm (conj _), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, ((B.psi k).2.1 _)]
      simp
    have T1 : μX 1 * act μc Λ (1 * 1) ≠ 0 := by
      refine mul_ne_zero (Finsupp.mem_support_iff.1 mean.2.1) ?_
      obtain ⟨b, η, hη, hb, -, e⟩ := cut.2.2.2.1 1 (near_one _ _) ((B.mat _ _).qs m).1
      have V := val B mx cut hT hL (h := 1) ⟨map_one _, fun v _ => map_one _⟩
      rw [map_one] at V
      obtain ⟨n, a, -, -, -, n4⟩ := V.2 b η hη hb e
      rw [one_mul, n4]
      exact mul_ne_zero (fun h => by have := (B.psi k).2.1 (sup 0 n); rw [h, norm_zero] at this; exact zero_ne_one this) h1
    show (μX.sum fun y c => c * act μc Λ (1 * y)) ≠ 0
    unfold Finsupp.sum
    rw [← Finset.sum_filter_ne_zero, Finset.sum_congr rfl (fun y hy => T y (Finset.mem_filter.1 hy).1 (Finset.mem_filter.1 hy).2), Finset.sum_const, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨mean.2.1, T1⟩))) h1
  · obtain ⟨y, hy, hy0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    obtain ⟨x, hx, rfl, -⟩ := mean.1 y hy
    have V := val B mx cut hT hL (on_mul hh (mx.on x hx))
    rw [map_mul] at V
    obtain ⟨b, η, hη, hb, e⟩ := V.1 (right_ne_zero_of_mul hy0)
    obtain ⟨n, a, n1, n2, n3, -⟩ := V.2 b η hη hb e
    have hX : a * x⁻¹ ∈ X := X.mul_mem (mx.lev _ n3).1 (X.inv_mem hx)
    have e2 : h = n * (a * x⁻¹) := by rw [← mul_assoc, ← n2, mul_inv_cancel_right]
    refine ⟨n, a * x⁻¹, hX, n1, ?_, e2⟩
    rw [show n = h * (a * x⁻¹)⁻¹ from eq_mul_inv_of_mul_eq e2.symm]
    exact on_mul hh (on_inv (mx.on _ hX))

end GeneralLinearForms.Proofs₂.LevelCutSupportValue
