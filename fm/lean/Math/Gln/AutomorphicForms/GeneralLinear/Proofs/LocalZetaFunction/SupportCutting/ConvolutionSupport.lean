import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedModel.LevelOfTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionSupport₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.LocalModelTranslateLevel GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem convSupp {H : Type} [Group H] (e m : H →₀ ℂ) (z : H) (hz : z ∈ (conv e m).support) : ∃ y ∈ e.support, ∃ x ∈ m.support, z = y * x := by
  unfold conv Finsupp.sum at hz
  obtain ⟨y, hy, hz1⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hz)
  obtain ⟨x, hx, hz2⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hz1)
  exact ⟨y, hy, x, hx, by simpa using Finsupp.support_single_subset hz2⟩

theorem actConv' {H : Type} [Group H] (e m : H →₀ ℂ) (F : H → ℂ) : WhittakerRays.act (conv e m) F = WhittakerRays.act e (WhittakerRays.act m F) := by
  have := actConv (MonoidHom.id H) e m F
  rwa [mapId, mapId, mapId] at this

theorem invAct {v : Pl k} (m : GL (Fin (n + 1)) (v.adicCompletion k) →₀ ℂ) (F : GL (Fin (n + 1)) (v.adicCompletion k) → ℂ) (h : IsUnipotentRadicalInvariant F) : IsUnipotentRadicalInvariant (WhittakerRays.act m F) := by
  intro x g
  unfold WhittakerRays.act
  exact Finsupp.sum_congr fun y _ => by rw [mul_assoc, h x]

theorem main : ReductionTheory.St_mat → St_cs1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → St_cs := by
  intro hmat hcs1 _ _ _ _ _ _ _ _ _ _ k _ _ v n χ ρ t hχ ht
  have M := hmat (v.adicCompletion k) (n + 1)
  have hχ0 : χ 0 = 1 := hχ.one 0 (by simpa using hχ.pos.le)
  have hU1 : Uni (1 : GL (Fin (n + 1)) (v.adicCompletion k)) := (M.z0 1).2.1.2 (M.zs 0).1
  have hUm : ∀ a b : GL (Fin (n + 1)) (v.adicCompletion k), Uni a → Uni b → Uni (a * b) := fun a b ha hb => (M.z0 _).2.1.2 ((M.zs 0).2.1 a b ((M.z0 a).2.1.1 ha) ((M.z0 b).2.1.1 hb))
  have hs1 : sup 0 (1 : GL (Fin (n + 1)) (v.adicCompletion k)) = 0 := by
    have := M.sup 0 1 1 hU1 hU1
    rw [mul_one] at this
    exact (left_eq_add.1 this)
  have key : ∀ d : ℕ, d ≤ n → ∃ (m : GL (Fin (n + 1)) (v.adicCompletion k) →₀ ℂ) (t' : v.adicCompletion k) (ε' : ℝ), t' ≠ 0 ∧ 0 < ε' ∧ (∀ y ∈ m.support, Uni y) ∧ (m.sum fun y c => c * χ (sup 0 y)) = 1 ∧
      ∀ F, IsUnipotentRadicalInvariant F → HasLevelAlong v (MonoidHom.id _) t F → IsUnipotentRadicalInvariant (WhittakerRays.act m F) ∧ HasLevelAlong v (MonoidHom.id _) t' (WhittakerRays.act m F) ∧ Van (n + 1 - d) ε' (WhittakerRays.act m F) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨Finsupp.single 1 1, t, 1, ht, one_pos, fun y hy => ?_, ?_, fun F hI hL => ?_⟩
      · have : y = 1 := by simpa using Finsupp.support_single_subset hy
        rw [this]; exact hU1
      · rw [Finsupp.sum_single_index (by simp), hs1, hχ0, one_mul]
      · have e1 : WhittakerRays.act (Finsupp.single 1 1) F = F := by
          funext g; rw [act_eq_linearCombination, Finsupp.linearCombination_single]; simp
        rw [e1]
        exact ⟨hI, hL, fun g ⟨l, hl, _⟩ => absurd l.isLt (by omega)⟩
    | succ d ih =>
      intro hd
      obtain ⟨m₁, t₁, ε₁, ht₁, hε₁, hU₁, hS₁, h₁⟩ := ih (by omega)
      obtain ⟨m₂, t₂, ε₂, ht₂, hε₂, hU₂, hS₂, h₂⟩ := hcs1 k v n (n + 1 - (d + 1)) χ ρ t₁ ε₁ hχ (by omega) (by omega) ht₁ hε₁
      refine ⟨conv m₂ m₁, t₂, ε₂, ht₂, hε₂, fun z hz => ?_, ?_, fun F hI hL => ?_⟩
      · obtain ⟨y, hy, x, hx, rfl⟩ := convSupp m₂ m₁ z hz
        exact hUm y x (hU₂ y hy).1 (hU₁ x hx)
      · have e1 : ((conv m₂ m₁).sum fun y c => c * χ (sup 0 y)) = WhittakerRays.act (conv m₂ m₁) (fun y => χ (sup 0 y)) 1 := by
          unfold WhittakerRays.act; simp only [one_mul]
        rw [e1, actConv']
        unfold WhittakerRays.act
        simp only [one_mul]
        have e2 : ∀ y ∈ m₂.support, (m₁.sum fun x c => c * χ (sup 0 (y * x))) = χ (sup 0 y) := by
          intro y hy
          have : (m₁.sum fun x c => c * χ (sup 0 (y * x))) = m₁.sum fun x c => χ (sup 0 y) * (c * χ (sup 0 x)) :=
            Finsupp.sum_congr fun x hx => by rw [M.sup 0 y x (hU₂ y hy).1 (hU₁ x hx), hχ.add]; ring
          rw [this, ← Finsupp.mul_sum, hS₁, mul_one]
        have e4 : (m₂.sum fun y c => c * m₁.sum fun x c' => c' * χ (sup 0 (y * x))) = m₂.sum fun y c => c * χ (sup 0 y) :=
          Finsupp.sum_congr fun y hy => by rw [e2 y hy]
        rw [e4]
        exact hS₂
      · obtain ⟨i1, l1, v1⟩ := h₁ F hI hL
        have e3 : n + 1 - (d + 1) + 1 = n + 1 - d := by omega
        rw [actConv']
        obtain ⟨l2, v2⟩ := h₂ _ i1 l1 (by rw [e3]; exact v1)
        exact ⟨invAct m₂ _ i1, l2, v2⟩
  obtain ⟨m, t', ε', a1, a2, a3, a4, a5⟩ := key n le_rfl
  refine ⟨m, t', ε', a1, a2, a3, a4, fun F hI hL => ?_⟩
  have := a5 F hI hL
  rwa [show n + 1 - n = 1 by omega] at this

end GeneralLinearForms.Proofs₂.ConvolutionSupport₃
