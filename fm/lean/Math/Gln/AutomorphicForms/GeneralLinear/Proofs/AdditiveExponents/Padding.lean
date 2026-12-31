import Gln.AutomorphicForms.GeneralLinear.AdditiveExponents.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExponentPadding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LevelCuts GeneralLinearForms.LevelFunctionalEquation GeneralLinearForms.AdditiveExponents

theorem main : NumberFieldPlaces.St_q1 → ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.IdeleClassCharacterIsCuspForm → ProductsFromTransfers.LebesgueMeasureSelfDual → ArchimedeanConverse.CuspFormArchimedeanListsExist → ArchimedeanConverse.AutomorphicForSumOfParameters → ArchimedeanParameters.RankOneArchimedeanLists → GeneralLinearForms.AdditiveExponents.ExponentsOfRelatedForms → GeneralLinearForms.AdditiveExponents.St_pad := by
  intro _ _ hchf hsdv hagB hes hil1 hilU k _ _ _ _ A S M hAr hDq hUn f a j hPar
  have hc : IsChar (1 : (Ad k)ˣ →* ℂ) := ⟨continuous_const, fun _ => by simp, fun _ => rfl⟩
  obtain ⟨hcu, hsat⟩ := hchf k 1 hc
  let e1 : Form k := ⟨1, one_pos, _, hcu⟩
  have hS1 : ∀ u, Sat u e1.φ {1} := fun u => hsat u 1 fun t j _ => by simp
  obtain ⟨L, hL, hΦ⟩ := hagB k A f S a 0 hAr hPar
  obtain ⟨Φ, hΦ⟩ := hΦ S subset_rfl hDq.1 hUn
  obtain ⟨L1, hL1, hΦ1⟩ := hagB k A e1 S (fun _ => {1}) 0 hAr fun u _ => hS1 u
  obtain ⟨Φ1, hΦ1⟩ := hΦ1 S subset_rfl hDq.1 hUn
  have z1 : ∀ b : Sys k, (fun u => (b u).map (· * ((q u ^ (0 : ℝ) : ℝ) : ℂ))) = b := by intro b; funext u; simp
  have z2 : ∀ L : (k →+* ℂ) → List CharacterEntry, (fun τ => shiftExponents (L τ) (-((0 : ℝ) : ℂ))) = L := by intro L; funext τ; simp [shiftExponents]
  rw [z1, z2] at hΦ hΦ1
  have hI := hil1 k ℝ (k →+* ℂ) A volume e1 (fun _ => (0, 0)) hsdv rfl (fun i t g => by simp [ArchimedeanWhittaker.ch, e1])
  have hex : ∀ τ, ex (L1 τ) = {0} := fun τ => by
    rw [(hilU k A e1 e1 _ L1 τ hI hL1).1 (Eventually.of_forall fun u => ⟨{1}, hS1 u, hS1 u⟩)]; simp [ex]
  refine ⟨L, ?_⟩
  suffices h : ∃ β, ∃ Φ : G k (f.n + j) → ℂ, HasLocalGodementJacquetData A S (fun u => a u + Multiset.replicate j 1) β Φ ∧ ∀ τ, (β τ).length = f.n + j ∧ ex (β τ) = ex (L τ) + Multiset.replicate j 0 by
    obtain ⟨β, Φ, h1, h2⟩ := h
    exact ⟨β, Φ, hL, h1, h2⟩
  induction j with
  | zero => exact ⟨L, Φ, by simpa using hΦ, fun τ => ⟨hL.1 τ, by simp⟩⟩
  | succ j ih =>
    obtain ⟨β, Θ, h1, h2⟩ := ih
    obtain ⟨Θ', h'⟩ := hes k A (f.n + j) 1 S _ _ β L1 Θ Φ1 (by omega) hAr hDq.1 hUn h1 hΦ1
    refine ⟨fun τ => β τ ++ L1 τ, Θ', ?_, fun τ => ⟨?_, ?_⟩⟩
    · have : (fun u => a u + Multiset.replicate (j + 1) (1 : ℂ)) = (fun u => a u + Multiset.replicate j 1) + fun _ => {1} := by
        funext u
        show _ = a u + Multiset.replicate j 1 + {1}
        rw [Multiset.replicate_succ, add_assoc, Multiset.add_comm (Multiset.replicate j 1), Multiset.singleton_add]
      rw [this]; exact h'
    · rw [List.length_append, (h2 τ).1, hL1.1 τ]; rfl
    · have : ex (β τ ++ L1 τ) = ex (β τ) + ex (L1 τ) := by
        unfold ex; rw [← Multiset.coe_add, Multiset.map_add]
      rw [this, (h2 τ).2, hex τ, Multiset.replicate_succ, add_assoc, Multiset.add_comm (Multiset.replicate j 0), Multiset.singleton_add]

end GeneralLinearForms.Proofs₂.ExponentPadding
