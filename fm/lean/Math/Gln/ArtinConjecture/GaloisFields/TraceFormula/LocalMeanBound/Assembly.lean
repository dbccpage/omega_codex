import Gln.ArtinConjecture.GaloisFields.MeasureTheory.LocalMean.PairsAbovePlace
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LocalTraceVariables
open ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.L6

theorem localFactor_of_core_roots (hC : LocalFactorMeanBound) (hR : DatumIsPowerSumOfRoots) : LocalMeanContinuationBound := by
  intro hSU hSp hB hPl hA k _ _ k' L K _ _ hS T gc hbase R
  obtain ⟨n₁, K₁, hcore⟩ := hC hSU hSp R
  obtain ⟨N₀, hN₀⟩ := hA k k' L K hS T ⟨0, 0, 0⟩
  refine ⟨max n₁ N₀, max K₁ 0, fun n hn Tw hTw i m m' π ρ hπ hρ => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₀ ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hp1, hp2, -⟩ := hN₀ Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩ hbase hTw (by rw [hTw]; omega)
  have hprob : ∀ v, IsProbabilityMeasure ((W0 T Tw n gc).hμ v) := hp1
  have hinv : ∀ v, ((W0 T Tw n gc).hμ v).IsMulLeftInvariant := hp2
  have hq : ∀ v, 2 ≤ (base T).q v := fun v => (hPl k).1 v
  have hroots := hR hB hPl k k' L K hS T gc hbase
  have hπR : ∀ a, (base T).rank (π a) ≤ R := fun a =>
    le_trans (Finset.single_le_sum (f := fun a => (base T).rank (π a)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)) hπ
  have hρR : ∀ j, (base T).rank (ρ j) ≤ 2 * R := fun j =>
    le_trans (Finset.single_le_sum (f := fun j => (base T).rank (ρ j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) hρ
  have key : ∀ v, ∃ hv : (Fin m → ℂ) × (Fin m' → ℂ) → ℂ, (DifferentiableOn ℂ hv (Uset (th R) m m') ∧
      ∀ z, Reg (th R) 0 z → hv z = LocalFactorMean (W0 T Tw n gc) i v (dz (W0 T Tw n gc) π ρ z)) ∧
      ∀ σ z, 0 ≤ σ → Reg (th R) σ z → ‖hv z - 1‖ ≤ max K₁ 0 * ((base T).q v : ℝ) ^ (-2 - σ) := by
    intro v
    by_cases hvS : v ∈ (W0 T Tw n gc).S
    · refine ⟨fun _ => 1, ⟨differentiableOn_const _, fun z _ =>
        (localMean_eq_one _ hprob i v _ (fun p hp => dz_eq_zero_of_mem_S _ π ρ v hvS z p hp)).symm⟩, fun σ z _ _ => ?_⟩
      simp only [sub_self, norm_zero]
      positivity
    · choose rA hA1 hA2 hA3 using fun a => hroots R (π a) (hπR a) v
      choose rB hB1 hB2 hB3 using fun j => hroots (2 * R) (ρ j) (hρR j) v
      have cA : ∀ s, ∑ a, (rA a s).card ≤ R := fun s => le_trans (Finset.sum_le_sum fun a _ => hA1 a s) hπ
      have cB : ∀ s, ∑ j, (rB j s).card ≤ 2 * R := fun s => le_trans (Finset.sum_le_sum fun j _ => hB1 j s) hρ
      obtain ⟨h, hd, heq, hbd⟩ := hcore n hn1 ((base T).split v) ((W0 T Tw n gc).hμ v) (hprob v) (hinv v)
        ((W0 T Tw n gc).ζ i v) ((base T).q v) (hq v) m m' rA rB cA cB hA2 hB2
      refine ⟨h, ⟨hd, fun z hz => ?_⟩, fun σ z hσ hz => (hbd σ z hσ hz).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
      have hac : ∀ s k, dz (W0 T Tw n gc) π ρ z (mkP v s k) = PLc ((base T).q v) rA rB z s k :=
        shiftedData_eq_localCoefficient (W0 T Tw n gc) π ρ v hvS rA rB (fun a s k => hA3 a (mkP v s k) rfl)
          (fun j s k => hB3 j (mkP v s k) rfl) z
      have hcs := summable_norm_localCoefficient R _ (hq v) rA rB cA cB hA2 hB2 z hz
      have hζ : ‖(((W0 T Tw n gc).ζ i v : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
      have hfun : (fun y => LocalExponentialFactor₂ (W0 T Tw n gc) i v (dz (W0 T Tw n gc) π ρ z) (Pi.mulSingle v y)) =
          LocalFactorOnLocalGroup (W0 T Tw n gc).n _ ((W0 T Tw n gc).ζ i v) (PLc ((base T).q v) rA rB z) :=
        funext (localFactor_mulSingle₂ (W0 T Tw n gc) i v _ _ hac)
      rw [heq z hz, localMean_eq_marginal_integral (W0 T Tw n gc) hprob i v _ (by rw [hfun]; exact continuous_localFactorOnLocalGroup _ _ _ hζ _ hcs), hfun]
      rfl
  choose hfun hfun1 hfun2 using key
  exact ⟨hfun, fun v => hfun1 v, fun v σ z hσ hz => hfun2 v σ z hσ hz⟩

theorem pLoc_of_pLoc2 (h : LocalMeanContinuationBound) : LocalMeanContinuation₂ := by
  intro hSU hSp hB hPl hA k _ _ k' L K _ _ hS T gc hbase R
  obtain ⟨n₀, K₁, hh⟩ := h hSU hSp hB hPl hA k k' L K hS T gc hbase R
  exact ⟨n₀, fun n hn Tw hTw => ⟨K₁, fun i m m' π ρ hπ hρ => hh n hn Tw hTw i m m' π ρ hπ hρ⟩⟩
end ArtinGaloisProofs.LocalTraceVariables

theorem ArtinGaloisProofs.LocalTraceVariables.localFactor_assembly : ArtinGalois.AutomorphicHeckeAnalysis.Lc.LocalMeanOfBoundAndRoots := fun hC hR =>
  ⟨ArtinGaloisProofs.LocalTraceVariables.localFactor_of_core_roots hC hR, ArtinGaloisProofs.LocalTraceVariables.pLoc_of_pLoc2 (ArtinGaloisProofs.LocalTraceVariables.localFactor_of_core_roots hC hR)⟩
