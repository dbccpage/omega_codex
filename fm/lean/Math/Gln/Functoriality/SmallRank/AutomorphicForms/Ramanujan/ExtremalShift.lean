import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Gln.Functoriality.SmallRank.LFunctions.NonVanishing.AsaiFactor
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.AsaiFactorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U NormalisedDualForm sa sa_spec unitaryNormalisation_unitary f_eq)
variable {k : Fld} [NumberField k]
theorem sh_main (I : In) {B Y Z : Isob k} (uY : AutomorphicTensorProduct.Unit Y) (uZ : AutomorphicTensorProduct.Unit Z) (δ : ℝ) (ρ : CF k) (mρ : ρ ∈ B)
    (hmin : ∀ ρ' ∈ B, yy ρ ≤ yy ρ') (A : AutomorphicTensorProduct.Pl k → Multiset ℂ) (n : ℝ) (n0 : 0 ≤ n)
    (G : ∀ᶠ v in cofinite, SphI Y v ∧ SphI Z v ∧ (∀ π ∈ B, ((uu π).loc v).Sph) ∧
      (∀ a ∈ A v, ‖a‖ ≤ SymplecticTransfer.qv v ^ δ) ∧ ((A v).card : ℝ) ≤ n ∧
      (∀ m, ‖pw (tens (satI B v) (satI {NormalisedDualForm ρ} v)) m‖ = ‖pw (A v) m‖ * ‖pw (satI Y v) m‖ * ‖pw (satI Z v) m‖) ∧
      ∀ w ∈ tens (satI B v) (satI {NormalisedDualForm ρ} v), ‖w‖ < SymplecticTransfer.qv v ^ (1 + δ)) : -yy ρ ≤ δ := by
  by_contra hlt
  push Not at hlt
  have fin := Filter.eventually_cofinite.1 G
  let S : Finset (AutomorphicTensorProduct.Pl k) := fin.toFinset
  have hS : ∀ v ∉ S, SphI Y v ∧ SphI Z v ∧ (∀ π ∈ B, ((uu π).loc v).Sph) ∧
      (∀ a ∈ A v, ‖a‖ ≤ SymplecticTransfer.qv v ^ δ) ∧ ((A v).card : ℝ) ≤ n ∧
      (∀ m, ‖pw (tens (satI B v) (satI {NormalisedDualForm ρ} v)) m‖ = ‖pw (A v) m‖ * ‖pw (satI Y v) m‖ * ‖pw (satI Z v) m‖) ∧
      ∀ w ∈ tens (satI B v) (satI {NormalisedDualForm ρ} v), ‖w‖ < SymplecticTransfer.qv v ^ (1 + δ) := fun v hv => by
    by_contra h
    exact hv (fin.mem_toFinset.2 h)
  obtain ⟨C, hC⟩ := tri_bd I uY uZ S (fun v => tens (satI B v) (satI {NormalisedDualForm ρ} v)) A n δ n0
    (fun v hv => ⟨(hS v hv).1, (hS v hv).2.1, (hS v hv).2.2.2.1, (hS v hv).2.2.2.2.1, (hS v hv).2.2.2.2.2.1,
      (hS v hv).2.2.2.2.2.2⟩) ((1 + δ + (1 - yy ρ)) / 2) (by linarith)
  exact eulerProduct_unbounded_of_min_shift I B ρ mρ hmin S (fun v hv => (hS v hv).2.2.1) C fun s hs L hL => hC s (by linarith) L hL
theorem mem3 {a b c : Multiset ℂ} {w : ℂ} (h : w ∈ tens (tens a b) c) : ∃ α ∈ a, ∃ β ∈ b, ∃ γ ∈ c, w = α * β * γ := by
  obtain ⟨t, ht, h2⟩ := Multiset.mem_bind.1 h
  obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.1 h2
  obtain ⟨α, hα, h3⟩ := Multiset.mem_bind.1 ht
  obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 h3
  exact ⟨α, hα, β, hβ, γ, hγ, rfl⟩
theorem unitary_singleton_unitaryDual (ρ : CF k) : AutomorphicTensorProduct.Unit ({NormalisedDualForm ρ} : Isob k) := fun π h => by
  rw [Multiset.mem_singleton.1 h]
  exact (unitaryNormalisation_unitary ρ).dual
theorem spherical_unitaryDual (I : In) (ρ : CF k) (v : AutomorphicTensorProduct.Pl k) (h : ((uu ρ).loc v).Sph) : SphI {NormalisedDualForm ρ} v := fun π m => by
  rw [Multiset.mem_singleton.1 m]
  exact (BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp _ ρ.2 (unitaryNormalisation_unitary _) v h).1
theorem norm_satake_unitaryDual_le (I : In) (ρ : CF k) (v : AutomorphicTensorProduct.Pl k) (δ : ℝ) (h : ((uu ρ).loc v).Sph) (b : Bd {U ρ} v δ) :
    ∀ a ∈ satI {NormalisedDualForm ρ} v, ‖a‖ ≤ SymplecticTransfer.qv v ^ δ := fun a ha => by
  rw [satake_singleton_unitaryDual, (BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp _ ρ.2 (unitaryNormalisation_unitary _) v h).2, ← BaseChangeAndInduction.UnitarityOfLifts.sat_conj I.exp _ ρ.2 (unitaryNormalisation_unitary _) v h] at ha
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 ha
  rw [Complex.norm_conj]
  exact b c (by simpa [satI, U] using hc)
end CyclicBaseChange.AsaiFactorProduct
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange AsaiFactorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U NormalisedDualForm sa sa_spec unitaryNormalisation_unitary f_eq)
set_option maxHeartbeats 1000000 in
theorem sh0 (I : AutomorphicTensorProduct.In) : ExtremalShiftBound := by
  intro k _ X Z B δ uX uZ W _ ρ mρ hmin hb
  have hG := I.glob
  have gB : ∀ᶠ w in cofinite, ∀ π ∈ B, ((uu π).loc w).Sph := by
    have := (Filter.eventually_all_finset B.toFinset).2 fun π _ => BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG (U π)
    exact this.mono fun w hw π hπ => hw π (Multiset.mem_toFinset.2 hπ)
  have gI : ∀ Y : Isob k, ∀ᶠ w in cofinite, SphI Y w := fun Y => by
    have := (Filter.eventually_all_finset Y.toFinset).2 fun π _ => BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG π
    exact this.mono fun w hw π hπ => hw π (Multiset.mem_toFinset.2 hπ)
  have G := W.and ((gI X).and ((gI Z).and gB))
  have uT := unitary_singleton_unitaryDual ρ
  have P : ∀ v, satI B v = tens (satI X v) (satI Z v) → ∀ m,
      pw (tens (satI B v) (satI {NormalisedDualForm ρ} v)) m = pw (satI X v) m * pw (satI Z v) m * pw (satI {NormalisedDualForm ρ} v) m := fun v e m => by
    rw [e, powerSum_tensor₂, powerSum_tensor₂]
  have ln : ∀ {Y : Isob k} {v}, AutomorphicTensorProduct.Unit Y → SphI Y v → ∀ a ∈ satI Y v, ‖a‖ ^ 2 < SymplecticTransfer.qv v := fun u s => satake_normSq_lt I u s
  have q1 := fun v : AutomorphicTensorProduct.Pl k => one_lt_q v
  rcases hb with hb | hb | hb
  · refine sh_main I uZ uT δ ρ mρ hmin (satI X) (rank X) (by positivity) ((G.and hb).mono ?_)
    rintro v ⟨⟨e, sX, sZ, sB⟩, b⟩
    have sT := spherical_unitaryDual I ρ v (sB ρ mρ)
    refine ⟨sZ, sT, sB, b, by rw [card_isobaricSatake_of_spherical I sX], fun m => ?_, fun w hw => ?_⟩
    · rw [P v e, norm_mul, norm_mul]
    · rw [e] at hw
      obtain ⟨α, hα, β, hβ, γ, hγ, rfl⟩ := mem3 hw
      exact elem _ δ (q1 v) _ _ _ (b α hα) (ln uZ sZ β hβ) (ln uT sT γ hγ)
  · refine sh_main I uX uT δ ρ mρ hmin (satI Z) (rank Z) (by positivity) ((G.and hb).mono ?_)
    rintro v ⟨⟨e, sX, sZ, sB⟩, b⟩
    have sT := spherical_unitaryDual I ρ v (sB ρ mρ)
    refine ⟨sX, sT, sB, b, by rw [card_isobaricSatake_of_spherical I sZ], fun m => ?_, fun w hw => ?_⟩
    · rw [P v e, norm_mul, norm_mul]; ring
    · rw [e] at hw
      obtain ⟨α, hα, β, hβ, γ, hγ, rfl⟩ := mem3 hw
      rw [mul_comm α β]
      exact elem _ δ (q1 v) _ _ _ (b β hβ) (ln uX sX α hα) (ln uT sT γ hγ)
  · refine sh_main I uX uZ δ ρ mρ hmin (satI {NormalisedDualForm ρ}) (rank ({NormalisedDualForm ρ} : Isob k)) (by positivity) ((G.and hb).mono ?_)
    rintro v ⟨⟨e, sX, sZ, sB⟩, b⟩
    have sT := spherical_unitaryDual I ρ v (sB ρ mρ)
    have b' := norm_satake_unitaryDual_le I ρ v δ (sB ρ mρ) b
    refine ⟨sX, sZ, sB, b', by rw [card_isobaricSatake_of_spherical I sT], fun m => ?_, fun w hw => ?_⟩
    · rw [P v e, norm_mul, norm_mul]; ring
    · rw [e] at hw
      obtain ⟨α, hα, β, hβ, γ, hγ, rfl⟩ := mem3 hw
      rw [show α * β * γ = γ * α * β by ring]
      exact elem _ δ (q1 v) _ _ _ (b' γ hγ) (ln uX sX α hα) (ln uZ sZ β hβ)
end CyclicBaseChange
