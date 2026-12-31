import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.WeightBound.WeightSum
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.WeightBound.Filtration
noncomputable section
open Classical
namespace PadicSections.G.LtL_Bd_C
open PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels PadicSections.G.LtL_Bd_F

variable {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R : Type} [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R)
variable {M I : Type} [AddCommGroup M] [Module ℚ_[l] M] [Fintype I] (w : I → M →+ R)

theorem stab (hr : ∀ i x, w i x ∈ P.Φ.range) (hli : P.PeriodsIndependent w) : ∃ N, PowerFiltration₃ P w N = ⊥ := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ m, Module.finrank k.1 (PowerFiltration₃ P w N) ≤ Module.finrank k.1 (PowerFiltration₃ P w m) := by
    let S : Set ℕ := Set.range fun m => Module.finrank k.1 (PowerFiltration₃ P w m)
    have hS : S.Nonempty := ⟨_, 0, rfl⟩
    obtain ⟨N, hN⟩ := Nat.sInf_mem hS
    refine ⟨N, fun m => ?_⟩
    have hN' : Module.finrank k.1 (PowerFiltration₃ P w N) = sInf S := hN
    rw [hN']
    exact Nat.sInf_le ⟨m, rfl⟩
  refine ⟨N, ?_⟩
  have heq : ∀ m, N ≤ m → PowerFiltration₃ P w m = PowerFiltration₃ P w N := fun m hm =>
    Submodule.eq_of_le_of_finrank_le (Fs_anti P w hm) (hN m)
  rw [eq_bot_iff]
  intro c hc
  rw [Submodule.mem_bot]
  apply Fs_inter P w hr hli
  intro s
  rcases le_total s N with h | h
  · exact Fs_anti P w h hc
  · rw [heq s h]
    exact hc

def dd (s : ℕ) : ℕ := Module.finrank k.1 (LinearMap.range (lam P w s))

theorem fr_step (s : ℕ) : Module.finrank k.1 (PowerFiltration₃ P w s) = dd P w s + Module.finrank k.1 (PowerFiltration₃ P w (s + 1)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (lam P w s)
  have hk : Module.finrank k.1 (LinearMap.ker (lam P w s)) = Module.finrank k.1 (PowerFiltration₃ P w (s + 1)) := by
    have : LinearMap.ker (lam P w s) = (PowerFiltration₃ P w (s + 1)).comap (PowerFiltration₃ P w s).subtype := by
      ext c
      simp [LinearMap.mem_ker, lam_zero_iff]
    rw [this]
    exact (Submodule.comapSubtypeEquivOfLe (Fs_anti P w (Nat.le_succ s))).finrank_eq
  rw [hk] at h
  unfold dd
  omega

theorem tel (N : ℕ) (hN : PowerFiltration₃ P w N = ⊥) : ∀ m t, t + m = N →
    Module.finrank k.1 (PowerFiltration₃ P w t) = ∑ j ∈ Finset.range m, dd P w (t + j) := by
  intro m
  induction m with
  | zero =>
    intro t ht
    simp only [add_zero] at ht
    subst ht
    rw [hN]
    simp
  | succ m ih =>
    intro t ht
    rw [fr_step, ih (t + 1) (by omega), Finset.sum_range_succ', add_zero, add_comm (dd P w t)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [add_assoc, add_comm 1 j]
