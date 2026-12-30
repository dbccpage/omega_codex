import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.LAdicLimit

noncomputable section

namespace PadicSections
namespace G
namespace PadicLimitCharacter

open AdicLimitOfResidues

variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G]

def Compat (δ : (c : ℕ) → G →* Multiplicative (ZMod (l ^ (c + 1)))) : Prop :=
  ∀ c σ, ZMod.castHom (pow_dvd_pow l (Nat.le_succ (c + 1))) (ZMod (l ^ (c + 1)))
    (Multiplicative.toAdd (δ (c + 1) σ)) = Multiplicative.toAdd (δ c σ)

def compatibleCharacterLimitValue (δ : (c : ℕ) → G →* Multiplicative (ZMod (l ^ (c + 1)))) (hδ : Compat δ) (σ : G) : ℤ_[l] :=
  seqLim l (fun c => Multiplicative.toAdd (δ c σ)) (fun c => hδ c σ)

theorem toZModPow_compatibleCharacterLimitValue (δ : (c : ℕ) → G →* Multiplicative (ZMod (l ^ (c + 1)))) (hδ : Compat δ)
    (σ : G) (c : ℕ) : PadicInt.toZModPow (c + 1) (compatibleCharacterLimitValue δ hδ σ) = Multiplicative.toAdd (δ c σ) :=
  toZModPow_seqLim l _ _ c

def lim (δ : (c : ℕ) → G →* Multiplicative (ZMod (l ^ (c + 1)))) (hδ : Compat δ) :
    G →* Multiplicative ℤ_[l] where
  toFun σ := Multiplicative.ofAdd (compatibleCharacterLimitValue δ hδ σ)
  map_one' := by
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
    congr 1
    refine eq_of_toZModPow_succ l fun c => ?_
    rw [toZModPow_compatibleCharacterLimitValue, map_one, map_zero]
    rfl
  map_mul' σ τ := by
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
    congr 1
    refine eq_of_toZModPow_succ l fun c => ?_
    simp only [toAdd_ofAdd, map_add, toZModPow_compatibleCharacterLimitValue, map_mul]
    rfl

theorem lim_spec (δ : (c : ℕ) → G →* Multiplicative (ZMod (l ^ (c + 1)))) (hδ : Compat δ)
    (σ : G) (c : ℕ) :
    PadicInt.toZModPow (c + 1) (Multiplicative.toAdd (lim δ hδ σ)) = Multiplicative.toAdd (δ c σ) :=
  toZModPow_compatibleCharacterLimitValue δ hδ σ c

theorem lim_cont [TopologicalSpace G] (δ : (c : ℕ) → G →* Multiplicative (ZMod (l ^ (c + 1))))
    (hδ : Compat δ) (hc : ∀ c, Continuous (δ c)) : Continuous (lim δ hδ) := by
  have hg : Continuous (compatibleCharacterLimitValue δ hδ) := by
    refine continuous_iff_continuousAt.2 fun σ0 => ?_
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt l hε
    have hU : IsOpen {σ : G | δ k σ = δ k σ0} :=
      (isOpen_discrete {δ k σ0}).preimage (hc k)
    filter_upwards [hU.mem_nhds rfl] with σ hσ
    rw [dist_eq_norm]
    have hm : compatibleCharacterLimitValue δ hδ σ - compatibleCharacterLimitValue δ hδ σ0 ∈ Ideal.span {(l : ℤ_[l]) ^ (k + 1)} := by
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, toZModPow_compatibleCharacterLimitValue, toZModPow_compatibleCharacterLimitValue]
      rw [show δ k σ = δ k σ0 from hσ, sub_self]
    have h1 := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 hm
    refine lt_of_le_of_lt (h1.trans ?_) hk
    exact zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt.le) (by omega)
  exact continuous_ofAdd.comp hg

end PadicLimitCharacter
end G
end PadicSections
