import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Abelianization
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AdicCharacters.CompatibleLimit
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AdicCharacters.SeparatingCharacters

noncomputable section

namespace PadicSections
namespace G
namespace DualCharactersPadicLimit

open AdicLimitOfResidues

variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem compat (x : ι → G) (D : (c : ℕ) → ι → (G →* Multiplicative (ZMod (l ^ (c + 1)))))
    (hDc : ∀ c i, Continuous (D c i))
    (hDx : ∀ c i m, D c i (x m) = Multiplicative.ofAdd (if i = m then 1 else 0))
    (huniq : ∀ c, ∀ χ χ' : G →* Multiplicative (ZMod (l ^ (c + 1))), Continuous χ → Continuous χ' →
      (∀ m, χ (x m) = χ' (x m)) → χ = χ') (i : ι) :
    PadicLimitCharacter.Compat (fun c => D c i) := by
  intro c σ
  let castM : Multiplicative (ZMod (l ^ (c + 1 + 1))) →* Multiplicative (ZMod (l ^ (c + 1))) :=
    AddMonoidHom.toMultiplicative
      (ZMod.castHom (pow_dvd_pow l (Nat.le_succ (c + 1))) (ZMod (l ^ (c + 1)))).toAddMonoidHom
  have h := huniq c (castM.comp (D (c + 1) i)) (D c i)
    ((continuous_of_discreteTopology (f := castM)).comp (hDc (c + 1) i)) (hDc c i) (by
      intro m
      rw [MonoidHom.comp_apply, hDx (c + 1) i m, hDx c i m]
      split_ifs
      · exact congrArg Multiplicative.ofAdd
          (map_one (ZMod.castHom (pow_dvd_pow l (Nat.le_succ (c + 1))) (ZMod (l ^ (c + 1)))))
      · exact congrArg Multiplicative.ofAdd
          (map_zero (ZMod.castHom (pow_dvd_pow l (Nat.le_succ (c + 1))) (ZMod (l ^ (c + 1))))))
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h σ)

def chF (x : ι → G) (D : (c : ℕ) → ι → (G →* Multiplicative (ZMod (l ^ (c + 1)))))
    (hDc : ∀ c i, Continuous (D c i))
    (hDx : ∀ c i m, D c i (x m) = Multiplicative.ofAdd (if i = m then 1 else 0))
    (huniq : ∀ c, ∀ χ χ' : G →* Multiplicative (ZMod (l ^ (c + 1))), Continuous χ → Continuous χ' →
      (∀ m, χ (x m) = χ' (x m)) → χ = χ') (i : ι) : G →* Multiplicative ℤ_[l] :=
  PadicLimitCharacter.lim (fun c => D c i) (compat x D hDc hDx huniq i)

theorem toZModPow_chF_eq (x : ι → G) (D : (c : ℕ) → ι → (G →* Multiplicative (ZMod (l ^ (c + 1)))))
    (hDc : ∀ c i, Continuous (D c i))
    (hDx : ∀ c i m, D c i (x m) = Multiplicative.ofAdd (if i = m then 1 else 0))
    (huniq : ∀ c, ∀ χ χ' : G →* Multiplicative (ZMod (l ^ (c + 1))), Continuous χ → Continuous χ' →
      (∀ m, χ (x m) = χ' (x m)) → χ = χ') (i : ι) (σ : G) (c : ℕ) :
    PadicInt.toZModPow (c + 1) (Multiplicative.toAdd (chF x D hDc hDx huniq i σ)) =
      Multiplicative.toAdd (D c i σ) :=
  PadicLimitCharacter.lim_spec _ _ σ c

theorem chF_isDualCharacterFamily [CompactSpace G] [TotallyDisconnectedSpace G]
    (hpro : ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → ∃ a : ℕ, N.index = l ^ a)
    (x : ι → G) (D : (c : ℕ) → ι → (G →* Multiplicative (ZMod (l ^ (c + 1)))))
    (hDc : ∀ c i, Continuous (D c i))
    (hDx : ∀ c i m, D c i (x m) = Multiplicative.ofAdd (if i = m then 1 else 0))
    (huniq : ∀ c, ∀ χ χ' : G →* Multiplicative (ZMod (l ^ (c + 1))), Continuous χ → Continuous χ' →
      (∀ m, χ (x m) = χ' (x m)) → χ = χ') :
    NrLE.IsDualCharacterFamily₂ l x (chF x D hDc hDx huniq) := by
  have hsp := toZModPow_chF_eq x D hDc hDx huniq
  have hcont : ∀ i, Continuous (chF x D hDc hDx huniq i) :=
    fun i => PadicLimitCharacter.lim_cont _ _ (fun c => hDc c i)
  refine ⟨hcont, ?_, ?_⟩
  · intro i m
    refine Multiplicative.toAdd.injective (eq_of_toZModPow_succ l fun c => ?_)
    rw [hsp, hDx c i m]
    by_cases h : i = m
    · simp [h]
    · simp [h]
  · intro y
    constructor
    · intro hy i
      have hcl : IsClosed ((chF x D hDc hDx huniq i).ker : Set G) := by
        have : ((chF x D hDc hDx huniq i).ker : Set G) = chF x D hDc hDx huniq i ⁻¹' {1} := by
          ext; simp
        rw [this]
        exact isClosed_singleton.preimage (hcont i)
      have hle : NrLE.ClosedLowerCentralTerm G 2 ≤ (chF x D hDc hDx huniq i).ker := by
        refine Subgroup.topologicalClosure_minimal _ ?_ hcl
        show (⊤ : Subgroup G).lowerCentralSeries 1 ≤ _
        rw [Subgroup.top_lowerCentralSeries_one]
        exact Abelianization.commutator_subset_ker _
      exact hle hy
    · intro h
      by_contra hy
      obtain ⟨c, f, hfc, hfy⟩ := CharactersSeparateAbelianization.ker_sep hpro y hy
      have hD1 : ∀ k, D c k y = 1 := by
        intro k
        have h1 := hsp k y c
        rw [h k] at h1
        apply Multiplicative.toAdd.injective
        rw [← h1]
        simp
      let P : G →* Multiplicative (ZMod (l ^ (c + 1))) :=
        ∏ k : ι, (D c k) ^ (Multiplicative.toAdd (f (x k))).val
      have hPapp : ∀ σ, P σ = ∏ k : ι, (D c k σ) ^ (Multiplicative.toAdd (f (x k))).val := by
        intro σ
        simp only [P, MonoidHom.finset_prod_apply, MonoidHom.pow_apply]
      have hPo : IsOpen ((⨅ k, (D c k).ker : Subgroup G) : Set G) := by
        rw [Subgroup.coe_iInf]
        refine isOpen_iInter_of_finite fun k => ?_
        have : ((D c k).ker : Set G) = D c k ⁻¹' {1} := by ext; simp
        rw [this]
        exact (isOpen_discrete _).preimage (hDc c k)
      have hPc : Continuous P := by
        refine CharactersSeparateAbelianization.cont_of_open P _ hPo ?_
        intro σ hσ
        rw [Subgroup.mem_iInf] at hσ
        rw [MonoidHom.mem_ker, hPapp]
        refine Finset.prod_eq_one fun k _ => ?_
        rw [hσ k, one_pow]
      have hPf : P = f := by
        refine huniq c P f hPc hfc fun m => ?_
        rw [hPapp, Finset.prod_eq_single m]
        · rw [hDx c m m, if_pos rfl, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
          rfl
        · intro k _ hkm
          rw [hDx c k m, if_neg hkm]
          simp
        · intro hm; exact absurd (Finset.mem_univ m) hm
      apply hfy
      rw [← hPf, hPapp]
      refine Finset.prod_eq_one fun k _ => ?_
      rw [hD1 k, one_pow]

end DualCharactersPadicLimit
end G
end PadicSections
