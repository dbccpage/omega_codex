import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.InertiaGeneratorLemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.ProcyclicCharacters
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.KrullHausdorff

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

variable {k' : Type} [Field k'] [IsAlgClosed k']

omit [IsAlgClosed k'] in
theorem isOpen_ker_kummerCharacter_modPow {l n : ℕ} [Fact l.Prime] (a : Fin n → Option k') (z : ℕ → k')
    (hz : twRoots k' l z) (r : ℕ → MarkedLineTower l a) (hr0 : ∀ m, r m ≠ 0)
    (ch : MarkedLineGaloisGroup l a →* Multiplicative ℤ_[l])
    (hrel : ∀ (σ : MarkedLineGaloisGroup l a) m, σ (r m) =
      cM l a (z m ^ (PadicInt.toZModPow m (Multiplicative.toAdd (ch σ))).val) * r m) (m : ℕ) :
    IsOpen ((ProcyclicPadicCharacters.characterModPow ch m).ker : Set (MarkedLineGaloisGroup l a)) := by
  refine Subgroup.isOpen_mono (H₁ := MulAction.stabilizer (MarkedLineGaloisGroup l a) (r m)) ?_
    (stabilizer_isOpen_of_isIntegral (r m))
  intro σ hσ
  have hσ' : σ (r m) = r m := hσ
  rw [MonoidHom.mem_ker]
  have h1 := hrel σ m
  rw [hσ'] at h1
  have h2 : cM l a (z m ^ (PadicInt.toZModPow m (Multiplicative.toAdd (ch σ))).val) = 1 := by
    have := mul_right_cancel₀ (hr0 m) (h1.symm.trans (one_mul (r m)).symm)
    exact this
  have h3 : z m ^ (PadicInt.toZModPow m (Multiplicative.toAdd (ch σ))).val = 1 := by
    have hinj : Function.Injective (cM l a) := fun x y hxy =>
      ((algebraMap (RatFunc k') (MarkedLineTower l a)).comp (algebraMap k' _)).injective hxy
    apply hinj
    rw [h2]
    simp [cM]
  rw [(hz m).1.pow_eq_one_iff_dvd] at h3
  have h4 : PadicInt.toZModPow m (Multiplicative.toAdd (ch σ)) = 0 := by
    obtain ⟨q, hq⟩ := h3
    rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow m (Multiplicative.toAdd (ch σ))), hq,
      Nat.cast_mul, ZMod.natCast_self, zero_mul]
  show Multiplicative.ofAdd (PadicInt.toZModPow m (Multiplicative.toAdd (ch σ))) = 1
  rw [h4]
  rfl

theorem exists_open_normal_subset_pow_mem {l n : ℕ} (hl : l.Prime) (hl0 : (l : k') ≠ 0) (a : Fin n → Option k')
    (si : MarkedLineGaloisGroup l a) (U : Set (MarkedLineGaloisGroup l a)) (hU : IsOpen U) (h1 : (1 : MarkedLineGaloisGroup l a) ∈ U) :
    ∃ N : Subgroup (MarkedLineGaloisGroup l a), N.Normal ∧ IsOpen (N : Set (MarkedLineGaloisGroup l a)) ∧ (N : Set (MarkedLineGaloisGroup l a)) ⊆ U ∧
      ∃ e : ℕ, si ^ (l ^ e) ∈ N := by
  have hb := towerBase_ratFunc (k' := k') l hl hl0
  obtain ⟨-, hc, ht, hidx⟩ := galois_towerGroup_isProL k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a) hb
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
  have hn : H.toSubgroup.Normal := H.isNormal'
  obtain ⟨e, he⟩ := hidx H.toSubgroup hn H.isOpen'
  refine ⟨H.toSubgroup, hn, H.isOpen', hH, e, ?_⟩
  rw [← he]
  exact H.toSubgroup.pow_index_mem si

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_open_subgroup_notMem_pow_mem {l n : ℕ} (hl : l.Prime) (hl0 : (l : k') ≠ 0) (a : Fin n → Option k')
    (si : MarkedLineGaloisGroup l a) (g : MarkedLineGaloisGroup l a) (hg : g ≠ 1) :
    ∃ N : Subgroup (MarkedLineGaloisGroup l a), IsOpen (N : Set (MarkedLineGaloisGroup l a)) ∧ g ∉ N ∧ ∃ e : ℕ, si ^ (l ^ e) ∈ N := by
  have : T2Space (MarkedLineGaloisGroup l a) :=
    t2Space_tower_galois_group k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a) inferInstance
  obtain ⟨N, -, hNo, hNU, e, he⟩ := exists_open_normal_subset_pow_mem hl hl0 a si ({g}ᶜ) isClosed_singleton.isOpen_compl
    (by simpa using hg.symm)
  exact ⟨N, hNo, fun hgN => hNU hgN rfl, e, he⟩

end HR
end G
end PadicSections
