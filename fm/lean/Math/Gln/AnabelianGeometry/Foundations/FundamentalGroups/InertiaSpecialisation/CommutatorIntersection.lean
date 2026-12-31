import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.GroupCriterion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.OpenKernels
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.InertiaGeneratorValues
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G

open B GenusZeroSpecialisation HR ChainFixerTower

namespace InertiaCommutatorIntersection

variable {k : Type} [Field k] [IsAlgClosed k]

theorem exists_kummerCharacter₂ {l n : ℕ} [Fact l.Prime] (hl0 : (l : k) ≠ 0) (hn : 3 ≤ n)
    (a : Fin n → Option k) (ha : PtNorm a) (z : ℕ → k) (hz : twRoots k l z) (c : k)
    (hc : ∃ j, a j = some c) :
    ∃ r : ℕ → MarkedLineTower l a, r 0 = tM l a - cM l a c ∧ (∀ m, r (m + 1) ^ l = r m) ∧ (∀ m, r m ≠ 0) ∧
      ∃ ch : MarkedLineGaloisGroup l a →* Multiplicative ℤ_[l], ∀ (σ : MarkedLineGaloisGroup l a) m, σ (r m) =
        cM l a (z m ^ (PadicInt.toZModPow m (Multiplicative.toAdd (ch σ))).val) * r m := by
  obtain ⟨r, hr00, hrs, hr0⟩ := exists_compatible_roots_coordinate_sub_cusp hl0 hn a ha z hz c hc
  have hζ : ∀ m, IsPrimitiveRoot (cM l a (z m)) (l ^ m) := fun m =>
    (hz m).1.map_of_injective (f := (algebraMap (RatFunc k) (MarkedLineTower l a)).comp (algebraMap k _))
      (RingHom.injective _)
  have hζs : ∀ m, cM l a (z (m + 1)) ^ l = cM l a (z m) := fun m => by
    simp only [cM, ← map_pow, (hz m).2]
  have hζR : ∀ m, ∃ d : RatFunc k, algebraMap (RatFunc k) (MarkedLineTower l a) d = cM l a (z m) :=
    fun m => ⟨_, rfl⟩
  have hrR : ∃ d : RatFunc k, algebraMap (RatFunc k) (MarkedLineTower l a) d = r 0 :=
    ⟨_, (hr00.trans (tM_sub_cM_eq_algebraMap_X_sub a c)).symm⟩
  refine ⟨r, hr00, hrs, hr0,
    PadicKummerCharacter.kummerCharHom (fun m => cM l a (z m)) hζ hζs hζR r hr0 hrs hrR, fun σ m => ?_⟩
  rw [PadicKummerCharacter.kummerCharHom_spec _ hζ hζs hζR r hr0 hrs hrR σ m]
  simp only [cM, map_pow]

theorem eq_one {l n : ℕ} [Fact l.Prime] (hl0 : (l : k) ≠ 0) (a : Fin n → Option k)
    (z : ℕ → k) (hz : twRoots k l z) (r : ℕ → MarkedLineTower l a) (hr0 : ∀ m, r m ≠ 0)
    (ch : MarkedLineGaloisGroup l a →* Multiplicative ℤ_[l])
    (hrel : ∀ (σ : MarkedLineGaloisGroup l a) m, σ (r m) =
      cM l a (z m ^ (PadicInt.toZModPow m (Multiplicative.toAdd (ch σ))).val) * r m)
    (si : MarkedLineGaloisGroup l a) (hu : IsUnit (Multiplicative.toAdd (ch si))) (x : MarkedLineGaloisGroup l a)
    (hx : x ∈ (Subgroup.zpowers si).topologicalClosure)
    (hxc : x ∈ (commutator (MarkedLineGaloisGroup l a)).topologicalClosure) : x = 1 := by
  have hker : ∀ m, IsOpen ((ProcyclicPadicCharacters.characterModPow ch m).ker : Set (MarkedLineGaloisGroup l a)) :=
    isOpen_ker_kummerCharacter_modPow a z hz r hr0 ch hrel
  refine ProcyclicPadicCharacters.inj ch hker hu (fun g hg => exists_open_subgroup_notMem_pow_mem (Fact.out) hl0 a si g hg) hx ?_
  apply PadicInt.ext_of_toZModPow.mp
  intro m
  have hcl : (commutator (MarkedLineGaloisGroup l a)).topologicalClosure ≤ (ProcyclicPadicCharacters.characterModPow ch m).ker :=
    Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker _)
      (Subgroup.isClosed_of_isOpen _ (hker m))
  have h1 := hcl hxc
  rw [MonoidHom.mem_ker] at h1
  rw [map_zero, ← ProcyclicPadicCharacters.characterModPow_apply, h1]
  rfl

end InertiaCommutatorIntersection

open InertiaCommutatorIntersection in
theorem inertiaClosedDisjointCommutator_holds : InertiaClosedDisjointCommutator := by
  intro k _ p l n a hy i Wb hWb
  obtain ⟨hk, hp, hch, hfin, hl, hpl, hn, ha⟩ := hy
  have := hk
  have := hch
  haveI : Fact l.Prime := ⟨hl⟩
  have hl0 : (l : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  have hb := towerBase_ratFunc (k' := k) l hl hl0
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ (k := k) l hl hl0
  obtain ⟨⟨si, hsi, -⟩, hgen⟩ :=
    canonical_inertia_generators k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a) hb z hz Wb
  have hst : twStab Wb = (Subgroup.zpowers si).topologicalClosure := hgen si hsi
  refine ⟨?_, ?_⟩
  · rw [hst]; exact Subgroup.isClosed_topologicalClosure _
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  rw [Subgroup.mem_inf, hst] at hx
  cases hai : a i with
  | none =>
    have h0 : 0 < n := by omega
    obtain ⟨r, hr00, hrs, hr0, ch, hrel⟩ :=
      exists_kummerCharacter₂ hl0 hn a ha z hz 0 ⟨⟨0, h0⟩, (ha.2 ⟨0, h0⟩).1 rfl⟩
    have hv := kummerCharacter_inertiaGenerator_infty a z hz 0 r hr0 hrs hr00 ch hrel i hai Wb hWb si hsi
    have hu : IsUnit (Multiplicative.toAdd (ch si)) := by rw [hv]; exact isUnit_one.neg
    exact eq_one hl0 a z hz r hr0 ch hrel si hu x hx.1 hx.2
  | some ci =>
    obtain ⟨r, hr00, hrs, hr0, ch, hrel⟩ := exists_kummerCharacter₂ hl0 hn a ha z hz ci ⟨i, hai⟩
    have hv := kummerCharacter_inertiaGenerator_finite a ha z hz i ci hai r hr0 hrs hr00 ch hrel i ci hai Wb hWb si hsi
    have hu : IsUnit (Multiplicative.toAdd (ch si)) := by rw [hv, if_pos rfl]; exact isUnit_one
    exact eq_one hl0 a z hz r hr0 ch hrel si hu x hx.1 hx.2

end G
end PadicSections
