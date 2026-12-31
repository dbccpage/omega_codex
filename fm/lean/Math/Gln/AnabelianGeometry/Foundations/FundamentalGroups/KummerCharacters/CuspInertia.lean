import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.OpenKernels
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.InertiaGeneratorValues
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

variable {k' : Type} [Field k'] [IsAlgClosed k']

theorem character_ne_zero_and_isUnit_iff_generates {l n : ℕ} [Fact l.Prime] (hl0 : (l : k') ≠ 0) (a : Fin n → Option k')
    (ψ : MarkedLineGaloisGroup l a →* Multiplicative ℤ_[l])
    (hψ : ∀ m, IsOpen ((ProcyclicPadicCharacters.characterModPow ψ m).ker : Set (MarkedLineGaloisGroup l a)))
    (W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a)) (si : MarkedLineGaloisGroup l a)
    (hstab : twStab W = (Subgroup.zpowers si).topologicalClosure)
    (hu : IsUnit (Multiplicative.toAdd (ψ si))) (σ : MarkedLineGaloisGroup l a) (hσ : σ ∈ twStab W) :
    (σ ≠ 1 → Multiplicative.toAdd (ψ σ) ≠ 0) ∧
      (IsUnit (Multiplicative.toAdd (ψ σ)) ↔ (Subgroup.zpowers σ).topologicalClosure = twStab W) := by
  have hl : l.Prime := Fact.out
  have hσc : σ ∈ (Subgroup.zpowers si).topologicalClosure := hstab ▸ hσ
  refine ⟨fun h1 h0 => h1 (ProcyclicPadicCharacters.inj ψ hψ hu (fun g hg => exists_open_subgroup_notMem_pow_mem hl hl0 a si g hg) hσc h0),
    ⟨fun hσu => ?_, fun hgen => ?_⟩⟩
  · have hcl : IsClosed ((twStab W : Subgroup (MarkedLineGaloisGroup l a)) : Set (MarkedLineGaloisGroup l a)) := by
      rw [hstab]; exact Subgroup.isClosed_topologicalClosure _
    apply le_antisymm
    · exact Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 hσ) hcl
    · rw [hstab]
      exact Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2
        (ProcyclicPadicCharacters.gen_of_unit ψ hψ hu (fun U hU h1 => exists_open_normal_subset_pow_mem hl hl0 a si U hU h1) hσc hσu))
        (Subgroup.isClosed_topologicalClosure _)
  · have hsi : si ∈ (Subgroup.zpowers σ).topologicalClosure := by
      rw [hgen, hstab]; exact Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers si)
    exact ProcyclicPadicCharacters.unit_of_gen ψ hψ hu hsi

theorem kummerCharacter_on_cusp_inertia {l n : ℕ} [Fact l.Prime] (hl0 : (l : k') ≠ 0) (hn : 3 ≤ n)
    (a : Fin n → Option k') (ha : PtNorm a) (z : ℕ → k') (hz : twRoots k' l z)
    (c : {i : Fin n // i.1 ≠ 2} → k') (hc : ∀ i, a i.1 = some (c i))
    (r : {i : Fin n // i.1 ≠ 2} → ℕ → MarkedLineTower l a) (hr0 : ∀ i m, r i m ≠ 0)
    (hrs : ∀ i m, r i (m + 1) ^ l = r i m) (hr00 : ∀ i, r i 0 = tM l a - cM l a (c i))
    (ch : {i : Fin n // i.1 ≠ 2} → MarkedLineGaloisGroup l a →* Multiplicative ℤ_[l])
    (hrel : ∀ i (σ : MarkedLineGaloisGroup l a) m, σ (r i m) =
      cM l a (z m ^ (PadicInt.toZModPow m (Multiplicative.toAdd (ch i σ))).val) * r i m)
    (j : Fin n) (W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a))
    (hW : twOverSet k' (RatFunc k') {V | OverPt (a j) V} _ W.1) (σ : MarkedLineGaloisGroup l a)
    (hσ : σ ∈ twStab W) :
    ∃ e : ℤ_[l],
      (∀ i, Multiplicative.toAdd (ch i σ) = if j.1 = 2 ∨ i.1 = j then e else 0) ∧
      (σ ≠ 1 → e ≠ 0) ∧
      (IsUnit e ↔ (Subgroup.zpowers σ).topologicalClosure = twStab W) := by
  have hl : l.Prime := Fact.out
  have hb := towerBase_ratFunc (k' := k') l hl hl0
  obtain ⟨si, hsi, -⟩ := (canonical_inertia_generators k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a) hb z hz W).1
  have hstab := (canonical_inertia_generators k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a) hb z hz W).2 si hsi
  have hσc : σ ∈ (Subgroup.zpowers si).topologicalClosure := hstab ▸ hσ
  have hker : ∀ i m, IsOpen ((ProcyclicPadicCharacters.characterModPow (ch i) m).ker : Set (MarkedLineGaloisGroup l a)) := fun i m =>
    isOpen_ker_kummerCharacter_modPow a z hz (r i) (hr0 i) (ch i) (hrel i) m
  have h2 : a ⟨2, by omega⟩ = none := (ha.2 ⟨2, by omega⟩).2.2 rfl
  cases haj : a j with
  | some cj =>
    have hj2 : j.1 ≠ 2 := fun h => by
      rw [show j = ⟨2, by omega⟩ from Fin.ext h, h2] at haj; cases haj
    set j' : {i : Fin n // i.1 ≠ 2} := ⟨j, hj2⟩
    have hval : ∀ i, Multiplicative.toAdd (ch i si) = if i.1 = j then 1 else 0 := fun i =>
      kummerCharacter_inertiaGenerator_finite a ha z hz i.1 (c i) (hc i) (r i) (hr0 i) (hrs i) (hr00 i) (ch i) (hrel i)
        j cj haj W hW si hsi
    have hu : Multiplicative.toAdd (ch j' si) = 1 := by rw [hval]; simp [j']
    obtain ⟨hne, hunit⟩ := character_ne_zero_and_isUnit_iff_generates hl0 a (ch j') (hker j') W si hstab (by rw [hu]; exact isUnit_one)
      σ hσ
    refine ⟨Multiplicative.toAdd (ch j' σ), fun i => ?_, hne, hunit⟩
    have hr := ProcyclicPadicCharacters.rel (ch i) (ch j') (hker i) (hker j') hσc
    rw [hu, mul_one, hval] at hr
    rw [hr]
    by_cases hij : i.1 = j
    · simp [hij]
    · simp [hij, hj2]
  | none =>
    have hj2 : j.1 = 2 := by
      have := ha.1 (haj.trans h2.symm)
      rw [this]
    set i0 : {i : Fin n // i.1 ≠ 2} := ⟨⟨0, by omega⟩, by simp⟩
    have hval : ∀ i, Multiplicative.toAdd (ch i si) = -1 := fun i =>
      kummerCharacter_inertiaGenerator_infty a z hz (c i) (r i) (hr0 i) (hrs i) (hr00 i) (ch i) (hrel i) j haj W hW si hsi
    obtain ⟨hne, hunit⟩ := character_ne_zero_and_isUnit_iff_generates hl0 a (ch i0) (hker i0) W si hstab
      (by rw [hval]; exact isUnit_one.neg) σ hσ
    refine ⟨Multiplicative.toAdd (ch i0 σ), fun i => ?_, hne, hunit⟩
    have hr := ProcyclicPadicCharacters.rel (ch i) (ch i0) (hker i) (hker i0) hσc
    rw [hval, hval, mul_neg_one, mul_neg_one, neg_inj] at hr
    rw [if_pos (Or.inl hj2), hr]

end HR
end G
end PadicSections
