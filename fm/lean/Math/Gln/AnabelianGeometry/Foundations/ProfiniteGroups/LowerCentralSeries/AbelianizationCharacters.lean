import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Lemmas
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Abelianization

noncomputable section

namespace PadicSections
namespace G
namespace NrLE

section Help5
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem dualCharacter_eq_one_of_mem_zpowersClosure_ne {l : ℕ} [Fact l.Prime] {ι : Type} [DecidableEq ι] {x : ι → G}
    {ch : ι → G →* Multiplicative ℤ_[l]} (hA : IsDualCharacterFamily₂ l x ch) {k m : ι} (hkm : k ≠ m) {z : G}
    (hz : z ∈ ZpowersClosure x m) : ch k z = 1 := by
  have hcl : IsClosed (((ch k).ker : Subgroup G) : Set G) :=
    isClosed_singleton.preimage (hA.1 k)
  have hle : Subgroup.zpowers (x m) ≤ (ch k).ker := by
    rw [Subgroup.zpowers_le, MonoidHom.mem_ker, hA.2.1 k m, if_neg hkm]
  exact Subgroup.topologicalClosure_minimal _ hle hcl hz

theorem exists_mem_zpowersClosure_dualCharacter_eq [CompactSpace G] {l : ℕ} [Fact l.Prime] {ι : Type} [DecidableEq ι]
    {x : ι → G} {ch : ι → G →* Multiplicative ℤ_[l]} (hA : IsDualCharacterFamily₂ l x ch) (i : ι) (t : ℤ_[l]) :
    ∃ z ∈ ZpowersClosure x i, ch i z = Multiplicative.ofAdd t := by
  let ψ : G → ℤ_[l] := fun g => Multiplicative.toAdd (ch i g)
  have hψ : Continuous ψ := hA.1 i
  have hK : IsClosed (ψ '' (ZpowersClosure x i : Set G)) :=
    ((Subgroup.isClosed_topologicalClosure _).isCompact.image hψ).isClosed
  have hr : Set.range (Int.cast : ℤ → ℤ_[l]) ⊆ ψ '' (ZpowersClosure x i : Set G) := by
    rintro _ ⟨n, rfl⟩
    refine ⟨x i ^ n, Subgroup.le_topologicalClosure _ (Subgroup.zpow_mem_zpowers _ _), ?_⟩
    simp [ψ, map_zpow, hA.2.1 i i]
  have ht : t ∈ ψ '' (ZpowersClosure x i : Set G) :=
    closure_minimal hr hK ((PadicInt.denseRange_intCast (p := l)).closure_eq ▸ Set.mem_univ t)
  obtain ⟨z, hz, e⟩ := ht
  exact ⟨z, hz, by rw [← e]; rfl⟩

theorem existsConjugatorAtDepth_two_of_factorization [T2Space G] {ι : Type} {x : ι → G} {i0 : ι} {de : G ≃ₜ* G} {f : ι → G}
    (h : ConjugatorsAgreeModCentralTerm x i0 1 de f) (w : G) (y z : ι → G) (hy : ∀ m, y m ∈ ClosedLowerCentralTerm G 2) (hz : ∀ m, z m ∈ ZpowersClosure x m)
    (hf : ∀ m, f m = w * y m * z m) : ExistsConjugatorAtDepth x i0 2 de := by
  refine ⟨fun m => w * y m, fun m => ?_, fun m => ?_⟩
  · rw [h.1 m, hf m]
    have hc := commute_of_mem_zpowersClosure (hz m)
    calc w * y m * z m * x m * (w * y m * z m)⁻¹
        = w * y m * (z m * x m) * (z m)⁻¹ * (w * y m)⁻¹ := by group
      _ = w * y m * (x m * z m) * (z m)⁻¹ * (w * y m)⁻¹ := by rw [hc]
      _ = w * y m * x m * (w * y m)⁻¹ := by group
  · have := (closedLowerCentralSeries_normal (G := G) 2).conj_mem _
      ((ClosedLowerCentralTerm G 2).mul_mem (hy m) ((ClosedLowerCentralTerm G 2).inv_mem (hy i0))) w
    convert this using 1; group

end Help5

theorem existsConjugatorAtDepth_two_of_dualCharacter_eq : ∀ (l : ℕ) [Fact l.Prime] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] (ι : Type) [Finite ι] [DecidableEq ι]
    (x : ι → G) (i0 : ι) (ch : ι → G →* Multiplicative ℤ_[l]), IsDualCharacterFamily₂ l x ch → (∃ i, i ≠ i0) →
    ∀ (de : G ≃ₜ* G) (f : ι → G), ConjugatorsAgreeModCentralTerm x i0 1 de f →
      (∀ i m m', m ≠ i → m' ≠ i → ch i (f m) = ch i (f m')) → ExistsConjugatorAtDepth x i0 2 de := by
  intro l _ G _ _ _ _ _ ι _ _ x i0 ch hA hne de f h hv
  have pick : ∀ i : ι, ∃ m : ι, m ≠ i := by
    intro i
    obtain ⟨i1, hi1⟩ := hne
    by_cases hi : i = i0
    · exact ⟨i1, hi ▸ hi1⟩
    · exact ⟨i0, Ne.symm hi⟩
  choose p hp using pick
  choose zz hzz hchz using fun i => exists_mem_zpowersClosure_dualCharacter_eq hA i (Multiplicative.toAdd (ch i (f (p i))))
  haveI := Fintype.ofFinite ι
  let w : G := ((Finset.univ : Finset ι).toList.map zz).prod
  have hw : ∀ k, ch k w = ch k (f (p k)) := by
    intro k
    have e : ch k w = ∏ i, ch k (zz i) := by
      simp only [w, map_list_prod, List.map_map]
      exact Finset.prod_map_toList _ _
    rw [e, Finset.prod_eq_single k (fun b _ hb => dualCharacter_eq_one_of_mem_zpowersClosure_ne hA (Ne.symm hb) (hzz b))
      (fun hk => absurd (Finset.mem_univ k) hk), hchz k]
    rfl
  choose zm hzm hchm using fun m => exists_mem_zpowersClosure_dualCharacter_eq hA m (Multiplicative.toAdd (ch m (w⁻¹ * f m)))
  refine existsConjugatorAtDepth_two_of_factorization h w (fun m => w⁻¹ * f m * (zm m)⁻¹) zm (fun m => ?_) hzm (fun m => by group)
  rw [hA.2.2]
  intro k
  by_cases hkm : k = m
  · subst hkm
    rw [map_mul, map_inv, hchm k]
    exact mul_inv_cancel _
  · rw [map_mul, map_inv, dualCharacter_eq_one_of_mem_zpowersClosure_ne hA hkm (hzm m), inv_one, mul_one, map_mul, map_inv, hw k,
      hv k (p k) m (hp k) (Ne.symm hkm), inv_mul_cancel]

theorem dualCharacter_conjugator_ratio_eq_of_inner_twist : ∀ (l : ℕ) [Fact l.Prime] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (ι : Type) [DecidableEq ι] (x : ι → G) (i0 : ι)
    (ch : ι → G →* Multiplicative ℤ_[l]), IsDualCharacterFamily₂ l x ch →
    Ce x → ∀ (de de' : G ≃ₜ* G) (w : G) (f f' : ι → G), (∀ y, de' y = w * de y * w⁻¹) →
      ConjugatorsAgreeModCentralTerm x i0 1 de f → ConjugatorsAgreeModCentralTerm x i0 1 de' f' →
      ∀ i m m', m ≠ i → m' ≠ i → ch i (f' m * (f' m')⁻¹) = ch i (f m * (f m')⁻¹) := by
  intro l _ G _ _ _ ι _ x i0 ch hA hCe de de' w f f' hw h h' i m m' hm hm'
  have hz : ∀ q, (w * f q)⁻¹ * f' q ∈ ZpowersClosure x q := fun q => hCe q (inv_mul_mem_centralizer_of_conj_eq (by
    rw [← h'.1 q, hw, h.1 q]; group))
  have e : ∀ q, f' q = w * f q * ((w * f q)⁻¹ * f' q) := fun q => by group
  rw [e m, e m']
  apply Multiplicative.toAdd.injective
  simp only [map_mul, map_inv, dualCharacter_eq_one_of_mem_zpowersClosure_ne hA (Ne.symm hm) (hz m), dualCharacter_eq_one_of_mem_zpowersClosure_ne hA (Ne.symm hm') (hz m'),
    toAdd_mul, toAdd_inv, toAdd_one]
  abel

end NrLE
end G
end PadicSections
