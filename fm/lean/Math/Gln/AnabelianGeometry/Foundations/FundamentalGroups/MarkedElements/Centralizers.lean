import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedElements.DualCharactersStatement

noncomputable section

namespace PadicSections
namespace G
namespace TypeZeroMarkedElements

open B HR GenusZeroPrimeToP
open Pointwise

theorem mk_eq (l : ℕ) {k' : Type} [Field k'] {n : ℕ} (a : Fin n → Option k') (x : Fin n → HR.MarkedLineGaloisGroup l a)
    (h : MarksAreInertia l a x) : PuncturedLineFrobeniusOrbits.AreInertiaGenerators l a x := by
  intro i
  obtain ⟨W, hW, f, hf⟩ := h i
  refine ⟨ptCuspA_act f⁻¹ W, ?_, ?_⟩
  · obtain ⟨V, hV, hVe⟩ := hW
    exact ⟨V, hV, (CyclicQuotientCountsTransferProof.comap_act f⁻¹ W).trans hVe⟩
  · rw [CyclicQuotientCountsTransferProof.stab_act, hf]
    ext g
    constructor
    · intro hg
      refine ⟨f * g * f⁻¹, ?_, ?_⟩
      · exact ⟨g, hg, rfl⟩
      · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group
    · rintro ⟨h, ⟨g', hg', rfl⟩, rfl⟩
      convert hg' using 1
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, MulAut.smul_def,
        MulDistribMulAction.toMonoidEnd_apply, MulDistribMulAction.toMonoidHom_apply]
      rw [show f⁻¹ * (f * g' * f⁻¹) * f⁻¹⁻¹ = g' by group]; exact Iff.rfl

theorem ce_of_areInertiaGenerators (p : ℕ) {k' : Type} [Field k'] [IsAlgClosed k'] [CharP k' p] (hp : p.Prime) (l n : ℕ)
    (hl : l.Prime) (hlp : l ≠ p) (hn : 3 ≤ n) (b : Fin n → Option k') (hb : HR.PtNorm b)
    (x : Fin n → HR.MarkedLineGaloisGroup l b) (hx : PuncturedLineFrobeniusOrbits.AreInertiaGenerators l b x) : NrLE.Ce x := by
  intro i y hy
  have hy' : y * x i = x i * y :=
    (Subgroup.mem_centralizer_iff.mp hy (x i) rfl).symm
  obtain ⟨W, hWo, hZ⟩ := hx i
  show y ∈ (Subgroup.zpowers (x i)).topologicalClosure
  rw [hZ]
  apply CyclicQuotientCountsTransferProof.mem_stab_of_act
  by_contra hne
  have hov : twOverSet k' (RatFunc k') (HR.ptS b) _ W.1 := by
    obtain ⟨V, hV, hVe⟩ := hWo
    exact ⟨V, ⟨i, hV⟩, hVe⟩
  have hov' : twOverSet k' (RatFunc k') (HR.ptS b) _ (ptCuspA_act y W).1 := by
    obtain ⟨V, hV, hVe⟩ := hov
    exact ⟨V, hV, (CyclicQuotientCountsTransferProof.comap_act y W).trans hVe⟩
  apply GenusZeroUniqueness.cuspStabilizersDistinctCharP_holds k' p l n hp hl hlp hn b hb.1 _ W hov' hov hne
  rw [CyclicQuotientCountsTransferProof.stab_act, ← hZ]
  have descentField1 : (Subgroup.zpowers (x i)).topologicalClosure ≤ Subgroup.centralizer {y} := by
    apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff.mp hh]; exact hy'
    · have : (Subgroup.centralizer {y} : Set (HR.MarkedLineGaloisGroup l b)) = {g | g * y = y * g} := by
        ext g; simp [Subgroup.mem_centralizer_iff, eq_comm]
      rw [this]
      exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  ext g
  constructor
  · rintro ⟨h, hh, rfl⟩
    have := Subgroup.mem_centralizer_iff.mp (descentField1 hh) y rfl
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [this, mul_inv_cancel_right]
    exact hh
  · intro hg
    refine ⟨g, hg, ?_⟩
    have := Subgroup.mem_centralizer_iff.mp (descentField1 hg) y rfl
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [this, mul_inv_cancel_right]

theorem markedElementsHypotheses_of_torsionFree (hK : InertiaDualCharacters) (hT : LowerCentralGradedTorsionFree) : MarkedElementsSatisfyHypotheses := by
  intro l _ n hn p k _ hKO a ha x hmk
  have hKO' := hKO
  obtain ⟨hp, hpl, hch, hac, hfin⟩ := hKO'
  have hl : l.Prime := Fact.out
  have hl0 : (l : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  have hx := mk_eq l a x hmk
  obtain ⟨hc, htd⟩ := compact_totallyDisconnected_towerGroup k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (HR.ptS a)
  have := PuncturedLineFrobeniusOrbits.proL_group_t2Space (k' := k) l n a
  have hpro : ∀ N : Subgroup (HR.MarkedLineGaloisGroup l a), N.Normal → IsOpen (N : Set (HR.MarkedLineGaloisGroup l a)) →
      ∃ e : ℕ, N.index = l ^ e :=
    fun N hN ho => towerGroup_open_normal_index_eq_pow k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (HR.ptS a) hl N hN ho
  let xs : Fin (n - 1) → HR.MarkedLineGaloisGroup l a := fun i => x (Fin.castLE (Nat.sub_le n 1) i)
  have hAb := hK k l n a hl hl0 hn ha x hx
  have Dex : ∀ c : ℕ, ∃ δ : Fin (n - 1) → (HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ (c + 1)))),
      (∀ i, Continuous (δ i)) ∧ ∀ i m : Fin (n - 1),
        δ i (xs m) = Multiplicative.ofAdd (if i = m then (1 : ZMod (l ^ (c + 1))) else 0) :=
    fun c => by
      obtain ⟨δ, h1, h2, -⟩ := (hAb (c + 1) (by omega)).1
      exact ⟨δ, h1, h2⟩
  choose D hDc hDx using Dex
  have huniq : ∀ c : ℕ, ∀ χ χ' : HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ (c + 1))),
      Continuous χ → Continuous χ' → (∀ m, χ (xs m) = χ' (xs m)) → χ = χ' :=
    fun c => (hAb (c + 1) (by omega)).2
  refine ⟨DualCharactersPadicLimit.chF xs D hDc hDx huniq, PuncturedLineFrobeniusOrbits.exists_openNormalSubgroup_notMem l n a, ?_, ?_, ?_, PuncturedLineFrobeniusOrbits.inertiaGenerators_sep l n hl a,
    DualCharactersPadicLimit.chF_isDualCharacterFamily hpro xs D hDc hDx huniq, hT l n hn p k hKO a ha, ?_⟩
  · intro V
    exact hpro V V.isNormal' V.isOpen'
  · by_contra hH
    obtain ⟨χ, hχo, hχ1, hχH⟩ := nrLCoreGenP_top l hpro _ (Subgroup.isClosed_topologicalClosure _) hH
    apply hχ1
    refine huniq 0 χ 1 (ContinuousDualCharacters.cont_of_ker χ hχo) continuous_const (fun m => ?_)
    rw [MonoidHom.one_apply]
    apply hχH
    apply Subgroup.le_topologicalClosure
    exact Subgroup.subset_closure ⟨m, rfl⟩
  · intro i
    exact ce_of_areInertiaGenerators p hp l n hl hpl.symm hn a ha x hx (Fin.castLE (Nat.sub_le n 1) i)
  · intro i V
    obtain ⟨e, he⟩ := hpro V V.isNormal' V.isOpen'
    refine ⟨e, ?_⟩
    rw [← he]
    exact Subgroup.pow_index_mem _ _

end TypeZeroMarkedElements
end G
end PadicSections
