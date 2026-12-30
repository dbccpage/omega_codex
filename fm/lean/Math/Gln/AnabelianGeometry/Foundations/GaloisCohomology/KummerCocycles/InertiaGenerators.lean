import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.CharacterSeparation
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerCocycles.DualCharacters
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AdicCharacters.DualFamily
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProEllQuotient.Generators
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProEllQuotient.Part03
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AdicCharacters.DualCharacterLimit

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open GenusZeroPrimeToP B HR

variable {k' : Type} [Field k'] [IsAlgClosed k']

theorem proL_group_t2Space (l n : ℕ) (b : Fin n → Option k') : T2Space (HR.MarkedLineGaloisGroup l b) := by
  have := twT_isGalois k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (HR.ptS b)
  exact krullTopology_t2

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_openNormalSubgroup_notMem (l n : ℕ) (b : Fin n → Option k') (y : HR.MarkedLineGaloisGroup l b) (hy : y ≠ 1) :
    ∃ V : OpenNormalSubgroup (HR.MarkedLineGaloisGroup l b), y ∉ (V : Subgroup (HR.MarkedLineGaloisGroup l b)) := by
  obtain ⟨hc, htd⟩ := compact_totallyDisconnected_towerGroup k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (HR.ptS b)
  have := proL_group_t2Space l n b
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := y)) (by simpa using (Ne.symm hy))
  exact ⟨V, fun h => hV h rfl⟩

theorem inertiaGenerators_sep (l n : ℕ) (hl : l.Prime) (b : Fin n → Option k') : NrLE.Sep (HR.MarkedLineGaloisGroup l b) := by
  intro s hs
  by_contra h1
  obtain ⟨hc0, htd0⟩ := compact_totallyDisconnected_towerGroup k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (HR.ptS b)
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_notMem l n b s h1
  have := U.isNormal'
  have : Fact l.Prime := ⟨hl⟩
  have hfin : Finite (HR.MarkedLineGaloisGroup l b ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  obtain ⟨c, hc⟩ := towerGroup_open_normal_index_eq_pow k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (HR.ptS b) hl
    U.toSubgroup U.isNormal' U.isOpen
  have hQ : IsPGroup l (HR.MarkedLineGaloisGroup l b ⧸ U.toSubgroup) :=
    IsPGroup.of_card (n := c) (by rw [← Subgroup.index_eq_card]; exact hc)
  have hnil := hQ.isNilpotent
  obtain ⟨m, hm⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hnil
  have hle : Subgroup.lowerCentralSeries (⊤ : Subgroup (HR.MarkedLineGaloisGroup l b)) m ≤ U.toSubgroup := by
    intro x hx
    have hmap : QuotientGroup.mk' U.toSubgroup x ∈
        (Subgroup.lowerCentralSeries (⊤ : Subgroup (HR.MarkedLineGaloisGroup l b)) m).map
          (QuotientGroup.mk' U.toSubgroup) := ⟨x, hx, rfl⟩
    rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective _
      (QuotientGroup.mk'_surjective _), hm] at hmap
    rw [Subgroup.mem_bot] at hmap
    exact (QuotientGroup.eq_one_iff x).1 hmap
  have hcl : NrLE.ClosedLowerCentralTerm (HR.MarkedLineGaloisGroup l b) (m + 1) ≤ U.toSubgroup := by
    unfold NrLE.ClosedLowerCentralTerm
    rw [Nat.add_sub_cancel]
    exact Subgroup.topologicalClosure_minimal _ hle (U.toOpenSubgroup.isClosed)
  exact hU (hcl (hs (m + 1)))

def AreInertiaGenerators (l : ℕ) {n : ℕ} (b : Fin n → Option k') (x : Fin n → HR.MarkedLineGaloisGroup l b) : Prop :=
  ∀ i, ∃ W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (HR.ptS b),
    twOverSet k' (RatFunc k') {V | HR.OverPt (b i) V} _ W.1 ∧
    (Subgroup.zpowers (x i)).topologicalClosure = twStab W

def finiteInertiaGenerators (l : ℕ) {n : ℕ} (b : Fin n → Option k') (x : Fin n → HR.MarkedLineGaloisGroup l b) :
    NrLCoreI n → HR.MarkedLineGaloisGroup l b := fun i => x i.1

theorem finiteInertiaGenerators_generate (l n : ℕ) (hl : l.Prime) (hl0 : (l : k') ≠ 0) (hn : 3 ≤ n)
    (b : Fin n → Option k') (hb : HR.PtNorm b) (x : Fin n → HR.MarkedLineGaloisGroup l b) (hx : AreInertiaGenerators l b x) :
    NrLE.Gen (finiteInertiaGenerators l b x) := by
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨hc, htd⟩ := compact_totallyDisconnected_towerGroup k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (HR.ptS b)
  have := proL_group_t2Space l n b
  by_contra hH
  obtain ⟨χ, hχo, hχ1, hχH⟩ := nrLCoreGenP_top l
    (fun N hN hNo => towerGroup_open_normal_index_eq_pow k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (HR.ptS b) hl N
      hN hNo)
    _ (Subgroup.isClosed_topologicalClosure _) hH
  apply hχ1
  refine (inertiaGeneratorsAbelianization_holds k' l n b hl hl0 hn hb x hx 1 le_rfl).2 χ 1 (ContinuousDualCharacters.cont_of_ker χ hχo)
    continuous_const (fun m hm => ?_)
  rw [MonoidHom.one_apply]
  apply hχH
  apply Subgroup.le_topologicalClosure
  exact Subgroup.subset_closure ⟨⟨m, hm⟩, rfl⟩

theorem ce_finiteInertiaGenerators (p : ℕ) [CharP k' p] (hp : p.Prime) (l n : ℕ) (hl : l.Prime) (hlp : l ≠ p)
    (hn : 3 ≤ n) (b : Fin n → Option k') (hb : HR.PtNorm b) (x : Fin n → HR.MarkedLineGaloisGroup l b)
    (hx : AreInertiaGenerators l b x) : NrLE.Ce (finiteInertiaGenerators l b x) := by
  intro i y hy
  have hy' : y * x i.1 = x i.1 * y :=
    (Subgroup.mem_centralizer_iff.mp hy (x i.1) rfl).symm
  obtain ⟨W, hWo, hZ⟩ := hx i.1
  show y ∈ (Subgroup.zpowers (x i.1)).topologicalClosure
  rw [hZ]
  apply CyclicQuotientCountsTransferProof.mem_stab_of_act
  by_contra hne
  have hov : twOverSet k' (RatFunc k') (HR.ptS b) _ W.1 := by
    obtain ⟨V, hV, hVe⟩ := hWo
    exact ⟨V, ⟨i.1, hV⟩, hVe⟩
  have hov' : twOverSet k' (RatFunc k') (HR.ptS b) _ (ptCuspA_act y W).1 := by
    obtain ⟨V, hV, hVe⟩ := hov
    exact ⟨V, hV, (CyclicQuotientCountsTransferProof.comap_act y W).trans hVe⟩
  apply GenusZeroUniqueness.cuspStabilizersDistinctCharP_holds k' p l n hp hl hlp hn b hb.1 _ W hov' hov hne
  rw [CyclicQuotientCountsTransferProof.stab_act, ← hZ]
  have descentField1 : (Subgroup.zpowers (x i.1)).topologicalClosure ≤ Subgroup.centralizer {y} := by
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

theorem inertiaGenerators_ab (l n : ℕ) (hl : l.Prime) (hl0 : (l : k') ≠ 0) (hn : 3 ≤ n)
    (b : Fin n → Option k') (hb : HR.PtNorm b) (x : Fin n → HR.MarkedLineGaloisGroup l b) (hx : AreInertiaGenerators l b x) :
    NrLE.AbelianizationIndependence (finiteInertiaGenerators l b x) := by
  have : Fact l.Prime := ⟨hl⟩
  have hAb := inertiaGeneratorsAbelianization_holds k' l n b hl hl0 hn hb x hx
  have Dex : ∀ c : ℕ, ∃ δ : Fin n → (HR.MarkedLineGaloisGroup l b →* Multiplicative (ZMod (l ^ (c + 1)))),
      (∀ i, Continuous (δ i)) ∧ ∀ i m : Fin n, i.1 ≠ 2 → m.1 ≠ 2 →
        δ i (x m) = Multiplicative.ofAdd (if i = m then (1 : ZMod (l ^ (c + 1))) else 0) :=
    fun c => (hAb (c + 1) (by omega)).1
  choose D hDc hDx using Dex
  have huniq : ∀ c : ℕ, ∀ χ χ' : HR.MarkedLineGaloisGroup l b →* Multiplicative (ZMod (l ^ (c + 1))),
      Continuous χ → Continuous χ' → (∀ m : Fin n, m.1 ≠ 2 → χ (x m) = χ' (x m)) → χ = χ' :=
    fun c => (hAb (c + 1) (by omega)).2
  let xs : NrLCoreI n → HR.MarkedLineGaloisGroup l b := finiteInertiaGenerators l b x
  let Ds : (c : ℕ) → NrLCoreI n → (HR.MarkedLineGaloisGroup l b →* Multiplicative (ZMod (l ^ (c + 1)))) :=
    fun c i => D c i.1
  have hDsc : ∀ c i, Continuous (Ds c i) := fun c i => hDc c i.1
  have hDsx : ∀ c i m, Ds c i (xs m) = Multiplicative.ofAdd (if i = m then 1 else 0) := by
    intro c i m
    show D c i.1 (x m.1) = _
    rw [hDx c i.1 m.1 i.2 m.2]
    by_cases h : i = m
    · rw [if_pos h, if_pos (congrArg Subtype.val h)]
    · rw [if_neg h, if_neg (fun e => h (Subtype.ext e))]
  have hsuniq : ∀ c, ∀ χ χ' : HR.MarkedLineGaloisGroup l b →* Multiplicative (ZMod (l ^ (c + 1))), Continuous χ →
      Continuous χ' → (∀ m, χ (xs m) = χ' (xs m)) → χ = χ' :=
    fun c χ χ' h1 h2 h3 => huniq c χ χ' h1 h2 (fun m hm => h3 ⟨m, hm⟩)
  obtain ⟨hc, htd⟩ := compact_totallyDisconnected_towerGroup k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (HR.ptS b)
  have := proL_group_t2Space l n b
  have hpro : ∀ N : Subgroup (HR.MarkedLineGaloisGroup l b), N.Normal → IsOpen (N : Set (HR.MarkedLineGaloisGroup l b)) →
      ∃ e : ℕ, N.index = l ^ e :=
    fun N hN ho => towerGroup_open_normal_index_eq_pow k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (HR.ptS b) hl N hN ho
  have h2 := DualCharactersPadicLimit.chF_isDualCharacterFamily hpro xs Ds hDsc hDsx hsuniq
  let i0 : NrLCoreI n := ⟨⟨0, by omega⟩, by simp⟩
  have hne : ∃ i, i ≠ i0 := ⟨⟨⟨1, by omega⟩, by simp⟩, by simp [i0]⟩
  refine (NrLE.padicCharactersFirstFiltrationStep_holds l (HR.MarkedLineGaloisGroup l b) (NrLCoreI n) xs i0 _ h2 hne (exists_openNormalSubgroup_notMem l n b)).1 ?_
  intro i V
  obtain ⟨e, he⟩ := hpro V V.isNormal' V.isOpen'
  refine ⟨e, ?_⟩
  rw [← he]
  exact Subgroup.pow_index_mem _ _

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
