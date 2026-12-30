import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.Statement02

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

def KummerPartsDef22 : Prop :=
  ∀ (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)), l.Prime → (l : HE.Cl K) ≠ 0 →
    3 ≤ n → HR.PtNorm a → ∀ (i : Fin n) (ai : HE.Cl K), a i = some ai → ∀ c : ℕ,
    ∃ y : HR.MarkedLineTower l a, y ^ (l ^ c) = HR.tM l a - HR.cM l a ai

theorem parts_lemma108 {F G : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [Group G] [TopologicalSpace G] (l : ℕ) (be : F →* G) (hc : Continuous be)
    (hker : be.ker = ⨅ (N : Subgroup F) (_ : IsOpen (N : Set F)) (_ : N.Normal)
      (_ : ∃ m : ℕ, N.index = l ^ m), N)
    (V : Subgroup G) (hV : IsOpen (V : Set G)) : ∃ m : ℕ, ∀ f : F, (be f) ^ (l ^ m) ∈ V := by
  classical
  let ι := {N : Subgroup F // IsOpen (N : Set F) ∧ N.Normal ∧ ∃ m : ℕ, N.index = l ^ m}
  let V' : Set F := be ⁻¹' (V : Set G)
  have hV' : IsOpen V' := hV.preimage hc
  let t : ι → Set F := fun N => (N.1 : Set F) ∩ V'ᶜ
  have htc : ∀ i, IsClosed (t i) := fun i =>
    (Subgroup.isClosed_of_isOpen _ i.2.1).inter hV'.isClosed_compl
  have hst : (Set.univ : Set F) ∩ ⋂ i, t i = ∅ := by
    ext f
    simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_iInter, Set.mem_empty_iff_false,
      iff_false, not_forall]
    by_contra h
    push Not at h
    have hk : f ∈ be.ker := by
      rw [hker]
      simp only [Subgroup.mem_iInf]
      intro N h1 h2 h3
      exact (h ⟨N, h1, h2, h3⟩).1
    have : f ∈ V' := by
      show be f ∈ V
      rw [MonoidHom.mem_ker.mp hk]; exact V.one_mem
    exact (h ⟨⊤, isOpen_univ, inferInstance, 0, by simp⟩).2 this
  obtain ⟨u, hu⟩ := isCompact_univ.elim_finite_subfamily_closed t htc (Set.disjoint_iff_inter_eq_empty.2 hst)
  choose mm hmm using fun i : ι => i.2.2.2
  refine ⟨∑ i ∈ u, mm i, fun f => ?_⟩
  rw [← map_pow]
  by_contra hn
  have : f ^ (l ^ ∑ i ∈ u, mm i) ∈ (Set.univ : Set F) ∩ ⋂ i ∈ u, t i := by
    refine ⟨trivial, ?_⟩
    simp only [Set.mem_iInter]
    intro i hi
    refine ⟨?_, hn⟩
    have h1 : f ^ i.1.index ∈ i.1 := by
      have := i.2.2.1
      exact Subgroup.pow_index_mem i.1 f
    have hd : i.1.index ∣ l ^ ∑ i ∈ u, mm i := by
      rw [hmm i]
      exact pow_dvd_pow l (Finset.single_le_sum (fun j _ => Nat.zero_le (mm j)) hi)
    obtain ⟨q, hq⟩ := hd
    rw [hq, pow_mul]
    exact i.1.pow_mem h1 q
  rw [hu.inter_eq] at this
  exact this

theorem parts_lemma109 {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (l : ℕ)
    (hexp : ∀ V : Subgroup G, IsOpen (V : Set G) → ∃ m : ℕ, ∀ g : G, g ^ (l ^ m) ∈ V)
    (x : G) (δ : (c : ℕ) → G →* Multiplicative (ZMod (l ^ c))) (hδc : ∀ c, Continuous (δ c))
    (hδx : ∀ c, 1 ≤ c → δ c x = Multiplicative.ofAdd 1) (w : G)
    (hw : w ∈ (Subgroup.zpowers x).topologicalClosure) (h : ∀ c, 1 ≤ c → δ c w = 1) : w = 1 := by
  by_contra hne
  have hU : IsOpen ({w}ᶜ : Set G) := isOpen_compl_singleton
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU
    (by simpa [eq_comm] using hne)
  obtain ⟨m, hm⟩ := hexp V.toSubgroup V.isOpen'
  set c := m + 1 with hc
  let V2 : Subgroup G := V.toSubgroup ⊓ (δ c).ker
  have hV2 : IsOpen (V2 : Set G) := by
    refine IsOpen.inter V.isOpen' ?_
    have : ((δ c).ker : Set G) = (δ c) ⁻¹' {1} := by ext; simp
    change IsOpen ((δ c).ker : Set G)
    rw [this]; exact (isOpen_discrete _).preimage (hδc c)
  have hwc : w ∈ closure ((Subgroup.zpowers x : Subgroup G) : Set G) := hw
  rw [mem_closure_iff] at hwc
  obtain ⟨g, hg1, hg2⟩ := hwc ((fun g => w⁻¹ * g) ⁻¹' (V2 : Set G))
    (hV2.preimage (continuous_const.mul continuous_id)) (by simp [V2.one_mem])
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg2
  have hk1 : w⁻¹ * x ^ k ∈ V2 := hg1
  have hk2 : δ c (w⁻¹ * x ^ k) = 1 := (Subgroup.mem_inf.mp hk1).2
  rw [map_mul, map_inv, h c (by omega), inv_one, one_mul, map_zpow, hδx c (by omega),
    ← ofAdd_zsmul, zsmul_one] at hk2
  have hk3 : ((l ^ c : ℕ) : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k (l ^ c)).mp
    (by simpa using hk2)
  obtain ⟨q, hq⟩ := hk3
  have hxV : x ^ k ∈ V.toSubgroup := by
    rw [hq, zpow_mul, zpow_natCast, hc, pow_succ, pow_mul]
    exact Subgroup.zpow_mem _ (Subgroup.pow_mem _ (hm x) l) q
  have hwV : w ∈ V.toSubgroup := by
    have h1 : w⁻¹ * x ^ k ∈ V.toSubgroup := (Subgroup.mem_inf.mp hk1).1
    have h2 := V.toSubgroup.mul_mem hxV (V.toSubgroup.inv_mem h1)
    simpa using h2
  exact hV hwV rfl

end GenusZeroPrimeToP
end G
end PadicSections
