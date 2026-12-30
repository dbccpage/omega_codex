import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.NormalizerHom.Statement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.CompactIntersection

namespace PadicSections
namespace G
namespace OpenNormalTorsionDegree

theorem tors {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (hT : ∀ x : G, ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1) (d : ℕ) (hd : 0 < d)
    (N : Subgroup G) (hN : IsOpenNormalSubgroup N) :
    ∃ N₂ : Subgroup G, IsOpenNormalSubgroup N₂ ∧ N₂ ≤ N ∧ ∀ x : G, x ^ d ∈ N₂ → x ∈ N := by
  by_contra hne
  push Not at hne
  have := hN.2
  let C : {M : Subgroup G // IsOpenNormalSubgroup M} → Set G := fun M => {x | x ^ d ∈ M.1} ∩ (N : Set G)ᶜ
  have hne' : ∀ M, (C M).Nonempty := by
    intro M
    have := M.2.2
    have hM : IsOpenNormalSubgroup (M.1 ⊓ N) :=
      ⟨by rw [Subgroup.coe_inf]; exact M.2.1.inter hN.1, inferInstance⟩
    obtain ⟨x, hx, hxN⟩ := hne (M.1 ⊓ N) hM inf_le_right
    exact ⟨x, (Subgroup.mem_inf.1 hx).1, hxN⟩
  have hcl : ∀ M, IsClosed (C M) := by
    intro M
    refine IsClosed.inter ?_ (isOpen_compl_iff.1 ?_)
    · exact (Subgroup.isClosed_of_isOpen M.1 M.2.1).preimage (continuous_pow d)
    · simpa using hN.1
  have hmono : ∀ i j : {M : Subgroup G // IsOpenNormalSubgroup M}, i.1 ≤ j.1 → C i ⊆ C j :=
    fun i j h x hx => ⟨h hx.1, hx.2⟩
  obtain ⟨x, hx⟩ := exists_mem_iInter_of_openNormal C hmono hne' hcl
  have h1 : x ^ d = 1 := by
    symm
    apply eq_of_forall_openNormal_mem
    intro M hM
    simpa using (hx ⟨M, hM⟩).1
  have hx1 := hT x d hd h1
  have hxN := (hx ⟨⊤, ⟨by simp, inferInstance⟩⟩).2
  exact hxN (by rw [hx1]; exact N.one_mem)

theorem deg_one {X : Type} [Group X] [TopologicalSpace X] {deg : X → ProfiniteInteger} (h : IsProfiniteDegree deg)
    (n : ℕ+) : (deg 1).1 n = 0 := by
  have := (h n).1 1 1
  rw [mul_one] at this
  simpa using this

noncomputable def hom {X : Type} [Group X] [TopologicalSpace X] (deg : X → ProfiniteInteger) (h : IsProfiniteDegree deg)
    (n : ℕ+) : X →* Multiplicative (ZMod n) where
  toFun g := Multiplicative.ofAdd ((deg g).1 n)
  map_one' := by rw [deg_one h n]; rfl
  map_mul' g k := by rw [(h n).1 g k]; rfl

theorem hom_apply {X : Type} [Group X] [TopologicalSpace X] (deg : X → ProfiniteInteger) (h : IsProfiniteDegree deg)
    (n : ℕ+) (g : X) : Multiplicative.toAdd (hom deg h n g) = (deg g).1 n := rfl

theorem hom_ker {X : Type} [Group X] [TopologicalSpace X] (deg : X → ProfiniteInteger) (h : IsProfiniteDegree deg)
    (n : ℕ+) : IsOpenNormalSubgroup (hom deg h n).ker := by
  refine ⟨?_, inferInstance⟩
  have : ((hom deg h n).ker : Set X) = {g : X | (deg g).1 n = 0} := by
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_ofPred_eq]
    exact ofAdd_eq_one
  rw [this]
  exact (h n).2

theorem openNormal_iInf_of_finite {X : Type} [Group X] [TopologicalSpace X] {ι : Type} [Finite ι]
    (K : ι → Subgroup X) (hK : ∀ i, IsOpenNormalSubgroup (K i)) : IsOpenNormalSubgroup (⨅ i, K i) := by
  refine ⟨?_, ⟨fun n hn g => Subgroup.mem_iInf.2 fun i =>
    (hK i).2.conj_mem _ (Subgroup.mem_iInf.1 hn i) g⟩⟩
  rw [Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite fun i => (hK i).1

theorem fin_above {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] (N₁ : Subgroup X) [N₁.Normal] (h : IsOpen (N₁ : Set X)) :
    Finite {N : Subgroup X // IsOpenNormalSubgroup N ∧ N₁ ≤ N} := by
  have := Subgroup.quotient_finite_of_isOpen N₁ h
  refine Finite.of_injective (fun N => N.1.map (QuotientGroup.mk' N₁)) ?_
  intro a b hab
  apply Subtype.ext
  have e : ∀ c : {N : Subgroup X // IsOpenNormalSubgroup N ∧ N₁ ≤ N},
      (c.1.map (QuotientGroup.mk' N₁)).comap (QuotientGroup.mk' N₁) = c.1 := by
    intro c
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']
    exact sup_eq_left.2 c.2.2
  rw [← e a, ← e b]
  exact congrArg _ hab

end OpenNormalTorsionDegree
end G
end PadicSections
