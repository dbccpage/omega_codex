import Gln.ForMathlib.Combinatorics.CardBound
import Gln.ForMathlib.Combinatorics.Setoid
import Gln.ForMathlib.Probability.Independent

open Filter Topology Finset Function

noncomputable section

namespace Discrete

def sitePartition (s : Set Site) : Setoid SampleSpace := Setoid.ker s.domRestrict

theorem sitePartition_iff {s : Set Site} {ω ω' : SampleSpace} :
    sitePartition s ω ω' ↔ ∀ n ∈ s, ω n = ω' n :=
  Set.domRestrict_eq_iff

theorem ker_pattern (I : Finset Site) : Setoid.ker (pattern I) = sitePartition I := rfl

theorem ker_pair {α β : Type*} (X : SampleSpace → α) (Y : SampleSpace → β) :
    Setoid.ker (pair X Y) = Setoid.ker X ⊓ Setoid.ker Y :=
  Setoid.ext fun _ _ => Prod.ext_iff

theorem sitePartition_union (s s' : Set Site) :
    sitePartition (s ∪ s') = sitePartition s ⊓ sitePartition s' := by
  ext ω ω'
  simp only [Setoid.inf_iff_and, sitePartition_iff, Set.mem_union, or_imp, forall_and]

theorem smul_iInf {ι : Sort*} (g : LocalPerm) (Y : ι → Setoid SampleSpace) :
    g • ⨅ i, Y i = ⨅ i, g • Y i :=
  Setoid.comap_iInf _ Y

theorem LocalPerm.eventually_mem_localPermsOn (g : LocalPerm) : ∀ᶠ I in atTop, g ∈ localPermsOn I :=
  g.exists_mem_localPermsOn.elim fun J hJ => (eventually_ge_atTop J).mono fun _ le =>
    localPermsOn_mono le hJ

theorem exists_perm_symm_updateFinset {g : LocalPerm} {I : Finset Site} (hg : g ∈ localPermsOn I) :
    ∃ e : Equiv.Perm (Pattern I),
      ∀ ω w, g.1.symm (updateFinset ω I w) = updateFinset ω I (e w) := by
  obtain ⟨e, he⟩ := (inv_mem hg).exists_perm
  have acts (ω) : g.1.symm ω = updateFinset ω I (e (pattern I ω)) :=
    he ω ▸ eq_updateFinset_pattern ((inv_mem hg).apply_of_notMem ω)
  exact ⟨e, by simp [acts, pattern_updateFinset, updateFinset_updateFinset_of_subset Subset.rfl]⟩

theorem smul_eq_self_of_disjoint {α : Type*} {X : SampleSpace → α} {I J : Finset Site}
    {g : LocalPerm} (hX : DependsOn X (J : Set Site)) (hIJ : Disjoint I J)
    (hg : g ∈ localPermsOn I) : g • X = X :=
  funext fun ω => hX fun n hn => (inv_mem hg).apply_of_notMem ω n (disjoint_right.1 hIJ hn)

end Discrete
