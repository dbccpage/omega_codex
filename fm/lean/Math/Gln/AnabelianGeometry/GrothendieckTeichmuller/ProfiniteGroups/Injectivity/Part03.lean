import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Endomorphisms.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace PathClassSubdivision
variable {X : Type} [TopologicalSpace X]

theorem path_trans_mem {V : Set X} {x y z : X} (p : Path x y) (q : Path y z)
    (hp : ∀ s, p s ∈ V) (hq : ∀ s, q s ∈ V) (s : unitInterval) : p.trans q s ∈ V := by
  rw [Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

theorem pathClass_inv_mul_mem_subgroup {V : Set X} {x y : X} {H : Subgroup (G X)}
    (h : ∀ p : Path x x, (∀ s, p s ∈ V) → cls p ∈ H) (j m : Path x y)
    (hj : ∀ s, j s ∈ V) (hm : ∀ s, m s ∈ V) : (cls j)⁻¹ * cls m ∈ H := by
  rw [← cls_symm, ← cls_trans]
  exact h _ (path_trans_mem _ _ hm fun s => hj _)

theorem pathClass_subpath_mul {x y : X} (p : Path x y) (a b c : unitInterval) :
    cls (p.subpath a c) = cls (p.subpath b c) * cls (p.subpath a b) := by
  rw [← cls_trans]
  exact (cls_hom ⟨Path.Homotopy.subpathTransSubpath p a b c⟩).symm
end PathClassSubdivision
open PathClassSubdivision

theorem TowerInjectivity.gc_holds : TowerInjectivity.GenerationByOpenCover := by
  intro X κ _ U x H hU hc hpc hH p
  obtain ⟨t, h0, hm, ⟨N, hN⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun k => p ⁻¹' U k) (fun k => (hU k).1.preimage p.continuous)
    (fun s _ => by
      have : p s ∈ ⋃ k, U k := hc ▸ Set.mem_univ _
      simpa using this)
  have key : ∀ n k (j : Path x (p (t n))), (∀ s, j s ∈ U k) →
      (cls j)⁻¹ * cls (p.subpath 0 (t n)) ∈ H := by
    intro n
    induction n with
    | zero =>
      intro k j hj
      have e : x = p (t 0) := by rw [h0, p.source]
      have e1 : cls (p.subpath 0 (t 0)) = 1 := by rw [h0, Path.subpath_self, cls_refl]
      rw [e1, mul_one, ← cls_cast j rfl e]
      exact H.inv_mem (hH k _ hj)
    | succ n ih =>
      intro k j hj
      obtain ⟨l, hl⟩ := ht n
      have hle : t n ≤ t (n + 1) := hm n.le_succ
      have ha : p (t n) ∈ U l := hl ⟨le_rfl, hle⟩
      have hb : p (t (n + 1)) ∈ U l := hl ⟨hle, le_rfl⟩
      have hbk : p (t (n + 1)) ∈ U k := by simpa using hj 1
      obtain ⟨m, hm'⟩ := (hpc k l).joinedIn x ⟨(hU k).2, (hU l).2⟩ _ ⟨hbk, hb⟩
      obtain ⟨q, hq⟩ := (hpc l l).joinedIn x ⟨(hU l).2, (hU l).2⟩ _ ⟨ha, ha⟩
      have hs : ∀ s, p.subpath (t n) (t (n + 1)) s ∈ U l := fun s => by
        have : p.subpath (t n) (t (n + 1)) s ∈ p '' Set.Icc (t n) (t (n + 1)) := by
          rw [← Path.range_subpath_of_le _ _ _ hle]; exact ⟨s, rfl⟩
        obtain ⟨u, hu, e⟩ := this
        exact e ▸ hl hu
      have h1 := pathClass_inv_mul_mem_subgroup (hH k) j m hj fun s => (hm' s).1
      have h2 := pathClass_inv_mul_mem_subgroup (hH l) m _ (fun s => (hm' s).2)
        (path_trans_mem q _ (fun s => (hq s).1) hs)
      have h3 := H.mul_mem (H.mul_mem h1 h2) (ih l q fun s => (hq s).1)
      rw [pathClass_subpath_mul p 0 (t n)]
      rw [cls_trans] at h3
      convert h3 using 1
      group
  obtain ⟨k, -⟩ := ht 0
  have e : p (t N) = x := by rw [hN N le_rfl, p.target]
  have h := key N k ((Path.refl x).cast rfl e) fun _ => (hU k).2
  rw [cls_cast, cls_refl, inv_one, one_mul, hN N le_rfl, Path.subpath_zero_one, cls_cast] at h
  exact h

end PadicSections.GrothendieckTeichmullerTheory
