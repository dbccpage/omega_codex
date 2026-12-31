import Mathlib

namespace PadicSections
namespace G
namespace ProfiniteFiberLift

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem fiber_open {H : Type} [Group H] (f : G →* H) (hk : IsOpen (f.ker : Set G)) (y : H) :
    IsOpen (f ⁻¹' {y}) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨(fun z => x⁻¹ * z) ⁻¹' (f.ker : Set G), ?_, (continuous_const_mul _).isOpen_preimage _ hk, ?_⟩
  · intro z hz
    simp only [Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv] at hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
    have : f z = f x := by
      have h2 := congrArg (fun t => f x * t) hz
      simpa using h2
    rw [this, hx]
  · simp

theorem fiber_closed {H : Type} [Group H] (f : G →* H) (hk : IsOpen (f.ker : Set G)) (y : H) :
    IsClosed (f ⁻¹' {y}) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨f ⁻¹' {f x}, ?_, fiber_open f hk (f x), by simp⟩
  intro z hz
  simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff] at hx hz ⊢
  rw [hz]; exact hx

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem sep {H : ℕ → Type} [∀ N, Group (H N)] (pr : ∀ N, G →* H N)
    (hinf : (⨅ N, (pr N).ker) = ⊥) {x y : G} (h : ∀ N, pr N x = pr N y) : x = y := by
  have hm : x * y⁻¹ ∈ (⨅ N, (pr N).ker) := by
    rw [Subgroup.mem_iInf]
    intro N
    simp [MonoidHom.mem_ker, h N]
  rw [hinf, Subgroup.mem_bot] at hm
  exact mul_inv_eq_one.mp hm

theorem lift_exists [CompactSpace G] {H : ℕ → Type} [∀ N, Group (H N)] (pr : ∀ N, G →* H N)
    (pi : ∀ N, H (N + 1) →* H N) (hsurj : ∀ N, Function.Surjective (pr N))
    (hk : ∀ N, IsOpen ((pr N).ker : Set G)) (hc : ∀ N, pr N = (pi N).comp (pr (N + 1)))
    (h : ∀ N, H N) (hh : ∀ N, pi N (h (N + 1)) = h N) : ∃ g : G, ∀ N, pr N g = h N := by
  have hne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun N => pr N ⁻¹' {h N}) ?_ ?_ ?_ ?_
  · obtain ⟨g, hg⟩ := hne
    refine ⟨g, fun N => ?_⟩
    have := Set.mem_iInter.mp hg N
    simpa using this
  · intro N x hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
    rw [hc N, MonoidHom.comp_apply, hx, hh]
  · intro N
    obtain ⟨x, hx⟩ := hsurj N (h N)
    exact ⟨x, by simpa using hx⟩
  · exact (fiber_closed (pr 0) (hk 0) (h 0)).isCompact
  · intro N
    exact fiber_closed (pr N) (hk N) (h N)

theorem ker_small [CompactSpace G] {H : ℕ → Type} [∀ N, Group (H N)] (pr : ∀ N, G →* H N)
    (pi : ∀ N, H (N + 1) →* H N)
    (hk : ∀ N, IsOpen ((pr N).ker : Set G)) (hc : ∀ N, pr N = (pi N).comp (pr (N + 1)))
    (hinf : (⨅ N, (pr N).ker) = ⊥) {U : Set G} (hU : IsOpen U) (h1 : (1 : G) ∈ U) :
    ∃ N, ((pr N).ker : Set G) ⊆ U := by
  by_contra hno0
  have hno : ∀ N, ¬ ((pr N).ker : Set G) ⊆ U := fun N hN => hno0 ⟨N, hN⟩
  have hne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun N => ((pr N).ker : Set G) ∩ Uᶜ) ?_ ?_ ?_ ?_
  · obtain ⟨x, hx⟩ := hne
    have hx1 : x = 1 := by
      have : x ∈ (⨅ N, (pr N).ker) := by
        rw [Subgroup.mem_iInf]
        intro N
        exact (Set.mem_iInter.mp hx N).1
      rwa [hinf, Subgroup.mem_bot] at this
    have := (Set.mem_iInter.mp hx 0).2
    rw [hx1] at this
    exact this h1
  · intro N x hx
    refine ⟨?_, hx.2⟩
    have := hx.1
    simp only [SetLike.mem_coe, MonoidHom.mem_ker] at this ⊢
    rw [hc N, MonoidHom.comp_apply, this, map_one]
  · intro N
    obtain ⟨x, hx, hxU⟩ := Set.not_subset.mp (hno N)
    exact ⟨x, hx, hxU⟩
  · exact ((Subgroup.isClosed_of_isOpen _ (hk 0)).inter hU.isClosed_compl).isCompact
  · intro N
    exact (Subgroup.isClosed_of_isOpen _ (hk N)).inter hU.isClosed_compl

end ProfiniteFiberLift
end G
end PadicSections
