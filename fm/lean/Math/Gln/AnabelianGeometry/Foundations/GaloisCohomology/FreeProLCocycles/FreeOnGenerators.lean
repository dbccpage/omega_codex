import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FreeProLCocycles.FiniteLevelLift

namespace PadicSections
namespace G
namespace CocyclesFreeOnGenerators

open ApproximateCocycles

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]

theorem smul_eq_J (l n : ℕ) :
    (Ideal.span {(l : O)} ^ n • (⊤ : Submodule O M)) = J O M l n := by
  rw [Ideal.span_singleton_pow]

theorem zero_of (l : ℕ) (hH : IsHausdorff (Ideal.span {(l : O)}) M) {m : M}
    (hm : ∀ n, m ∈ J O M l n) : m = 0 :=
  hH.haus' m fun n => by
    rw [smul_eq_J, SModEq.sub_mem, sub_zero]
    exact hm n

theorem uniq {d : ℕ} {x : Fin d → D}
    (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup D) : Set D))
    (σ : Representation O D M) (l : ℕ) (hH : IsHausdorff (Ideal.span {(l : O)}) M)
    (z z' : D → M) (hz : ∀ g h, z (g * h) = z g + σ g (z h))
    (hz' : ∀ g h, z' (g * h) = z' g + σ g (z' h))
    (hc : ∀ c, ∃ U : Subgroup D, IsOpen (U : Set D) ∧ ∀ u ∈ U, z u ∈ J O M l c)
    (hc' : ∀ c, ∃ U : Subgroup D, IsOpen (U : Set D) ∧ ∀ u ∈ U, z' u ∈ J O M l c)
    (he : ∀ i, z (x i) = z' (x i)) : z = z' := by
  funext g
  rw [← sub_eq_zero]
  refine zero_of l hH fun n => ?_
  obtain ⟨U, hU, hzU⟩ := hc n
  obtain ⟨U', hU', hzU'⟩ := hc' n
  refine small hx σ l n (fun g => z g - z' g) (fun g h => ?_) (U ⊓ U') (hU.inter hU')
    (fun u hu => Submodule.sub_mem _ (hzU u hu.1) (hzU' u hu.2)) (fun i => ?_) g
  · rw [hz, hz', map_sub]
    have : z g + σ g (z h) - (z' g + σ g (z' h)) - (z g - z' g) - (σ g (z h) - σ g (z' h)) = 0 := by
      abel
    rw [this]
    exact Submodule.zero_mem _
  · rw [he, sub_self]
    exact Submodule.zero_mem _

theorem exists_cocycle_eq_on_generators (l : ℕ) [Fact l.Prime] (hPL : CgProL l D) {d : ℕ} {x : Fin d → D}
    (hx : CgFreeOn l x) (σ : Representation O D M) [∀ c, Finite (M ⧸ J O M l c)]
    (hσ : ∀ c, ∃ U : Subgroup D, IsOpen (U : Set D) ∧ ∀ u ∈ U, ∀ v, σ u v - v ∈ J O M l c)
    (hH : IsHausdorff (Ideal.span {(l : O)}) M) (hP : IsPrecomplete (Ideal.span {(l : O)}) M)
    (f : Fin d → M) :
    ∃ z : D → M, (∀ g h, z (g * h) = z g + σ g (z h)) ∧
      (∀ c, ∃ U : Subgroup D, IsOpen (U : Set D) ∧ ∀ u ∈ U, z u ∈ J O M l c) ∧
      ∀ i, z (x i) = f i := by
  choose y hy using fun c => FiniteLevelCocycleLift.level l hPL hx σ c (hσ c) f
  have hyc := fun c => (hy c).1
  have hyx := fun c => (hy c).2.2
  choose U hU hyU using fun c => (hy c).2.1
  have hcomp : ∀ {m n : ℕ}, m ≤ n → ∀ g, y m g - y n g ∈ J O M l m := by
    intro m n hmn g
    refine small hx.1 σ l m (fun g => y m g - y n g) (fun g h => ?_) (U m ⊓ U n)
      ((hU m).inter (hU n))
      (fun u hu => Submodule.sub_mem _ (hyU m u hu.1) (J_mono l hmn (hyU n u hu.2)))
      (fun i => ?_) g
    · have e : y m (g * h) - y n (g * h) - (y m g - y n g) - σ g (y m h - y n h) =
          (y m (g * h) - y m g - σ g (y m h)) - (y n (g * h) - y n g - σ g (y n h)) := by
        rw [map_sub]; abel
      rw [e]
      exact Submodule.sub_mem _ (hyc m g h) (J_mono l hmn (hyc n g h))
    · have e : y m (x i) - y n (x i) = (y m (x i) - f i) - (y n (x i) - f i) := by abel
      rw [e]
      exact Submodule.sub_mem _ (hyx m i) (J_mono l hmn (hyx n i))
  have hlim : ∀ g, ∃ L : M, ∀ n, y n g - L ∈ J O M l n := by
    intro g
    obtain ⟨L, hL⟩ := hP.prec (f := fun n => y n g) (fun {m n} hmn => by
      rw [smul_eq_J, SModEq.sub_mem]
      exact hcomp hmn g)
    exact ⟨L, fun n => by
      have := hL n
      rw [smul_eq_J, SModEq.sub_mem] at this
      exact this⟩
  choose z hz using hlim
  refine ⟨z, fun g h => ?_, fun c => ⟨U c, hU c, fun u hu => ?_⟩, fun i => ?_⟩
  · rw [← sub_eq_zero]
    have e : ∀ n, z (g * h) - (z g + σ g (z h)) =
        -(y n (g * h) - z (g * h)) + (y n g - z g) + σ g (y n h - z h) +
          (y n (g * h) - y n g - σ g (y n h)) := by
      intro n; rw [map_sub]; abel
    refine zero_of l hH fun n => ?_
    rw [e n]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.neg_mem _ (hz _ n)) (hz _ n)) (J_map l n _ (hz _ n))) (hyc n g h)
  · have e : z u = -(y c u - z u) + y c u := by abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.neg_mem _ (hz u c)) (hyU c u hu)
  · rw [← sub_eq_zero]
    refine zero_of l hH fun n => ?_
    have e : z (x i) - f i = -(y n (x i) - z (x i)) + (y n (x i) - f i) := by abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.neg_mem _ (hz _ n)) (hyx n i)

end CocyclesFreeOnGenerators
end G
end PadicSections
