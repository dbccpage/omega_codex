import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Preliminaries

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open ModuliFrameLemmas

theorem AbelianizationFibre.ord {I : Type} [Finite I] (u : I) (n : ℕ) (hn : Nat.card I = n + 1) :
    ∃ (e : Fin (n + 1) ≃ I) (o : I ↪ ℝ), StrictMono (o ∘ e) ∧ e (Fin.last n) = u := by
  classical
  have e0 : Fin (n + 1) ≃ I := ((Finite.equivFin I).trans (finCongr hn)).symm
  let e : Fin (n + 1) ≃ I := e0.trans (Equiv.swap (e0 (Fin.last n)) u)
  refine ⟨e, ⟨fun i => ((e.symm i).1 : ℝ), fun i j h => ?_⟩, fun i j h => ?_, by simp [e]⟩
  · exact e.symm.injective (Fin.ext (Nat.cast_injective (R := ℝ) h))
  · show ((e.symm (e i)).1 : ℝ) < ((e.symm (e j)).1 : ℝ)
    simpa using h

theorem AbelianizationFibre.fib (H : PureBraidPremises) {I : Type} [Finite I] (a : M I) (u : I) (hI : 3 ≤ Nat.card I) :
    ∀ p ∈ PointPushingSubgroup u a, (∀ i j k l w, i ≠ j → k ≠ l → IsRatioWinding i j k l w → w p = 1) → p ∈ dr (ProfiniteFundamentalGroup a) := by
  intro p hp hw
  obtain ⟨n, hn⟩ : ∃ n, Nat.card I = n + 1 := ⟨Nat.card I - 1, by omega⟩
  have h2 : 2 ≤ n := by omega
  obtain ⟨e, o, ho, rfl⟩ := AbelianizationFibre.ord u n hn
  obtain ⟨g, hg⟩ := (H.fr I o a).1
  obtain ⟨x, hcl, hT⟩ : ∃ x : ℕ → G (M I), cl (x '' Set.Iio n) = PointPushingSubgroup (e (Fin.last n)) a ∧
      ∀ i : Fin n, IsClusterTwist {e (Fin.last n), e i.castSucc} a (x i) :=
    ⟨_, (H.sb I n e o a g h2 ho hg).2.2.1, (H.sb I n e o a g h2 ho hg).2.2.2.2⟩
  have hr : Set.range (fun i : Fin n => x i) = x '' Set.Iio n := by
    ext y
    exact ⟨fun ⟨i, h⟩ => ⟨i, i.2, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩
  rw [← hr] at hcl
  obtain ⟨k, l, hkl⟩ : ∃ k l : Fin n, k ≠ l := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hkl' : e k.castSucc ≠ e l.castSucc := by simpa using hkl
  have hu : ∀ i : Fin n, e (Fin.last n) ≠ e i.castSucc := fun i h =>
    (Fin.castSucc_lt_last i).ne' (e.injective h)
  choose w hwr using fun i : Fin n => (H.wd.2 I _ _ _ _ (hu i) hkl').1
  have hv := fun i j : Fin n => ((H.wd.2 I _ _ _ _ (hu i) hkl').2 _ (hwr i)).2 _ _ _ (hT j)
  have hc : ∀ j : Fin n,
      cnt [{e (Fin.last n), e j.castSucc}] 1 (e k.castSucc) (e l.castSucc) = 0 := by
    intro j
    have : ¬ (k = j ∧ l = j) := fun h => hkl (h.1.trans h.2.symm)
    simp [cnt, this]
  let s : cl (Set.range fun i : Fin n => x i) →ₜ* G (M I) :=
    ⟨Subgroup.subtype _, continuous_subtype_val⟩
  have key := (H.h2.fab (G (M I)) (Fin n) (fun i => x i) (fun i => (w i).comp s)
    (fun i _ => by
      show w i (x i) = _
      rw [hv, hc]; simp [cnt])
    (fun i j _ hij => by
      show w i (x j) = _
      rw [hv, hc]; simp [cnt, hij, zi]) ⟨p, hcl ▸ hp⟩).2
    (fun i => hw _ _ _ _ _ (hu i) hkl' (hwr i))
  have hle : cl (Set.range fun i : Fin n => x i) ≤ ProfiniteFundamentalGroup a := hcl ▸ inf_le_left
  exact Subgroup.topologicalClosure_mono (Subgroup.commutator_mono hle hle) key

end PadicSections.GrothendieckTeichmullerTheory
end
