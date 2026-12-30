import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.Vector
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.SelmerVanishing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisNumbers.Separation
noncomputable section
namespace ArtinSoluble.L.Rep
open Matrix Lines IsLocalRing
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A R k ν ι κ : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R]
  [Field k] [Algebra A k] [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {S T Z : Set (Place p)} {Q : ι → Marked p} {W : MatRep K.toSubgroup ν k}

theorem Adapted.exists_separates {H γ τ l} (h : Adapted A W S H γ τ l) (hZ : IsPrimeSet K Z) :
    ∃ (n : ℕ) (Q : Fin n → Marked p), InCoset S Q H γ ∧ (∀ i, (Q i).w ∉ Z) ∧ Separates A W S Q fun _ => l := by
  obtain ⟨e, he⟩ := exists_indep h.toTame h.rep h.hasNoResidualInvariants_of_regular
  obtain ⟨l', hl⟩ := h.line.exists_fixed
  have new {J} (f : Point.Fit (S ∪ Z) H γ J) := (f.lines h hl).new
  have line {J} (f : Point.Fit (S ∪ Z) H γ J) (q : J) := ((f.lines h hl).line q q.2).line
  have M {J} (f : Point.Fit (S ∪ Z) H γ J) := (nonempty_lModel h.toTame (new f) h.rep (line f)).some
  let N (J : {J // Point.Fit (S ∪ Z) H γ J}) := LinearMap.ker ((M J.2).delta (fun _ => l) e)
  have hN : ∀ J a, a ∈ N J ↔ ∀ s, ∑ I, a I * (M J.2).num Subtype.val (fun _ => l) (e ∘ I) s = 0 := fun J a => by
    simp [N, GModel.delta, Fintype.linearCombination_apply, funext_iff]
  have anti : ∀ J J' : {J // Point.Fit (S ∪ Z) H γ J}, J.1 ⊆ J'.1 → N J' ≤ N J := fun J J' le a ha => (hN _ _).2 fun s => by
    let j : J.1 ↪ J'.1 := Subtype.impEmbedding _ _ le
    obtain ⟨v, hv⟩ := GModel.num_comp h.toTame (new J'.2) h.rep (line J'.2) j (M J'.2) (M J.2)
    rw [← v.mul_right_eq_zero, Finset.mul_sum, ← (hN _ _).1 ha (s.map j)]
    exact Finset.sum_congr rfl fun I _ => by rw [hv (e ∘ I) fun _ => Point.mem_cycles_of_indep he _]; exact mul_left_comm _ _ _
  obtain ⟨⟨J, f⟩, -, min⟩ := (InvImage.wf N wellFounded_lt).has_min .univ ⟨⟨∅, by simp, by simp [D.Distinct]⟩, trivial⟩
  have sep := (h.separates_iff (new f) (line f) (M f) he).2 <| (injective_iff_map_eq_zero _).2 fun a ha => by_contra fun n => by
    obtain ⟨J', f', n⟩ := Point.exists_num_ne_zero h hZ he f n
    exact min ⟨_, f'⟩ trivial ((anti ⟨J, f⟩ ⟨_, f'⟩ Finset.subset_union_right).lt_of_not_ge fun le =>
      n _ ((hN _ _).1 (anti ⟨J', f'.left⟩ ⟨_, f'⟩ Finset.subset_union_left (le ha)) _))
  have hQ := (new f).comp J.equivFin.symm.toEmbedding
  have q := fun i => f.each _ (J.equivFin.symm i).2
  exact ⟨_, _, ⟨hQ, fun i => (q i).2.1, fun i => (q i).2.2.2⟩, fun i a => (q i).2.2.1 (.inr a),
    h.separates_of_comp hQ (fun _ => line f _) J.equivFin.toEmbedding (by simpa [Function.comp_def] using sep)⟩

end ArtinSoluble.L.Rep
