import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.BoundaryPlaces
import Gln.GaussianModel.AllRanks.Values.Rank.Main

namespace FormsAsCovers.Graph

open GaussianFoundations Grand NumberField

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))]

variable (n) in
def planar : Set (Pair n) := {p ∈ whole n | p.chain.IsPlanar}

theorem Joined.equation_planar [IsGauss (Fld n)] (J : Joined L n) (two : 2 ≤ frank n) {m} (uses : ∀ s ∈ J.𝓖.sights, s.UsesOnly m) :
    LivesOn J.numbers (Pair.val '' planar n) ∧ ∃ (P : Type) (_ : PairPlaces n P), Realises P J.numbers (planar n) := by
  choose s m e using fun j => (FarHeightComposite.forall_heights (P := fun h => ∃ s ∈ J.𝓖.sights, h = s.height)).2 (fun s m => ⟨s, m, rfl⟩) _ (Place.listed_mem j)
  obtain ⟨B⟩ := Exponent.HasBasis.out n
  obtain ⟨P, _, r⟩ := J.sized.exists_places (J.livesOn_of (Q := fun c => Boundary.Bars.Whole c ∧ c.IsPlanar) fun S t count => by
    filter_upwards [Value.hasPlanar J.𝓖 uses S _ (Set.countable_range B.fn), Value.ae_fixed_whole (funext e) S
      (fun j ψ => (J.𝓖.agrees (m j) ψ).mono_left Nat.hyperfilter_le_atTop) (count.union (Set.countable_range B.fn))] with x ⟨c', _, p, k⟩ ⟨c, f, w, h⟩
    exact ⟨c, f, ⟨w, p.of_val (Value.val_eq_of_basis B fun i => (h _ (.inr ⟨i, rfl⟩)).trans (k _ ⟨i, rfl⟩).symm)⟩, fun σ m => h σ (.inl m)⟩)
  have := r.lives (T := planar n) ((almost_tropical P two).mono fun p t => ⟨⟨t, (r.mem p).1⟩, (r.mem p).2⟩)
  exact ⟨this, J.sized.exists_places this⟩

end FormsAsCovers.Graph
