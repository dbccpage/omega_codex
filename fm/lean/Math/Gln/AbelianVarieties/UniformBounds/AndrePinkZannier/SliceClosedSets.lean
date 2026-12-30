import Gln.AbelianVarieties.UniformBounds.RelativeStatements

set_option autoImplicit false
noncomputable section
namespace AndrePinkZannierTheory.P.Ord
open SiegelZilberPink SiegelEffective SiegelEffective.U
variable {g h N : ℕ} {s : Pt h}
theorem sliceImage_mono {W V : Set (Pt g)} (a : W ⊆ V) : io N s W ⊆ io N s V := by
  rintro x ⟨γ, hγ, y, ⟨τ, hτ, e⟩, e'⟩
  exact ⟨γ, hγ, y, ⟨τ, a hτ, e⟩, e'⟩
theorem slicePreimage_mono {W V : Set (Pt (g + h))} (a : W ⊆ V) : pb s W ⊆ pb s V := fun _ hx => ⟨hx.1, a hx.2⟩
theorem subset_siegel_of_isThetaClosed {W : Set (Pt g)} (a : IsThetaClosed N W) : W ⊆ siegel g := by
  obtain ⟨T, -, rfl⟩ := a
  exact fun _ hx => hx.1
theorem gc (emb : AndrePinkZannierTheory.BlockSumEmbedding) (l1 : IsAdmissibleLevel₃ g N) (l2 : IsAdmissibleLevel₃ (g + h) N) (hs : s ∈ siegel h) {W : Set (Pt g)} {A : Set (Pt (g + h))} (a : IsThetaClosed N W) (b : IsThetaClosed N A) :
    io N s W ⊆ A ↔ W ⊆ pb s A := by
  obtain ⟨e1, e2, -⟩ := emb g h N l1 l2 s hs
  exact ⟨fun c => (e2 W a).2.symm.subset.trans (slicePreimage_mono c), fun c => (sliceImage_mono c).trans ((e1 A b).2.subset.trans Set.inter_subset_left)⟩
end AndrePinkZannierTheory.P.Ord

open SiegelZilberPink SiegelEffective SiegelEffective.U AndrePinkZannierTheory AndrePinkZannierTheory.P.Ord in
theorem AndrePinkZannierTheory.P.ord (emb : AndrePinkZannierTheory.BlockSumEmbedding) : AndrePinkZannierTheory.SliceOrderCorrespondence := by
  intro g h N l1 l2 s hs
  obtain ⟨e1, e2, -⟩ := emb g h N l1 l2 s hs
  have eqv : ∀ W V : Set (Pt g), IsThetaClosed N W → IsThetaClosed N V → (io N s W ⊆ io N s V ↔ W ⊆ V) := fun W V a b => by
    rw [gc emb l1 l2 hs a (e2 V b).1, (e2 V b).2]
  have lt : ∀ W V : Set (Pt g), IsThetaClosed N W → IsThetaClosed N V → (io N s W < io N s V ↔ W < V) := fun W V a b =>
    lt_iff_lt_of_le_iff_le' (eqv V W b a) (eqv W V a b)
  have up : ∀ W : Set (Pt g), Sub N W → Sub N (io N s W) := fun W ⟨a, ⟨τ, hτ⟩, b⟩ => by
    refine ⟨(e2 W a).1, ⟨_, ((e2 W a).2.symm.subset hτ).2⟩, fun A B hA hB c => ?_⟩
    rw [gc emb l1 l2 hs a hA, gc emb l1 l2 hs a hB]
    refine b _ _ (e1 A hA).1 (e1 B hB).1 fun x hx => ?_
    have := (e2 W a).2.symm.subset hx
    exact (c this.2).imp (fun d => ⟨this.1, d⟩) fun d => ⟨this.1, d⟩
  have dn : ∀ W' : Set (Pt (g + h)), Sub N W' → W' ⊆ io N s (siegel g) → ∃ W, Sub N W ∧ io N s W = W' := fun W' ⟨a, ⟨x, hx⟩, b⟩ c => by
    have e : io N s (pb s W') = W' := (e1 W' a).2.trans (Set.inter_eq_left.2 c)
    obtain ⟨-, -, -, ⟨τ, hτ, -⟩, -⟩ := e.symm.subset hx
    refine ⟨_, ⟨(e1 W' a).1, ⟨τ, hτ⟩, fun A B hA hB d => ?_⟩, e⟩
    rw [← eqv _ _ (e1 W' a).1 hA, ← eqv _ _ (e1 W' a).1 hB, e]
    refine b _ _ (e2 A hA).1 (e2 B hB).1 fun y hy => ?_
    obtain ⟨γ, hγ, z, ⟨t, ht, u⟩, u'⟩ := e.symm.subset hy
    exact (d ht).imp (fun k => ⟨γ, hγ, z, ⟨t, k, u⟩, u'⟩) fun k => ⟨γ, hγ, z, ⟨t, k, u⟩, u'⟩
  refine ⟨fun W hW => ⟨up W hW, congrArg sSup (Set.ext fun n => ⟨?_, ?_⟩)⟩, dn, eqv⟩
  · rintro ⟨c, m, hc⟩
    choose d hd e using fun i => dn (c i) (hc i).1 ((hc i).2.trans (sliceImage_mono (subset_siegel_of_isThetaClosed hW.1)))
    refine ⟨d, fun i j ij => (lt _ _ (hd i).1 (hd j).1).1 ?_, fun i => ⟨hd i, (eqv _ _ (hd i).1 hW.1).1 ((e i).subset.trans (hc i).2)⟩⟩
    rw [e, e]
    exact m ij
  · rintro ⟨c, m, hc⟩
    exact ⟨fun i => io N s (c i), fun i j ij => (lt _ _ (hc i).1.1 (hc j).1.1).2 (m ij), fun i => ⟨up _ (hc i).1, sliceImage_mono (hc i).2⟩⟩
