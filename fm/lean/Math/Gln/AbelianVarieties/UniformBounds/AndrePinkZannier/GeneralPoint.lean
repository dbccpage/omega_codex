import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.SliceClosedSets
import Gln.ZilberPink.SiegelEffective.UniformBounds.SingleFactorSupport

set_option autoImplicit false

open SiegelZilberPink SiegelEffective SiegelEffective.U AndrePinkZannierTheory AndrePinkZannierTheory.P.Ord in
theorem AndrePinkZannierTheory.P.genericPointSpecialClosure_holds₂ (rs : AndrePinkZannierTheory.RealSpanCharacterisation) (lst : AndrePinkZannierTheory.LeastSpecialSubvariety) (emb : AndrePinkZannierTheory.BlockSumEmbedding) (f : SiegelEffective.SiegelBackgroundResults) : AndrePinkZannierTheory.GenericPointSpecialClosure := by
  intro g h N l1 l2 s hs W hW
  obtain ⟨s1, s2⟩ := lst g h N l1 l2 s hs
  obtain ⟨e1, e2, -⟩ := emb g h N l1 l2 s hs
  have s3 : ∀ S, Special (stab (g + h) N) S → Sub N S := (f.fP3 _ _ _ _ _ _ _ _ _ (f.firstAuxiliaryFact _ _ _ l2.1) (f.fTS _ _ _ l2.1 l2.2)).1.1
  have := (rs g h).1
  have := (rs (g + h) 0).2.1
  let 𝒞 : Set (Set (Pt g)) := {S | ¬ W ⊆ S ∧ (SpecialAt (stab g N) s S ∨ ∃ S', Special (stab (g + h) N) S' ∧ S = pb s S')}
  have : Countable 𝒞 := Set.Countable.to_subtype (((Set.countable_range fun 𝔥 : Pair g h => orb (stab g N) (fibre 𝔥 s)).union
    (Set.countable_range fun 𝔪 : Lie (g + h) => pb s (orb (stab (g + h) N) (domain 𝔪)))).mono (by
      rintro S ⟨-, ⟨𝔥, -, -, rfl⟩ | ⟨_, ⟨𝔪, -, rfl⟩, rfl⟩⟩
      exacts [.inl ⟨𝔥, rfl⟩, .inr ⟨𝔪, rfl⟩]))
  obtain ⟨p, hp, k⟩ : ∃ p ∈ W, ∀ S ∈ 𝒞, p ∉ S := by
    by_contra! n
    obtain ⟨a, ha⟩ := SiegelEffective.U.SingleFactorSupport.cover f l1.1 hW (Subtype.val : 𝒞 → _) (by
      rintro ⟨S, -, c | ⟨S', c, rfl⟩⟩
      exacts [(s1 S c).1, (e1 S' (s3 S' c).1).1]) fun τ t => (n τ t).elim fun S c => ⟨⟨S, c.1⟩, c.2⟩
    exact a.2.1 ha
  have q := (e2 W hW.1).2.symm.subset hp
  have a := (s2 p q.1).1
  have b := ((f.secondAuxiliaryFact _ _ _ l2.1).2.2 _ (subset_siegel_of_isThetaClosed (e2 W hW.1).1 q.2)).1
  refine ⟨p, hp, ⟨⟨a.1.1, ?_⟩, fun S c => a.2 ⟨c.1, c.2 hp⟩⟩, ⟨b.1.1, (gc emb l1 l2 hs hW.1 (s3 _ b.1.1).1).2 ?_⟩, fun S c => b.2 ⟨c.1, c.2 q.2⟩⟩
  · by_contra n
    exact k _ ⟨n, .inl a.1.1⟩ a.1.2
  · by_contra n
    exact k _ ⟨n, .inr ⟨_, b.1.1, rfl⟩⟩ ⟨q.1, b.1.2⟩
