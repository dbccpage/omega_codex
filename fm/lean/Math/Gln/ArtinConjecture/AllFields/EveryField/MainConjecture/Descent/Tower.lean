import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Tower.Step
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Tower.Weil
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.ChoiceOfPrimes
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleDescent
open Topology Sh.PatchedCuspForms
open ArtinSoluble (QPlace GQ)
open ArtinSoluble.Z.PadicHeckeCharacter (pt recip)
open ArtinSoluble.C.Zeta (pl)
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (𝔫 : Sh.Num F) {Q : F.Lev} {O : Type} [CommRing O] [ArtinSoluble.CA.IsCNL O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra ℤ_[p] O]

theorem towers {P : Rep p n O} (h : IsTuple Q P) : Towers 𝔫.fld fun L => ∃ F' ≤ F, ∃ 𝔫' : Sh.Num F', 𝔫'.fld = L ∧ Reached P (IsLocalRing.maximalIdeal O) F' := by
  have fin {A B} {F' : Fld E} (s : Relation.TransGen (EveryFieldAutomorphy.Step A B) F.K F'.K) (r : Reached P (IsLocalRing.maximalIdeal O) F') (pr : ∀ l ∈ A, l.Prime) :
      ∃ m t, 0 < m ∧ ArtinGalois.BEnd.CycTower A B 𝔫.fld m t ∧ ∃ 𝔫' : Sh.Num F', 𝔫'.fld = t m := by
    obtain ⟨_, c, -⟩ := r
    obtain ⟨L, _, e⟩ := EveryFieldAutomorphy.FixedFieldDescent.exists_of (U := F'.K) c.fixed
    rw [𝔫.eq] at s
    obtain ⟨m, t, a, b, c⟩ := EveryFieldAutomorphy.FixedFieldDescent.cycTower (K := 𝔫.fld) (L := L) s e pr subset_rfl
    exact ⟨m, t, a, b, (Sh.FixedFieldPlaces.exists_num L e).imp fun _ k => k.trans c.symm⟩
  refine ⟨⟨(Q.isLevel.finite.preimage (f := Filter.Germ.const) fun _ _ _ _ => Filter.Germ.const_inj.1).toFinset, fun A B pr dj => ?_⟩, fun v w ne => ?_⟩
  · obtain ⟨F', l, s, r⟩ := DescentTower.reach_split (A := A) B h fun w ⟨l, a, b⟩ m => Finset.disjoint_left.1 dj a ((Set.Finite.mem_toFinset _).2 ⟨w, m, b⟩)
    obtain ⟨m, t, a, b, 𝔫', e⟩ := fin s r pr
    exact ⟨m, t, a, b, F', l, 𝔫', e, r⟩
  obtain ⟨k, D, pos, dg, mem⟩ := DescentTower.exists_deg 𝔫.eq v w.1 w.2 ne
  have G {F' : Fld E} (𝔫' : Sh.Num F') : k ∈ F'.G ↔ w.1 ∈ DworkFamily.St.Gal 𝔫'.fld := (SetLike.ext_iff.1 𝔫'.eq k).trans (mem 𝔫'.fld.fixingSubgroup)
  obtain ⟨F', l, s, hk, r⟩ := DescentTower.reach_keep h ⟨v.char, ArtinSoluble.Place.char_ofSeq _⟩ dg pos ((G 𝔫).2 (ArtinSoluble.Z.PadicHeckeCharacter.mem_grp w))
  obtain e | s := Relation.reflTransGen_iff_eq_or_transGen.1 s
  · obtain ⟨𝔫', e⟩ := Sh.FixedFieldPlaces.exists_num 𝔫.fld (e.trans 𝔫.eq)
    exact ⟨0, fun _ => 𝔫.fld, ⟨rfl, nofun⟩, ArtinSoluble.Z.PadicHeckeCharacter.mem_grp w, F', l, 𝔫', e, r⟩
  · obtain ⟨m, t, -, b, 𝔫', e⟩ := fin s r (by simp)
    exact ⟨m, t, ⟨b.1, fun i h => (b.2 i h).imp fun _ c => ⟨c.1, c.2.1⟩⟩, by rw [← e]; exact (G 𝔫').1 hk, F', l, 𝔫', e, r⟩

end ArtinAllFields.EF.MC.TupleDescent
