import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.InitialPoints.Tower
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Links.Assembly
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S T : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))}

theorem Spreads.all {Q : ∀ {F : Fld E} (S : F.Lev), Ideal (S.𝔸 O (n + 1)) → Prop} (h : Spreads Q)
    (base : ∀ {F : Fld E} {A}, F.IsBase (n + 1) A → ∀ S : F.Lev, S.IsDeep →
      BaseChange₃.HoldsAtLargerLevel S fun T _ => ∃ z : Sd F O n, z.IsAt T ∧ z.InCharts ∧ ∀ V, T ≤ V → z.IsAt V → Q V (z.pt V))
    (h𝔰 : IsChainPt 𝔰) : Q S 𝔰 := by
  refine Sds.of_inCharts h (fun {F A} hF S z a c => ?_) h𝔰
  obtain ⟨V, l, new, z', a', c', q⟩ := base hF S a.deep _ a.fresh
  obtain ⟨T, l', -, b, b', 𝔤, s, u, u'⟩ := exists_level_common_isSeedPt hF (a.mono (a'.deep.deepLE l) a'.large new) c a' c' _ Filter.univ_mem
  have g := b.toIsChainPt.of_le s u
  exact h.level z (l.trans l') a b ((h.near b.toIsChainPt g u).2 ((h.near b'.toIsChainPt g u').1 (q T l' b')))

end ArtinAllFields.EisensteinLadder
