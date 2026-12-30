import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaDeformationDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Product
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Letters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.Values
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.Site
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} {u : 𝔷.Units n S} {r : Bool}

variable (𝔷 C) in
theorem ZetaOperatorFamily.edge_site (y : ∀ c k, c + k ≤ n → MC.SimpleBase A (summand 𝔶 c k)) (y' : MC.SimpleBase A 𝔶) (b) : ∀ᶠ S in high A, ∀ 𝔦, (𝔷.zetaAlphabet true S).Edge A 𝔶 b C 𝔦 →
    (∀ r, (𝔷.zetaAlphabet r S).HasKatz 𝔷.𝒪 S) ∧ EdgeLemmas.Forced S 𝔱 𝔦 C ∧ ∃ 𝔰, Seed (C.c + b) 𝔶 S 𝔰 ∧ ∀ ν : NumberedSplittingAlgebra (𝔱.fr n S), Nonempty (EdgeLemmas.Site 𝔷.𝒪 𝔰 ν) := by
  by_cases hb : b + 2 * D.b ≤ C.k
  swap; exact .of_forall fun _ _ e => (hb e.ours.fits).elim
  filter_upwards [forced (𝔱 := 𝔱) (C := C) y y' (.inl hb), EdgeLemmas.nonempty_site 𝔱 𝔷.𝒪 y'.1, seed_locus y'.1 (C.c + b)] with S fo st sd 𝔦 e
  replace sd := sd S e.whole.level e.whole.large le_rfl
  refine ⟨𝔷.hasKatz (TowerConstituents.deep e.whole.toReady) e.whole.large (.refl S) fun m => e.whole.large.l2 (Ideal.mem_sup_left m), ⟨?_, ?_, fun k _ s g j h a c d o => (fo k s g j (h.trans e.eq) a c d o).1⟩, _, sd, fun ν => st ν _ _ sd⟩
  · rw [e.comap_eq_locus]; exact e.ours.lineY
  · rw [e.other_eq]; exact e.other.line

variable (𝔷 C) in
theorem ZetaOperatorFamily.atEdge (y : ∀ c k, c + k ≤ n → MC.SimpleBase A (summand 𝔶 c k)) (y' : MC.SimpleBase A 𝔶) (b) : ∀ᶠ S in high A, ∀ 𝔦,
    MC.Simple (𝔱.fr C.k S) 𝔱.𝔫 (hecke ((blk D b).locus (summand 𝔶 C.c C.k) S)) → (𝔷.zetaAlphabet true S).Edge A 𝔶 b C 𝔦 → (𝔷.zetaAlphabet true S).AtEdge 𝔶 b C 𝔦 := by
  filter_upwards [𝔷.edge_site C y y' b] with S h 𝔦 _ e
  obtain ⟨kz, fo, 𝔰, s, σ⟩ := h 𝔦 e
  have := Fact.mk (TowerConstituents.deep e.whole.toReady)
  exact (σ (Classical.arbitrary _)).some.atEdge s e.whole (kz _) fo e.eq.symm

end ArtinAllFields.EF.RankInduction₂.Purity₃
