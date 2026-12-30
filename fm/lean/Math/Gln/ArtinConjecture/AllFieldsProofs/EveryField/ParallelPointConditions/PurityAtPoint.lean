import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ParallelPointConditions.LiftBasePoint
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions.RegularAtPurePoint
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions.LocalRings
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GaloisRibbon
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
set_option autoImplicit false
noncomputable section
namespace ThetaMeasures.ParallelSeparationAtLift
open ArtinAllFields.EF ArtinAllFields.EF.ParallelLoci ArtinAllFields.EF.ParallelLoci.RegularCompressions ArtinAllFields.EF.RankInduction₂ ArtinAllFields.EF.RankInduction₂.Purity₃ Filter IsLocalRing
open ArtinAllFields.Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] {D : Setting p} {A : D.Cls}
  {n b : ℕ} {S : D.K.Lev}

theorem noeth_galois {V : ℕ → Ideal (𝔹 (OO W) D)} {𝔶 : Ideal (𝒰 (OO W) D.K n)} (U : IsUnobstructed₃ 𝔶 S) (m : ℕ) :
    IsNoetherianRing (𝒰 (OO W) D.K n ⧸ galois V 𝔶 b S m) :=
  FlaggedLoci.noeth (I := sols (OO W) n S) ((le_sup_left.trans le_sup_left).trans (le_sat (Branches₂.nice U (Branches₂.std_blk b)).prime)) inferInstance

theorem exists_gen {V : ℕ → Ideal (𝔹 (OO W) D)} {𝔩} (loc : RankInduction₂.IsLocal V 𝔩) {𝔶 : Ideal (𝒰 (OO W) D.K n)} (U : IsUnobstructed₃ 𝔶 S) (fits : b + 2 * D.b ≤ n)
    {m : ℕ} (pos : 0 < m) : ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsArtinianRing R) (x : 𝒰 (OO W) D.K n →+* R),
      (maximalIdeal R).comap x = (blk D b).locus 𝔶 S ∧ RingHom.ker x = galois V 𝔶 b S m := by
  have := noeth_galois (V := V) (b := b) U m
  exact exists_generic (loc.ribbon U fits) pos

variable [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] (X : ParallelLociChoices W A) {V : ℕ → Ideal (𝔹 (OO W) D)} (loc : RankInduction₂.IsLocal V (LocalAtP.genericBlockIdeal (OO W) D))
  (into : ∀ m, X.𝔱.families X.𝔜 0 n b S m ≤ RankInduction₂.hecke (galois V (X.𝔜.pt 0 n) b S m))
  (G : (X.𝔷.zetaAlphabet true S).Generic A (X.𝔜.pt 0 n) b)
include loc into G

theorem pureAt_of_pure {𝔯} (P : (X.𝔷.zetaAlphabet true S).IsPurePoint (X.𝔜.pt 0 n) b 𝔯) : (X.ctx V).PureAt n b S 𝔯 := by
  intro m pos
  obtain ⟨R, _, _, _, x, cx, kx⟩ := exists_gen loc G.unob G.fits pos
  have le : X.𝔱.family n b S (hecke ((blk D b).locus (X.𝔜.pt 0 n) S)) m ≤ RingHom.ker (x.comp (data (OO W) D.K n).toRingHom) := by
    rw [← RingHom.comap_ker, kx]; exact into m
  obtain ⟨val, c, -, r⟩ := exists_isComp G cx le P.inner P.alone P.good
  exact ⟨R, _, _, x, val, cx, kx, c, r⟩

theorem pureAt_edge (hY : (X.𝔷.zetaAlphabet true S).IsPurePoint (X.𝔜.pt 0 n) b ((blk D b).locus (X.𝔜.pt 0 n) S)) {𝔦}
    (N : Nice ((blk D b).locus (X.𝔜.pt 0 n) S) 𝔦 (X.𝔜.pt 0 n)) (ch : (p : 𝒰 (OO W) D.K n) ∉ 𝔦) (good : ¬ (X.𝔷.zetaAlphabet true S).Bad (X.𝔜.pt 0 n) b 𝔦)
    (line : ∃ θ, (X.𝔷.zetaAlphabet true S).Cuts ((X.𝔱.fr n S).ord _) ((gen 𝔦).comp (data (OO W) D.K n).toRingHom) θ ∧ (X.𝔷.zetaAlphabet true S).IsTheta (X.𝔜.pt 0 n) (gen 𝔦) θ) :
    (X.ctx V).PureAt n b S 𝔦 := by
  intro m pos
  have := noeth_galois (V := V) (b := b) G.unob m
  have rb := loc.ribbon G.unob G.fits (b := b) (V := V)
  obtain ⟨R, _, _, _, x, cx, kx⟩ := exists_generic rb pos
  have le : X.𝔱.family n b S (hecke ((blk D b).locus (X.𝔜.pt 0 n) S)) m ≤ RingHom.ker (x.comp (data (OO W) D.K n).toRingHom) := by
    rw [← RingHom.comap_ker, kx]; exact into m
  obtain ⟨val, c, th, -⟩ := exists_isComp G cx le hY.inner hY.alone hY.good
  obtain ⟨U, _, _, _, y, j, g, inj, ex⟩ := exists_sub rb cx kx N.prime N.ge
  obtain ⟨e, -, o⟩ := c.on
  obtain ⟨val', cu, th'⟩ := exists_true G N ch good line inj (germ_comap g) ex cx o.has th
  refine ⟨R, _, _, x, j ∘ val', cx, kx, ?_, fun T _ => ?_⟩
  · have cu' := cuts_map cu j
    rw [← RingHom.comp_assoc, ex] at cu'
    exact isComp G cx le cu' th'
  · obtain ⟨r, u, hu, e'⟩ := g.surj (val' T)
    refine ⟨r, u, hu, ?_⟩
    have := congrArg j e'
    rw [map_mul] at this
    rw [← ex]; exact this

end ThetaMeasures.ParallelSeparationAtLift
