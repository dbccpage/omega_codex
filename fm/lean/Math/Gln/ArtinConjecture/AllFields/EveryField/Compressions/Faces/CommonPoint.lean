import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.BranchToArc
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.Amalgamation
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions.RegularAtPurePoint
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Branches.Basic
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.JetComparison.GermDescent
noncomputable section
namespace ArtinAllFields.EF.Rat.CompressionFaces
open ArtinSoluble.CA Gal RankInduction₂ Purity₃ Filter IsLocalRing
open Pat (OO)
open LocalRingUniversalProperty Function
variable {p : ℕ} [Fact p.Prime] {W B R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing B] [IsCNL B] [CommRing R]
  {D : Setting p} {A : D.Cls} {n b m : ℕ} {S T T' : D.K.Lev} {𝔱 : ComplexChoices W D} {𝔶 𝔦 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n}
variable {𝔞 : LevelAlphabet 𝔱 S} {G G' : ℕ → Ideal (𝒰 (OO W) D.K n)}

theorem exists_common (E : 𝔞.Edge A 𝔶 b C 𝔦) (h : 𝔞.AtEdge 𝔶 b C 𝔦) (a : 𝔞.Arc 𝔶 b C 𝔦) (g : IsRibbon (uS _ D.K n).w G ((blk D (C.c + b)).locus 𝔶 S))
    (fl : FlatAt (uS _ D.K n).w G 𝔦) (pos : 0 < m) (l : 𝔱.family n (C.c + b) S (hecke ((blk D (C.c + b)).locus 𝔶 S)) m ≤ hecke (G m)) (g' : IsRibbon (uS _ D.K n).w G' 𝔦)
    (le : ∀ m, G m ⊔ RankInduction₂.tIdeal _ D n {C.edge} ≤ G' m) (ours : 𝔱.family C.k b S (hecke ((blk D b).locus (summand 𝔶 C.c C.k) S)) m ≤ hecke ((G' m).comap (C.constituentSubMap _ _)))
    (other : 𝔦.comap (C.other _ _) ≤ (G' m).comap (C.other _ _)) : ∃ (Q : Type) (_ : CommRing Q) (x : 𝒰 (OO W) D.K n →+* Q) (j : a.R →+* Q) (e : Q →+* ResidueField a.R),
    RingHom.ker x = G' m ∧ IsLocalHom e ∧ e.comp x = a.s ∧ e ∘ j = residue _ ∧ j.comp a.g = x.comp (C.data₃ _ _).toRingHom := by
  obtain ⟨β, M, dv, F, c, d⟩ := branch_arc E h a
  have Y := g.one.ge.trans (le_sup_left.trans ((le 1).trans g'.one.le))
  have := β.prime
  let := (C.in₀ (OO W) D.K).toRingHom.toAlgebra
  obtain ⟨ε, φ, M⟩ := M.isMeet g.prime Y
  obtain ⟨U, _, ψ, γ, z⟩ := BranchToFlatRibbon.exists_gen g' pos
  have P := (sup_le_sup_right (sup_le_sup (Ideal.map_mono ours) (Ideal.map_mono (Ideal.comap_mono (E.other_eq.ge.trans other)))) _).trans (C.prod_le (le_sup_right.trans (le m)))
  obtain ⟨Q, _, i, j, e, h₁, h₂, h₃, h₄, h₅⟩ := common_point M (β.isBranch g.prime Y) (Branches₂.ribbonData g) (Branches₂.flat fl) pos l (Branches₂.ribbonData g') (le_sup_left.trans (le m)) P γ z a.ker_s
    a.g a.ov a.w (dv m) F c d
  exact ⟨Q, _, i.comp ψ, j, e, (RingHom.ker_comp_of_injective _ h₁).trans (Ideal.ext z), h₂, RingHom.ext h₃, funext h₄, RingHom.ext h₅⟩

structure Regular (𝔞 : LevelAlphabet 𝔱 S) (𝔶 : Ideal (𝒰 (OO W) D.K n)) (b : ℕ) (I 𝔦 : Ideal (𝒰 (OO W) D.K n)) where
  (U R : Type)
  [i₁ : CommRing U] [i₂ : CommRing R] [i₃ : IsLocalRing R]
  y : 𝒰 (OO W) D.K n →+* U
  j : U →+* R
  x : 𝒰 (OO W) D.K n →+* R
  val : (𝔱.fr n S).Ops 𝔱.𝔫 → U
  germ : IsGerm I 𝔦 y
  inj : Injective j
  eq : j.comp y = x
  pt : (maximalIdeal R).comap x = (blk D b).locus 𝔶 S
  ker : RingHom.ker x = I
  has : (𝔱.fr n S).Has (𝔱.crit n b S) (y.comp (data _ _ n).toRingHom) val
  comp : IsComp 𝔱 n b S (𝔞.set n) (x.comp (data _ _ n).toRingHom) (j ∘ val)
  th : 𝔞.IsTheta 𝔶 ((residue R).comp x) (residue R ∘ j ∘ val)

variable (gen : 𝔞.Generic A 𝔶 b) (g : IsRibbon (uS _ D.K n).w G ((blk D b).locus 𝔶 S)) (l : ∀ m, 𝔱.family n b S (hecke ((blk D b).locus 𝔶 S)) m ≤ hecke (G m)) (pos : 0 < m)
include gen g l pos

theorem regular_gen : Nonempty (Regular 𝔞 𝔶 b (G m) ((blk D b).locus 𝔶 S)) := by
  obtain ⟨U, _, x, γ, z⟩ := BranchToFlatRibbon.exists_gen g pos
  have := germ_local γ
  have := (trunc g γ z).artinian
  have : IsCNL U := {}
  have cx := ParallelLoci.RegularCompressions.germ_comap γ
  obtain ⟨val, d, c⟩ := gen.exists_deforms rfl { JetComparison.inner (b := b) gen.unob with ge := le_rfl } gen.pure gen.good (ParallelLoci.RegularCompressions.ker_res cx) (g := x.comp (data _ _ n).toRingHom)
    (fun _ => rfl) fun k r h => by
      obtain ⟨u, hu, s, e⟩ := (sat_sup g.prime).1 ((Branches₂.ribbonData g).le_sat (Branches₂.ribbonData g).flat g.prime k m (l k h))
      exact (γ.unit.2 hu).dvd_mul_left.1 ⟨x s, by simpa [sub_eq_zero] using γ.zero e⟩
  exact ⟨U, U, x, .id U, x, val, γ, injective_id, rfl, cx, Ideal.ext z, d.has, ParallelLoci.RegularCompressions.isComp gen cx (fun _ h => γ.zero (l m h)) c d.theta, d.theta⟩

theorem regular_edge (ge : sols _ n S ≤ G m) (N : Nice ((blk D b).locus 𝔶 S) 𝔦 𝔶) (ch : (p : 𝒰 (OO W) D.K n) ∉ 𝔦) (good : ¬ 𝔞.Bad 𝔶 b 𝔦)
    (line : ∃ θ, 𝔞.Cuts ((𝔱.fr n S).ord _) ((RankInduction₂.gen 𝔦).comp (data (OO W) D.K n).toRingHom) θ ∧ 𝔞.IsTheta 𝔶 (RankInduction₂.gen 𝔦) θ) : Nonempty (Regular 𝔞 𝔶 b (G m) 𝔦) := by
  obtain ⟨_, R, _, _, x, _, -, -, -, cx, k, -, c, th⟩ := regular_gen gen g l pos
  have := c.pt.art
  have := isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective ge)
  obtain ⟨U, _, _, _, y, j, γ, inj, e⟩ := ParallelLoci.RegularCompressions.exists_sub g cx k N.prime N.ge
  obtain ⟨_, _, o⟩ := c.on
  obtain ⟨val, c, th⟩ := ParallelLoci.RegularCompressions.exists_true gen N ch good line inj (ParallelLoci.RegularCompressions.germ_comap γ) e cx o.has th
  exact ⟨U, R, y, j, x, val, γ, inj, e, cx, k, c.elim fun _ h => h.1.has,
    ParallelLoci.RegularCompressions.isComp gen cx (fun _ h => k.ge (l m h)) (by rw [← e, RingHom.comp_assoc]; exact ParallelLoci.RegularCompressions.cuts_map c j) th, th⟩

end ArtinAllFields.EF.Rat.CompressionFaces
