import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions.ThetaValues
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions.TriangleLines
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions.LocalRings
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FlatPurity
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Clear
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Constituents
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.SeparationDefs
namespace ArtinAllFields.EF.ParallelLoci.RegularCompressions
open CategoryTheory IsLocalRing RankInduction₂ RankInduction₂.Purity₃ HomologicalComplex LocalRingUniversalProperty
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b m : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔭 : Ideal (𝒰 (OO W) D.K n)} {𝔞 : LevelAlphabet 𝔱 S} {R U k : Type} [CommRing R] [IsLocalRing R] [CommRing U] [IsLocalRing U] [Field k]

theorem exists_on {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K} {Z : Set (𝔣.Ops 𝔫)} {τ₁ τ τ₃ : 𝔣.Tower 𝔫} (hZ : ∀ T ∈ Z, 𝔣.IsLetter T) {g : 𝕋 (OO W) D.K n →+* U} {j : U →+* R}
    (inj : Function.Injective j) (nil : ∀ a, residue R (j a) = 0 → IsNilpotent a) {u} (pf : Sh.Perf u (𝔣.cx τ g)) (hu : IsUnit u) {g₀ g'} (e₀ : g₀ = (residue U).comp g) (e' : g' = j.comp g)
    (t : InductionComplexes.Tri (𝔣.op τ₁ g₀) (𝔣.op τ g₀) (𝔣.op τ₃ g₀)) {θ val} (line : ∃ e, 𝔣.CutsOutRankOneEigenmodule τ₁ g₀ e θ ∧ ∀ T ∈ e.support, T ∈ 𝔣.polys Z)
    (kill : ∃ T ∈ 𝔣.polys Z, θ T ≠ 0 ∧ ∀ i, homologyMap (𝔣.op τ₃ g₀ T) i = 0) (has : 𝔣.Has τ g' val)
    (mul : ∀ x ∈ 𝔣.polys Z, ∀ y ∈ 𝔣.polys Z, residue R (val (x * y)) = residue R (val x) * residue R (val y))
    (reg : ∀ T ∈ 𝔣.polys Z, ∃ a, residue U a = θ T ∧ residue R (val T) = residue R (j a)) :
    ∃ val', (∃ e, 𝔣.CutsOutRankOneEigenmodule τ g e val' ∧ ∀ T ∈ e.support, T ∈ 𝔣.polys Z) ∧ ∀ T ∈ 𝔣.polys Z, residue R (j (val' T)) = residue R (val T) := by
  subst e₀ e'
  obtain ⟨e, line, me⟩ := line
  obtain ⟨T, mT, ne, z⟩ := kill
  obtain ⟨e, val', c, su, res, rel⟩ := exists_comp inj nil (𝔣.exists_opHom τ g) pf hu (𝔣.polys Z) t (𝔣.exists_iso τ g (residue U)) z mT line.2 me ne (𝔣.exists_iso τ g j) has.2 mul reg
  exact ⟨val', ⟨e, ⟨fun v m i T => ⟨rel _ _ _ fun _ a _ b => (has_sandwich has hZ v m i T a b).1, rel _ _ _ fun _ a _ b => (has_sandwich has hZ v m i T a b).2⟩, c⟩, su⟩, res⟩

variable (G : 𝔞.Generic A 𝔶 b)
include G

theorem perf (g : 𝕋 (OO W) D.K n →+* U) : Sh.Perf (p : U) ((𝔱.fr n S).cx (𝔱.crit n b S) g) := by
  obtain ⟨c, h⟩ := 𝔱.isFin (deep G.1) G.fits (𝔱.crit n b S) (.tail _ (.head _))
  rw [Frame.cx, Frame.x, ← RingHom.comp_assoc]
  exact h.perf ((𝔱.fr n S).small.ok (deep G.1) fun u => IsScal.p_mem (O := W) (by simpa using u.map MvPowerSeries.constantCoeff)) (ThetaCoefficients.isAE_comp_lim _) (.inl rfl)

section
variable (N : Nice ((blk D b).locus 𝔶 S) 𝔭 𝔶) (ch : (p : 𝒰 (OO W) D.K n) ∉ 𝔭) {s : 𝒰 (OO W) D.K n →+* k}
include N ch

theorem tri (e : RingHom.ker s = 𝔭) : letI g := s.comp (data (OO W) D.K n).toRingHom
    InductionComplexes.Tri ((𝔱.fr n S).op ((𝔱.fr n S).ord 𝔱.𝔫) g) ((𝔱.fr n S).op (𝔱.crit n b S) g) ((𝔱.fr n S).op (𝔱.comp n b S) g) :=
  have l : fixed _ n b S ≤ RingHom.ker (s.comp (data (OO W) D.K n).toRingHom) := fun _ m => e.ge (N.ge ((Branches₂.nice G.unob (Branches₂.std_blk b)).ge (fixed_le m)))
  𝔱.triangle (deep G.1) G.fits _ (.mk0 _ fun z => ch (e.le ((map_natCast s p).trans z))) (le_sup_left.trans l) (l (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))

variable (good : ¬ 𝔞.Bad 𝔶 b 𝔭)
include good

theorem exists_kill (e : RingHom.ker s = 𝔭) {θ} (h : 𝔞.IsTheta 𝔶 s θ) :
    ∃ T ∈ (𝔱.fr n S).polys (𝔞.set n), θ T ≠ 0 ∧ ∀ i, homologyMap ((𝔱.fr n S).op (𝔱.comp n b S) (s.comp (data (OO W) D.K n).toRingHom) T) i = 0 := by
  obtain ⟨T, m, ⟨a, ne, c, -, u⟩, z⟩ := LevelAlphabet.misses G.1 N ch good
  exact ⟨T, m, fun z => ne (e.le ((h T m a c u).symm.trans (mul_eq_zero_of_right _ z))), fun i => kills_map (J := hecke 𝔭) (by rw [← e]; rfl) (z i)⟩

theorem exists_true [IsArtinianRing R] (line : ∃ θ, 𝔞.Cuts ((𝔱.fr n S).ord _) ((gen 𝔭).comp (data (OO W) D.K n).toRingHom) θ ∧ 𝔞.IsTheta 𝔶 (gen 𝔭) θ)
    {y : 𝒰 (OO W) D.K n →+* U} {j : U →+* R} (inj : Function.Injective j) (cy : (maximalIdeal U).comap y = 𝔭) {x} (ex : j.comp y = x) (cx : (maximalIdeal R).comap x = (blk D b).locus 𝔶 S)
    {val} (has : (𝔱.fr n S).Has (𝔱.crit n b S) (x.comp (data (OO W) D.K n).toRingHom) val) (th : 𝔞.IsTheta 𝔶 ((residue R).comp x) (residue R ∘ val)) :
    ∃ val', 𝔞.Cuts (𝔱.crit n b S) (y.comp (data (OO W) D.K n).toRingHom) val' ∧ 𝔞.IsTheta 𝔶 ((residue R).comp x) (residue R ∘ j ∘ val') := by
  obtain ⟨θ, cu, th₀⟩ : ∃ θ, 𝔞.Cuts ((𝔱.fr n S).ord _) (((residue U).comp y).comp (data (OO W) D.K n).toRingHom) θ ∧ 𝔞.IsTheta 𝔶 ((residue U).comp y) θ := by
    obtain ⟨θ, c, t⟩ := line
    obtain ⟨φ, e⟩ := exists_gen (ker_res cy)
    rw [← e, RingHom.comp_assoc]
    exact ⟨_, cuts_map c φ, fun T m a c u => (φ.map_mul _ _).symm.trans (congrArg φ (t T m a c u))⟩
  have un {r} (h : r ∉ 𝔭) : IsUnit (y r) := not_not.1 fun u => h (cy.le u)
  obtain ⟨val', c, res⟩ := exists_on (g := y.comp (data (OO W) D.K n).toRingHom) (letter (𝔞 := 𝔞)) inj
    (fun a z => (IsNilpotent.map_iff inj).1 (Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.2 ((residue_eq_zero_iff _).1 z))) (perf G _) (map_natCast y p ▸ un ch)
    (RingHom.comp_assoc ..) (by rw [← ex, RingHom.comp_assoc]) (tri G N ch (ker_res cy)) cu (exists_kill G N ch good (ker_res cy) th₀) has
    (theta_mul G.1 (Branches₂.nice_blk G.unob (Branches₂.std_blk b)) (ker_res cx) th) fun T m => by
      obtain ⟨a, c, ne, u⟩ := exists_thetaValue G.1 N m
      obtain ⟨q, e⟩ := (un ne).dvd (a := y a)
      have h := And.intro (th₀ T m a c u) (th T m a c u)
      simp only [← ex, RingHom.comp_apply, e, RingHom.map_mul] at h
      exact ⟨q, ((un ne).map (residue U)).mul_left_cancel h.1.symm, (((un ne).map j).map (residue R)).mul_left_cancel h.2⟩
  exact ⟨val', c, fun T m a c u => (congrArg _ (res T m)).trans (th T m a c u)⟩
end

section
variable [IsArtinianRing R] {x : 𝒰 (OO W) D.K n →+* R} (cx : (maximalIdeal R).comap x = (blk D b).locus 𝔶 S)
  (le : 𝔱.family n b S (hecke ((blk D b).locus 𝔶 S)) m ≤ RingHom.ker (x.comp (data (OO W) D.K n).toRingHom))
include cx le

theorem isComp {val} (c : 𝔞.Cuts (𝔱.crit n b S) (x.comp (data (OO W) D.K n).toRingHom) val) (th : 𝔞.IsTheta 𝔶 ((residue R).comp x) (residue R ∘ val)) :
    Rat.IsComp 𝔱 n b S (𝔞.set n) (x.comp (data (OO W) D.K n).toRingHom) val := by
  obtain ⟨e, c, su⟩ := c
  obtain ⟨_, rel⟩ := (G.ribbon rfl).2.2 m
  have N := Branches₂.nice_blk G.unob (Branches₂.std_blk b)
  have ch : _ ∉ _ := (G.unob.p_mem (G.unob.at_of_std (Branches₂.std_blk b))).1
  have ord : (𝔱.fr n S).Has ((𝔱.fr n S).ord _) ((residue R).comp (x.comp (data (OO W) D.K n).toRingHom)) (residue R ∘ val) := by
    obtain ⟨T, -, ne, z⟩ := exists_kill G N ch G.good (ker_res cx) th
    have c := c.map (residue R)
    rw [← RingHom.comp_assoc] at c ⊢
    exact ⟨c.1, vec_left (tri G N ch (ker_res cx)) z c.2 ne⟩
  exact ⟨⟨‹_›, rel.trans le, val, c.has, ord⟩, isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.lift_surjective_of_surjective (𝔱.family n b S (hecke ((blk D b).locus 𝔶 S)) m)
    (f := (x.comp (data (OO W) D.K n).toRingHom).rangeRestrict) (fun _ m => Subtype.ext (le m)) (RingHom.rangeRestrict_surjective _)), ord, e, su, c⟩

theorem exists_isComp (P : Inner ((blk D b).locus 𝔶 S) 𝔭 𝔶) (alone : 𝔞.Alone 𝔶 b 𝔭) (good : ¬ 𝔞.Bad 𝔶 b 𝔭) :
    ∃ val, Rat.IsComp 𝔱 n b S (𝔞.set n) (x.comp (data (OO W) D.K n).toRingHom) val ∧ 𝔞.IsTheta 𝔶 ((residue R).comp x) (residue R ∘ val) ∧
      ∀ T ∈ (𝔱.fr n S).polys (𝔞.set n), ∃ a, ∃ u ∉ 𝔭, x u * val T = x a := by
  have : ArtinSoluble.CA.IsCNL R := {}
  obtain ⟨val, d, c, r⟩ := G.regular rfl P alone good (ker_res cx) (g := x.comp (data (OO W) D.K n).toRingHom) (fun _ => rfl) le
  exact ⟨val, isComp G cx le c d.theta, d.theta, fun T m => let ⟨a, u, h⟩ := r T (Subring.closure_mono (Set.union_subset_union_left _ letter) m); ⟨data _ _ n a, data _ _ n u, h⟩⟩
end

end ArtinAllFields.EF.ParallelLoci.RegularCompressions
