import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.CompressionUniqueness
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions.TriangleLines
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.CompressionExistence.ComplexSystems
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {X : Ctx W A} {n b m : ℕ} {S : D.K.Lev}
variable {U R R' : Type} [CommRing U] [CommRing R] [CommRing R'] {y : 𝕋 (OO W) D.K n →+* R} {val : X.Ops n S → R} {𝔥 𝔥' : Ideal (𝕋 (OO W) D.K n)}

theorem Tr.perf (L : IsHighLevel X n b S) (g : 𝕋 (OO W) D.K n →+* U) : Sh.Perf (p : U) ((X.𝔱.fr n S).cx (X.𝔱.crit n b S) g) := by
  obtain ⟨c, h⟩ := X.𝔱.isFin L.deep L.fits (X.𝔱.crit n b S) (.tail _ (.head _))
  rw [RankInduction₂.Frame.cx]
  exact h.perf (InductionComplexes.frame_datum_valid_of_isDeep _ L.deep) (InductionComplexes.frame_ae _ g) (.inl rfl)

seal RankInduction₂.Frame.cx RankInduction₂.Frame.op ComplexChoices.crit
variable (X n b S) in
abbrev Tr.sys : Tr.Sys (𝕋 (OO W) D.K n) (X.Ops n S) :=
  ⟨(X.𝔱.fr n S).cx (X.𝔱.crit n b S), (X.𝔱.fr n S).op (X.𝔱.crit n b S), (X.𝔱.fr n S).exists_opHom _, (X.𝔱.fr n S).exists_iso _⟩

theorem Pure.cuts (L : IsHighLevel X n b S) (h : Pure X b S 𝔥) : ∃ z : HeckePolynomial₂ X n S, IsHeckeThetaUnit X b 𝔥 z ∧ CutsAt X b 𝔥 z := by
  obtain ⟨R, _, _, y, val, e, r⟩ := h
  have reg := e ▸ r.reg
  obtain rfl := ParallelLoci.RegularCompressions.ker_res e
  obtain ⟨e, su, o⟩ := r.on_
  obtain ⟨z, ne, cu⟩ := (Tr.sys X n b S).cuts (X.polys n S) (y := (residue R).comp y) (val := residue R ∘ val)
    (Tr.charZero (IsScal.p_mem (p := p) (O := OO W)) (((residue R).comp y).comp (algebraMap (OO W) _)) fun z => reg.char ((map_natCast _ p).trans z))
    ⟨_, fun T m => su T (Finsupp.support_mapRange m), (o.map (residue R)).2⟩
    (fun T T' => by
      have := (r.isCoef L).mul (.single T 1) (.single T' 1)
      simp only [MonoidAlgebra.single_mul_single, lin_single, one_mul] at this
      exact this)
    fun T => let ⟨a, c, ne, t⟩ := reg.th _ T.2; ⟨a, c, ne, r.theta _ T.2 a c t⟩
  exact ⟨z, (r.theta.unit_iff L reg z).2 ne, cu⟩

theorem exists_true (L : IsHighLevel X n b S) (r : Reg X b S 𝔥) {z : HeckePolynomial₂ X n S} (u : IsHeckeThetaUnit X b 𝔥 z) (c : CutsAt X b 𝔥 z) [IsLocalRing R]
    (e : (maximalIdeal R).comap y = 𝔥) (k : fam X n b m S ≤ RingHom.ker y) : ∃ (val : X.Ops n S → R) (Q : Polynomial R), Reads X b y val ∧
      ∀ F F', lin X val (F * Polynomial.aeval (mp y z) Q * F') = lin X val F * lin X val F' := by
  obtain ⟨γ⟩ := L.nonempty (m := m) (Nat.pos_of_ne_zero (by rintro rfl; exact RingHom.ker_ne_top y (top_unique (L.family.zero.ge.trans k))))
  obtain ⟨g, pt, ker⟩ := L.gen γ
  generalize γ.x.comp (plainDataHom (OO W) D n).toRingHom = x at g pt ker
  obtain ⟨_, -, o⟩ := g.on_
  obtain ⟨v, Q, ⟨ε, su, on⟩, th, rel, eq⟩ := (Tr.sys X n b S).exists_true (X.polys n S) γ.comp.pt.art e (pt.le.trans r.ge) (ker.le.trans k) r.char (Tr.perf L) o.has.2 (g.isCoef L)
    ((X.𝔱.fr n S).Th (RankInduction₂.hecke (X.Y n b S))) g.theta r.th (z := z) c (by rintro _ _ g θ rfl t; exact (IsTh.unit_iff L t r z).1 u)
  exact ⟨v, Q, ⟨e ▸ r, ⟨ε, su, fun v m i T => ⟨rel _ _ _ fun _ a _ b => (ParallelLoci.RegularCompressions.has_sandwich o.has L.letter v m i T a b).1,
    rel _ _ _ fun _ a _ b => (ParallelLoci.RegularCompressions.has_sandwich o.has L.letter v m i T a b).2⟩, on⟩, th⟩, eq⟩

end ArtinAllFields.EF.Rat.ThinPolynomials
