import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.SelectingPolynomialPart02
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.EigenCompression
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.FormExtension
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.HeckeRingRegularity
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.JetComparison.MeasureRatio
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.OperatorZeta
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] {D : Setting p} {A : D.Cls} {X : Ctx W A} {n b m : ℕ} {S : D.K.Lev}

theorem SelectingPolynomial.points (L : IsHighLevel X n b S) (s : Site X b S (X.B.P 0 n b S)) {𝔥} (e : (overK (X.B.P 0 n b S)).comap (plainDataHom (OO W) D n) = 𝔥) (r : Reg X b S 𝔥)
    (l : (X.𝔱.fr n S).IsLine X.𝔱.𝔫 𝔥) {f : X.polys n S} (un : IsHeckeThetaUnit X b 𝔥 (.single f 1))
    (null : ∀ j, HomologicalComplex.homologyMap ((X.𝔱.fr n S).op (X.𝔱.comp n b S) (RankInduction₂.gen 𝔥) f.1) j = 0) (pos : 0 < m) :
    ∃ a : X.OperatorForm n S, X.Free b m a ∧ ∃ u ∉ 𝔥, ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (x : PlainUniversalRingEmpty (OO W) D n →+* R) (y),
      x.comp (plainDataHom (OO W) D n).toRingHom = y → IsUnit (y u) → X.C n b m S ≤ RingHom.ker x →
      (∃ val, IsComp X.𝔱 n b S (X.Z n S) y val ∧ Eig (fun T : X.polys n S => val T.1) f ∧ ∀ T ∈ X.polys n S, x (a 1) * val T = x (a T)) ∧
      (𝔥 ≤ (maximalIdeal R).comap y → ∀ val, IsComp X.𝔱 n b S (X.Z n S) y val → Eig (fun T : X.polys n S => val T.1) f → ∀ T ∈ X.polys n S, x (a 1) * val T = x (a T)) := by
  obtain ⟨z, uz, cut, u₁, n₁, like⟩ := exists_seed L r l un null
  obtain ⟨Q, t⟩ := exists_thin L r uz cut pos
  obtain ⟨a, h⟩ := ThinPolynomials.exists_form L pos s (IsHeckeThin.isThin L (e ▸ t))
  have q := r.prime
  obtain ⟨u₂, n₂, fm⟩ := near_form L q pos t s.reg.le h
  obtain ⟨u₃, n₃, ex⟩ := near_eig L r uz cut
  obtain ⟨u₄, n₄, ord⟩ := near_ord L r un null
  obtain ⟨u₅, n₅, th⟩ := near_theta L r l
  obtain ⟨u₆, n₆, reg⟩ := near_reg L r
  refine ⟨a, ⟨_, h, fun T => by rw [coeff_mp]; exact frameFree_dataP _⟩, _, q.mul_notMem n₁ (q.mul_notMem n₂ (q.mul_notMem n₃ (q.mul_notMem n₄ (q.mul_notMem n₅ n₆)))),
    fun R _ _ _ x y hy u k => ?_⟩
  simp only [y.map_mul, IsUnit.mul_iff] at u
  obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆⟩ := u
  have iff {val : X.Ops n S → R} (rd : Reads X b y val) : Eig (lin X val) (mp y z) ↔ Eig (fun T : X.polys n S => val T.1) f :=
    rd.on_.elim fun _ h => ((like h.2.has).eig v₁).trans eig_single
  have key {val : X.Ops n S → R} (rd : Reads X b y val) (ei : Eig (lin X val) (mp y z)) : ∀ T ∈ X.polys n S, x (a 1) * val T = x (a T) := by
    subst hy
    exact fm x v₂ k rd (by rw [mp_aeval]; exact ei.aeval (rd.isCoef L).one _)
  refine ⟨?_, fun le val c ei => ?_⟩
  · have k' := hy ▸ fam_le L k
    obtain ⟨val, rd, ei⟩ := ex y v₃ k'
    exact ⟨val, isComp L rd k' (ord R y val v₄ rd), (iff rd).1 ei, key rd ei⟩
  · have rd : Reads X b y val := ⟨reg _ (Ideal.comap_isPrime _ _) (r.ge.trans le) (not_not.2 v₆), c.on,
      th _ _ _ (le.trans (ParallelLoci.RegularCompressions.ker_res rfl).ge) (v₅.map (residue R)).ne_zero c.ord⟩
    exact key rd ((iff rd).2 ei)

theorem exists_picks₂ (L : IsHighLevel X (2 * D.b) 0 S) (s : Site X 0 S (X.B.P 0 (2 * D.b) 0 S))
    (reg : RegAt (RankInduction₂.hecke (X.Y (2 * D.b) 0 S)) ((overK (X.B.P 0 (2 * D.b) 0 S)).comap (plainDataHom (OO W) D (2 * D.b))))
    (first : ∃ 𝔮, RankInduction₂.Nice (X.Y _ 0 S) 𝔮 (X.𝔜.pt 0 _) ∧ LocalAtP.Lifts 𝔮 (X.B.P 0 (2 * D.b) 0 S) ∧
      (X.𝔱.fr _ S).IsLine X.𝔱.𝔫 (RankInduction₂.hecke 𝔮) ∧ X.𝔱.NotBad _ 0 S (X.Z _ S) (X.𝔜.pt 0 _) 𝔮) : ∃ f : X.Ops (2 * D.b) S, X.Picks f := by
  obtain ⟨𝔮, N, li, line, f, mf, ⟨α, ne, β, -, th⟩, null⟩ := first
  have e : (overK (X.B.P 0 (2 * D.b) 0 S)).comap (plainDataHom (OO W) D _) = RankInduction₂.hecke 𝔮 := by rw [← comap_dataP_eq_hecke, li]
  have r := L.reg reg (by simpa only [Ideal.mem_comap, map_natCast] using s.char)
  rw [e] at r
  refine ⟨f, fun m pos => ?_⟩
  obtain ⟨a, free, u, hu, H⟩ := SelectingPolynomial.points L s e r line (f := ⟨f, mf⟩) (SelectingPolynomial.unit_of r N.prime N.ge rfl ne th) null pos
  rw [← e] at hu H
  obtain ⟨c, hc, cut⟩ := s.cut m
  refine ⟨a, free, ⟨_, s.prime.mul_notMem hu (s.prime.mul_notMem hc free.choose_spec.1.one), fun E z _ le ne R x ⟨pt, k⟩ => ?_⟩, _, hu, fun Q _ _ _ x un k => (H Q x _ rfl un k).1.imp fun _ h => ⟨h.1, h.2.2⟩⟩
  have unit {t} : IsUnit (x.f t) ↔ z (toK _ D Empty _ t) ≠ 0 := by rw [JetComparison.unit_iff, pt, AlgHom.comp_apply]
  simp only [map_mul, mul_ne_zero_iff] at ne
  have := IsArtinianRing.of_finite E.κ R
  obtain ⟨⟨val, cp, ei, -⟩, uq⟩ := H R x.f.toRingHom (x.f.comp (plainDataHom (OO W) D _)).toRingHom rfl (unit.2 ne.1) fun t h => JetComparison.kill x (unit.2 ne.2.1) (k (cut t h))
  refine ⟨⟨val, cp, fun T h => ei ⟨T, h⟩⟩, fun val o T h => ?_⟩
  rw [Ctx.value, Ring.eq_mul_inverse_iff_mul_eq _ _ _ (unit.2 ne.2.2), mul_comm (val T)]
  exact uq (fun t h u => unit.1 u (le h)) val o.1 (fun T => o.2 T.1 T.2) T h

end ArtinAllFields.EF.Rat.ThinPolynomials
