import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.CoefficientEigenvectors
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.CompressionUniqueness
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials.SelectingPolynomial
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] {D : Setting p} {A : D.Cls} {X : Ctx W A} {n b m : ℕ} {S : D.K.Lev}

theorem like_graph {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K} {τ : 𝔣.Tower 𝔫} {Z : Set (𝔣.Ops 𝔫)} {g : 𝕋 (OO W) D.K n →+* R} {val} (h : 𝔣.Has τ g val) (hZ : ∀ T ∈ Z, 𝔣.IsLetter T)
    {f U t} (mf : f ∈ 𝔣.polys Z) (m : (U, t) ∈ ThetaCoefficients.graph 𝔣 𝔫) : Like val (U * f) f (g t) := fun T => by
  have : ∀ x ∈ ThetaCoefficients.graph 𝔣 𝔫, ∀ T, val (T * x.1 * f) = g x.2 * val (T * f) := ThetaCoefficients.closure_right ((ThetaCoefficients.valAdd h).comp (.mulRight f)) g <| by
    rintro _ (⟨v, k, m, rfl⟩ | ⟨a, rfl⟩) T
    · have := (ParallelLoci.RegularCompressions.has_sandwich h hZ v m k T (Subring.one_mem _) mf).1
      rw [one_mul, one_mul] at this
      exact this
    · exact ThetaCoefficients.val_smul h a fun i => show T i * a i • 1 * f i = a i • (T i * f i) by rw [mul_smul_one, smul_mul_assoc]
  rw [mul_assoc, ← mul_assoc T]
  exact ⟨ThetaCoefficients.val_left h _ m _, this _ m T⟩

seal Frame.cx Frame.op ComplexChoices.crit ComplexChoices.comp Frame.ord
variable {𝔥 : Ideal (𝕋 (OO W) D.K n)} {f : X.polys n S} (L : IsHighLevel X n b S) (r : Reg X b S 𝔥)
include L r

theorem tri {k : Type} [Field k] {y : 𝕋 (OO W) D.K n →+* k} (e : RingHom.ker y = 𝔥) :
    InductionComplexes.Tri ((X.𝔱.fr n S).op ((X.𝔱.fr n S).ord X.𝔱.𝔫) y) ((X.𝔱.fr n S).op (X.𝔱.crit n b S) y) ((X.𝔱.fr n S).op (X.𝔱.comp n b S) y) := by
  have l := L.family.one.le.trans (r.ge.trans e.ge)
  refine X.𝔱.triangle L.deep L.fits y (Ne.isUnit fun z => r.char (e.le ((map_natCast y p).trans z))) ((L.family.ge 1).trans l) (l ?_)
  simpa using (L.family.mul 0 1).2 (L.family.zero.ge trivial)

theorem seed_of {K : Type} [Field K] {g : 𝕋 (OO W) D.K n →+* K} (ker : RingHom.ker g = 𝔥) (fr : ∀ t, ∃ a c, g c ≠ 0 ∧ g c * t = g a)
    (univ : ∀ (k : Type) [Field k] (y : 𝕋 (OO W) D.K n →+* k), RingHom.ker y = 𝔥 → ∃ φ : K →+* k, φ.comp g = y) {e : X.Ops n S →₀ K} {θ : X.Ops n S → K}
    (su : ∀ T ∈ e.support, T ∈ (X.𝔱.fr n S).polys ∅) (o : (X.𝔱.fr n S).CutsOutRankOneEigenmodule ((X.𝔱.fr n S).ord X.𝔱.𝔫) g e θ) (th : IsTh X b g θ) (un : IsHeckeThetaUnit X b 𝔥 (.single f 1))
    (z : ∀ j, HomologicalComplex.homologyMap ((X.𝔱.fr n S).op (X.𝔱.comp n b S) (RankInduction₂.gen 𝔥) f.1) j = 0) :
    ∃ z : HeckePolynomial₂ X n S, IsHeckeThetaUnit X b 𝔥 z ∧ CutsAt X b 𝔥 z ∧ ∃ s ∉ 𝔥, ∀ {R : Type} [CommRing R] {τ} {y : 𝕋 (OO W) D.K n →+* R} {val : X.Ops n S → R},
      (X.𝔱.fr n S).Has τ y val → Like (lin X val) (mp y z) (.single f 1) (y s) := by
  subst ker
  obtain ⟨d, c, ne, hc⟩ := exists_common fr e.support e
  choose! t ht using fun T m => ThetaCoefficients.exists_graph (su T m)
  choose! ι hι using fun T m => show ∃ U : X.polys n S, U.1 = T from ⟨⟨T, ThetaCoefficients.polys_mono (su T m)⟩, rfl⟩
  have like {R : Type} [CommRing R] {τ} {y : 𝕋 (OO W) D.K n →+* R} {val : X.Ops n S → R} (h : (X.𝔱.fr n S).Has τ y val) :
      Like (lin X val) (mp y (∑ T ∈ e.support, .single (ι T * f) (c T))) (.single f 1) (y (∑ T ∈ e.support, c T * t T)) :=
    like_sum c fun T m U => by simpa only [Subring.coe_mul, hι T m] using like_graph h L.letter f.2 (ht T m) U.1
  have ns : g (∑ T ∈ e.support, c T * t T) ≠ 0 := by
    rwa [map_sum, Finset.sum_congr rfl fun T m => by rw [g.map_mul, hc T m, ← ThetaCoefficients.val_graph o.has (ht T m), mul_assoc], ← Finset.mul_sum, ThetaCoefficients.sum_one o, mul_one]
  refine ⟨_, ?_, fun k _ y h => ?_, _, ns, @like⟩
  · rw [th.unit_iff L r] at un ⊢
    rw [mp_single, g.map_one] at un
    rw [(like o.has).val]; exact mul_ne_zero ns un
  · obtain ⟨φ, rfl⟩ := univ k y h
    obtain ⟨-, v, pr, -⟩ := o.map φ
    exact rank_tri (tri L r h) ThetaCoefficients.op_mul (f := f) (fun i => ParallelLoci.RegularCompressions.kills_map h (z i)) pr hι (y := φ.comp g) (c := c) (r := φ (g d))
      (fun T m => by rw [φ.comp_apply, hc T m, φ.map_mul]) rfl

theorem exists_seed (l : (X.𝔱.fr n S).IsLine X.𝔱.𝔫 𝔥) (un : IsHeckeThetaUnit X b 𝔥 (.single f 1))
    (z : ∀ j, HomologicalComplex.homologyMap ((X.𝔱.fr n S).op (X.𝔱.comp n b S) (RankInduction₂.gen 𝔥) f.1) j = 0) :
    ∃ z : HeckePolynomial₂ X n S, IsHeckeThetaUnit X b 𝔥 z ∧ CutsAt X b 𝔥 z ∧ ∃ s ∉ 𝔥, ∀ {R : Type} [CommRing R] {τ} {y : 𝕋 (OO W) D.K n →+* R} {val : X.Ops n S → R},
      (X.𝔱.fr n S).Has τ y val → Like (lin X val) (mp y z) (.single f 1) (y s) := by
  have := r.prime
  obtain ⟨e, su, o⟩ := l.line
  exact seed_of L r (g := RankInduction₂.gen 𝔥) (Ideal.ext fun _ => ThetaCoefficients.gen_eq_zero) (fun t => let ⟨a, c, m, e⟩ := ThetaCoefficients.exists_frac t; ⟨a, c, ThetaCoefficients.gen_eq_zero.not.2 m, e⟩)
    (fun _ _ _ => ParallelLoci.RegularCompressions.exists_gen) su o (fun T m _ _ => ThetaCoefficients.th_mono L.deep L.line l r.ge L.letter m) un z

omit L in
theorem unit_of {𝔮 : Ideal (𝒰 (OO W) D.K n)} (q : 𝔮.IsPrime) (l : X.Y n b S ≤ 𝔮) (e : RankInduction₂.hecke 𝔮 = 𝔥) {a c} (ne : a ∉ 𝔮) (h : (X.𝔱.fr n S).ThU (X.Y n b S) f.1 a c) :
    IsHeckeThetaUnit X b 𝔥 (.single f 1) := by
  subst e
  obtain ⟨v, u, m, t⟩ := r.th f.1 f.2
  refine ⟨u, m, v, fun z => q.mul_notMem ne m ((𝔮.sub_mem_iff_left (𝔮.mul_mem_right c z)).1 (l (h _ _ t))), ?_⟩
  rw [mp_single, lin_single, RingHom.map_one, one_mul]; exact t

end ArtinAllFields.EF.Rat.ThinPolynomials.SelectingPolynomial
