import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.CompressionExistence
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.Projectors
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.RankOpenness.FrameComplexes
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Clear
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {X : Ctx W A} {n b m : ℕ} {S : D.K.Lev}
variable {𝔥 : Ideal (𝕋 (OO W) D.K n)} (L : IsHighLevel X n b S) (r : Reg X b S 𝔥)
seal Frame.cx Frame.op
include L

theorem RankOpenness.sum_ne {R : Type} [CommRing R] [IsLocalRing R] {y : 𝕋 (OO W) D.K n →+* R} {val : X.Ops n S → R} (re : Reads X b y val) {g : HeckePolynomial₂ X n S}
    (un : IsHeckeThetaUnit X b ((maximalIdeal R).comap y) g) : (g.coeff.sum fun T a => (residue R).comp y a * (residue R ∘ val) T.1) ≠ 0 := by
  have := (((re.unit_iff L g).1 un).map (residue R)).ne_zero
  rwa [← lin_mp, mp_mp, lin, ev_sum] at this

theorem RankOpenness.tri {k : Type} [Field k] {y : 𝕋 (OO W) D.K n →+* k} (r : Reg X b S (RingHom.ker y)) :
    InductionComplexes.Tri ((X.𝔱.fr n S).op ((X.𝔱.fr n S).ord X.𝔱.𝔫) y) ((X.𝔱.fr n S).op (X.𝔱.crit n b S) y) ((X.𝔱.fr n S).op (X.𝔱.comp n b S) y) :=
  have l : Purity₃.fixed _ n b S ≤ RingHom.ker y := fun _ m => r.ge ((RankInduction₂.Branches₂.nice L.unob (RankInduction₂.Branches₂.std_blk b)).ge (Purity₃.fixed_le m))
  X.𝔱.triangle L.deep L.fits _ (.mk0 _ fun z => r.char ((map_natCast y p).trans z)) (le_sup_left.trans l) (l (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))

include r

theorem near_reg : ∃ u ∉ 𝔥, ∀ 𝔯 : Ideal _, 𝔯.IsPrime → RankInduction₂.hecke (X.Y n b S) ≤ 𝔯 → u ∉ 𝔯 → Reg X b S 𝔯 := by
  obtain ⟨u, ne, h⟩ := RankOpenness.common r.prime (L.line.fg_span L.deep (X.polys n S)) (Set.forall_mem_image.2 r.th)
  exact ⟨u * p, r.prime.mul_notMem ne r.char, fun 𝔯 q le ne => ⟨q, le, fun m => ne (𝔯.mul_mem_left _ m),
    fun T m => (h _ ⟨T, m, rfl⟩).imp fun a e => ⟨u, fun m => ne (𝔯.mul_mem_right _ m), e⟩⟩⟩

omit r in
theorem RankOpenness.unit_aeval {z : HeckePolynomial₂ X n S} (un : IsHeckeThetaUnit X b 𝔥 z) : ∃ c : 𝕋 (OO W) D.K n, ∃ a ∉ 𝔥, ∀ (Q : Polynomial (𝕋 (OO W) D.K n)) (𝔯 : Ideal _), Q.eval a ∉ 𝔯 →
    IsHeckeThetaUnit X b 𝔯 (Polynomial.aeval (c • z) Q) := by
  obtain ⟨c, -, a, ne, e⟩ := un
  exact ⟨c, a, ne, fun Q 𝔯 ne => ⟨1, fun m => ne (𝔯.mem_of_one_mem m _), _, ne, RankOpenness.ev_aeval (L.line.exists_hom L.letter) e Q⟩⟩

theorem near_cuts {z : HeckePolynomial₂ X n S} (un : IsHeckeThetaUnit X b 𝔥 z) (c : CutsAt X b 𝔥 z) : ∃ Q : Polynomial (𝕋 (OO W) D.K n), ∃ u ∉ 𝔥,
    ∀ 𝔯 : Ideal _, 𝔯.IsPrime → RankInduction₂.hecke (X.Y n b S) ≤ 𝔯 → u ∉ 𝔯 → IsHeckeThetaUnit X b 𝔯 (Polynomial.aeval z Q) ∧ CutsAt X b 𝔯 (Polynomial.aeval z Q) := by
  obtain ⟨Y, ρ, pf, F⟩ := RankOpenness.exists_fib L.deep (X.𝔱.isFin L.deep L.fits (X.𝔱.crit n b S) (.tail _ (.head _)))
  obtain ⟨d, a, na, uQ⟩ := RankOpenness.unit_aeval L un
  have := r.prime
  obtain ⟨K, _, x, rfl⟩ : ∃ (K : Type) (_ : Field K) (x : 𝕋 (OO W) D.K n →+* K), RingHom.ker x = 𝔥 := ⟨_, inferInstance, RankInduction₂.gen 𝔥, RankOpenness.ker_gen 𝔥⟩
  obtain ⟨R, _, _, y, val, re, cy⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (y : 𝕋 (OO W) D.K n →+* R) (val : X.Ops n S → R),
      Reads X b y val ∧ (maximalIdeal R).comap y = RankInduction₂.hecke (X.Y n b S) :=
    (L.nonempty one_pos).elim fun γ => ⟨γ.R, _, γ.loc, _, _, (L.gen γ).1, (L.gen γ).2.1⟩
  obtain ⟨e, -, h⟩ := re.on_
  obtain ⟨Q', Q, e, ne, k⟩ := RankOpenness.spread_cuts (φ := x) pf r.char na r.ge ((F x).down_rep pf r.char d (g := z) (RankOpenness.low_rank (c K x rfl).1))
    (fun i l => (F x).down_rep pf r.char d (g := z) (RankOpenness.low_rank ((c K x rfl).2 i l)))
    fun Q k => by_contra fun ne => RankOpenness.sum_ne L re (uQ Q _ fun m => ne (cy.le m)) ((F ((residue R).comp y)).null (h.has.map (residue R)).2 k)
  refine ⟨Q', _, ne, fun 𝔯 _ le ne => ⟨e ▸ uQ Q 𝔯 ne, ?_⟩⟩
  rintro _ _ y rfl
  exact ⟨(F y).up (k y le ne).1, fun i l => (F y).up ((k y le ne).2 i l)⟩

theorem near_ord {f : X.polys n S} (un : IsHeckeThetaUnit X b 𝔥 (.single f 1))
    (z : ∀ j, HomologicalComplex.homologyMap ((X.𝔱.fr n S).op (X.𝔱.comp n b S) (RankInduction₂.gen 𝔥) f.1) j = 0) :
    ∃ u ∉ 𝔥, ∀ (R : Type) [CommRing R] [IsLocalRing R] (y : 𝕋 (OO W) D.K n →+* R) (val : X.Ops n S → R), IsUnit (y u) → Reads X b y val →
      (X.𝔱.fr n S).Has ((X.𝔱.fr n S).ord _) ((residue R).comp y) (residue R ∘ val) := by
  obtain ⟨Y, ρ, pf, F⟩ := RankOpenness.exists_fib L.deep (X.𝔱.isFin L.deep L.fits (X.𝔱.comp n b S) (.tail _ (.tail _ (.head _))))
  obtain ⟨d, a, na, uQ⟩ := RankOpenness.unit_aeval L un
  have := r.prime
  obtain ⟨K, _, x, e⟩ : ∃ (K : Type) (_ : Field K) (x : 𝕋 (OO W) D.K n →+* K), RingHom.ker x = 𝔥 := ⟨_, inferInstance, RankInduction₂.gen 𝔥, RankOpenness.ker_gen 𝔥⟩
  replace z (j) := ParallelLoci.RegularCompressions.kills_map e (z j)
  subst e
  obtain ⟨Q, ne, k⟩ := RankOpenness.spread_null (φ := x) (s := fun _ => True) pf r.char na fun i _ => (F x).down_single pf r.char d (z i)
  refine ⟨_, ne, fun R _ _ y val u re => ?_⟩
  obtain ⟨e, -, h⟩ := re.on_
  have nz := RankOpenness.sum_ne L re (uQ Q _ fun m => m u)
  have rg := re.reg
  replace h := h.map (residue R)
  replace k := k ((residue R).comp y) (u.map (residue R)).ne_zero (Sh.top (n + 1) X.𝔱.𝔫.K) trivial
  rw [Polynomial.aeval_algHom_apply] at k
  rw [← ParallelLoci.RegularCompressions.ker_res (y := y) rfl] at rg
  exact ⟨h.1, RankOpenness.vec_first (RankOpenness.tri L rg) _ Subtype.val ((F _).up k) h.2 nz⟩

theorem near_theta (l : (X.𝔱.fr n S).IsLine X.𝔱.𝔫 𝔥) : ∃ u ∉ 𝔥, ∀ (k : Type) [Field k] (y : 𝕋 (OO W) D.K n →+* k) (θ : X.Ops n S → k),
    𝔥 ≤ RingHom.ker y → y u ≠ 0 → (X.𝔱.fr n S).Has ((X.𝔱.fr n S).ord _) y θ → IsTh X b y θ := by
  have := r.prime
  obtain ⟨e, su, h⟩ := l.line
  obtain ⟨u, ne, k⟩ := RankOpenness.near_line L.deep (X.𝔱.isFin L.deep L.fits _ (.head _)) (x := RankInduction₂.gen 𝔥) (RankOpenness.gen_ne.2 r.char)
    (fun y => let ⟨a, c, m, e⟩ := ThetaCoefficients.exists_frac y; ⟨a, c, RankOpenness.gen_ne.2 m, e⟩) h su
  refine ⟨u, RankOpenness.gen_ne.1 ne, fun _ _ y θ le nu has T m α β th => ?_⟩
  obtain ⟨a, k⟩ := k T
  replace le := (RankOpenness.ker_gen 𝔥).trans_le le
  exact frac_move ⟨a, u, nu, k h.has le_rfl, k has le⟩ (fun _ z => le z) (ThetaCoefficients.th_mono L.deep L.line l r.ge L.letter m th)

end ArtinAllFields.EF.Rat.ThinPolynomials
