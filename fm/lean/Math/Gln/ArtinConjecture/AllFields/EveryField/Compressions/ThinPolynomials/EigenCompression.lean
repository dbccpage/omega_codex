import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.CoefficientEigenvectors
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.CompressionIndependence
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.OpenRankOneLocus
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials.SelectingPolynomial
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] {D : Setting p} {A : D.Cls} {X : Ctx W A} {n b m : ℕ} {S : D.K.Lev}

theorem ribbon_le {w : R} {I J 𝔯} (rb : IsRibbon w I J) (q : Ideal.IsPrime 𝔯) (l : I m ≤ 𝔯) : J ≤ 𝔯 := fun r h => by
  obtain ⟨u, hu, s, e⟩ := rb.flat m r (rb.one.ge h)
  refine q.mem_of_pow_mem m (l (rb.cancel m _ (u ^ m) (mt (rb.prime.mem_of_pow_mem m) hu) ?_))
  have := (I m).mem_of_dvd (sub_dvd_pow_sub_pow _ _ m) e
  rw [mul_pow, mul_pow] at this
  exact ((I m).sub_mem_iff_left ((rb.pow_mul m 0 _).2 (rb.zero.ge trivial))).1 this

theorem noeth_range {U : Type} [CommRing U] {I : Ideal U} (h : IsNoetherianRing (U ⧸ I)) {y : U →+* R} (l : I ≤ RingHom.ker y) : IsNoetherianRing y.range :=
  have := isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective l)
  isNoetherianRing_of_ringEquiv _ y.quotientKerEquivRange

theorem frac_push {U R' : Type} [CommRing U] [CommRing R'] {g : U →+* R'} {y : U →+* R} (l : RingHom.ker g ≤ RingHom.ker y) {s t a c u v} (un : IsUnit (y c))
    (i : g c * s = g a) (j : y c * t = y a) (e : g u * s = g v) : y u * t = y v := by
  have : y (u * a - c * v) = 0 := l (show g _ = 0 by simp only [map_sub, map_mul, ← i, ← e]; ring)
  simp only [map_sub, map_mul, ← j] at this
  exact un.mul_left_cancel (by linear_combination this)

variable {𝔥 : Ideal (𝕋 (OO W) D.K n)} {z : HeckePolynomial₂ X n S} (L : IsHighLevel X n b S)
include L

theorem fam_le {x : PlainUniversalRingEmpty (OO W) D n →+* R} (k : X.C n b m S ≤ RingHom.ker x) : fam X n b m S ≤ RingHom.ker (x.comp (plainDataHom (OO W) D n).toRingHom) :=
  fun _ h => k ((L.ribbonData.2 m).2.2.ge h)

theorem isComp [IsLocalRing R] [IsArtinianRing R] {y : 𝕋 (OO W) D.K n →+* R} {val : X.Ops n S → R} (r : Reads X b y val) (k : fam X n b m S ≤ RingHom.ker y)
    (h : (X.𝔱.fr n S).Has ((X.𝔱.fr n S).ord _) ((residue R).comp y) (residue R ∘ val)) : IsComp X.𝔱 n b S (X.Z n S) y val :=
  ⟨⟨‹_›, (L.family.ge m).trans k, val, r.on_.elim fun _ h => h.2.has, h⟩, noeth_range (L.family.noeth m) k, h, r.on_⟩

theorem near_form (q : 𝔥.IsPrime) (pos : 0 < m) (t : IsHeckeThin X b m 𝔥 z) {a : X.OperatorForm n S} {𝔭} (l : X.PlainLocus n b S ≤ overK 𝔭) (h : X.IsForm b m 𝔭 (mp (plainDataHom (OO W) D n).toRingHom z) a) :
    ∃ u ∉ 𝔥, ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : PlainUniversalRingEmpty (OO W) D n →+* R) {val : X.Ops n S → R}, IsUnit (x.comp (plainDataHom (OO W) D n).toRingHom u) →
      X.C n b m S ≤ RingHom.ker x → Reads X b (x.comp (plainDataHom (OO W) D n).toRingHom) val → Eig (lin X val) (mp (x.comp (plainDataHom (OO W) D n).toRingHom) z) →
        ∀ T ∈ X.polys n S, x (a 1) * val T = x (a T) := by
  obtain ⟨u, hu, v, hv, e⟩ := t.unit
  refine ⟨u * v, q.mul_notMem hu hv, @fun R _ _ x val un k r ei T mT => ?_⟩
  rw [RingHom.map_mul, IsUnit.mul_iff] at un
  have t' : IsHeckeThin X b m ((maximalIdeal R).comap (x.comp (plainDataHom (OO W) D n).toRingHom)) z := ⟨⟨u, not_not.2 un.1, v, not_not.2 un.2, e⟩, t.slim⟩
  obtain ⟨α, β, ne, sp⟩ := t'.spec L pos ⟨R, _, _, _, val, rfl, r⟩ (.single ⟨T, mT⟩ 1)
  obtain ⟨γ⟩ := L.nonempty pos
  obtain ⟨r', c', k'⟩ := L.gen γ
  obtain ⟨s, i⟩ := sp R _ val r le_rfl (fam_le L k)
  have j := (sp γ.R _ _ r' (c'.le.trans r.reg.ge) k'.ge).2
  have f := ((isForm_iff L l).1 h).2.2 γ ⟨T, mT⟩
  rw [ei.form s.unit, mp_single, lin_single, RingHom.map_one, one_mul] at i
  rw [mp_single, RingHom.map_one] at j
  rw [mp_mp] at f
  exact frac_push (γ.ker.le.trans k) (c := plainDataHom (OO W) D n β) (a := plainDataHom (OO W) D n α) (not_not.1 ne) j i f

variable (r : Reg X b S 𝔥) (un : IsHeckeThetaUnit X b 𝔥 z) (c : CutsAt X b 𝔥 z)
include r un c

theorem exists_thin (pos : 0 < m) : ∃ Q : Polynomial (𝕋 (OO W) D.K n), IsHeckeThin X b m 𝔥 (Polynomial.aeval z Q) := by
  have := L.family.noeth m
  obtain ⟨Λ, _, _, _, y, g, univ⟩ := ParallelLoci.RegularCompressions.exists_germ (J := fam X n b m S) r.prime ((L.family.anti pos).trans (L.family.one.le.trans r.ge))
  obtain ⟨val, Q, rd, pr⟩ := exists_true (m := m) L r un c (ParallelLoci.RegularCompressions.germ_comap g) fun _ => g.zero
  have o := (rd.isCoef L).one
  obtain ⟨Q, s⟩ := exists_isRankOneElement_aeval o (fun t => let ⟨a, c, m, e⟩ := g.surj t; ⟨a, c, g.unit.2 m, e⟩) pr
  refine ⟨Q, ParallelLoci.RegularCompressions.germ_comap g ▸ (rd.unit_iff L _).2 s.unit, fun γ => ?_⟩
  obtain ⟨r', c', k'⟩ := L.gen γ
  obtain ⟨φ, e⟩ := univ _ k'.ge fun t h => not_not.1 fun u => h (r.ge (c'.le u))
  rw [← e] at r' ⊢
  obtain ⟨i, j⟩ := rd.akin L φ r'
  have o' : lin X (φ ∘ val) 1 = 1 := by rw [← (mp φ).map_one, lin_mp, o, φ.map_one]
  rw [← mp_mp]
  exact (j.isRankOneElement_and_form_eq (i.isCoef (r'.isCoef L) o') (r'.isCoef L).one (s.map φ)).1

theorem near_eig : ∃ u ∉ 𝔥, ∀ {m} {R : Type} [CommRing R] [IsLocalRing R] (y : 𝕋 (OO W) D.K n →+* R), IsUnit (y u) → fam X n b m S ≤ RingHom.ker y →
    ∃ val : X.Ops n S → R, Reads X b y val ∧ Eig (lin X val) (mp y z) := by
  obtain ⟨u, hu, reg⟩ := near_reg L r
  obtain ⟨Q, v, hv, cut⟩ := near_cuts L r un c
  refine ⟨u * v, r.prime.mul_notMem hu hv, @fun m R _ _ y un k => ?_⟩
  rw [RingHom.map_mul, IsUnit.mul_iff] at un
  have q : ((maximalIdeal R).comap y).IsPrime := Ideal.comap_isPrime _ _
  have l := ribbon_le L.family.toIsRibbon q (k.trans (Ideal.ker_le_comap y))
  obtain ⟨i, j⟩ := cut _ q l (not_not.2 un.2)
  obtain ⟨val, Q', rd, pr⟩ := exists_true L (reg _ q l (not_not.2 un.1)) i j rfl k
  rw [mp_aeval, ← Polynomial.aeval_comp] at pr
  exact ⟨val, rd, eig_of_proj (rd.isCoef L).one pr⟩

end ArtinAllFields.EF.Rat.ThinPolynomials.SelectingPolynomial
