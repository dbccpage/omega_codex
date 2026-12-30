import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.Projectors
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions.ThetaValues
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions.LocalRings
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.JetComparison.GermDescent
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {X : Ctx W A} {n b m : ℕ} {S : D.K.Lev}
variable {U R R' : Type} [CommRing U] [CommRing R] [CommRing R'] {y : 𝕋 (OO W) D.K n →+* R} {val : X.Ops n S → R} {𝔥 𝔥' : Ideal (𝕋 (OO W) D.K n)}
seal Frame.cx Frame.op ComplexChoices.crit Frame.ord

@[simp] theorem lin_single (T : X.polys n S) (a : R) : lin X val (.single T a) = a * val T.1 := ev_single ..
theorem lin_mp (φ : R →+* R') (g) : lin X (φ ∘ val) (mp φ g) = φ (lin X val g) := ev_mp φ g
theorem gen_ev (γ : X.Gen n b m S) (g) : γ.ev g = lin X γ.val (mp γ.x g) := (ev_sum ..).symm
theorem plainToLadder_dataP (r) : plainToLadder (OO W) D n (plainDataHom _ D n r) = RankInduction₂.data _ _ n r := DFunLike.congr_fun JetLifting.plainToLadder_data r
theorem comap_dataP_eq_hecke (𝔮 : Ideal (𝒰 (OO W) D.K n)) : (𝔮.comap (plainToLadder _ D n)).comap (plainDataHom _ D n) = RankInduction₂.hecke 𝔮 := Ideal.ext fun _ => by simp only [Ideal.mem_comap, plainToLadder_dataP]
theorem comp_dataP (x : 𝒰 (OO W) D.K n →+* R) : (x.comp (plainToLadder (OO W) D n).toRingHom).comp (plainDataHom (OO W) D n).toRingHom = x.comp (RankInduction₂.data (OO W) D.K n).toRingHom :=
  RingHom.ext fun r => congrArg x (plainToLadder_dataP r)

theorem eventually_isHighLevel (ok : X.Ok) (s : IsSeg D 0 n b) (ribbonData : ∀ᶠ S in high A, IsPlainRibbon X n b S) : ∀ᶠ S in high A, IsHighLevel X n b S := by
  filter_upwards [ribbonData, high_le (X.𝔜.base 0 n).eventually_isUnobstructed, high_le (far_isLevel (A := A)), ok.letter n, ok.line 0 n b, ok.segmentFamilies.family s, ok.calm s] with S r U l z li f ⟨⟨𝔮, N, _, pu, _⟩, _⟩
  have q := (JetComparison.inner (b := b) U).prime
  exact ⟨s.le, l.1, U, ok.loc, z, li, f, r, pu _ q le_rfl N.ge (by rw [codim, Ideal.map_quotient_self, Ideal.height_bot]; exact zero_le_one)⟩

theorem Reads.has [IsLocalRing R] (r : Reads X b y val) : (X.𝔱.fr n S).Has (X.𝔱.crit n b S) y val := let ⟨_, _, h⟩ := r.on_; h.has

section
variable {k : Type} [Field k] {y : 𝕋 (OO W) D.K n →+* k} {θ : X.Ops n S → k} (t : IsTh X b y θ) (r : Reg X b S (RingHom.ker y))
include t r
theorem IsTh.frac (g : HeckePolynomial₂ X n S) : ∃ a c, y c ≠ 0 ∧ RankInduction₂.gen (RankInduction₂.hecke (X.Y n b S)) c *
    lin X ((X.𝔱.fr n S).theta (RankInduction₂.hecke (X.Y n b S))) (mp (RankInduction₂.gen (RankInduction₂.hecke (X.Y n b S))) g) = RankInduction₂.gen (RankInduction₂.hecke (X.Y n b S)) a ∧ y c * lin X θ (mp y g) = y a :=
  frac_ev (fun T => let ⟨a, c, ne, h⟩ := r.th T.1 T.2; ⟨a, c, ne, h, t _ T.2 _ _ h⟩) g
end

variable (L : IsHighLevel X n b S)
include L
theorem IsHighLevel.deep : S.IsDeep := (show A.Level from ⟨S, L.level⟩).isDeep
theorem IsHighLevel.reg (r : RegAt (RankInduction₂.hecke (X.Y n b S)) 𝔥) (c : (p : 𝕋 (OO W) D.K n) ∉ 𝔥) : Reg X b S 𝔥 :=
  have i := JetComparison.inner (b := b) L.unob
  ⟨r.1, r.le, c, fun _ => L.line.defAt L.deep i.prime ((L.unob.nice (L.unob.at_of_std JetComparison.std_nil)).ge.trans i.ge) L.letter r⟩

variable [IsLocalRing R] [IsLocalRing R']
theorem IsHighLevel.reads (c : IsComp X.𝔱 n b S (X.Z n S) y val) (e : (maximalIdeal R).comap y = RankInduction₂.hecke (X.Y n b S)) : Reads X b y val := by
  have q := L.line.prime
  refine ⟨by rw [e]; exact ⟨q, le_rfl, L.line.char, fun _ _ => ThetaCoefficients.exists_frac _⟩, c.on, fun T _ α β h => ?_⟩
  obtain ⟨φ, k⟩ := ParallelLoci.RegularCompressions.exists_gen (ParallelLoci.RegularCompressions.ker_res e)
  rw [L.line.unique φ (val := residue R ∘ val) (by rw [k]; exact c.ord), ← k]
  exact (φ.map_mul _ _).symm.trans (congrArg φ h)
theorem IsHighLevel.nonempty (pos : 0 < m) : Nonempty (X.Gen n b m S) := by
  obtain ⟨R, _, _, g, val, e, k, c, -⟩ := L.pure m pos
  exact ⟨⟨R, g.comp (plainToLadder (OO W) D n).toRingHom, val, by rw [← Ideal.comap_comap, e]; rfl, by rw [(L.ribbonData.2 m).2.1, ← k]; rfl, by rwa [comp_dataP]⟩⟩
theorem IsHighLevel.plain {x : PlainUniversalRingEmpty (OO W) D n →+* R} (k : RingHom.ker x = X.C n b m S) : RingHom.ker (x.comp (plainDataHom (OO W) D n).toRingHom) = fam X n b m S := by
  rw [fam, ← (L.ribbonData.2 m).2.2, ← k]; rfl
theorem IsHighLevel.gen (γ : X.Gen n b m S) : Reads X b (γ.x.comp (plainDataHom (OO W) D n).toRingHom) γ.val ∧
    (maximalIdeal γ.R).comap (γ.x.comp (plainDataHom (OO W) D n).toRingHom) = RankInduction₂.hecke (X.Y n b S) ∧
    RingHom.ker (γ.x.comp (plainDataHom (OO W) D n).toRingHom) = fam X n b m S :=
  have e : (maximalIdeal γ.R).comap (γ.x.comp (plainDataHom (OO W) D n).toRingHom) = RankInduction₂.hecke (X.Y n b S) := by rw [← Ideal.comap_comap, γ.pt]; exact comap_dataP_eq_hecke _
  ⟨L.reads γ.comp e, e, L.plain γ.ker⟩

theorem Reads.isCoef (r : Reads X b y val) : IsCoef (lin X val) := isCoef_of (ThetaCoefficients.val_one r.has) fun T T' => by
  obtain ⟨θ, h⟩ := L.line.exists_hom L.letter
  obtain ⟨a, c, m, u⟩ := r.reg.th _ T.2
  obtain ⟨a', c', m', v⟩ := r.reg.th _ T'.2
  have := r.theta _ (T * T').2 (a * a') (c * c') (by
    rw [Frame.Th, ← h] at u v ⊢
    rw [RingHom.map_mul, RingHom.map_mul, RingHom.map_mul, ← u, ← v, mul_mul_mul_comm])
  rw [RingHom.map_mul, RingHom.map_mul, ← r.theta _ T.2 _ _ u, ← r.theta _ T'.2 _ _ v, mul_mul_mul_comm] at this
  exact mul_left_cancel₀ (mul_ne_zero (mt (residue_eq_zero_iff _).1 m) (mt (residue_eq_zero_iff _).1 m')) this
theorem Reads.akin (r : Reads X b y val) (φ : R →+* R') {val' : X.Ops n S → R'} (r' : Reads X b (φ.comp y) val') :
    Akin (lin X val') (lin X (φ ∘ val)) ∧ Akin (lin X (φ ∘ val)) (lin X val') := by
  obtain ⟨e, su, o⟩ := r.on_
  obtain ⟨e', su', o'⟩ := r'.on_
  have a : Akin (lin X val') (lin X (φ ∘ val)) := (proj_akin _ (Frame.exists_opHom ..) (fun T m => su T (Finsupp.support_mapRange m)) (o.map φ).2 o'.has.2).2 <| by
    rw [toPoly_map]
    refine unit_push φ (v := fun T : X.polys n S => val T.1) (fun T => ?_) (by rw [(proj_akin _ (Frame.exists_opHom ..) su o.2 o.has.2).1]; exact isUnit_one)
    obtain ⟨a, c, ne, h⟩ := r.reg.th _ T.2
    exact ⟨y a, y c, not_not.1 ne, r.theta _ T.2 _ _ h, r'.theta _ T.2 _ _ h⟩
  obtain ⟨one, k⟩ := proj_akin _ (Frame.exists_opHom ..) su' o'.2 (o.map φ).has.2
  refine ⟨a, k (.of_map (residue R') (lin X (φ ∘ val) _) ?_)⟩
  rw [a.res (r'.isCoef L) (ev_one.trans (ThetaCoefficients.val_one (o.map φ).has)), lin, one, map_one]; exact isUnit_one
theorem IsTh.unit_iff {k : Type} [Field k] {y : 𝕋 (OO W) D.K n →+* k} {θ : X.Ops n S → k} (t : IsTh X b y θ) (r : Reg X b S (RingHom.ker y)) (g : HeckePolynomial₂ X n S) :
    IsHeckeThetaUnit X b (RingHom.ker y) g ↔ lin X θ (mp y g) ≠ 0 := by
  refine ⟨fun ⟨u, _, v, ne, e⟩ z => ne ((frac_move (t.frac r g) (fun _ z => r.ge (ThetaCoefficients.gen_eq_zero.1 z)) e).symm.trans (mul_eq_zero_of_right _ z)), fun ne => ?_⟩
  obtain ⟨a, c, n, e, f⟩ := t.frac r g
  exact ⟨c, n, a, f.symm.trans_ne (mul_ne_zero n ne), e⟩
theorem Reads.unit_iff (r : Reads X b y val) (g : HeckePolynomial₂ X n S) : IsHeckeThetaUnit X b ((maximalIdeal R).comap y) g ↔ IsUnit (lin X val (mp y g)) := by
  have k := ParallelLoci.RegularCompressions.ker_res (y := y) rfl
  rw [← k, r.theta.unit_iff L (k ▸ r.reg), ← mp_mp, lin_mp, residue_ne_zero_iff_isUnit]

end ArtinAllFields.EF.Rat.ThinPolynomials
