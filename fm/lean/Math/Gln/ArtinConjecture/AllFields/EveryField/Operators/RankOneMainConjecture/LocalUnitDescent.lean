import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Integers
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring.Positive
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.UnitDistributions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.LinearFormExtension
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.RankOneMainConjecture
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (wildLev frob)
open ArtinSoluble.L (Chars)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af wild)
open ArtinAllFields.EF.Op.EulerCycleRatio (boundaryValueAtZeta evZ)
open ArtinAllFields.EF.Op.EulerCycleRatio.RatioDeterminant (rc lv)
variable {p k : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : L.Base p} [B.Over F.G] {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) {S : F.Lev}
  (V : ∀ v, L.Vec.Vectors (𝔬.M v) .one)

namespace LocalUnitDescent
open Iwasawa
open BoundaryRing₂ (cf)
variable {W O G : Type} [CommRing W] [IsCNL W] [CommRing O] [IsCNL O] [CommGroup G] [TopologicalSpace G] (i : W →+* O) [IsLocalHom i] (r : O →+ W)

inductive Rel : 𝔸 O G → 𝔸 W G → Prop
  | of (a y) : Rel (algebraMap O _ a * measureRingMap i y) (algebraMap W _ (r a) * y)
  | add {x y x' y'} : Rel x y → Rel x' y' → Rel (x + x') (y + y')

variable {i r} {x : 𝔸 O G} {y : 𝔸 W G}

theorem Rel.mul (h : Rel i r x y) (z) : Rel i r (x * measureRingMap i z) (y * z) := by
  induction h with
  | of a y => rw [mul_assoc, mul_assoc, ← map_mul]; exact .of ..
  | add _ _ a b => rw [add_mul, add_mul]; exact a.add b

theorem Rel.toCl {X : F.Lev} {x y} (h : Rel i r x y) (S) : Rel i r (glob X S x) (glob X S y) := by
  have c {R : Type} [CommRing R] [IsCNL R] (a) : glob X S (algebraMap R _ a) = algebraMap R (𝔸 R _) a := AlgHom.commutes _ (algebraMap R (𝕆 R) a)
  induction h with
  | of a y => rw [map_mul, map_mul, c, c, show glob X S (measureRingMap i y) = measureRingMap i (glob X S y) from push_mapCoeff ..]; exact .of ..
  | add _ _ a b => rw [map_add, map_add]; exact a.add b

theorem cf_algebraMap_mul [IsTopologicalGroup G] (a : O) (U q k) : cf U q k (algebraMap O _ a * x) = a * cf U q k x := q.induction_on fun g => EF.Op.BoundaryOperators.co_const a x U g k

theorem Rel.coeff_eq_retract_coeff [IsTopologicalGroup G] (h : Rel i r x y) (s : L.Fam.Retract.IsResidualRetraction i r) (U q k) : cf U q k y = r (cf U q k x) := by
  induction h with
  | of a y => rw [cf_algebraMap_mul, cf_algebraMap_mul, BoundaryRing₂.cf_amap_eq_map_cf, mul_comm a, s.lin, mul_comm]
  | add _ _ a b => simp only [map_add, a, b]

theorem total [IsTopologicalGroup G] [Ints p W] [Ints p O] (he : (Ints.e (p := p)).comp i = Ints.e) (s : L.Fam.Retract.IsResidualRetraction i r) (x : 𝔸 O G) : ∃ y, Rel i r x y := by
  have ex (ℓ : O →+ W) (l : ∀ (J : Ideal W), ∀ a ∈ J.map i, ℓ a ∈ J) : ∃ y : 𝔸 W G, ∀ U q k, cf U q k y = ℓ (cf U q k x) := by
    obtain ⟨n, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg s.rad (IsNoetherian.noetherian _)
    choose f e using fun z : 𝕆 O => (𝕆.exists_iff (c := fun k => ℓ (z.coeff k))).2 fun e => (𝕆.exists_iff.1 ⟨z, fun _ => rfl⟩ (n * e)).mono fun k m =>
      l _ _ (by rw [Ideal.map_pow]; rw [pow_mul] at m; exact Ideal.pow_right_mono le e m)
    exact ⟨mapAdd G (.mk' f fun a b => by ext k; simp only [e, (BoundaryRing₂.lin k).1, map_add]) x, fun U q k => by simp [BoundaryRing₂.measureCoeff_apply, e]⟩
  obtain ⟨n, b, y, e⟩ : ∃ (n : ℕ) (b : Fin n → O) (y : Fin n → 𝔸 W G), ∀ U q k, ∑ j, i (cf U q k (y j)) * b j = cf U q k x := by
    let := i.toAlgebra
    have := Ints.free he; have : Module.Finite W O := Ints.finite he
    let b := Module.finBasis W O
    choose y e using fun j => ex (b.coord j).toAddMonoidHom fun J a m => by simpa using Submodule.smul_top_le_comap_smul_top J (b.coord j) ((Ideal.smul_top_eq_map J).ge m)
    exact ⟨_, b, y, fun U q k => by simp only [e]; exact b.sum_repr _⟩
  rw [show x = ∑ j, algebraMap O _ (b j) * measureRingMap i (y j) from BoundaryRing₂.eq_of_forall_cf_eq fun U q k => by simp only [map_sum, cf_algebraMap_mul, BoundaryRing₂.cf_amap_eq_map_cf, mul_comm (b _), e]]
  exact Finset.sum_induction _ (∃ y, Rel i r · y) (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩) ⟨0, by simpa using Rel.of (i := i) (r := r) 0 (0 : 𝔸 W G)⟩ fun _ _ => ⟨_, .of ..⟩

variable (p) [IsFiniteZpModule p G] [PComplete p W] [PComplete p O] (s : L.Fam.Retract.IsResidualRetraction i r)
include p s

theorem Rel.isUnit (h : Rel i r x y) (u : IsUnit x) : IsUnit y := by
  have m := Ideal.mem_map_of_mem (aug (𝕆 O) G).toRingHom ((BoundaryRing₂.mem_map_iff_forall_measureCoeff_mem (p := p) (J := maximalIdeal O) (x := measureRingMap i y - x)).2 fun U q k => by
    rw [map_sub, BoundaryRing₂.cf_amap_eq_map_cf, h.coeff_eq_retract_coeff s]; exact Ideal.Quotient.eq.1 (s.res _))
  rw [Ideal.map_map, show (aug (𝕆 O) G).toRingHom.comp (algebraMap O _) = algebraMap O _ from RingHom.ext fun a => (aug (𝕆 O) G).commutes (algebraMap O _ a),
    ← 𝕆.maximalIdeal_eq, map_sub] at m
  have : IsUnit (aug _ G (measureRingMap i y)) := by_contra fun n => (Submodule.sub_mem_iff_right (maximalIdeal (𝕆 O)) n).1 m (u.map _)
  rw [measureRingMap, aug_mapCoeff] at this
  exact (Iwasawa.isUnit_iff (p := p) _).2 (.of_map _ _ this)

theorem Rel.exists_inc {u} (h : Rel i r (inc O G u) y) (un : IsUnit u) : ∃ v : (𝕀 W G)ˣ, y = inc W G v := by
  have c (U q n) : ((proj U (BoundaryRing₂.pos y)).coeff q).coeff n = r (((proj U u).coeff q).coeff n) := by simp [BoundaryRing₂.coeff_pos, h.coeff_eq_retract_coeff s, BoundaryRing₂.cf_inc_eq_ite]
  have e : mapCoeff G ((residue O).comp PowerSeries.constantCoeff) u = mapCoeff G (((residue O).comp i).comp PowerSeries.constantCoeff) (BoundaryRing₂.pos y) :=
    ext_coeff fun U q => by simp only [coeff_proj_mapCoeff, RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, c, s.res]
  have := ((congrArg IsUnit e).mp (un.map _)).map (aug _ G)
  rw [aug_mapCoeff] at this
  refine ⟨((Iwasawa.isUnit_iff (p := p) _).2 (PowerSeries.isUnit_iff_constantCoeff.2 (.of_map ((residue O).comp i) _ this))).unit, BoundaryRing₂.eq_of_forall_cf_eq fun U q k => ?_⟩
  simp only [IsUnit.unit_spec, h.coeff_eq_retract_coeff s, BoundaryRing₂.cf_inc_eq_ite, c, apply_ite r, map_zero]
end LocalUnitDescent

theorem Ext.exists_is {W : Type} [CommRing W] [IsCNL W] [PComplete p W] [Ints p W] (A : Ext p W) : ∃ r, L.Fam.Retract.IsResidualRetraction A.i r := by
  have he : (Ints.e (p := p)).comp A.i = Ints.e := RingHom.ext A.e_i
  let := A.i.toAlgebra
  have := Ints.free he; have : Module.Finite W A.O := Ints.finite he
  have := Ints.isDomain p W; have := Ints.isDomain p A.O; have := Ints.pid p (O := W)
  exact L.Fam.Retract.exists_is (Ints.injective he) (Module.finBasis W A.O) (fun x => ⟨_, (Module.finBasis W A.O).sum_repr x⟩)
    fun b => (Ints.residue_onto he (residue _ b)).imp fun _ e => Ideal.Quotient.eq.1 e.symm

theorem descend_unit {W : Type} [CommRing W] [IsCNL W] [PComplete p W] [Ints p W] (A : Ext p W) {θ Ξ : 𝔸 W S.LevelClassGroup} {u} (un : IsUnit u)
    (e : measureRingMap A.i θ = inc _ _ u * measureRingMap A.i Ξ) : ∃ v, IsUnit v ∧ θ = inc W _ v * Ξ := by
  obtain ⟨r, s⟩ := A.exists_is
  obtain ⟨_, h⟩ := LocalUnitDescent.total (RingHom.ext A.e_i) s (inc _ _ u)
  obtain ⟨v, rfl⟩ := h.exists_inc p s un
  obtain ⟨c, ec⟩ := ((IsUnit.of_map ((residue _).comp A.i) (r 1) (by simp [s.res])).map PowerSeries.C).map (algebraMap _ (𝕀 W S.LevelClassGroup))
  have : inc W _ v.1 * Ξ = inc W _ c.1 * θ := BoundaryRing₂.eq_of_forall_cf_eq fun U q k => by
    rw [(h.mul Ξ).coeff_eq_retract_coeff s, ← e, show inc W _ c.1 = algebraMap W _ (r 1) from ec ▸ Iwasawa.mapCoeff_algebraMap .., LocalUnitDescent.cf_algebraMap_mul, mul_comm, ← s.lin, mul_one, BoundaryRing₂.cf_amap_eq_map_cf]
  exact ⟨_, c⁻¹.isUnit.mul v.isUnit, by rw [map_mul, mul_assoc, this, ← mul_assoc, ← map_mul, c.inv_mul, map_one, one_mul]⟩

theorem descend {W : Type} [CommRing W] [IsCNL W] [PComplete p W] [Ints p W] (A : Ext p W) {X : F.Lev} (b : (𝔸 A.O X.H)ˣ) : ∃ c, IsUnit c ∧
    ∀ S θ Ξ u, IsUnit u → measureRingMap A.i θ = inc _ _ u * glob X S b.1 * measureRingMap A.i Ξ → ∃ v, IsUnit v ∧ θ = inc W _ v * glob X S c * Ξ := by
  have he : (Ints.e (p := p)).comp A.i = Ints.e := RingHom.ext A.e_i
  obtain ⟨r, s⟩ := A.exists_is
  obtain ⟨c, hc⟩ := LocalUnitDescent.total he s b.1
  refine ⟨c, hc.isUnit p s b.isUnit, ?_⟩
  rintro S θ Ξ _ ⟨u, rfl⟩ e
  obtain ⟨_, h⟩ := LocalUnitDescent.total he s (inc _ _ u⁻¹.1)
  obtain ⟨v, rfl⟩ := h.exists_inc p s u⁻¹.isUnit
  have h := h.mul θ
  rw [e, ← mul_assoc, ← mul_assoc, ← map_mul, u.inv_mul, map_one, one_mul] at h
  refine ⟨_, v⁻¹.isUnit, ?_⟩
  rw [mul_assoc, ← BoundaryRing₂.eq_of_forall_cf_eq fun U q k => (h.coeff_eq_retract_coeff s U q k).trans (((hc.toCl S).mul Ξ).coeff_eq_retract_coeff s U q k).symm, ← mul_assoc, ← map_mul, v.inv_mul, map_one, one_mul]

end ArtinAllFields.EF.MC.RankOneMainConjecture
