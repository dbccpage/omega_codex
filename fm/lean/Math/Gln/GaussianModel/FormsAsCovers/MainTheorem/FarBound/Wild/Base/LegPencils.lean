import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.TotalSpaceBase
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.ChainMonomials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.BigPoles
import Gln.GaussianModel.FormsAsCovers.Cover.EulerCharacteristics.FibreClasses

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild.Base

open GaussianFoundations.Laurent Grand Grand.Limit Filter FormsAsCovers.Graph NumberField
open GaussianFoundations (Lin World)
open FormsAsCovers.Tests.Hecke (Good)

variable {L : Lin} [World L] [Arith L] {n M : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (base n)} {S : Total.Surface L n}
  [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] (T : Total 𝓖 𝓗 S) (full : T.IsFull)

def exponent : Exponent (base n) →+ (chained T full).counted.E :=
  (AddMonoidHom.single (fun j => (full.source.𝓕 j).E) (some ()))

theorem val_exponent (p φ) : (chained T full).counted.val p (exponent T full φ) = -(chain T full p).val φ :=
  .trans (congrArg _ (by simp [Total.lowExp]; exact (add_zero _).symm.trans (congrArg _ (Pi.single_zero _).symm))) ((val_lowExp T full p (-φ)).trans (map_neg ..))

variable {T full} (A : (chained T full).counted.Atlas)

def exponents : AddSubgroup (Exponent (base n)) where
  carrier := {φ | ∀ᶠ m in atTop, exponent T full φ ∈ (A.piece m).V}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' a b := (a.and b).mono fun _ h => map_add (exponent T full) .. ▸ add_mem h.1 h.2

theorem eventually_mem (φ) : ∀ᶠ A in (chained T full).counted.models, φ ∈ exponents A := Counted.eventually_mem ..

def monomials (Y : A.model.Over) : Monomials Y (chain T full) (exponents A) where
  x := AddChar.toMonoidHomEquiv.symm ((UltraPower.diag tripleUltrafilter).toRingHom.toMonoidHom.comp <| Y.change.hom.toRingHom.toMonoidHom.comp
    ((chained T full).counted.x.compAddMonoidHom ((exponent T full).comp (exponents A).subtype)).toMonoidHom).toHomUnits
  is φ := by
    obtain ⟨m, i⟩ := φ.2.exists
    convert isMonomial Y m ⟨_, i⟩ using 1
    exacts [funext fun p => (val_exponent T full p _).symm, Units.ext congr(UltraPower.diag tripleUltrafilter (Y.change.hom $((A.piece m).x ⟨_, i⟩))).symm]

theorem val_monomials (Y : A.model.Over) (φ) : ((monomials A Y).x φ).1 = UltraPower.diag tripleUltrafilter (Y.change.hom ((chained T full).counted.x (exponent T full φ))) := rfl

theorem val_half (p j) : T.val p (full.hom.exp (full.holds.half j)) = (T.place p).1.det.val (Total.legs (base n) (Pi.single j 1)) := by
  have e : Total.parts 𝓖 𝓗 S (full.hom.exp (full.holds.exp (Pi.single j 1))) = (0, 0, Pi.single j 1, 0) :=
    (congrArg _ (Square.expMap_single (g := Total.Core.lower) ..)).trans (by simp [Total.parts])
  have k {n} [HasField n] (c : Chain n) (a) : c.val (anomalyExponent a) = c.fieldAnomaly a := by simp [anomalyExponent, Chain.fieldAnomaly]
  have leg (q : Pair n) r : q.det.val (Total.legs (base n) r) = q.chain.val (Total.legs n r) := by
    simp only [Total.legs, Fintype.linearCombination_apply, Fin.sum_univ_two, map_add, map_rat_smul, Matrix.cons_val, ← Chain.fieldMirror_val, k, ← Pair.first, ← Pair.second]; rfl
  rw [Source.Holds.half, map_neg, map_neg, leg]
  simp [Total.val, Total.back, e, Period.Over.val, Pair.val]

variable [NeZero M] [Subsingleton (InfinitePlace (Fld n))] (G : Good n M)

variable (T full) in
theorem legs_pos : 0 < deg (cl (fun p => -(chain T full p).val (fast G).exponentFieldMirror)⁺ * cl (fun p => -(chain T full p).val (fast G))⁺) := by
  let W := (chained T full).counted
  let c (j : Fin 2) p := ![chain T full p, (chain T full p).fieldMirror] j
  have fixed : ∀ j p, (c j p).IsFixed := Fin.forall_fin_two.2 ⟨(isChains T full).fixed, fun p => ((isChains T full).fixed p).isFixed_fieldMirror⟩
  obtain ⟨w⟩ : Nonempty (InfinitePlace (Fld n)) := inferInstance
  have pos := Real.log_pos (Period.Local.one_lt_place G w)
  have unit j : (W.val · (full.holds.half j)) ∈ units _ := ⟨_, rfl⟩
  have half j : cl (fun p => -(c j p).val (fast G))⁺ = (Real.log (w G.b.1) / Real.log 2) • cl ((W.val · (full.holds.half j)) ⊔ 0) := by
    rw [Tests.Stage.cl_poles (unit j), ← map_smul]
    refine congrArg cl (funext fun p => ?_)
    have e : W.val p (full.holds.half j) = (c j p).fieldAnomaly (JointVariety.two _) := (val_half p.1 j).trans <| by
      rw [Total.legs, Fintype.linearCombination_apply_single, one_smul]
      fin_cases j; exacts [val_anomalyExponent .., val_fmirror_anomalyExponent ..]
    change max _ 0 = _ * max (-W.val p _) 0
    rw [e, FormsAsCovers.Cover.Thick.poles_two (fixed j p)]
    beta_reduce; rw [val_anomalyExponent]
    obtain z | z := (c j p).z_nonneg.eq_or_lt
    · simpa [← z] using (Period.Local.zeros_fieldAnomaly G (fixed j p)).2.1 z.symm
    rw [(fixed j p).fieldAnomaly_of_z_pos z, neg_neg, Subsingleton.elim (α := InfinitePlace (Fld n)) (c j p).place w]
    exact (max_eq_left (mul_pos z pos).le).trans (by field)
  have sq j := Tests.Stage.cl_poles_mul (unit j) (f := (W.val · (full.holds.half j)) ⊔ 0) ((IsDivisor.of_unit (unit j)).max .zero) (by simp)
  have poly (φ : W.E) : IsPolytope fun G : Val _ => max (G φ) 0 := by classical exact ⟨{φ, 0}, by simp, by ext; simp⟩
  have num := W.computes (j := 2) fun _ => ((poly (full.holds.half 0)).add (poly (full.holds.half 1))).toric
  simp only [Fin.prod_const] at num
  have big : 0 < deg (cl ((W.val · (full.holds.half 0)) ⊔ 0 + (W.val · (full.holds.half 1)) ⊔ 0) ^ 2) :=
    ((div_pos_iff_of_pos_right (by positivity)).1 (Prime.Yoneda.vol_box full)).trans_eq num.symm
  rw [map_add, add_sq, pow_two, pow_two, sq, sq, zero_add, add_zero, mul_assoc, two_mul (cl _ * cl _), map_add, pos_add_self_iff, mul_comm (cl _)] at big
  simp only [← Chain.fieldMirror_val]
  refine lt_of_lt_of_eq ?_ congr(deg ($(half 1) * $(half 0))).symm
  rw [smul_mul_smul_comm, map_smul, smul_eq_mul]; positivity

variable (Y : A.model.Over) (slow : (fast G).exponentFieldMirror ∈ exponents A) (mem : fast G ∈ exponents A)

def legs : Pencils Y := .of rfl ((monomials A Y).is ⟨_, slow⟩) ((monomials A Y).is ⟨_, mem⟩) (legs_pos T full G)

theorem legs_over : (legs A G Y slow mem).Over (finites (chain T full)) := over_legs (isChains T full) G rfl rfl fun _ h =>
  have l := legs_nonneg (isChains T full) G h; add_nonpos (max_le (neg_nonpos.2 l.1) le_rfl) (max_le (neg_nonpos.2 l.2) le_rfl)

end FormsAsCovers.Summit.Far.Wild.Base
