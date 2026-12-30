import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.UnitCube.Limit
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.UnitCube.Masses
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Ratio
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.RankOneValue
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

variable (W : Type) [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] [Ints p W] [Fits p W]

theorem Cube.isMass (md : Mod 𝔬.X S) (x : Ext p W) (U : OpenSubgroup S.LevelClassGroup) (g : S.LevelClassGroup) : letI := 𝔬.alg; haveI := Fact.mk B.seven_le
    R1Cube.IsMass 𝔬.𝔰 (EF.Op.EulerCycleRatio.RatioDeterminant.sd 𝔫) (lv 𝔫 S) (rc 𝔫 S · / g ∈ U) (𝕆.map x.i ((Iwasawa.proj U (𝔬.one W S)).coeff ↑g)) := fun j => by
  let := 𝔬.alg; have := Fact.mk B.seven_le
  have nil := Th.nil_st x.O (PComplete.mem_maximalIdeal p _) j
  have ad := Th.adm_fixed (c := ⟨S, U, g, 0⟩) 𝔬 md (𝔫.isLev S 0) le_rfl
  have Z := ad.isZeta nil (𝔬.nonempty_cyc _ nil).some 0
  have hi (w : Witt p) : algebraMap _ x.O w = x.i (algebraMap _ _ w) := Ints.inj (p := p) (by rw [x.e_i, Fits.e_witt, Fits.e_witt])
  refine ⟨(𝔬.nonempty_cyc _ nil).some.1, Th.fn (𝔫 := 𝔫) (Sh.TruncatedStageRing x.O j) fun a => 𝔫.limCl S (fun _ => a) / g ∈ U, (𝔬.nonempty_cyc _ nil).some.2,
    fun a => if_congr .rfl ((𝔬.nonempty_cyc _ nil).some.2 _).symm rfl, Z, fun n => ?_⟩
  have := MainConjecturePropagation.ThetaPropagation.RankOneTheta.map_ms_raw_op_eq_of_one (c := ⟨S, U, g, n⟩) 𝔬 nil md (𝔫.isLev S 0) le_rfl (.id _) ((algebraMap x.O _).comp x.i) fun w => congrArg (algebraMap x.O (Sh.TruncatedStageRing x.O j)) (hi w)
  rw [Th.op_eq, Th.gop_eq_zop_ker nil, R1Cube.ms_zop_eq_latOne_indicator Z, RingHom.id_apply, ← R1Cube.zOne] at this
  rw [𝕆.coeff_map]; exact this

theorem one_cube (md : Mod 𝔬.X S) : ∃ (I : Type) (_ : Fintype I) (a : I → (Af 𝔫.fld)ˣ) (c : Wˣ), IsReps a ∧ (∀ i, ArtinAllFields.Cx.part (lv 𝔫 S) (a i) = 1) ∧
    ∀ x : OneSidedWeightCharacter k 𝔨 S W, NumberField.Units.torsionOrder 𝔫.fld * x.ev (algebraMap W _ c.1 * 𝔬.one W S) = ∑ i, piece 𝔬 x (a i) := by
  let := 𝔬.alg; have := Fact.mk B.seven_le
  have hS : 𝔬.𝔰.IsModulus (lv 𝔫 S) := ⟨(𝔫.isLev S 0).1, by rw [𝔬.j_eq]; exact 𝔬.wild_lt.trans_subset (𝔫.lev_mono _ md.le 0)⟩
  obtain ⟨I, _, a, reps, one⟩ := R1Cube.exists_reps (EF.Op.EulerCycleRatio.RatioDeterminant.sd 𝔫) (EF.Op.EulerCycleRatio.KernelInterpolation.lev_of hS)
  obtain ⟨c, e⟩ := (R1Cube.sgn (EF.Op.EulerCycleRatio.RatioDeterminant.sd 𝔫))⁻¹.isUnit.map (Int.castRingHom W)
  refine ⟨I, ‹_›, a, c, reps, one, fun x => ?_⟩
  have := R1Cube.of_approx (X := EF.Op.EulerCycleRatio.RatioDeterminant.sd 𝔫) hS reps one (EF.Op.EulerCycleRatio.RatioDeterminant.approx 𝔫 md.fixed x.i (𝔬.one W S) (χ := x.ψ) fun g => Ideal.Quotient.eq.2 (x.small g))
    (by rintro _ _ ⟨i, rfl, rfl⟩; exact ⟨_, rfl, Cube.isMass 𝔬 W md x.toExt i.1 i.2⟩)
  rw [e, eq_intCast, map_intCast, map_mul, map_intCast, mul_left_comm, OneSidedWeightCharacter.ev, RingHom.comp_apply, this, ← mul_assoc, ← Int.cast_mul, Units.inv_mul, Int.cast_one, one_mul]
  rfl

end ArtinAllFields.EF.MC.RankOneMainConjecture
