import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.LegPencils
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Pencils

noncomputable section

namespace FormsAsCovers.Summit.Far.Boxes

open Grand Grand.Limit FormsAsCovers.Graph NumberField
open GaussianFoundations (Lin World)
open FormsAsCovers.Tests.Hecke (Good)
open Real (log)

variable {n m N : ℕ} {P : Type}

def IsFast (φ : Exponent n) [HasField n] : Prop := ∀ ⦃c : Chain n⦄, c.IsFixed → (c.val φ)⁻ = c.z

variable [HasField n]

theorem exists_exponent (f) : ∃ φ : Exponent n, ∀ c : Chain n, c.G f = c.val φ :=
  let ⟨_, _, _, all⟩ := _root_.Grand.Limit.Build.exists_exponent (HasField.pos n).ne' 0; (all f).imp fun _ => And.right

variable (n m) in
def natExp : Exponent n := (log m)⁻¹ • (exists_exponent (Chain.shrink m (Chain.origin n))).choose

theorem val_natExp (c : Chain n) : c.val (natExp n m) = (log m)⁻¹ * c.anomaly m := by
  rw [Chain.anomaly, (exists_exponent (Chain.shrink m (Chain.origin n))).choose_spec c]; simp [natExp]

theorem parts_natExp (one : 1 < m) (c : Chain n) : (c.val (natExp n m))⁺ = (log m)⁻¹ * c.zp m ∧ (c.val (natExp n m))⁻ = c.z := by
  have pos : 0 < log m := Real.log_pos (mod_cast one)
  have a := mul_nonneg (inv_pos.2 pos).le (c.fibreWeight_nonneg m)
  rw [val_natExp, c.anomaly_nat (by omega), mul_sub, mul_comm c.z, inv_mul_cancel_left₀ pos.ne']
  obtain z | z := mul_eq_zero.1 (c.z_mul_fibreWeight m)
  exacts [by simp [z, a], by simp [z, c.z_nonneg]]

theorem isFast_natExp (one : 1 < m) : IsFast (natExp n m) := fun c _ => (parts_natExp one c).2

variable [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] [NeZero N] [Subsingleton (InfinitePlace (Fld n))] (G : Good n N)

theorem exists_isFast : ∃ t > (0 : ℝ), IsFast (t • Wild.fast G) := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace (Fld n)) := inferInstance
  have pos := Real.log_pos (Period.Local.one_lt_place G w)
  refine ⟨_, inv_pos.2 pos, fun c fixed => ?_⟩
  rw [show c.val ((log (w G.b.1))⁻¹ • Wild.fast G) = (log (w G.b.1))⁻¹ * c.val (Wild.fast G) by simp, val_anomalyExponent]
  obtain z | z := c.z_nonneg.eq_or_lt
  · exact (negPart_eq_zero.2 (mul_nonneg (inv_pos.2 pos).le ((Period.Local.zeros_fieldAnomaly G fixed).2.1 z.symm))).trans z
  rw [fixed.fieldAnomaly_of_z_pos z, Subsingleton.elim (α := InfinitePlace (Fld n)) c.place w, mul_neg, negPart_neg, mul_comm c.z]
  exact (congrArg _ (inv_mul_cancel_left₀ pos.ne' _)).trans (posPart_eq_self.2 z.le)

variable {L : Lin} [World L] [Arith L] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (base n)} {S : Total.Surface L n} (T : Total 𝓖 𝓗 S) (full : T.IsFull) {φ ψ : Exponent (base n)}

local notation "𝐜" => Wild.Base.chain T full

abbrev polesOf (φ : Exponent (base n)) : (Wild.Base.chained T full).Place → ℝ := fun p => -(𝐜 p).val φ

omit [Subsingleton (InfinitePlace (Fld n))] in
theorem polesOf_mem (φ) : polesOf T full φ ∈ units _ := ⟨_, funext (Wild.Base.val_exponent T full · φ)⟩

omit [Subsingleton (InfinitePlace (Fld n))] in
theorem IsFast.poles (h : IsFast φ) : (polesOf T full φ)⁺ = (𝐜 · |>.z) := funext fun p => h ((Wild.Base.isChains T full).fixed p)

omit [Subsingleton (InfinitePlace (Fld n))] in
theorem IsFast.pencils (h : IsFast φ) {M : Model (Wild.Base.chained T full).Place 2} (Y : M.Over) : letI e := (polesOf T full φ)⁻; letI z := (𝐜 · |>.z)
    IsPencil (Wild.Base.surface Y ⊤) e z ∧ IsPencil (Wild.Base.surface Y ⊤) z e ∧ e ⊓ z = 0 := by
  rw [← h.poles T full]
  exact ⟨by simpa only [posPart_neg, negPart_neg] using isPencil (Y := Y) (neg_mem (polesOf_mem T full φ)), isPencil (polesOf_mem T full φ),
    (inf_comm ..).trans (posPart_inf_negPart_eq_zero _)⟩

omit [Subsingleton (InfinitePlace (Fld n))] in
theorem poles_slow (one : 1 < m) : (polesOf T full (-(natExp _ m).exponentFieldMirror))⁺ = fun p => (log m)⁻¹ * (𝐜 p).mirror.zp m := funext fun p => by
  rw [← Chain.fmirror_zp_eq_mirror_zp, ← (parts_natExp one _).1, Chain.fieldMirror_val]; exact congrArg (·⁺) (show -(𝐜 p).val (-(natExp _ m).exponentFieldMirror) = _ by rw [map_neg, neg_neg])

include G in
theorem IsFast.meets (h : IsFast φ) (k : IsFast ψ) : 0 < deg (cl (polesOf T full (-ψ.exponentFieldMirror))⁺ * cl (polesOf T full φ)⁺) := by
  obtain ⟨t, pos, good⟩ := exists_isFast G
  have mirror {ψ} (k : IsFast ψ) : (polesOf T full ψ.exponentFieldMirror)⁺ = (𝐜 · |>.fieldMirror.z) := funext fun p =>
    (congrArg (·⁻) ((𝐜 p).fieldMirror_val ψ)).symm.trans (k ((Wild.Base.isChains T full).fixed p).isFixed_fieldMirror)
  have scale (u : (Wild.Base.chained T full).Place → ℝ) : (t • u)⁺ = t • u⁺ := funext fun p => ((mul_max_of_nonneg (u p) 0 pos.le).trans (by rw [mul_zero]; rfl)).symm
  have turn : cl (polesOf T full (-ψ.exponentFieldMirror))⁺ = cl (polesOf T full ψ.exponentFieldMirror)⁺ := by
    rw [show polesOf T full (-ψ.exponentFieldMirror) = -polesOf T full ψ.exponentFieldMirror from funext fun _ => congrArg _ (map_neg ..), posPart_neg, eq_comm, ← sub_eq_zero, ← map_sub, posPart_sub_negPart]
    exact cl_unit (polesOf_mem T full _)
  rw [turn, mirror k, ← mirror good, h.poles, ← good.poles, show polesOf T full (t • Wild.fast G) = t • polesOf T full (Wild.fast G) by ext; simp,
    show polesOf T full (t • Wild.fast G).exponentFieldMirror = t • polesOf T full (Wild.fast G).exponentFieldMirror by ext; simp only [polesOf, Pi.smul_apply, ← Chain.fieldMirror_val]; simp,
    scale, scale, map_smul, map_smul, smul_mul_smul_comm, map_smul]
  exact mul_pos (mul_pos pos pos) (Wild.Base.legs_pos T full G)

end FormsAsCovers.Summit.Far.Boxes
