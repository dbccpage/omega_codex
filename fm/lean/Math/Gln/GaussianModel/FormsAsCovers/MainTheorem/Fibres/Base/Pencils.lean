import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.NarrowSection
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.PlaceExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.CoverSquare

namespace FormsAsCovers.Summit
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period NumberField
open GaussianFoundations (Lin World)

variable {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]

theorem Cover.square_pole {P : Type} {d : ℕ} [Meets d P] {c : P → Chain n} (f : ∀ p, (c p).IsFixed) (u : ∀ b, (fun p => (c p).fieldAnomaly b) ∈ units P)
    (k : IsConvex fun p => (c p).z) : cl (fun p => (c p).z) * cl (fun p => (c p).z) = 0 := by
  obtain ⟨𝔭⟩ : Nonempty (GaussianFoundations.Ideles.Place (Fld n)) := inferInstance
  have m := Submodule.smul_mem _ (fdeg n : ℝ) (Plain.leg_convex f u 𝔭).1
  have := cl_mul_cl k.isDivisor ((IsDivisor.of_unit m).add k.isDivisor) fun p => (c p).z_nonneg.eq_or_lt'.imp_right fun z => by
    simp [(c p).zFin_of_z_pos z, mul_div_cancel₀ _ (FormsAsCovers.Cover.Link.field_degree_pos (n := n)).ne']
  rwa [cl_add, cl_unit m, zero_add] at this

variable {L : Lin} [World L] [Arith L] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)} {S : Total.Surface L n} (T : Total 𝓖 𝓗 S)

theorem Total.arePencils : Summit.Cover.ArePencils (fun p => (T.place p).1.det.z) fun p => (T.place p).1.det.mirror.z := by
  have k := T.places.dets
  obtain ⟨a, b, -⟩ := Summit.Cover.convex_legs k
  refine ⟨⟨a, b⟩, ⟨fun _ => Chain.z_nonneg _, fun _ => Chain.z_nonneg _⟩, ⟨Summit.Cover.square_pole k.fixed (fun b =>
    Set.mem_of_eq_of_mem (funext fun _ => (val_anomalyExponent _ b).symm) (k.unit (anomalyExponent b).val)) a, ?_⟩, FormsAsCovers.Cover.Thick.exists_pos T.places.toRealises⟩
  simpa only [Chain.fieldMirror_z] using Summit.Cover.square_pole (k.fixed · |>.isFixed_fieldMirror) (fun b =>
    Set.mem_of_eq_of_mem (funext fun _ => (val_fmirror_anomalyExponent _ b).symm) (k.unit (anomalyExponent b).exponentFieldMirror.val)) (by simpa only [Chain.fieldMirror_z] using b)

theorem Total.narrow (A : T.counted.Atlas) {a b : ℝ} {G} (z : 0 ≤ a) : letI fast (p) := (T.place p).1.det.z; letI slow (p) := (T.place p).1.det.mirror.z
    Summit.Cover.HasDegrees fast slow a b G → ∃ s ∈ Set.Icc 0 b, ∀ ⦃w p N : ℝ⦄ ⦃H⦄, 0 ≤ w → (2 * b + w) * a < w * p → 0 < N → A.model.IsBig H →
      A.model.Effective (N • (s • slow - G + (w • slow + p • fast)) + H) ∧ A.model.Effective (N • (G - s • slow + (w • slow + p • fast)) + H) :=
  fun k => T.arePencils.narrow (X := A.model) rfl (T.arePencils.numbers k z) z

end FormsAsCovers.Summit
