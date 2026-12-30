import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.PartsStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem residue_series_embedding_of (hA : CoefficientsFromResidueField) (hW : ReductionEqIffSeriesEq) (hR : RegularSeriesRingHom) : ResidueSeriesEmbedding := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X rd h1 j
  have hA' := hA l f r k ρ R Ω κ F B P b a ε E Y M τ S X rd h1 j
  have hW' := hW l f r k ρ R Ω κ F B P b a ε E Y M τ S X rd h1 j
  obtain ⟨r1, r2, r3, r4⟩ := hR l f r k ρ R Ω κ F B P b a ε E Y M τ S X rd h1 j
  set i := (X.w j).1
  set T := DiscRegularFunctions X j
  have hV : ∀ x ∈ T, x ∈ M.V i := fun x hx => hx.1
  have redadd : ∀ x ∈ T, ∀ x' ∈ T, M.red i (x + x') = M.red i x + M.red i x' := fun x hx x' hx' => by
    unfold GaussModel.red; rw [dif_pos (hV x hx), dif_pos (hV x' hx'), dif_pos ((M.V i).add_mem _ _ (hV x hx) (hV x' hx')), ← map_add]; rfl
  have reduction_mul₂ : ∀ x ∈ T, ∀ x' ∈ T, M.red i (x * x') = M.red i x * M.red i x' := fun x hx x' hx' => by
    unfold GaussModel.red; rw [dif_pos (hV x hx), dif_pos (hV x' hx'), dif_pos ((M.V i).mul_mem _ _ (hV x hx) (hV x' hx')), ← map_mul]; rfl
  have redone : M.red i 1 = 1 := by unfold GaussModel.red; rw [dif_pos (M.V i).one_mem]; exact map_one _
  let O : Subalgebra κ (M.Fb i) :=
    { carrier := M.red i '' T
      mul_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩; exact ⟨x * x', (r3 x hx x' hx').2.1, reduction_mul₂ x hx x' hx'⟩
      add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩; exact ⟨x + x', (r3 x hx x' hx').1, redadd x hx x' hx'⟩
      algebraMap_mem' := fun c => by
        obtain ⟨x'', hx'', e1, -⟩ := r4 c 1 r1
        exact ⟨x'', hx'', by rw [e1, redone, Algebra.smul_def, mul_one]⟩ }
  have hOc : (O : Set (M.Fb i)) = M.red i '' T := rfl
  have hrep : ∀ y : O, ∃ x ∈ T, M.red i x = y := fun y => y.2
  let xr : O → F := fun y => (hrep y).choose
  have hxr : ∀ y : O, xr y ∈ T ∧ M.red i (xr y) = y := fun y => (hrep y).choose_spec
  let q : O → PowerSeries κ := fun y => PowerSeries.mk fun n => (hA' (xr y) (hxr y).1 n).choose
  have hq : ∀ y : O, PowerSeries.map (algebraMap κ B) (q y) = DiscPowerSeries X rd j (xr y) := by
    intro y; ext n
    simp only [q, PowerSeries.coeff_map, PowerSeries.coeff_mk, DiscPowerSeries]
    exact (hA' (xr y) (hxr y).1 n).choose_spec.symm
  have hinjm : Function.Injective (PowerSeries.map (algebraMap κ B)) := by
    intro p p' h; ext n
    have := congrArg (PowerSeries.coeff n) h
    simp only [PowerSeries.coeff_map] at this
    exact (algebraMap κ B).injective this
  have hqx : ∀ y : O, ∀ x ∈ T, M.red i x = y → PowerSeries.map (algebraMap κ B) (q y) = DiscPowerSeries X rd j x := by
    intro y x hx hxy
    rw [hq]
    exact (hW' _ (hxr y).1 x hx).1 ((hxr y).2.trans hxy.symm)
  have hmul : ∀ y y' : O, q (y * y') = q y * q y' := by
    intro y y'
    apply hinjm
    rw [map_mul, hq y, hq y', ← (r3 _ (hxr y).1 _ (hxr y').1).2.2.2]
    exact hqx _ _ (r3 _ (hxr y).1 _ (hxr y').1).2.1 (by rw [reduction_mul₂ _ (hxr y).1 _ (hxr y').1, (hxr y).2, (hxr y').2]; rfl)
  have hadd : ∀ y y' : O, q (y + y') = q y + q y' := by
    intro y y'
    apply hinjm
    rw [map_add, hq y, hq y', ← (r3 _ (hxr y).1 _ (hxr y').1).2.2.1]
    exact hqx _ _ (r3 _ (hxr y).1 _ (hxr y').1).1 (by rw [redadd _ (hxr y).1 _ (hxr y').1, (hxr y).2, (hxr y').2]; rfl)
  have hone : q 1 = 1 := by
    apply hinjm
    rw [map_one, hqx 1 1 r1 (by rw [redone]; rfl), r2]
  have hcomm : ∀ c : κ, q (algebraMap κ O c) = algebraMap κ (PowerSeries κ) c := by
    intro c
    obtain ⟨x'', hx'', e1, e2⟩ := r4 c 1 r1
    apply hinjm
    rw [hqx _ x'' hx'' (by rw [e1, redone, Algebra.smul_def, mul_one]; rfl), e2, r2]
    ext n
    simp [Algebra.smul_def, PowerSeries.coeff_C]
  have hzero : q 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact (left_eq_add.1 h)
  let σ : O →ₐ[κ] PowerSeries κ :=
    { toFun := q, map_one' := hone, map_mul' := hmul, map_zero' := hzero, map_add' := hadd, commutes' := hcomm }
  refine ⟨O, σ, hOc, fun y y' h => ?_, fun x hx y hy => hqx y x hx hy.symm⟩
  have h2 : DiscPowerSeries X rd j (xr y) = DiscPowerSeries X rd j (xr y') := by
    rw [← hq, ← hq]; exact congrArg _ h
  apply Subtype.ext
  rw [← (hxr y).2, ← (hxr y').2]
  exact (hW' _ (hxr y).1 _ (hxr y').1).2 h2
end PadicSections.G.LocalCurveModels
