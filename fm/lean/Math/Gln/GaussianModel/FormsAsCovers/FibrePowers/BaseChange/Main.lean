import Gln.GaussianModel.FormsAsCovers.FibrePowers.BaseChange.Field
import Gln.GaussianModel.AllRanks.Variety.Product

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Function Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {K K' F G E : Type} [OpField K] [OpField K'] [OpField F] [OpField G] [Consts K F] [Consts K' G] [AddCommGroup E] [Module ℚ E] {d e : ℕ} {μ δ : ℝ}

theorem exists_ray_image (R : Ray K F e μ δ) (i : F →ₒ G) (p : 0 < μ) (h : ∀ V : Set F, V.Finite → ∀ Λ > 0, excess K' Λ (i '' V) ∅ = excess K Λ V ∅) :
    ∃ R' : Ray K' G e μ δ, R'.prod = i '' R.prod := by
  refine ⟨⟨(i '' R.V ·), fun k => ⟨1, R.one_mem k, map_one i⟩, fun k => (R.finite k).image i, R.trivial.subset fun k n e => n (by simp [e, singleton_one]),
    fun k l n => forall_mem_image.2 fun s a => forall_mem_image.2 fun t b => apart_map i (R.apart n s a t b),
    fun l => (R.rich l).trans (h _ (R.finite _) _ (by positivity)).ge⟩, ?_⟩
  have (L : List (ℕ × ℕ)) : (L.map (i '' R.V ·)).prod = i '' (L.map R.V).prod := by rw [image_list_prod, List.map_map]; rfl
  ext; simp only [Ray.prod, this, mem_image, mem_ofPred_eq]; grind

theorem dim_le_iff {X : Pads K E} (h : X.Axioms) {D r} (z : 0 ≤ r) : X.dim D ≤ r ↔ DimLe K iteratedPairUltrafilter (X.κ ·.2) (X.pad D ·.2) (fun _ => ∅) r := by
  refine ⟨fun l Λ p ε e => (h.dimLe_sub (D := -1) (D' := D) (by simp) Λ p ε e).mono fun _ h => by grw [← l]; simpa using h, fun l => ?_⟩
  have := Ambient.Rk_of_le ((dimLe_image_oddEmbedding_iff (fun _ => X.finite_pad ..) fun _ => finite_empty).2 l)
  simp only [image_empty, Ambient.of_empty] at this
  exact ENNReal.toReal_le_of_le_ofReal z (X.space_eq D ▸ this)

structure BaseChange (j : K →ₒ K') (X : Pads K E) (Y : Pads K' E) where
  hom : X.F →ₒ Y.F
  const (a : K) : hom (emb K _ a) = emb K' _ (j a)
  x (φ : E) : hom (X.x φ) = Y.x φ
  H : Y.H = X.H
  κ : Y.κ = X.κ
  pad (D : Val E → ℝ) (n : ℕ) : Y.pad D n = hom '' X.pad D n
  excess (V : Set X.F) : V.Finite → ∀ Λ > 0, excess K' Λ (hom '' V) ∅ = excess K Λ V ∅

namespace BaseChange
variable {j : K →ₒ K'} {X : Pads K E} {Y : Pads K' E} (b : BaseChange j X Y)

theorem tendsto_sections (D) : Tendsto (b.hom '' ·) (X.sections D) (Y.sections D) := by
  refine Y.tendsto_sections.2 ⟨(X.eventually_finite D).mono fun _ f => f.image _, fun t p ε e =>
    ((X.tendsto_sections.1 tendsto_id).2 t p ε e).mono fun N h => h.mono fun n => le_trans ?_⟩
  simp only [Pads.defect, b.pad, b.H, b.κ, id]
  convert excess_image_le j.toRingHom b.hom.toRingHom b.const _ _ using 2
  exacts [(image_tens ..).symm, by simp only [image_image]; exact image_congr fun _ _ => (map_oddEmbedding b.hom _).symm]

include b in
theorem axioms (h : X.Axioms) (base : Y.base = (b.hom '' X.base ·)) : Y.Axioms where
  stable t p := (h.stable t p).imp fun v => .imp_right fun h Λ l => (h Λ l).congr fun n => by
    rw [b.pad, b.H, b.κ, b.excess _ (X.finite_pad ..) _ (mul_pos (mod_cast X.κ_pos n) l)]
  narrow := base ▸ (b.tendsto_sections 0).comp h.narrow
  growth m n δ p := (h.growth (b.tendsto_sections 0 m) n δ p).imp fun e => .imp fun C h => h.mono fun i ⟨μ, o, R, m, l⟩ => by
    obtain ⟨R', e⟩ := exists_ray_image R b.hom (by positivity) b.excess
    refine ⟨μ, o, R', e ▸ m, le_trans ?_ l⟩
    simpa [e, b.pad, b.H, ← image_tens] using excess_image_le j.toRingHom b.hom.toRingHom b.const _ ∅

include b in
theorem vol_eq (h : X.Axioms) (h' : Y.Axioms) (D) : Y.vol D = X.vol D := by
  have iff {D r} (z : 0 ≤ r) : Y.dim D ≤ r ↔ X.dim D ≤ r := by
    rw [dim_le_iff h z, dim_le_iff h' z]
    refine forall₂_congr fun Λ l => ?_
    simp only [b.pad, b.κ, fun n => b.excess _ (X.finite_pad D n) _ (mul_pos (Nat.cast_pos.2 (X.κ_pos n)) l)]
  refine tendsto_nhds_unique (h'.tendsto_dim D) ((h.tendsto_dim D).congr fun t => ?_)
  rw [b.H]
  exact ((iff ENNReal.toReal_nonneg).1 le_rfl).antisymm ((iff ENNReal.toReal_nonneg).2 le_rfl)

theorem mem (h : X.Axioms) {D s} (m : s ∈ X.𝒜 D) : UltraPower.map late b.hom s ∈ Y.𝒜 D := by
  obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
  simpa using Y.mk_mem (D := D) (s := (b.hom <| s ·)) (by simpa [comp_def] using (b.tendsto_sections D).comp (h.mk_mem_iff.1 m))

end BaseChange

theorem exists_baseChange (X : Grand.Variety K E d) (j : K →ₒ K') : ∃ Y : Grand.Variety K' E d, Y.numbers = X.numbers ∧ Nonempty (BaseChange j X.toPads Y.toPads) := by
  obtain ⟨G, _, _, i, _, const, same⟩ := exists_extension X.F j
  let Y : Pads K' E :=
    { F := G, finite := X.finite, x := i.toRingHom.toMonoidHom.compAddChar X.x, smul_x := fun g φ => (map_smul i g _).symm.trans (congrArg i (X.smul_x g φ))
      H := X.H, polytope := X.polytope, absorbs := X.absorbs, grid := X.grid, mem_grid := X.mem_grid, finite_grid := X.finite_grid
      base := (i '' X.base ·), finite_base := fun n => (X.finite_base n).image i, κ := X.κ, κ_pos := X.κ_pos, κ_top := X.κ_top }
  let b : BaseChange j X.toPads Y := ⟨i, const, fun _ => rfl, rfl, rfl, fun D n => by rw [Pads.pad, Pads.pad, image_mul, image_image]; rfl, same⟩
  have h := b.axioms X.axioms rfl
  exact ⟨⟨Y, h, X.numbers, fun p => (b.vol_eq X.axioms h _).trans (X.vol_eq p)⟩, rfl, ⟨b⟩⟩

end FormsAsCovers.Powers
