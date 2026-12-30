import Gln.GaussianModel.Cohomology.Formula.ApproximateHomomorphisms

noncomputable section
namespace GaussianCohomology.Formula
open Submodule Matrix
variable {B' N N' N'' : Type} [Ring B'] [Ring N] [Ring N'] [Ring N''] {B : Subring N} {U V : Submodule N N} {p q f g u : N}

namespace Presents
variable (h : Presents U V p q)
include h

theorem le : V ≤ U := h.sup ▸ le_sup_left
theorem mem : p ∈ U := h.sup ▸ mem_sup_right (mem_span_singleton_self p)
theorem idem : p * q * (p * q) = p * q := by rw [← mul_assoc, h.regular]
theorem mul_eq_zero (m : u ∈ V) : u * q = 0 := img_le.1 h.kills.le u m

theorem sub_mem (m : u ∈ U) : u - u * q * p ∈ V := by
  obtain ⟨v, a, _, b, rfl⟩ := mem_sup.1 (h.sup ▸ m)
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 b
  rwa [add_mul, h.mul_eq_zero a, zero_add, smul_mul_assoc, smul_mul_assoc, h.regular, add_sub_cancel_right]

theorem inf_pre : U ⊓ pre ⊥ q = V :=
  le_antisymm (fun u m => by simpa [show u * q = 0 from m.2] using h.sub_mem m.1) fun _ m => ⟨h.le m, h.mul_eq_zero m⟩

theorem mul (a : f ∈ keeping U) (b : g ∈ keeping V) : p * f * q * (p * g * q) = p * (f * g) * q := by
  linear_combination (norm := noncomm_ring) -h.mul_eq_zero (b _ (h.sub_mem (a _ h.mem)))

theorem relDim_eq_realModuleDim_img [Norm N] [Neumann N] {A} (l : A ≤ U) : exc A V = rdim N (img A q) := by
  rw [← h.inf_pre, relDim_inf, relDim_of_le l, inf_eq_left.2 l, zero_add, ← relDim_img_eq_relDim_pre, relDim_bot]

theorem norm_eq [Norm N] [Neumann N] (a : f ∈ keeping U) (b : f ∈ keeping V) : ‖p * f * q‖ = exc (img U f) V := by
  rw [h.relDim_eq_realModuleDim_img (mem_keeping.1 a), ← h.sup, img_sup, img_sup, bot_unique ((img_mono (mem_keeping.1 b)).trans h.kills.le), bot_sup_eq, img_span, img_span,
    realDim_span_singleton]

theorem dim_eq [Norm N] [Neumann N] : ‖p * q‖ = exc U V := by simpa using h.norm_eq (one_mem _) (one_mem _)

end Presents

theorem IsFormula.exists_presents [RegularRing B] (h : IsFormula B U V) : ∃ p ∈ B, ∃ q ∈ B, Presents U V p q := by
  obtain ⟨e, a, i, rfl⟩ := h.top.exists_idem
  obtain ⟨f, b, j, rfl⟩ := h.bot.exists_idem
  obtain ⟨c, (k : c * e = f)⟩ := mem_span_singleton.1 (h.le (mem_span_singleton_self f))
  have l : f * e = f := by rw [← k, mul_assoc, i]
  refine ⟨e * (1 - f), mul_mem a (sub_mem B.one_mem b), 1 - f, sub_mem B.one_mem b, le_antisymm (sup_le h.le ?_) ?_, by simp [img_span, mul_sub, j], ?_⟩
  · exact (span_singleton_le_iff_mem ..).2 (mem_span_singleton.2 ⟨1 - e * c, by simp [sub_mul, mul_sub, mul_assoc, k]⟩)
  · exact (span_singleton_le_iff_mem ..).2 (mem_sup.2 ⟨e * f, mem_span_singleton.2 ⟨e, rfl⟩, _, mem_span_singleton_self _, by noncomm_ring⟩)
  linear_combination (norm := noncomm_ring) e * j * e * (1 - f) + i * (1 - f) - e * l * (1 - f) + e * j

theorem IsFormula.mono {C : Subring N} (h : IsFormula B U V) (l : B ≤ C) : IsFormula C U V := ⟨h.top.mono l, h.bot.mono l, h.le⟩

open GaussianFoundations GaussianFoundations.Laurent in
theorem regular_lying {R : Type} [OpField R] {T : Set Site} (t : T.Countable) : RegularRing (lying R Tᶜ) := ⟨fun x => by
  obtain ⟨y, e⟩ := OpField.regular x.1
  obtain ⟨g, f, l⟩ := Lies.exists_copy x.2 t (Nominal.lies y)
  exact ⟨⟨_, l⟩, Subtype.ext (by simpa [f] using congrArg (g • ·) e)⟩⟩

def along (j : N →+* N') (U : Submodule N N) : Submodule N' N' := Ideal.map j U

variable {j : N →+* N'}

theorem mem_along (m : u ∈ U) : j u ∈ along j U := Ideal.mem_map_of_mem j m
theorem along_le {W} : along j U ≤ W ↔ ∀ u ∈ U, j u ∈ W := Ideal.map_le_iff_le_comap
@[gcongr] theorem along_mono (l : U ≤ V) : along j U ≤ along j V := Ideal.map_mono l
@[simp] theorem along_top : along j ⊤ = ⊤ := Ideal.map_top j
@[simp] theorem along_bot : along j ⊥ = ⊥ := Ideal.map_bot
@[simp] theorem along_id : along (.id N) U = U := Ideal.map_id U
theorem along_sup : along j (U ⊔ V) = along j U ⊔ along j V := Ideal.map_sup ..
theorem along_along (k : N' →+* N'') : along k (along j U) = along (k.comp j) U := Ideal.map_map ..
theorem along_span : along j (N ∙ u) = N' ∙ j u := (Ideal.map_span j {u}).trans (by simp)

theorem along_img : along j (img U f) = img (along j U) (j f) :=
  le_antisymm (along_le.2 fun _ ⟨u, m, e⟩ => ⟨j u, mem_along m, e ▸ (j.map_mul ..).symm⟩)
    (img_le_iff_le_pre.2 (along_le.2 fun u m => by simpa using mem_along (j := j) (mul_mem_img (f := f) m)))

theorem Presents.along (h : Presents U V p q) (j : N →+* N') : Presents (along j U) (along j V) (j p) (j q) :=
  ⟨by rw [← h.sup, along_sup, along_span], by rw [← along_img, h.kills, along_bot], by simpa using congrArg j h.regular⟩

variable [RegularRing N]

@[simp] theorem along_space (t : System B') (φ : B' →+* N) : along j (t.space φ) = t.space (j.comp φ) := by
  classical
  refine le_antisymm (along_le.2 fun u m => ?_) ?_
  · obtain ⟨v, a, rfl⟩ := (t.mem_space φ).1 m
    exact (t.mem_space _).2 ⟨j ∘ v, fun k => by simpa using congrArg j (a k), by simp⟩
  rintro _ ⟨v, (m : v ᵥ* (t.eqs.map φ).map j = 0), rfl⟩
  obtain ⟨Q, q⟩ := exists_quasi_matrix (t.eqs.map φ)
  obtain ⟨P, z, e⟩ : ∃ P : Matrix t.ι t.ι N, P * t.eqs.map φ = 0 ∧ v ᵥ* P.map j = v := ⟨1 - t.eqs.map φ * Q, by simp [Matrix.sub_mul, q], by
    rw [Matrix.map_sub _ (map_sub j), Matrix.map_mul, vecMul_sub, ← vecMul_vecMul, m]; simp⟩
  rw [← e, vecMul_eq_sum, map_sum]
  refine sum_mem fun i _ => ?_
  rw [LinearMap.map_smul]; refine smul_mem _ _ ?_
  simpa [Fintype.linearCombination_apply] using mem_along (j := j) ((t.mem_space φ).2 ⟨P i, congrFun₂ z i, rfl⟩)

theorem Definable.along {C : Subring N'} (h : Definable B U) (l : ∀ b ∈ B, j b ∈ C) : Definable C (along j U) := by
  obtain ⟨t, rfl⟩ := h
  rw [along_space]; exact t.definable fun b => l _ b.2

theorem IsFormula.along {C : Subring N'} (h : IsFormula B U V) (l : ∀ b ∈ B, j b ∈ C) : IsFormula C (along j U) (along j V) :=
  ⟨h.top.along l, h.bot.along l, along_mono h.le⟩

theorem Definable.along_inf (a : Definable B U) (b : Definable B V) : Formula.along j (U ⊓ V) = Formula.along j U ⊓ Formula.along j V := by
  obtain ⟨⟨s, rfl⟩, t, rfl⟩ := And.intro a b
  have e {N : Type} [Ring N] (U : Submodule N N) : pre U 1 = U := by ext; simp
  simpa [e] using along_space (j := j) (s.pull t 1) B.subtype

theorem Definable.relDim_along [Norm N] [Neumann N] [Norm N'] [Neumann N'] {C : Subring N} (a : Definable B U) (b : Definable C V) :
    exc (Formula.along j U) (Formula.along j V) = exc U V := by
  obtain ⟨⟨s, rfl⟩, t, rfl⟩ := And.intro (a.mono le_top) (b.mono le_top)
  simp [System.relDim_space_comp]

end GaussianCohomology.Formula
