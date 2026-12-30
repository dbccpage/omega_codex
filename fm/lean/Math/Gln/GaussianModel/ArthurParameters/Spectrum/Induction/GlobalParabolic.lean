import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.WeakContainment
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.Parabolic

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace ArthurParameters
open NumberField IsDedekindDomain MeasureTheory Matrix Chevalley Cartan
open scoped AdeleRing ENNReal
variable {ι ι' n E : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] [Field E] [NumberField E]
  {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n) (σ : C'.Embedding C) (v : HeightOneSpectrum (𝓞 E)) {g : ι → ℂˣ} {z : ι → ℤ}

local notation "K" => HeightOneSpectrum.adicCompletion E v

namespace Spectrum.Induce

theorem block_place (ρ) : block G σ (G.place v (Subtype.val ρ)).1.1 = ((G.levi σ).place v (toLevi K G σ ρ)).1.1 := Matrix.ext fun a b => by
  simp only [block_apply, coe_place, Arithmetic.matrixAt_apply, coe_toLevi]
  split_ifs <;> simp_all

theorem isFactor : IsFactor (G.place v) (G.component v) (horo K G σ) (horo 𝔸[E] G σ) := by
  refine ⟨G.continuous_place v, G.continuous_component v, G.component_place v, G.commute_place v, fun ρ => ⟨fun a b lt => ?_, ?_⟩, (map_mem_horo _ ·.2)⟩
  · simp [coe_place, Arithmetic.matrixAt_apply, ρ.2.1 a b lt, show a ≠ b from fun e => by simp [e] at lt]
  · rw [block_place]
    exact (mem_scheme _).1 (points_le_scheme _ (Subtype.prop _))

theorem cocompact_kernel : ∃ Z, IsCompact Z ∧ ∀ u, toLevi 𝔸[E] G σ u = 1 → ∃ γ ∈ (G.rational E).subgroupOf _, u * γ ∈ Z := by
  obtain ⟨Z, c, h⟩ := G.cocompact_U E (face σ)
  refine ⟨_, (isClosed_horo (G := G) (σ := σ)).isClosedEmbedding_subtypeVal.isCompact_preimage (G.isClosedEmbedding_points.isCompact_preimage c).inv, fun u e => ?_⟩
  obtain ⟨u', m, f⟩ := exists_radical u
  rw [e, Subgroup.coe_one, mul_one] at f
  obtain ⟨γ, p, q⟩ := h _ (inv_mem m)
  let δ : G.points E := ⟨γ, G.U_le_points _ p⟩
  refine ⟨⟨G.mapPoints (algebraMap E 𝔸[E]) δ, map_mem_horo _ (mem_horo_of_U (U_face_le G σ p))⟩⁻¹, inv_mem ⟨γ, δ.2, rfl⟩, ?_⟩
  simpa only [Set.mem_preimage, Set.mem_inv, Subgroup.coe_mul, Subgroup.coe_inv, _root_.mul_inv_rev, inv_inv, coe_mapPoints, f] using q

variable (E) in
theorem isSplit : IsSplit ((G.rational E).subgroupOf _) ((G.levi σ).rational E) (toLevi 𝔸[E] G σ) where
  continuous := continuous_toLevi
  map_mem γ m := (mem_rational _).2 fun a b => by
    rw [coe_toLevi, block_apply]
    split_ifs
    exacts [G.mem_rational.1 (Subgroup.mem_subgroupOf.1 m) a b, zero_mem _]
  split := ⟨ofLevi G σ, continuous_ofLevi, toLevi_ofLevi, fun γ m => by rw [Subgroup.mem_subgroupOf, mem_rational, coe_ofLevi]; exact (G.levi σ).mem_rational.1 m⟩
  cocompact := cocompact_kernel G σ
  perfect := (G.levi σ).hom_eq_one ((algebraMap E _).comp (Rat.castHom E))

theorem mem_of_away (γ) (m : γ ∈ G.rational E) (h : (G.place v (G.component v γ))⁻¹ * γ ∈ horo _ G σ) : γ ∈ horo _ G σ := by
  obtain ⟨δ, p, e⟩ := m
  obtain rfl : G.mapPoints (algebraMap E _) ⟨δ, p⟩ = γ := Subtype.ext e
  refine map_mem_horo _ (mem_horo_of_map (GaussianFoundations.Ideles.arch.comp (algebraMap E 𝔸[E])).injective ?_)
  have := map_mem_horo GaussianFoundations.Ideles.arch h
  rwa [map_mul, map_inv, show G.mapPoints GaussianFoundations.Ideles.arch (G.place v _) = 1 from Subtype.ext (Arithmetic.arch_matrixAt _), inv_one, one_mul] at this

end Spectrum.Induce
end ArthurParameters
