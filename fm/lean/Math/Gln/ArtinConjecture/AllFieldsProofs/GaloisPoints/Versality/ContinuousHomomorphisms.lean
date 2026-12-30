import Gln.ArtinConjecture.AllFields.GaloisPoints.RepresentationLemmas
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.SelmerAtPoints

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YVersal1
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal Module Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {A k : Type} [CommRing A] [IsCNL A] [Field k] [CharP k p] [Algebra A k]

theorem homs_inertia {η : F.G → k} (h : η ∈ S.homs k) {g : F.G} (hg : g ∈ inertiaOff F.G S.set) : η g = 0 := by
  obtain ⟨w, hw, hg⟩ := hg
  exact h.2 g (Subgroup.mem_sInf.2 fun _ h => h.2.2.2 w hw hg)

omit [CharP k p] in
theorem add_one {η : F.G → k} (h : ∀ g g', η (g * g') = η g + η g') : η 1 = 0 := by simpa using h 1 1

omit [CharP k p] in
theorem add_inv {η : F.G → k} (h : ∀ g g', η (g * g') = η g + η g') (g : F.G) : η g⁻¹ = - η g := by
  have := h g⁻¹ g
  rw [inv_mul_cancel, add_one h] at this
  linear_combination -this

theorem homs_isLocallyConstant {η : F.G → k} (h : η ∈ S.homs k) : IsLocallyConstant η := by
  let _ := ZMod.algebra k p
  let Φ : Set (S.homs (ZMod p)) := {ψ | ∃ φ : k →ₗ[ZMod p] ZMod p, (ψ : F.G → ZMod p) = φ ∘ η}
  have hker : IsOpen {g | η g = 0} := by
    have e : {g | η g = 0} = ⋂ ψ ∈ Φ, {g | (ψ : F.G → ZMod p) g = 0} := by
      ext g
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      refine ⟨fun e ψ ⟨φ, hφ⟩ => by simp [hφ, e], fun e => (Module.forall_dual_apply_eq_zero_iff (ZMod p) _).1 fun φ => ?_⟩
      exact e ⟨φ ∘ η, fun a b => by simp [h.1], fun a ha => by simp [h.2 a ha]⟩ ⟨φ, rfl⟩
    rw [e]
    exact (Set.toFinite Φ).isOpen_biInter fun ψ _ => (isOpen_discrete {0}).preimage (S.mem_homs_zmod.1 ψ.2).2.1
  refine (IsLocallyConstant.iff_eventually_eq η).2 fun x => ?_
  have hx : {y | η (x⁻¹ * y) = 0} ∈ nhds x :=
    (hker.preimage (continuous_const_mul x⁻¹)).mem_nhds (by simp [add_one h.1])
  filter_upwards [hx] with y hy
  simpa [hy] using h.1 x (x⁻¹ * y)

theorem homs_cont {η : F.G → k} (h : η ∈ S.homs k) : IsCont A η :=
  .of_isLocallyConstant (homs_isLocallyConstant h)

theorem sigma_eq (g : F.G) : sigma F k g = ZMod.castHom (dvd_refl p) k (F.σ g) := by
  simp [sigma, ZMod.natCast_val]

theorem sigma_mem (S : F.Lev) : sigma F k ∈ S.homs k :=
  ⟨fun g g' => by simp only [sigma_eq, (S.σ_mem).1, map_add], fun g hg => by simp only [sigma_eq, (S.σ_mem).2 g hg, map_zero]⟩

theorem exists_sigma_ne : ∃ g, sigma F k g ≠ 0 := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 F.σ_ne_zero
  exact ⟨g, fun e => hg ((ZMod.castHom (dvd_refl p) k).injective (by rw [← sigma_eq, e, Pi.zero_apply, map_zero]))⟩

end ArtinAllFieldsProofs.YVersal1
