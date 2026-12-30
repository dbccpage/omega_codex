import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.TorusVanishing
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments

open AddMonoidAlgebra Finset MeasureTheory ArtinGalois.AW

variable {n : ℕ}

section main
variable (μ : Measure (grp n False)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

include μ in
lemma ker_const {d : ℕ} {H : grp n False → ℂ} (hH : H ∈ WeightFiltrationSpan n d) (hL : Lap H = 0) (g : grp n False) :
    H g = H 1 := by
  have hs := smooth_of_mem hH
  have hc : ∀ (a : SymplecticCasimirIndex n) g (t : ℝ), H (eg (isLie_casimirBasis a) t * g) = H g :=
    fun a g t => const_along hs (fun g' => D1_zero_of_Lap μ hs hL a g') g t
  exact const_of_class hc (fun a g => class_of_mem hH a g) g

lemma one_mem (d : ℕ) : (fun _ : grp n False => (1 : ℂ)) ∈ WeightFiltrationSpan n d := by
  rw [← mono_zero]; exact mono_mem 0 (by simp)

def RestrictedLaplacian (d : ℕ) : WeightFiltrationSpan n d →ₗ[ℂ] WeightFiltrationSpan n d where
  toFun x := ⟨Lap x.1, Lap_mem x.2⟩
  map_add' x y := by
    apply Subtype.ext; show Lap (x.1 + y.1) = Lap x.1 + Lap y.1
    exact (smooth_of_mem x.2).Lap_add (smooth_of_mem y.2)
  map_smul' c x := by
    apply Subtype.ext; show Lap (c • x.1) = c • Lap x.1
    exact (smooth_of_mem x.2).Lap_smul c

set_option maxHeartbeats 800000 in
include μ in
theorem decomp {d : ℕ} {F : grp n False → ℂ} (hF : F ∈ WeightFiltrationSpan n d) :
    ∃ (c : ℂ) (H : grp n False → ℂ), H ∈ WeightFiltrationSpan n d ∧ F = (fun _ => c) + Lap H := by
  obtain ⟨one, hone⟩ : ∃ one : WeightFiltrationSpan n d, one = ⟨fun _ => 1, one_mem d⟩ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Submodule ℂ (WeightFiltrationSpan n d), K = Submodule.span ℂ {one} := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Submodule ℂ (WeightFiltrationSpan n d), R = LinearMap.range (RestrictedLaplacian d) := ⟨_, rfl⟩
  have hone0 : one ≠ 0 := by
    intro h; have := congrArg (fun x : WeightFiltrationSpan n d => x.1 1) h; simp [hone] at this
  have hker : LinearMap.ker (RestrictedLaplacian (n := n) d) ≤ K := by
    rw [hK]; intro x hx
    have hL : Lap x.1 = 0 := congrArg Subtype.val hx
    rw [Submodule.mem_span_singleton]
    refine ⟨x.1 1, ?_⟩
    apply Subtype.ext; funext g
    simp [hone, ker_const μ x.2 hL g]
  have hint1 : ∫ g, (1 : ℂ) ∂μ = 1 := by simp
  have hRK : R ⊓ K = ⊥ := by
    rw [eq_bot_iff]; intro y hy
    obtain ⟨hyR, hyK⟩ := Submodule.mem_inf.1 hy
    rw [hR] at hyR; rw [hK] at hyK
    obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hyR
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hyK
    have h1 : ∫ g, y.1 g ∂μ = c := by
      have e : ∀ g, y.1 g = c := by intro g; rw [← hc, hone]; show c * 1 = c; ring
      simp [e]
    have h2 : ∫ g, y.1 g ∂μ = 0 := by
      rw [← hw]; exact int_Lap μ (smooth_of_mem w.2)
    rw [Submodule.mem_bot, ← hc, ← h1, h2, zero_smul]
  have hfr := LinearMap.finrank_range_add_finrank_ker (RestrictedLaplacian (n := n) d)
  have hK1 : Module.finrank ℂ K = 1 := by rw [hK]; exact finrank_span_singleton hone0
  have hk1 : Module.finrank ℂ (LinearMap.ker (RestrictedLaplacian (n := n) d)) ≤ 1 :=
    (Submodule.finrank_mono hker).trans hK1.le
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq R K
  rw [hRK, finrank_bot, add_zero, hK1] at hsup
  have htop : R ⊔ K = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rw [hsup]; rw [← hR] at hfr; omega
  have hx : (⟨F, hF⟩ : WeightFiltrationSpan n d) ∈ R ⊔ K := by rw [htop]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hx
  rw [hR] at hy; rw [hK] at hz
  obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hy
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hz
  refine ⟨c, w.1, w.2, ?_⟩
  rw [show F = (y + z).1 from (congrArg Subtype.val hyz).symm, ← hw, ← hc, hone]
  funext g
  show Lap w.1 g + c * 1 = c + Lap w.1 g
  ring

end main

end ArtinGaloisProofs.SymplecticWeylMoments
