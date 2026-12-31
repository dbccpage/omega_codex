import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Branches
import Gln.ZilberPink.Siegel.WeaklySpecial.LocalFiniteness
import Gln.ZilberPink.Siegel.WeaklySpecial.SpecialDomains
import Gln.ZilberPink.Siegel.SiegelMethodStatements
import Gln.AbelianVarieties.UniformBounds.Hecke

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open SiegelZilberPink Filter Topology Matrix Metric
open scoped Matrix.Norms.Elementwise

variable {g : ℕ}

structure OrbitInputs : Prop where
  words : AndrePinkZannierTheory.Words
  andrePinkZannier : AndrePinkZannierTheory.AndrePinkZannier
  levels : GoodLevelExists
  closed_iff : ∀ g M 𝒯, Lvl g M 𝒯 → ∀ Γ : Subgroup (Sp g), (∀ γ : Sp g, Cong M γ.1 1 → γ ∈ Γ) →
    ∀ W, Closed (forms Γ) W ↔ Closed (thForms M) W ∧ orb Γ W = W

namespace Orbits

def principal (g N : ℕ) : Subgroup (Sp g) :=
  ((Int.castRingHom (ZMod N)).mapMatrix.toMonoidHom.comp (symplecticGroup (Fin g) ℤ).subtype).ker

theorem mem_principal {N : ℕ} {γ : Sp g} : γ ∈ principal g N ↔ Cong N γ.1 1 := by
  change (Int.castRingHom (ZMod N)).mapMatrix γ.1 = 1 ↔ _
  rw [← sub_eq_zero, ← map_one (Int.castRingHom (ZMod N)).mapMatrix, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => ZMod.intCast_zmod_eq_zero_iff_dvd _ _

theorem principal_le {M N : ℕ} (h : N ∣ M) : principal g M ≤ principal g N := fun _ hγ =>
  mem_principal.2 fun i j => (Int.natCast_dvd_natCast.2 h).trans (mem_principal.1 hγ i j)

theorem congruence_principal {N : ℕ} (h : 0 < N) : Congruence (principal g N) :=
  ⟨N, h, fun _ => mem_principal.2⟩

theorem closed_inter {𝓕 : Set (Pt g → ℂ)} {V W : Set (Pt g)} (hV : Closed 𝓕 V) (hW : Closed 𝓕 W) :
    Closed 𝓕 (V ∩ W) := by
  obtain ⟨S, hS, rfl⟩ := hV
  obtain ⟨T, hT, rfl⟩ := hW
  refine ⟨S ∪ T, Set.union_subset hS hT, Set.ext fun τ => ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, or_imp, forall_and]
  tauto

theorem exists_isLeast (I : OrbitInputs) {Γ : Subgroup (Sp g)} (hΓ : Congruence Γ) {l : Filter (Pt g)}
    (hl : siegel g ∈ l) : ∃ W, IsLeast {W | Closed (forms Γ) W ∧ W ∈ l} W := by
  obtain ⟨N, hN, hΓ⟩ := hΓ
  obtain ⟨M, hM, h⟩ := I.levels g
  obtain ⟨𝒯, h⟩ := h (M * N) (mul_pos hM hN) (dvd_mul_right _ _)
  obtain ⟨W, hW, hmin⟩ := (InvImage.wf (fun W : Set (Pt g) => MvPolynomial.vanishingIdeal ℂ (thetaNull₂ (M * N) '' W))
    wellFounded_gt).has_min {W | Closed (forms Γ) W ∧ W ∈ l} ⟨_, ⟨∅, Set.empty_subset _, by simp⟩, hl⟩
  refine ⟨W, hW, fun V hV τ hτ => ?_⟩
  have he := (MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) (Set.image_mono (f := thetaNull₂ (M * N))
    (Set.inter_subset_right (s := V)))).eq_of_not_lt (hmin _ ⟨closed_inter hV.1 hW.1, inter_mem hV.2 hW.2⟩)
  obtain ⟨T, hT, rfl⟩ := ((I.closed_iff g _ 𝒯 h Γ (fun γ hγ => hΓ γ
    (mem_principal.1 (principal_le (dvd_mul_left N M) (mem_principal.2 hγ)))) V).1 hV.1).1
  refine ⟨by obtain ⟨_, _, rfl⟩ := hW.1; exact hτ.1, fun f hf => ?_⟩
  obtain ⟨k, P, -, -, rfl⟩ := hT hf
  exact he.ge (x := P) (by rintro _ ⟨σ, hσ, rfl⟩; exact hσ.1.2 _ hf) _ ⟨τ, hτ, rfl⟩

theorem orbit_subset (s : Pt g) : AndrePinkZannierTheory.orbit g s ⊆ siegel g := fun τ ⟨_, _, h⟩ =>
  (h.ge (Set.mem_singleton τ)).1

theorem exists_weak (I : OrbitInputs) {Γ : Subgroup (Sp g)} (hΓ : Congruence Γ) {s : Pt g} (hs : s ∈ siegel g)
    {𝒰 : Ultrafilter (Pt g)} (h : AndrePinkZannierTheory.orbit g s ∈ 𝒰) :
    ∃ 𝔩 τ, Nor 𝔩 τ ∧ IsLeast {W | Closed (forms Γ) W ∧ W ∈ 𝒰} (orb Γ (ws 𝔩 τ)) := by
  obtain ⟨W, hW, hmin⟩ := exists_isLeast I hΓ (l := 𝒰) (mem_of_superset h (orbit_subset s))
  obtain ⟨⟨𝔩, τ, hn, rfl⟩, -⟩ := (I.andrePinkZannier g g s hs Γ hΓ W ⟨hW.1, 𝒰.nonempty_of_mem hW.2,
    fun A B hA hB hAB => (Ultrafilter.union_mem_iff.1 (mem_of_superset hW.2 hAB)).imp
      (fun h => hmin ⟨hA, h⟩) fun h => hmin ⟨hB, h⟩⟩).1
    fun Z hZ hsub => hmin ⟨hZ, mem_of_superset (inter_mem hW.2 h) hsub⟩
  exact ⟨𝔩, τ, hn, hW, hmin⟩

theorem act_mem_quotients {s τ : Pt g} (h : τ ∈ AndrePinkZannierTheory.quotients g s) (γ : Sp g) :
    act γ.1 τ ∈ AndrePinkZannierTheory.quotients g s := by
  refine ⟨act_mem γ h.1, fun v hv => ?_⟩
  have := h.2 (v ᵥ* γ.1) fun α hα => by
    rw [vecMul_vecMul]
    refine hv _ ?_
    rw [AndrePinkZannierTheory.IsHom, show (γ.1 * α).map (Int.cast : ℤ → ℝ) = intMatrixToReal γ.1 * α.map Int.cast from
      Matrix.map_mul (f := Int.castRingHom ℝ), ← mul_assoc, complexStructure_act_mul γ h.1, mul_assoc, hα, mul_assoc]
  exact eq_zero_of_vecMul_eq_zero (SymplecticGroup.symplectic_det γ.2).ne_zero this

theorem subset_orb (Γ : Subgroup (Sp g)) (D : Set (Pt g)) : D ⊆ orb Γ D := fun τ h =>
  ⟨1, one_mem _, τ, h, (act_one τ).symm⟩

theorem exists_generic (I : OrbitInputs) {κ : Type} (𝒰 : Ultrafilter κ) {s : Pt g} (hs : s ∈ siegel g)
    {τ : κ → Pt g} (hτ : ∀ k, τ k ∈ AndrePinkZannierTheory.quotients g s) (Γ₀ : Subgroup (Sp g)) :
    ∃ (𝔩 : Lie g) (τ₀ : Pt g) (γ : κ → Sp g), Nor 𝔩 τ₀ ∧ (∀ k, γ k ∈ Γ₀) ∧
      (∀ᶠ k in 𝒰, act (γ k).1 (τ k) ∈ ws 𝔩 τ₀) ∧ ∀ Γ ≤ Γ₀, Congruence Γ → ∀ V, Closed (forms Γ) V →
        (∀ᶠ k in 𝒰, act (γ k).1 (τ k) ∈ V) → ws 𝔩 τ₀ ⊆ V := by
  obtain ⟨⟨𝔩, τ₀⟩, ⟨hn, hmem⟩, hmin⟩ := (InvImage.wf (fun x : Lie g × Pt g => md x.1 x.2) wellFounded_lt).has_min
    {x | Nor x.1 x.2 ∧ ∀ᶠ k in 𝒰, ∃ γ : Γ₀, act γ.1.1 (τ k) ∈ ws x.1 x.2} (by
      obtain ⟨𝔰, ha, hd, -⟩ := ((specialDomainsAdmissible_holds g s).2.2.2 hs).2.2
      obtain ⟨hn, hw, -⟩ := (specialDomainsAdmissible_holds g s).2.1 𝔰 ha
      exact ⟨(𝔰, s), hn, .of_forall fun k => ⟨1, hw.le (hd.ge (act_mem _ (hτ k).1))⟩⟩)
  obtain ⟨γ, hγ⟩ := hmem.choice
  refine ⟨𝔩, τ₀, (γ ·), hn, fun k => (γ k).2, hγ, fun Γ hle hΓ V hV hVm => ?_⟩
  obtain ⟨w1, w2, -, w3⟩ := I.words.2 g g s hs
  obtain ⟨𝔩₁, τ₁, hn₁, ⟨-, h1⟩, h2⟩ := exists_weak I hΓ hs (𝒰 := 𝒰.map fun k => act (γ k).1.1 (τ k))
    (univ_mem' (f := (𝒰 : Filter κ)) fun k => w2 (w1 (act_mem_quotients (hτ k) _)))
  obtain ⟨δ, hδ, hsub⟩ := ((translatesLocallyFinite_holds g 𝔩 τ₀ hn).2 Γ).2 𝔩₁ τ₁ hn₁ ((subset_orb Γ _).trans
    (h2 ⟨((w3 Γ hΓ).1 _ ⟨𝔩, τ₀, hn, rfl⟩).1, hγ.mono fun k hk => subset_orb Γ _ hk⟩))
  have hmd : md 𝔩 τ₀ ≤ md 𝔩₁ τ₁ := not_lt.1 (hmin (𝔩₁, τ₁) ⟨hn₁, by
    filter_upwards [show ∀ᶠ k in 𝒰, act (γ k).1.1 (τ k) ∈ orb Γ (ws 𝔩₁ τ₁) from h1] with k ⟨ε, hε, σ, hσ, e⟩
    exact ⟨⟨ε⁻¹ * γ k, mul_mem (inv_mem (hle hε)) (γ k).2⟩, by
      rwa [act_mul _ _ (hτ k).1, e, act_inv_act ε hσ.1]⟩⟩)
  obtain ⟨c1, -, c3⟩ := lieTransportOfStructure_holds g _ ((L2_holds g).2.1 δ).1
  obtain ⟨𝔩₂, hc⟩ := c1 𝔩
  obtain ⟨hn₂, -, -, hw, hd⟩ := (c3 𝔩 𝔩₂ hc).2.2 τ₀ hn.1
  replace hw : act δ.1 '' ws 𝔩 τ₀ = _ := (Set.image_congr' ((L2_holds g).1 δ.1)).trans hw
  obtain ⟨hn₃, hw₃, hd₃⟩ := (L9_holds g _ _ (hn₂ hn)).2.1 τ₁ (hw.le (hsub (L9_holds g _ _ hn₁).1))
  have he := (((L9_holds g _ _ hn₁).2.2.2.1 𝔩₂ hn₃).2 (by rwa [hw₃, ← hw])).2 (by rwa [hd₃, hd])
  exact fun σ hσ => h2 ⟨hV, hVm⟩ ⟨δ⁻¹, inv_mem hδ, act δ.1 σ, by rw [he, hw₃, ← hw]; exact ⟨σ, hσ, rfl⟩,
    (act_inv_act δ hσ.1).symm⟩

theorem eq_of_invariant_eq_zero {𝔩 : Lie g} {σ τ : Pt g} (h : Nor 𝔩 τ) (h0 : md 𝔩 τ = 0) (hσ : σ ∈ ws 𝔩 τ) : σ = τ := by
  obtain ⟨hn, hw, -⟩ := (specialDomainsAdmissible_holds g τ).2.2.2 h.1
  have := (((L9_holds g _ _ hn).2.2.2.1 𝔩 h).2 (by simpa [hw] using (L9_holds g _ _ h).1)).2 (by omega)
  exact hw.le (this.ge hσ)

end Orbits
end MainClauses.AnabelianReciprocity.Forms.Hecke
