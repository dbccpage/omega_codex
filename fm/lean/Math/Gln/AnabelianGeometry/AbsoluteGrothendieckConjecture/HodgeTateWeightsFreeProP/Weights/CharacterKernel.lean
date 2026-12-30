import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.CoboundariesAndFixingGroup

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime]

variable {F : Type} [Group F] [TopologicalSpace F]

def characterKerInAmbient (V : Subgroup F) (ψ : V →* ℂ_[p]ˣ) : Subgroup F := ψ.ker.map V.subtype

theorem characterKerInAmbient_le (V : Subgroup F) (ψ : V →* ℂ_[p]ˣ) : characterKerInAmbient V ψ ≤ V :=
  Subgroup.map_subtype_le _

theorem characterKerInAmbient_mem (V : Subgroup F) (ψ : V →* ℂ_[p]ˣ) (v : V) :
    (v : F) ∈ characterKerInAmbient V ψ ↔ ψ v = 1 := by
  constructor
  · rintro ⟨w, hw, hwv⟩
    have : w = v := Subtype.ext hwv
    rw [← this]
    exact hw
  · intro h
    exact ⟨v, h, rfl⟩

theorem characterKerInAmbient_open {V : Subgroup F} (hV : IsOpen (V : Set F)) {ψ : V →* ℂ_[p]ˣ}
    (hψ : IsLocallyConstant ψ) : IsOpen (characterKerInAmbient V ψ : Set F) := by
  have h1 : IsOpen ((ψ.ker : Subgroup V) : Set V) := by
    have := hψ.isOpen_fiber 1
    convert this using 1
    ext x
    simp [MonoidHom.mem_ker]
  have := hV.isOpenMap_subtype_val _ h1
  convert this using 1
  ext x
  simp [characterKerInAmbient]

theorem characterKerInAmbient_normal (V : Subgroup F) (ψ : V →* ℂ_[p]ˣ) :
    ∀ v ∈ V, ∀ u ∈ characterKerInAmbient V ψ, v * u * v⁻¹ ∈ characterKerInAmbient V ψ := by
  intro v hv u hu
  have huV := characterKerInAmbient_le V ψ hu
  have hu1 : ψ ⟨u, huV⟩ = 1 := (characterKerInAmbient_mem V ψ ⟨u, huV⟩).1 hu
  have e : v * u * v⁻¹ = ((⟨v, hv⟩ * ⟨u, huV⟩ * (⟨v, hv⟩ : V)⁻¹ : V) : F) := rfl
  rw [e, characterKerInAmbient_mem, map_mul, map_mul, hu1, mul_one, map_inv, mul_inv_cancel]

theorem tw_B [IsTopologicalGroup F] [CompactSpace F] {V U : Subgroup F} (hUV : U ≤ V)
    (hV : IsOpen (V : Set F)) (hU : IsOpen (U : Set F)) (ψ : V →* ℂ_[p]ˣ)
    {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F) (σ : H0) (k : ℤ)
    (hVk : ∀ u : F, ρ σ u ∈ V ↔ u ∈ V) (hUk : ∀ u : F, ρ σ u ∈ U ↔ u ∈ U)
    (hψσ : ∀ v : V, ∀ h : ρ σ (v : F) ∈ V,
      (ψ ⟨ρ σ (v : F), h⟩ : ℂ_[p]) = (σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p]))
    (hfix : ∀ v : V, (σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p]) = ψ v)
    {φ : V → ℂ_[p]} (hφ : φ ∈ crossedHomSubmodule p V ψ)
    (heig : ∀ u : U, ∀ h : ρ σ (u : F) ∈ U, φ ⟨ρ σ (u : F), hUV h⟩ =
      cyclotomicCharPow p (σ : padicInertiaSubgroup p) k * ((σ : padicInertiaSubgroup p) • φ ⟨u, hUV u.2⟩)) :
    twistedEquivarianceDefect p ρ V σ k φ ∈ coboundarySubmodule p V ψ := by
  set T := MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)
  have hsm : ∀ x : ℂ_[p], (σ : padicInertiaSubgroup p) • x = T x := fun x => rfl
  have htw : ∀ v : V, twistedEquivarianceDefect p ρ V σ k φ v =
      φ ⟨ρ σ (v : F), (hVk _).2 v.2⟩ - cyclotomicCharPow p (σ : padicInertiaSubgroup p) k * T (φ v) := by
    intro v
    unfold twistedEquivarianceDefect
    rw [dif_pos ((hVk _).2 v.2)]
    rfl
  apply B_of_crossed hV hU ψ
  · intro v w
    rw [htw, htw, htw]
    have e : (⟨ρ σ ((v * w : V) : F), (hVk _).2 (v * w).2⟩ : V) =
        ⟨ρ σ (v : F), (hVk _).2 v.2⟩ * ⟨ρ σ (w : F), (hVk _).2 w.2⟩ :=
      Subtype.ext (by simp [map_mul])
    have hfix' : ∀ v : V, T (ψ v : ℂ_[p]) = ψ v := hfix
    rw [e, hφ.2, hφ.2, hψσ, hsm, hfix', map_add, map_mul, hfix']
    ring
  · intro v hv
    rw [htw]
    have h1 := heig ⟨v, hv⟩ ((hUk _).2 hv)
    rw [← hsm]
    simp only at h1
    rw [← h1]
    ring

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights
