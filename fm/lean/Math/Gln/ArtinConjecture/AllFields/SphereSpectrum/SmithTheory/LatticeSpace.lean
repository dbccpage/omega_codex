import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.InducedSpace.FixedLocus
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.InducedSpace.Sections
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
noncomputable section
namespace ArtinAllFields.SphereSpectrum.SmithTheory
open Ch ArtinAllFields.Cx Topology Function
variable {p N : ℕ} [Fact p.Prime] {K L R G Q Q₀ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [CommRing R] [Group G] [MulSemiringAction G L]
  {X : Side p K} {T : Set (Pl K)} {Y : Side p L} {S : Set (Pl L)} {i : K →+* L} {σ : G} {θ₀ : Torus N K →* Equiv.Perm Q₀}
  {θ : Torus N L →* Equiv.Perm Q} {m : Q₀ → Q} {n : Equiv.Perm Q} {χ : Torus N L →* Rˣ} {f : GA L N → Q → R}

@[simp] theorem Space.lat_mk (a q) : (mk Y S θ a q).lat = (a : Lat p N S) := InducedSpace₂.lat_of a q

theorem Space.isLocallyConstant_lat : IsLocallyConstant (lat : Space Y S θ → _) := (IsLocallyConstant.iff_continuous _).2 InducedSpace₂.continuous_lat

theorem IsOver.map_mk (h : IsOver X T θ₀ Y S θ i m) (g a q) : (Space.mk X T θ₀ a q).map Y S θ g i m = .mk Y S θ (g * adelicGeneralLinearMap i a) (m q) := InducedSpace₂.map_of h g a q

theorem IsOver.continuous (h : IsOver X T θ₀ Y S θ i m) (g) : Continuous fun y : Space X T θ₀ => y.map Y S θ g i m := InducedSpace₂.continuous_map h g

theorem IsOver.lat_eq (h : IsOver X T θ₀ Y S θ i m) (g) (y z : Space X T θ₀) : (y.map Y S θ g i m).lat = (z.map Y S θ g i m).lat ↔ y.lat = z.lat := InducedSpace₂.map_lat h g y z

theorem mk_mem_supp (hf : f ∈ inducedCoefficientModule Y S θ χ) (a q) : Space.mk Y S θ a q ∈ supp Y S θ f ↔ f a q ≠ 0 := InducedSpace₂.mem_supp hf a q

theorem IsNeatAction.eq_one (h : IsNeatAction p S θ) {γ : GeneralLinearOver L N} (e : γ ^ p = 1) {a q} (fix : Space.mk Y S θ (Y.emb γ * a) q = .mk Y S θ a q) : γ = 1 := InducedSpace₂.eq_one_of_pow_eq_one_of_fixed_point h e fix

theorem Space.mk_injective (a) : Injective (mk Y S θ a) := InducedSpace₂.mk_inj a

section
variable [Finite Q] (lev : IsLev p S) (sm : Smooth S θ)
include lev sm

variable (Y) in
theorem Space.totallySeparated : TotallySeparatedSpace (Space Y S θ) := InducedSpace₂.separated Y sm

variable (Y) in
theorem Space.secondCountable : SecondCountableTopology (Space Y S θ) := InducedSpace₂.second Y sm

variable (Y) in
theorem Space.isCompact_lat (x) : IsCompact {y : Space Y S θ | y.lat = x} := InducedSpace₂.proper_lat isCompact_singleton

theorem isCompact_supp (hf : f ∈ inducedCoefficientModule Y S θ χ) : IsCompact (supp Y S θ f) ∧ IsOpen (supp Y S θ f) := ⟨InducedSpace₂.compact_supp hf, (InducedSpace₂.isClopen_supp hf).2⟩

theorem locallyConstant_mul_mem_inducedCoefficientModule {φ : Space Y S θ → R} (hφ : IsLocallyConstant φ) (hf : f ∈ inducedCoefficientModule Y S θ χ) :
    (fun a q => φ (.mk Y S θ a q) * f a q) ∈ inducedCoefficientModule Y S θ χ := InducedSpace₂.mul_mem_inducedCoefficientModule sm hφ hf

theorem mem_sch_one_iff_schwartz : f ∈ inducedCoefficientModule Y S θ (1 : _ →* Rˣ) ↔
    ∃ φ : Space Y S θ → R, IsLocallyConstant φ ∧ HasCompactSupport φ ∧ ∀ a q, φ (.mk Y S θ a q) = f a q := InducedSpace₂.mem_inducedCoefficientModule_one_iff sm

end

theorem IsFix.smooth₀ (h : IsFix X T Y S i σ θ₀ θ m n) : Smooth T θ₀ := InducedSpace₂.smooth_of h.emb h.inj h.smooth

theorem IsFix.isClosedEmbedding (h : IsFix X T Y S i σ θ₀ θ m n) : IsClosedEmbedding fun y : Space X T θ₀ => y.map Y S θ 1 i m := InducedSpace₂.closedEmbedding h

theorem IsFix.range (h : IsFix X T Y S i σ θ₀ θ m n) (z : Space Y S θ) :
    (∃ y : Space X T θ₀, y.map Y S θ 1 i m = z) ↔ z.map Y S θ 1 (ArtinAllFields.Cx.gal L σ) n = z := InducedSpace₂.range_eq h z

end ArtinAllFields.SphereSpectrum.SmithTheory
