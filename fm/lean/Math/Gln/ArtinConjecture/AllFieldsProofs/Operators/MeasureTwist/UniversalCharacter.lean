import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.CentralActionTwist
open ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Kron (IsTest IsDist)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N : ℕ}
  [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)


variable (p G) in
abbrev UnivRing : Type := ArtinSoluble.Iwasawa (Z2 p) G

theorem univ_local : IsLocalRing (UnivRing (p := p) G) := inferInstance
theorem univ_noeth : IsNoetherianRing (UnivRing (p := p) G) := inferInstance
theorem univ_complete [IsLocalRing (UnivRing (p := p) G)] : IsAdicComplete (maximalIdeal (UnivRing (p := p) G)) (UnivRing (p := p) G) := inferInstance
theorem universalRing_pComplete : PComplete p (UnivRing (p := p) G) := inferInstance
theorem univ_mem [IsLocalRing (UnivRing (p := p) G)] (g : G) : ((ArtinSoluble.Iwasawa.univChar (Z2 p) G g : UnivRing (p := p) G) - 1) ∈ maximalIdeal (UnivRing (p := p) G) := by
  rw [ArtinSoluble.Iwasawa.maximalIdeal_eq, ArtinSoluble.Iwasawa.mem_adicIdeal]
  simp

theorem exists_lift [IsLocalRing (UnivRing (p := p) G)] (Λ : Type) [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ] (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) :
    ∃ j : UnivRing (p := p) G →+* Λ, IsLocalHom j ∧ (∀ z : Z2 p, j (algebraMap _ _ z) = algebraMap _ Λ z) ∧
      ∀ g, (η g : Λ) = j (ArtinSoluble.Iwasawa.univChar (Z2 p) G g) := by
  obtain ⟨F, hFa, hFg⟩ := ArtinSoluble.Iwasawa.exists_ringHom (p := p) (G := G) (algebraMap (Z2 p) Λ) (maximalIdeal Λ)
    (ArtinSoluble.PComplete.mem_maximalIdeal p Λ) ((Units.coeHom Λ).comp η) hη
  have hpΛ : (p : Λ) ∈ maximalIdeal Λ := ArtinSoluble.PComplete.mem_maximalIdeal p Λ
  have hres : (residue Λ).comp F =
      (residue Λ).comp ((algebraMap (Z2 p) Λ).comp (ArtinSoluble.Iwasawa.aug (Z2 p) G).toRingHom) := by
    refine ArtinSoluble.Iwasawa.ringHom_ext' (p := p) (⊥ : Ideal (ResidueField Λ)) ?_ ?_ ?_ ?_
    · rw [Ideal.mem_bot, ← map_natCast (residue Λ) p, residue_eq_zero_iff]
      exact hpΛ
    · intro g
      rw [Ideal.mem_bot, RingHom.comp_apply, hFg, ← map_one (residue Λ), ← map_sub, residue_eq_zero_iff]
      exact hη g
    · intro a
      simp [hFa]
    · intro g
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hFg]
      have h1 : (ArtinSoluble.Iwasawa.aug (Z2 p) G).toRingHom (ArtinSoluble.Iwasawa.of (Z2 p) g) = 1 := by simp
      rw [h1, map_one, map_one, ← sub_eq_zero, ← map_one (residue Λ), ← map_sub, residue_eq_zero_iff]
      exact hη g
  refine ⟨F, ((local_hom_TFAE F).out 4 1).1 ?_, hFa, fun g => ?_⟩
  · intro x hx
    rw [Ideal.mem_comap, ← residue_eq_zero_iff]
    have hx' := RingHom.congr_fun hres x
    rw [RingHom.comp_apply] at hx'
    rw [hx', RingHom.comp_apply, RingHom.comp_apply, residue_eq_zero_iff]
    rw [ArtinSoluble.Iwasawa.maximalIdeal_eq, ArtinSoluble.Iwasawa.mem_adicIdeal, ArtinSoluble.L.Vec.maximalIdeal_Z2] at hx
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hx
    have hc' : (ArtinSoluble.Iwasawa.aug (Z2 p) G).toRingHom x = (p : Z2 p) * c := hc
    rw [hc', map_mul, map_natCast]
    exact Ideal.mul_mem_right _ _ hpΛ
  · simpa using (hFg g).symm

end ArtinAllFieldsProofs.CentralActionTwist
