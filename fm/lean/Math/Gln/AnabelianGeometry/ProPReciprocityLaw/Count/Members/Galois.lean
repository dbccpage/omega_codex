import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Weight.Steinitz
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Members.Specialisation
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Germs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Parts

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Members
open Filter Topology

variable {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p])

def embedding : PadicAlgCl p →+* ℂ := ι.symm.toRingHom.comp (algebraMap _ ℂ_[p])

@[simp] theorem apply_embedding (c : PadicAlgCl p) : ι (embedding ι c) = algebraMap _ ℂ_[p] c :=
  ι.apply_symm_apply _

theorem isAlgebraic_iff_mem_range {z : ℂ} : IsAlgebraic ℚ_[p] (ι z) ↔ z ∈ Set.range (embedding ι) := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one (PadicAlgCl p) (ι z)
      (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral.tower_top))
    exact ⟨c, ι.injective ((apply_embedding ι c).trans hc)⟩
  · rintro ⟨c, rfl⟩
    exact apply_embedding ι c ▸ (Algebra.IsAlgebraic.isAlgebraic c).algebraMap

def Extends (σ' : ℂ ≃+* ℂ) (σ : PadicAlgCl p ≃+* PadicAlgCl p) : Prop :=
  ∀ c, σ' (embedding ι c) = embedding ι (σ c)

theorem exists_extends (σ : PadicAlgCl p ≃+* PadicAlgCl p) : ∃ σ', Extends ι σ' σ :=
  letI := (embedding ι).toAlgebra
  Bound.Weight.exists_ringEquiv_extend (Ω := ℂ) σ

theorem exists_isLocal (σ : Gal(PadicAlgCl p/ℚ_[p])) :
    ∃ σ', IsLocal ι σ' ∧ Extends ι σ' σ.toRingEquiv := by
  obtain ⟨s, norm, above⟩ := Reduction.exists_isometry σ
  exact ⟨(ι.trans s).trans ι.symm, fun z => by simp [norm], fun c =>
    congrArg ι.symm ((congrArg s (apply_embedding ι c)).trans (above c))⟩

variable {ι} {σ' τ' : ℂ ≃+* ℂ} {σ τ : PadicAlgCl p ≃+* PadicAlgCl p}

theorem exists_restriction (h : IsLocal ι σ') :
    ∃ σ : Gal(PadicAlgCl p/ℚ_[p]), Extends ι σ' σ.toRingEquiv := by
  let s := (ι.symm.trans σ').trans ι
  have isometry := AddMonoidHomClass.isometry_of_norm s fun z => (h (ι.symm z)).trans (by simp)
  have fixes := (Padic.denseRange_ratCast p).equalizer
    (isometry.continuous.comp (continuous_algebraMap ℚ_[p] ℂ_[p])) (continuous_algebraMap ℚ_[p] ℂ_[p])
    (funext fun q => by simp)
  let e : Gal(ℂ_[p]/ℚ_[p]) := .ofRingEquiv (f := s) (congrFun fixes)
  refine ⟨e.restrictNormal _, fun c => ι.injective ?_⟩
  exact ((apply_embedding ι _).trans (e.restrictNormal_commutes _ c)).symm

namespace Extends

theorem mul (h : Extends ι σ' σ) (h' : Extends ι τ' τ) : Extends ι (σ' * τ') (σ * τ) :=
  fun c => (congrArg σ' (h' c)).trans (h _)

theorem inv (h : Extends ι σ' σ) : Extends ι σ'⁻¹ σ⁻¹ :=
  fun c => σ'.injective (by simp [h _])

theorem pow (h : Extends ι σ' σ) : ∀ i : ℕ, Extends ι (σ' ^ i) (σ ^ i)
  | 0 => fun _ => rfl
  | i + 1 => by simpa only [pow_succ] using (h.pow i).mul h

theorem isInertial (h : Extends ι σ' σ) (isLocal : IsLocal ι σ') (hσ : Density.IsInertial σ) :
    IsInertial ι σ' := by
  refine ⟨isLocal, fun z hz => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : PadicAlgCl p, dist (ι z) (algebraMap _ _ c) < 1 :=
    UniformSpace.Completion.denseRange_coe.exists_dist_lt (ι z) one_pos
  have norm (c : PadicAlgCl p) : ‖algebraMap _ ℂ_[p] c‖ = ‖c‖ := PadicComplex.norm_extends p c
  have trans {x y z : ℂ_[p]} (h : dist x y < 1) (h' : dist y z < 1) : dist x z < 1 :=
    (dist_triangle_max x y z).trans_lt (max_lt h h')
  have near := dist_comm (ι z) _ ▸ hc
  rw [← dist_eq_norm]
  refine trans (trans (y := algebraMap _ _ (σ c)) ?_ ?_) near
  · rwa [← apply_embedding ι, ← h, dist_eq_norm, ← map_sub, ← map_sub, isLocal, map_sub,
      apply_embedding, ← dist_eq_norm]
  · rw [dist_eq_norm, ← map_sub, norm]
    refine hσ.2 c ?_
    rw [← norm, ← dist_zero_right]
    exact (dist_triangle_max _ (ι z) _).trans (max_le near.le (by simpa))

end Extends

theorem eventually_of_fixing {S : Set ℂ} (hS : S ⊆ Set.range (embedding ι)) {q : (ℂ ≃+* ℂ) → Prop}
    (h : ∀ᶠ σ' in fixing S, q σ') : ∀ᶠ σ in globalGalois _, ∀ σ', Extends ι σ' σ → q σ' := by
  obtain ⟨T, finite, le, hT⟩ := mem_biInf_principal.1 h
  have near : ∀ᶠ σ in globalGalois _, ∀ z ∈ T, ∀ σ', Extends ι σ' σ → σ' z = z :=
    finite.eventually_all.2 fun z hz => by
      obtain ⟨c, rfl⟩ := hS (le z hz)
      exact mem_iInf_of_mem c (mem_principal.2 fun σ hσ σ' h => (h c).trans (congrArg _ hσ))
  exact near.mono fun σ hσ σ' h => hT (Set.mem_iInter₂.2 fun z hz => hσ z hz σ' h)

theorem eventually_of_decomposition {q : (ℂ ≃+* ℂ) → Prop} (h : ∀ᶠ σ' in decomposition ι, q σ') :
    ∀ᶠ σ in localGalois p, ∃ σ', Extends ι σ' σ ∧ q σ' := by
  rw [decomposition, inf_comm, eventually_inf_principal] at h
  have near := (eventually_of_fixing (fun _ => (isAlgebraic_iff_mem_range ι).1) h).filter_mono
    localGalois_le_globalGalois
  exact eventually_map.2 <| (eventually_map.1 near).mono fun σ hσ =>
    (exists_isLocal ι σ).imp fun σ' h => ⟨h.2, hσ σ' h.2 h.1⟩

variable (ι) in
theorem eventually_of_localGalois {q : (PadicAlgCl p ≃+* PadicAlgCl p) → Prop}
    (h : ∀ᶠ σ in localGalois p, q σ) : ∀ᶠ σ' in decomposition ι, ∃ σ, Extends ι σ' σ ∧ q σ := by
  obtain ⟨s, hs⟩ := eventually_localGalois.1 h
  have near : ∀ᶠ σ' in decomposition ι, ∀ c ∈ s, σ' (embedding ι c) = embedding ι c :=
    s.eventually_all.2 fun c _ => mem_inf_of_right <| mem_iInf_of_mem (embedding ι c) <|
      mem_iInf_of_mem ((isAlgebraic_iff_mem_range ι).2 ⟨c, rfl⟩) (mem_principal_self _)
  filter_upwards [near, mem_inf_of_left (mem_principal_self _)] with σ' fixes isLocal
  obtain ⟨σ, hσ⟩ := exists_restriction isLocal
  exact ⟨_, hσ, hs _ (fun c hc => (embedding ι).injective ((hσ c).symm.trans (fixes c hc))) σ.commutes⟩

variable {r : ℕ} {R W : (ℂ ≃+* ℂ) → Mat r ℂ_[p]}
  {ρ ω : (PadicAlgCl p ≃+* PadicAlgCl p) → Mat r (PadicAlgCl p)}

variable (ι R ρ) in
def IsInflation : Prop :=
  ∀ᶠ σ in globalGalois _, ∀ σ', Extends ι σ' σ → R σ' = (ρ σ).map (algebraMap _ ℂ_[p])

namespace IsInflation
variable (hR : IsInflation ι R ρ)
include hR

protected theorem shift (h : Extends ι τ' τ) (i : ℕ) : IsInflation ι (shift τ' i R) (shift τ i ρ) :=
  ((tendsto_globalGalois_conj (τ ^ i)).eventually hR).mono fun _ hσ _ h' =>
    hσ _ (((h.pow i).inv.mul h').mul (h.pow i))

theorem isFull (h : IsFull (localGalois p) ρ) : IsFull (decomposition ι) R := by
  refine fun U traceless stable => isFull_map h U traceless ?_
  filter_upwards [eventually_of_decomposition stable, localGalois_le_globalGalois hR]
    with σ ⟨σ', above, h⟩ eq
  rwa [← eq σ' above]

theorem isLinked (hW : IsInflation ι W ω) (h : IsLinked (decomposition ι) R W) :
    IsLinked (localGalois p) ρ ω := by
  refine isLinked_of_map (K := ℂ_[p]) (h.imp fun f hf => ?_)
  filter_upwards [eventually_of_decomposition hf, localGalois_le_globalGalois hR,
    localGalois_le_globalGalois hW] with σ ⟨σ', above, h⟩ eq eq'
  rwa [← eq σ' above, ← eq' σ' above]

theorem intertwines (hW : IsInflation ι W ω) {u : Mat r (PadicAlgCl p)}
    (h : ∀ᶠ σ in localGalois p, u * ρ σ = ω σ * u) : ∀ᶠ σ' in decomposition ι,
      u.map (algebraMap _ ℂ_[p]) * R σ' = W σ' * u.map (algebraMap _ ℂ_[p]) := by
  filter_upwards [eventually_of_localGalois ι (h.and ((hR.and hW).filter_mono localGalois_le_globalGalois))]
    with σ' ⟨σ, above, h, eq, eq'⟩
  rw [eq σ' above, eq' σ' above, ← Matrix.map_mul, ← Matrix.map_mul, h]

theorem eventually_eq_smul (hW : IsInflation ι W ω) {u : Mat r (PadicAlgCl p)}
    (h : ∀ᶠ σ' in numberGalois, ∃ c : ℂ_[p],
      W σ' * u.map (algebraMap _ ℂ_[p]) = c • (u.map (algebraMap _ ℂ_[p]) * R σ')) :
    ∀ᶠ σ in globalGalois _, ∃ c : PadicAlgCl p, ω σ * u = c • (u * ρ σ) := by
  have le : {z : ℂ | IsAlgebraic ℚ z} ⊆ Set.range (embedding ι) := fun z hz =>
    Reduction.mem_fieldRange_of_isAlgebraic _ (Set.empty_subset _) (IsAlgebraic.tower_top _ hz)
  filter_upwards [eventually_of_fixing le h, hR, hW] with σ h eq eq'
  obtain ⟨σ', above⟩ := exists_extends ι σ
  obtain ⟨c, hc⟩ := h σ' above
  rw [eq σ' above, eq' σ' above, ← Matrix.map_mul, ← Matrix.map_mul] at hc
  exact exists_eq_smul_of_map hc

end IsInflation
end MainClauses.AnabelianReciprocity.ProP.Count.Members
