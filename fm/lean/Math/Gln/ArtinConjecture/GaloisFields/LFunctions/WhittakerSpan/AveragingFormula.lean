import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerSpan.FixingSubgroup
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.CentralCharacter
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z Topology
noncomputable section
namespace ArtinGaloisProofs.ZetaIntegralSpan₂
variable {x : LF} {n : ℕ}

theorem irred (σ : Irr x n) : SymplecticTransfer.Irred σ.π := by
  have hs := σ.irr
  refine ⟨?_, fun W hW => ?_⟩
  · by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    refine hs.bot_ne_top (Subrepresentation.ext ?_)
    show (⊥ : Submodule ℂ σ.V) = ⊤
    exact Submodule.eq_bot_of_subsingleton.symm
  · let S : Subrepresentation σ.π := ⟨W, fun g v hv => hW g v hv⟩
    rcases hs.eq_bot_or_eq_top S with h | h
    · exact Or.inl (congrArg Subrepresentation.toSubmodule h)
    · exact Or.inr (congrArg Subrepresentation.toSubmodule h)

theorem adm (σ : Irr x n) : SymplecticTransfer.Admis σ.π := LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL (F := x.F) x.v σ.π σ.smooth (irred σ)

theorem span_dual (σ : Irr x n) (J : Subgroup (x.G n)) (hJ : IsOpen (J : Set (x.G n))) (Λ : σ.V →ₗ[ℂ] ℂ)
    (hΛ : Λ ≠ 0) (ℓ : σ.V →ₗ[ℂ] ℂ) : ∃ (r : ℕ) (c : Fin r → ℂ) (h : Fin r → x.G n),
      ∀ w ∈ SymplecticTransfer.LB.fx σ.π J, ℓ w = ∑ i, c i * Λ (σ.π (h i) w) := by
  have := SymplecticTransfer.LB.fd_adm (adm σ) hJ
  let X := SymplecticTransfer.LB.fx σ.π J
  let f : x.G n → Module.Dual ℂ X := fun h => (Λ ∘ₗ σ.π h) ∘ₗ X.subtype
  have htop : Submodule.span ℂ (Set.range f) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (Set.range f))]
    suffices e : (Submodule.span ℂ (Set.range f)).dualCoannihilator = ⊥ by
      rw [e, Submodule.dualAnnihilator_bot]
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_dualCoannihilator] at hw
    have h0 : ∀ h, Λ (σ.π h w) = 0 := fun h => hw (f h) (Submodule.subset_span ⟨h, rfl⟩)
    let S : Submodule ℂ σ.V :=
      { carrier := {v | ∀ h, Λ (σ.π h v) = 0}
        add_mem' := fun {a b} ha hb h => by simp [ha h, hb h]
        zero_mem' := fun h => by simp
        smul_mem' := fun c v hv h => by simp [hv h] }
    have hS : ∀ g, ∀ v ∈ S, σ.π g v ∈ S := fun g v hv h => by
      show Λ (σ.π h (σ.π g v)) = 0
      rw [← Module.End.mul_apply, ← map_mul]
      exact hv _
    rcases (irred σ).2 S hS with e | e
    · have hw' : (w : σ.V) ∈ S := fun h => h0 h
      rw [e, Submodule.mem_bot] at hw'
      exact (Submodule.mem_bot ℂ).2 (Subtype.ext hw')
    · exfalso
      apply hΛ
      ext v
      have : v ∈ S := e ▸ Submodule.mem_top
      simpa using this 1
  have hℓ : ℓ ∘ₗ X.subtype ∈ Submodule.span ℂ (Set.range f) := htop ▸ Submodule.mem_top
  obtain ⟨r, c, g, hg⟩ := Submodule.mem_span_set'.1 hℓ
  choose h hh using fun i => (g i).2
  refine ⟨r, c, h, fun w hw => ?_⟩
  have e := congrArg (fun F : Module.Dual ℂ X => F ⟨w, hw⟩) hg
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at e
  rw [← e, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, ← hh i, smul_eq_mul]
  rfl

section avg
variable (σ τ : Irr x n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (J : Subgroup (x.G n)) (ν : Measure J)
  [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] (Λ : σ.V →ₗ[ℂ] ℂ)

theorem cont_orb (h : x.G n) (v : σ.V) : Continuous fun j : J => Λ (σ.π (h * (j : x.G n)⁻¹) v) :=
  (((SymplecticTransfer.LB.orb_lc σ.smooth v).comp_continuous
    (continuous_const.mul (continuous_subtype_val.inv))).comp Λ).continuous

theorem int_orb [CompactSpace J] (h : x.G n) (v : σ.V) :
    Integrable (fun j : J => Λ (σ.π (h * (j : x.G n)⁻¹) v)) ν :=
  (cont_orb σ J Λ h v).integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))

def mAvg [CompactSpace J] (h : x.G n) : σ.V →ₗ[ℂ] ℂ where
  toFun v := ∫ j, Λ (σ.π (h * (j : x.G n)⁻¹) v) ∂ν
  map_add' v w := by
    simp only [map_add]
    exact integral_add (int_orb σ J ν Λ h v) (int_orb σ J ν Λ h w)
  map_smul' c v := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply]
    exact integral_const_mul c _

theorem average_eq_zero_of_mem_coinvariantKer [CompactSpace J] (h : x.G n) {w : σ.V} (hw : w ∈ SymplecticTransfer.LB.cv σ.π J) : mAvg σ J ν Λ h w = 0 := by
  refine (SymplecticTransfer.LB.coinvariantsKer_le₂ (S := LinearMap.ker (mAvg σ J ν Λ h)) (fun j hj ξ => ?_) hw : w ∈ LinearMap.ker _)
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
  show ∫ k, Λ (σ.π (h * (k : x.G n)⁻¹) (σ.π j ξ)) ∂ν = ∫ k, Λ (σ.π (h * (k : x.G n)⁻¹) ξ) ∂ν
  have e : ∀ k : J, Λ (σ.π (h * (k : x.G n)⁻¹) (σ.π j ξ)) =
      (fun k : J => Λ (σ.π (h * (k : x.G n)⁻¹) ξ)) ((⟨j, hj⟩ : J)⁻¹ * k) := fun k => by
    rw [← Module.End.mul_apply, ← map_mul]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, _root_.mul_inv_rev, inv_inv, mul_assoc]
  simp_rw [e]
  exact integral_mul_left_eq_self (fun k : J => Λ (σ.π (h * (k : x.G n)⁻¹) ξ)) _

theorem average_eq_of_mem_fixed [CompactSpace J] (h : x.G n) {w : σ.V} (hw : w ∈ SymplecticTransfer.LB.fx σ.π J) :
    mAvg σ J ν Λ h w = Λ (σ.π h w) := by
  show ∫ k, Λ (σ.π (h * (k : x.G n)⁻¹) w) ∂ν = _
  have e : ∀ k : J, Λ (σ.π (h * (k : x.G n)⁻¹) w) = Λ (σ.π h w) := fun k => by
    rw [map_mul, Module.End.mul_apply, hw _ (inv_mem k.2)]
  simp_rw [e]
  simp

variable {σ τ B J ν Λ}
theorem avg_formula [CompactSpace J] (hB : ∀ g a b, B (σ.π g a) (τ.π g b) = B a b) {b : τ.V}
    (hb : ∀ j ∈ J, τ.π j b = b) {r : ℕ} {c : Fin r → ℂ} {h : Fin r → x.G n}
    (hc : ∀ w ∈ SymplecticTransfer.LB.fx σ.π J, B w b = ∑ i, c i * Λ (σ.π (h i) w)) (v : σ.V) :
    B v b = ∑ i, c i * ∫ j, Λ (σ.π (h i * (j : x.G n)⁻¹) v) ∂ν := by
  obtain ⟨e, he, hev⟩ := SymplecticTransfer.LB.mean σ.smooth (isCompact_iff_compactSpace.2 ‹_›) v
    (A := J) fun j hj => ⟨j, hj, rfl⟩
  have hl : B (e - v) b = 0 := by
    refine (SymplecticTransfer.LB.coinvariantsKer_le₂ (S := LinearMap.ker (B.flip b)) (fun j hj ξ => ?_) hev : e - v ∈ LinearMap.ker _)
    rw [LinearMap.mem_ker, LinearMap.flip_apply, map_sub, LinearMap.sub_apply, sub_eq_zero]
    conv_lhs => rw [← hb j hj]
    exact hB j ξ b
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at hl
  rw [← hl, hc e he]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := average_eq_zero_of_mem_coinvariantKer σ J ν Λ (h i) hev
  rw [map_sub, sub_eq_zero, average_eq_of_mem_fixed σ J ν Λ (h i) he] at h1
  rw [h1]
  rfl
end avg

end ArtinGaloisProofs.ZetaIntegralSpan₂
