import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeFibres.CuspFormPairings
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CharacterInduction.RankOneForms
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_chars
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.EL
open LocalCorrespondence (lf WD)

theorem ext_le {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext y x) : (∀ a : y.K, ‖a‖ ≤ 1 → ‖e.f a‖ ≤ 1) ∧
    ∀ a : y.K, ‖a‖ < 1 → ‖e.f a‖ < 1 := by
  constructor
  · intro a ha
    obtain ⟨C, hC⟩ := ((SymplecticTransfer.isCompact_int y.v).image e.cont).isBounded.exists_norm_le
    by_contra l
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt C (not_le.1 l)
    have := hC (e.f (a ^ j)) ⟨a ^ j, (by
      show ‖a ^ j‖ ≤ 1
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha), rfl⟩
    rw [map_pow, norm_pow] at this
    exact absurd this (not_le.2 hj)
  · intro a ha
    have t := ((e.cont.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha))
    rw [map_zero] at t
    obtain ⟨j, hj⟩ := ((tendsto_zero_iff_norm_tendsto_zero.1 t).eventually (gt_mem_nhds zero_lt_one)).exists
    simp only [Function.comp_apply, map_pow, norm_pow] at hj
    by_contra l
    exact absurd hj (not_lt.2 (one_le_pow₀ (not_lt.1 l)))

theorem ext_surj {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext y x) (h : e.deg = 1) : Function.Surjective e.f := by
  let _ := e.f.toAlgebra
  intro z
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : x.K) one_ne_zero).1 h z
  exact ⟨c, by rwa [Algebra.smul_def, mul_one] at hc⟩

theorem ext_unit {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext y x) (a : y.K) (ha : ‖a‖ = 1) : ‖e.f a‖ = 1 := by
  obtain ⟨hle, -⟩ := ext_le e
  have h0 : a ≠ 0 := by rintro rfl; simp at ha
  have h1 : ‖a⁻¹‖ = 1 := by rw [norm_inv, ha, inv_one]
  have u1 := hle a ha.le
  have u2 := hle a⁻¹ h1.le
  rw [map_inv₀, norm_inv] at u2
  have hpos : 0 < ‖e.f a‖ := norm_pos_iff.2 ((map_ne_zero e.f).2 h0)
  exact le_antisymm u1 ((inv_le_one₀ hpos).1 u2)

theorem ext_unit_rev {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext y x) (a : y.K) (ha : ‖e.f a‖ = 1) : ‖a‖ = 1 := by
  obtain ⟨-, hlt⟩ := ext_le e
  rcases lt_trichotomy ‖a‖ 1 with h | h | h
  · exact absurd ha (hlt a h).ne
  · exact h
  · have h0 : a ≠ 0 := by rintro rfl; rw [norm_zero] at h; linarith
    have h2 : ‖a⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
    have h3 := hlt _ h2
    rw [map_inv₀, norm_inv, ha, inv_one] at h3
    exact absurd h3 (lt_irrefl 1)

theorem deg_one {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (P : RamanujanSelberg.Pl L)
    (he : P.asIdeal.ramificationIdx ℤ = 1) (hf : P.asIdeal.inertiaDeg ℤ = 1) :
    (P.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ P.asIdeal.inertiaDeg (𝓞 F) = 1) ∧
      ((P.under (𝓞 F)).asIdeal.ramificationIdx ℤ = 1 ∧ (P.under (𝓞 F)).asIdeal.inertiaDeg ℤ = 1) := by
  have := P.isMaximal
  have : P.asIdeal.LiesOver (P.under (𝓞 F)).asIdeal := ⟨rfl⟩
  rw [Ideal.ramificationIdx_tower (P.under (𝓞 F)).asIdeal P.asIdeal] at he
  rw [Ideal.inertiaDeg_tower (P.under (𝓞 F)).asIdeal P.asIdeal] at hf
  exact ⟨⟨Nat.eq_one_of_mul_eq_one_left he, Nat.eq_one_of_mul_eq_one_left hf⟩,
    Nat.eq_one_of_mul_eq_one_right he, Nat.eq_one_of_mul_eq_one_right hf⟩

theorem exists_over {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (u : RamanujanSelberg.Pl F) :
    ∃ x : RamanujanSelberg.Pl K, x.under (𝓞 F) = u := by
  by_contra h
  push Not at h
  have h1 := ArtinGaloisProofs.e_adj.sum_ramificationIdx_mul_inertiaDeg_over (F := F) (K := K) u
  rw [Finset.sum_eq_zero fun x hx => absurd (Set.Finite.mem_toFinset _ |>.1 hx) (h x)] at h1
  exact Module.finrank_pos.ne h1

section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem unr_res (hM : Main) (hNP : NearPar) (hk : HeckeCharacterRankOneForm) (χ : RamanujanSelberg.Form F) (χ' : RamanujanSelberg.Form K) (hn : χ.n = 1)
    (hn' : χ'.n = 1) (hae : EqAtAlmostAllPlaces (cuspFormDatum χ') (res K (cuspFormDatum χ))) (w : RamanujanSelberg.Pl K)
    (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hf : w.asIdeal.inertiaDeg (𝓞 F) = 1) :
    Unr w χ'.φ ↔ Unr (w.under (𝓞 F)) χ.φ := by
  have hD := ArtinGalois.AbelianUnramifiedComparison.nDeg_holds hM.llc F K w
  obtain ⟨e, hov⟩ := hD.1
  have hd1 : e.deg = 1 := by rw [(hD.2 e hov).1, he, hf]
  rw [ArtinGaloisProofs.e_r1.unr_iff hM hNP hk χ' hn' w, ArtinGaloisProofs.e_r1.unr_iff hM hNP hk χ hn]
  have key : ∀ z : (lf (w.under (𝓞 F))).Kˣ,
      ArtinGalois.EL.loc χ' w (Units.map e.f.toMonoidHom z) = ArtinGalois.EL.loc χ _ z := by
    intro z
    apply ArtinGaloisProofs.e_r1.loc_norm_res hM hNP hk χ χ' hn hn' hae _ w e hov
    letI := e.f.toAlgebra
    show (z : (lf (w.under (𝓞 F))).K) = Algebra.norm (lf (w.under (𝓞 F))).K
      (algebraMap (lf (w.under (𝓞 F))).K (lf w).K (z : (lf (w.under (𝓞 F))).K))
    rw [Algebra.norm_algebraMap]
    have : Module.finrank (lf (w.under (𝓞 F))).K (lf w).K = 1 := hd1
    rw [this, pow_one]
  constructor
  · intro h z hz
    rw [← key z]
    exact h _ (by simpa using ext_unit e _ hz)
  · intro h y hy
    obtain ⟨c, hc⟩ := ext_surj e hd1 (y : (lf w).K)
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact y.ne_zero hc.symm
    have hy' : Units.map e.f.toMonoidHom (Units.mk0 c hc0) = y := Units.ext (by simpa using hc)
    rw [← hy', key]
    exact h _ (ext_unit_rev e c (by rw [hc]; exact hy))
end

end ArtinGaloisProofs.e_chars
