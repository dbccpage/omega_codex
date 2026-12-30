import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.SphericalWhittaker
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace ArtinGaloisProofs.WhittakerFunctionalNonvanishing
open SymplecticTransfer AdelicSymplecticBasics

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem irr_sub (σ : LocalCorrespondence.Irr x n) (S : Submodule ℂ σ.V) (h : ∀ g, ∀ c ∈ S, σ.π g c ∈ S) : S = ⊥ ∨ S = ⊤ := by
  have := σ.irr
  rcases IsSimpleOrder.eq_bot_or_eq_top (⟨S, fun g c hc => h g c hc⟩ : Subrepresentation σ.π) with e | e
  · left
    have := congrArg Subrepresentation.toSubmodule e
    exact this
  · right
    have := congrArg Subrepresentation.toSubmodule e
    exact this

def fT (σ : LocalCorrespondence.Irr x n) (Λ : σ.V →ₗ[ℂ] ℂ) (d : x.G n) : σ.V →ₗ[ℂ] (x.G n → ℂ) where
  toFun c := fun g => Λ (σ.π (d * g) c)
  map_add' a b := by funext g; simp
  map_smul' r a := by funext g; simp

theorem fT_apply_eq_functional_translate (σ : LocalCorrespondence.Irr x n) (Λ : σ.V →ₗ[ℂ] ℂ) (d : x.G n) (c : σ.V) (g : x.G n) :
    fT σ Λ d c g = Λ (σ.π (d * g) c) := rfl

theorem rt_fT_eq_fT_action (σ : LocalCorrespondence.Irr x n) (Λ : σ.V →ₗ[ℂ] ℂ) (d : x.G n) (c : σ.V) (h : x.G n) :
    rt h (fT σ Λ d c) = fT σ Λ d (σ.π h c) := by
  funext g; simp only [rt, fT_apply_eq_functional_translate, ← mul_assoc, map_mul, Module.End.mul_apply]

theorem ne_of_ne (σ : LocalCorrespondence.Irr x n) (Λ : σ.V →ₗ[ℂ] ℂ) (hΛ : Λ ≠ 0) (d : x.G n) (c : σ.V) (hc : c ≠ 0) :
    fT σ Λ d c ≠ 0 := by
  intro e
  let S : Submodule ℂ σ.V := {
    carrier := {b | ∀ g, Λ (σ.π g b) = 0}
    add_mem' := fun ha hb g => by simp [ha g, hb g]
    zero_mem' := fun g => by simp
    smul_mem' := fun r a ha g => by simp [ha g] }
  have hS : ∀ g, ∀ b ∈ S, σ.π g b ∈ S := fun g b hb g' => by
    have := hb (g' * g); simpa [map_mul] using this
  have hcS : c ∈ S := fun g => by
    have := congrFun e (d⁻¹ * g); simpa [fT_apply_eq_functional_translate, ← mul_assoc] using this
  rcases irr_sub σ S hS with h | h
  · exact hc (by rw [h] at hcS; simpa using hcS)
  · apply hΛ; ext b
    have : b ∈ S := by rw [h]; trivial
    simpa using this 1

theorem smooth_functional_translate (σ : LocalCorrespondence.Irr x n) (Λ : σ.V →ₗ[ℂ] ℂ) (d : x.G n) (c : σ.V) : FSmooth (fT σ Λ d c) := by
  unfold FSmooth
  rw [isOpen_iff_mem_nhds]
  intro h0 hh0
  have hU : IsOpen {g : x.G n | σ.π g c = c} := σ.smooth c
  have hcont : Continuous fun h : x.G n => h0⁻¹ * h := continuous_const.mul continuous_id
  have hm : (fun h : x.G n => h0⁻¹ * h) ⁻¹' {g | σ.π g c = c} ∈ nhds h0 :=
    hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simp))
  refine Filter.mem_of_superset hm fun h hh => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hh hh0 ⊢
  have e : σ.π h c = σ.π h0 c := by
    have := congrArg (σ.π h0) hh
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at this
  rw [rt_fT_eq_fT_action, e, ← rt_fT_eq_fT_action]
  exact hh0

theorem irrAdm (σ : LocalCorrespondence.Irr x n) (Λ : σ.V →ₗ[ℂ] ℂ) (hΛ : Λ ≠ 0) (d : x.G n) :
    IrrAdmFn (LinearMap.range (fT σ Λ d)) := by
  have rinv : IsRightInvariantSpace (LinearMap.range (fT σ Λ d)) := by
    rintro h f ⟨c, rfl⟩
    exact ⟨σ.π h c, (rt_fT_eq_fT_action σ Λ d c h).symm⟩
  have sm : ∀ f ∈ LinearMap.range (fT σ Λ d), FSmooth f := by
    rintro f ⟨c, rfl⟩
    exact smooth_functional_translate σ Λ d c
  have irr : ∀ W' ≤ LinearMap.range (fT σ Λ d), IsRightInvariantSpace W' → W' = ⊥ ∨ W' = LinearMap.range (fT σ Λ d) := by
    intro W' hle hr
    rcases irr_sub σ (W'.comap (fT σ Λ d)) (fun g c hc => by
      show fT σ Λ d (σ.π g c) ∈ W'
      rw [← rt_fT_eq_fT_action]
      exact hr g _ hc) with h | h
    · left
      rw [eq_bot_iff]
      intro f hf
      obtain ⟨c, rfl⟩ := hle hf
      have hc : c ∈ W'.comap (fT σ Λ d) := hf
      rw [h, Submodule.mem_bot] at hc
      rw [Submodule.mem_bot, hc, map_zero]
    · right
      refine le_antisymm hle ?_
      rintro f ⟨c, rfl⟩
      have hc : c ∈ W'.comap (fT σ Λ d) := by rw [h]; trivial
      exact hc
  have ne : LinearMap.range (fT σ Λ d) ≠ ⊥ := by
    obtain ⟨c, hc⟩ : ∃ c, Λ c ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hΛ (LinearMap.ext hh)
    intro e
    have hm : fT σ Λ d (σ.π d⁻¹ c) ∈ LinearMap.range (fT σ Λ d) := ⟨_, rfl⟩
    rw [e, Submodule.mem_bot] at hm
    have h1 := congrFun hm 1
    rw [fT_apply_eq_functional_translate, mul_one, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply] at h1
    exact hc h1
  exact ⟨rinv, ne, sm, irr, LocalHarmonicAnalysis.inIrrAdm x.v (Fin n) _ rinv sm irr⟩

def stab (σ : LocalCorrespondence.Irr x n) (a : σ.V) : Subgroup (x.G n) where
  carrier := {g | σ.π g a = a}
  one_mem' := by simp
  mul_mem' := fun {g h} hg hh => by
    simp only [Set.mem_ofPred_eq, map_mul, Module.End.mul_apply] at *
    rw [hh, hg]
  inv_mem' := fun {g} hg => by
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← hg]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem integralGL_le_stabilizer (σ : LocalCorrespondence.Irr x n) (a : σ.V)
    (hK : ∀ u : x.G n, (∀ i j, ‖u.val i j‖ ≤ 1) → (∀ i j, ‖(u⁻¹ : x.G n).val i j‖ ≤ 1) → σ.π u a = a) :
    IntegralGLSubgroup x.v (Fin n) ≤ stab σ a :=
  (Subgroup.closure_le _).2 fun u hu => hK u hu.1 hu.2

theorem isWhittakerSpace_range_diagonalTranslate (σ : LocalCorrespondence.Irr x n) (ψ : AddChar x.K Circle) (Λ : σ.V →ₗ[ℂ] ℂ)
    (hΛ : ∀ u : x.G n, u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ b,
      Λ (σ.π u b) = (ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * Λ b)
    (D : Fin n → x.Kˣ) (c0 : x.K) (hD : ∀ i j : Fin n, j.val = i.val + 1 → (D i).val * ((D j)⁻¹).val = c0) :
    IsWhittakerSpace (ψ.compAddMonoidHom (AddMonoidHom.mulLeft c0)) (LinearMap.range (fT σ Λ (dg D))) := by
  rintro W ⟨c, rfl⟩ u hu a
  have hu' := UniT.conj_diagonalGL hu D
  rw [fT_apply_eq_functional_translate, fT_apply_eq_functional_translate, show dg D * (u * a) = (dg D * u * (dg D)⁻¹) * (dg D * a) by group, map_mul,
    Module.End.mul_apply, hΛ _ ?bt ?dg]
  · congr 2
    show ψ _ = ψ (c0 * supA u.val)
    congr 1
    rw [superdiagonalSum_fin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diagonalGL_conj_val]
    by_cases h : (j : ℕ) = i + 1
    · rw [if_pos h.symm, if_pos h, ← hD i j h]
      ring
    · rw [if_neg (fun e => h e.symm), if_neg h, mul_zero]
  · intro i j hij
    have hij' : j < i := hij
    have := hu' i j hij'.le
    rwa [one_apply_ne (ne_of_gt hij')] at this
  · intro i
    have := hu' i i le_rfl
    rwa [one_apply_eq] at this

theorem cond_le (ψ : AddChar x.K Circle) {a b : x.K} (ha : a ≠ 0)
    (hA : ∀ y : x.K, ‖y‖ ≤ 1 → ψ (a * y) = 1) (hB : ∃ y : x.K, ‖y‖ ≤ (x.q : ℝ) ∧ ψ (b * y) ≠ 1) :
    ‖a‖ ≤ ‖b‖ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨y, hy, hne⟩ := hB
  have hr : ‖b / a‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 ha)]
    exact hlt
  have hr' := (SymplecticTransfer.norm_lt_one_iff (F := x.F) (v := x.v) (b / a)).1 hr
  have hq : (x.q : ℝ) = qv x.v := rfl
  apply hne
  have e : b * y = a * (b / a * y) := by field_simp
  rw [e]
  apply hA
  rw [norm_mul]
  calc ‖b / a‖ * ‖y‖ ≤ (qv x.v)⁻¹ * qv x.v :=
        mul_le_mul hr' (hq ▸ hy) (norm_nonneg _) (inv_nonneg.2 (residueCard_pos₃ x.v).le)
    _ = 1 := inv_mul_cancel₀ (residueCard_ne_zero₄ x.v)

theorem t_eq (t : x.G n) (hd : t.val.IsDiag) : ∃ T : Fin n → x.Kˣ, t = dg T ∧ ∀ i, (T i).val = t.val i i := by
  have hnz : ∀ i, t.val i i ≠ 0 := by
    intro i h0
    have h1 : (t.val * (t⁻¹ : x.G n).val) i i = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_eq]
    rw [← hd.diagonal_diag, diagonal_mul] at h1
    simp [Matrix.diag, h0] at h1
  refine ⟨fun i => Units.mk0 _ (hnz i), Units.ext ?_, fun i => rfl⟩
  rw [diagonalGL_val]
  simp only [Units.val_mk0]
  exact hd.diagonal_diag.symm

theorem norm_diagonal_entries_le_one (D : Fin n → x.Kˣ) (h : ∀ i, ‖(D i).val‖ = 1) :
    (∀ i j, ‖(dg D).val i j‖ ≤ 1) ∧ (∀ i j, ‖((dg D)⁻¹ : x.G n).val i j‖ ≤ 1) := by
  constructor
  · intro i j
    rw [diagonalGL_val]
    by_cases hij : i = j
    · subst hij
      rw [diagonal_apply_eq, h]
    · rw [diagonal_apply_ne _ hij, norm_zero]
      exact zero_le_one
  · intro i j
    rw [← diagonalGL_inv₃, diagonalGL_val]
    by_cases hij : i = j
    · subst hij
      rw [diagonal_apply_eq, Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv, h, inv_one]
    · rw [diagonal_apply_ne _ hij, norm_zero]
      exact zero_le_one

end ArtinGaloisProofs.WhittakerFunctionalNonvanishing
