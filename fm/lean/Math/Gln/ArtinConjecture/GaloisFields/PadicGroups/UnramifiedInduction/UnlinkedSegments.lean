import Gln.ArtinConjecture.GaloisFields.PadicGroups.InducedIsomorphism.IrreducibleInduced
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.UnramifiedRepresentations
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.UnramifiedCharacter
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open LocalCorrespondence (lf)
noncomputable section
namespace ArtinGaloisProofs.UnramifiedIrreducibility

section chars
variable {k : Type} [Field k] [NumberField k] (w : RamanujanSelberg.Pl k)

theorem exists_unif' : ∃ ϖ : (lf w).Kˣ, RamanujanSelberg.Unif w ϖ := by
  obtain ⟨a, ha⟩ := (lf w).v.valuedAdicCompletion_surjective (lf w).F (WithZero.exp (-1 : ℤ))
  have h0 : a ≠ 0 := by
    intro h; rw [h, map_zero] at ha; exact WithZero.exp_ne_zero ha.symm
  exact ⟨Units.mk0 a h0, ha⟩

theorem norm_one_iff' {z : (lf w).K} : ‖z‖ = 1 ↔ Valued.v z = 1 :=
  ⟨fun h => le_antisymm (Valued.toNormedField.norm_le_one_iff.mp h.le) (Valued.toNormedField.one_le_norm_iff.mp h.ge),
    fun h => le_antisymm (Valued.toNormedField.norm_le_one_iff.mpr h.le) (Valued.toNormedField.one_le_norm_iff.mpr h.ge)⟩

theorem unif_lt {ϖ : (lf w).Kˣ} (h : RamanujanSelberg.Unif w ϖ) : ‖(ϖ : (lf w).K)‖ < 1 := by
  rw [Valued.toNormedField.norm_lt_one_iff]
  have : Valued.v (ϖ : (lf w).K) = WithZero.exp (-1 : ℤ) := h
  rw [this, ← WithZero.exp_zero]
  exact WithZero.exp_lt_exp.2 (by norm_num)

theorem cpow_ne {r : ℝ} (hr : r ≠ 0) (s : ℂ) : ((r : ℂ) ^ s) ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hr)]
  exact Complex.exp_ne_zero _

def nuC (s : ℂ) : (lf w).Kˣ →* ℂˣ where
  toFun z := Units.mk0 (((‖(z : (lf w).K)‖ : ℝ) : ℂ) ^ s) (cpow_ne (norm_ne_zero_iff.2 z.ne_zero) s)
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by
    simp only [Units.val_mul, norm_mul, Complex.ofReal_mul, Units.val_mk0]
    exact Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _) s)

theorem nuC_apply_eq_norm_cpow (s : ℂ) (z : (lf w).Kˣ) : ((nuC w s z : ℂˣ) : ℂ) = ((‖(z : (lf w).K)‖ : ℝ) : ℂ) ^ s := rfl

theorem char_eq {c : (lf w).Kˣ →* ℂˣ} {u : ℂ} (hc : ArtinGalois.AutomorphicHeckeAnalysis.URep2.IsUnramifiedCharWithValue w c u) (hu : ‖u‖ = 1) :
    ∃ s : ℂ, s.re = 0 ∧ c = nuC w s := by
  obtain ⟨ϖ, hϖ⟩ := exists_unif' w
  have hr0 : 0 < ‖(ϖ : (lf w).K)‖ := norm_pos_iff.2 ϖ.ne_zero
  have hr1 := unif_lt w hϖ
  have hlog : Real.log ‖(ϖ : (lf w).K)‖ ≠ 0 := (Real.log_neg hr0 hr1).ne
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  refine ⟨Complex.log u / (Real.log ‖(ϖ : (lf w).K)‖ : ℂ), ?_, ?_⟩
  · rw [Complex.div_ofReal_re, Complex.log_re, hu, Real.log_one, zero_div]
  · refine ArtinGaloisProofs.FamilyCount.unr_eq hϖ (fun z hz => hc.1 z ((norm_one_iff' w).2 hz))
      (fun z hz => Units.ext (by rw [nuC_apply_eq_norm_cpow, (norm_one_iff' w).2 hz]; simp)) (Units.ext ?_)
    rw [hc.2 ϖ hϖ, nuC_apply_eq_norm_cpow, Complex.cpow_def_of_ne_zero (by exact_mod_cast hr0.ne'),
      ← Complex.ofReal_log hr0.le, mul_div_cancel₀ _ (by exact_mod_cast hlog), Complex.exp_log hu0]
end chars

theorem repIso_triv_twist_of_norm_det_cpow {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} (ρ : Rp (GLv (Fin 1) v)) (hg : ρ.Good)
    (s : ℂ) (h : ∀ (g : GLv (Fin 1) v) (y : ρ.Y), ρ.π g y = ((‖g.val.det‖ : ℂ) ^ s) • y) :
    AutomorphicRepresentationsGL.IsIsomorphicRep ρ ((AutomorphicRepresentationsGL.triv (GLv (Fin 1) v)).tw s) := by
  obtain ⟨y0, hy0⟩ := @exists_ne _ hg.2.1 0
  have hsp : Submodule.span ℂ {y0} = ⊤ := by
    rcases hg.2.2 (Submodule.span ℂ {y0}) (fun g y hy => by rw [h]; exact Submodule.smul_mem _ _ hy) with e | e
    · exfalso
      have : y0 ∈ Submodule.span ℂ {y0} := Submodule.mem_span_singleton_self y0
      rw [e, Submodule.mem_bot] at this
      exact hy0 this
    · exact e
  have hsurj : ∀ y : ρ.Y, ∃ t : ℂ, t • y0 = y := fun y =>
    Submodule.mem_span_singleton.1 (hsp ▸ Submodule.mem_top : y ∈ Submodule.span ℂ {y0})
  let E : ℂ ≃ₗ[ℂ] ρ.Y := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ ρ.Y y0)
    ⟨fun a b hab => smul_left_injective ℂ hy0 hab, fun y => hsurj y⟩
  have hE : ∀ t : ℂ, E t = t • y0 := fun t => rfl
  refine ⟨E.symm, fun g y => ?_⟩
  obtain ⟨t, rfl⟩ := hsurj y
  have e1 : ∀ a, E.symm (E a) = a := E.symm_apply_apply
  rw [← hE t, h, ← map_smul]
  refine (e1 _).trans ?_
  change (‖g.val.det‖ : ℂ) ^ s • t = ((‖g.val.det‖ : ℂ) ^ s • (1 : Module.End ℂ ℂ)) (E.symm (E t))
  rw [e1]
  simp

theorem unlinked_of_exponent_eq_zero {l : SymmetricPowerDeduction.Loc} (φ : l.Par) (h : ∀ a ∈ φ, a.2 = 0) : SymmetricPowerDeduction.Loc.Unlinked φ := by
  rintro a ha b hb ⟨-, k, hk1, -, heq, hlt⟩
  rw [h a ha, h b hb] at heq
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hlt' : (l.len a.1 : ℝ) < k + l.len b.1 := by exact_mod_cast hlt
  linarith

end ArtinGaloisProofs.UnramifiedIrreducibility
