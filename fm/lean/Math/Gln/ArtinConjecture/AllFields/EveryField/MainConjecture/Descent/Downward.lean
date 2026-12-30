import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.CellEigenvector
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Downward.Series
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleDescent
open Topology Sh.PatchedCuspForms
open ArtinSoluble (QPlace GQ)
open ArtinSoluble.Z.PadicHeckeCharacter (pt recip)
open ArtinSoluble.C.Zeta (pl)
variable {n : ℕ} {K : CharactersWithLocalConditions.Fld} [NumberField K]

namespace DownwardDescent
open AdelicSymplecticBasics (Pl Fv)
variable {v : Pl K} {ξ : Fin (n + 1) → (Fv K v)ˣ →* ℂ} (sm : ∀ i, ∀ᶠ u in 𝓝 1, ξ i u = 1)
include sm

theorem exists_unitary : ∃ χ : Fin (n + 1) → (Fv K v)ˣ →* ℂˣ, (∀ i, Continuous (χ i)) ∧ (∀ i u, mu ξ i u = χ i u * (‖u.1‖ : ℂ) ^ (-n / 2 : ℂ)) ∧
    ∀ i u, ξ i u = (‖u.1‖ : ℂ) ^ (((n + 1 : ℕ) - 1) / 2 - i.1 : ℂ) * χ i u := by
  obtain ⟨χ, e⟩ : ∃ χ : Fin (n + 1) → (Fv K v)ˣ →* ℂˣ, ∀ i u, (χ i u).1 = ξ i u * (‖u.1‖ : ℂ) ^ (i.1 - n / 2 : ℂ) :=
    ⟨fun i => MonoidHom.toHomUnits ⟨⟨fun u => ξ i u * (‖u.1‖ : ℂ) ^ (i.1 - n / 2 : ℂ), by simp⟩, fun a b => by
      simp only [map_mul, Units.val_mul, norm_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (norm_nonneg a.1) (norm_nonneg b.1)]; ring⟩, fun _ _ => rfl⟩
  refine ⟨χ, fun i => ?_, fun i u => ?_, fun i u => ?_⟩
  · simp only [Units.isEmbedding_val₀.continuous_iff, Function.comp_def, e]
    exact (continuous_of_continuousAt_one (ξ i) (Filter.EventuallyEq.continuousAt (sm _))).mul
      ((Complex.continuous_ofReal.comp Units.continuous_val.norm).cpow continuous_const fun u => Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 u.ne_zero))
  · have : (i.1 + i.rev.1 : ℂ) = n := by norm_cast; rw [Fin.val_rev]; omega
    rw [e, mul_assoc, ← Complex.cpow_add _ _ (by simp), show (i.1 - n / 2 + -n / 2 : ℂ) = -i.rev.1 by linear_combination this, Complex.cpow_neg, Complex.cpow_natCast, mu, div_eq_mul_inv]
  · rw [e, mul_left_comm, ← Complex.cpow_add _ _ (by simp)]; simp

theorem hasChr {χ : Fin (n + 1) → (Fv K v)ˣ →* ℂˣ} (e : ∀ i u, ξ i u = (‖u.1‖ : ℂ) ^ (((n + 1 : ℕ) - 1) / 2 - i.1 : ℂ) * χ i u)
    {W : Type} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (GL (Fin (n + 1)) (Fv K v)) W}
    (h : ∃ T : W →ₗ[ℂ] GL (Fin (n + 1)) (Fv K v) → ℂ, Function.Injective T ∧ (∀ g y z, T (π g y) z = T y (z * g)) ∧ ∀ f, ArtinSoluble.Z.Form.InSeries χ f → ∃ y, T y = f) : HasChr π ξ := by
  obtain ⟨T, inj, eq, su⟩ := h
  obtain ⟨r, hr, f, one, right, left, eig⟩ := IwahoriCellEigenvector.exists_cell sm
  have o : SymplecticTransfer.FSmooth f := SymplecticTransfer.smooth_of_eventually_rightTranslate_eq (Filter.mem_of_superset ((IwahoriCellEigenvector.isOpen (r := r)).mem_nhds (one_mem _)) fun k m => funext fun g => right g k m)
  obtain ⟨y, rfl⟩ := su f ⟨by simpa only [SymplecticTransfer.FSmooth, funext_iff, SymplecticTransfer.rt] using o, by simpa only [e] using left⟩
  refine ⟨r, hr, y, fun z => by simp [z] at one, fun k m => inj (funext fun g => (eq ..).trans (right g k m)), fun t => inj (funext fun g => ?_)⟩
  rw [IwahoriCellEigenvector.dbl_apply, T.map_smul, Pi.smul_apply, smul_eq_mul, ← eig _ t.2]
  simp only [Top.InductionDescent₂.hs, IwahoriCellEigenvector.sum_eq, map_sum, Finset.sum_apply, eq]
end DownwardDescent

variable {π : AutomorphicRepresentationsGL.Cusp K (Fin (n + 1))} {P : QPlace} {ξ : Fin (n + 1) → (AdelicSymplecticBasics.Fv K (pl K P))ˣ →* ℂ}

theorem hasChr_of_tr (sm : ∀ i, ∀ᶠ u in 𝓝 1, ξ i u = 1) (un : Unlinked ξ) (h : ∀ w : (pt K P).W, WeilDeligneTheory.deg K P.ideal w ≠ 0 → tr π P w = ∑ i, mu ξ i (recip K P w)) :
    HasChr (π.loc (pl K P)).π ξ := by
  obtain ⟨χ, c, m, e⟩ := DownwardDescent.exists_unitary sm
  obtain ⟨g, -, G, -, gp, -⟩ := BaseChangeAndInduction.Main.glob K _ π (pl K P) n.succ_pos
  have unl (i k) (ne : i ≠ k) (l : ∀ u, (χ i u).1 = χ k u * (‖u.1‖ : ℂ)) : False := (un i k ne).elim fun u z => z (by rw [m, m, l]; ring)
  have t (w : (pt K P).W) (ne : WeilDeligneTheory.deg K P.ideal w ≠ 0) : WeilDeligneTheory.chP (pt K P) (AutomorphicRepresentationsGL.Cusp.par (pt K P) π) w = ∑ i, (χ i (recip K P w)).1 := by
    specialize h w ne
    simp only [tr, m, ← Finset.sum_mul] at h
    exact mul_right_cancel₀ (by simp) h
  exact DownwardDescent.hasChr sm e (DownwardDescent.full (x := pt K P) (χ := χ) (ρ := π.loc (pl K P)) c unl g G gp (DownwardDescent.paramCharacter_eq_sum_of_deg_ne_zero t))

end ArtinAllFields.EF.MC.TupleDescent
