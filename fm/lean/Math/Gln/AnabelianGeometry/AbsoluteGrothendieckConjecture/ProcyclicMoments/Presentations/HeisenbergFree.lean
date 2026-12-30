import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.FromPresentations

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.Presentations₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem pres_T_of_Theta {ι : Type} [Fintype ι] [DecidableEq ι] {V : Subgroup F} {e : ι → V}
    (hG : isAbelianPPowerBasis p V e) (π : ι → F → ℤ_[p]) (hπ : ∀ i, IsHom p V (π i))
    (he : ∀ i j, π i (e j) = if j = i then 1 else 0) (c c' : ι → ℤ_[p]) (k : ℕ)
    (Θ : V →* heisenbergZModPow₂ p k) (hΘ : IsLocallyConstant Θ)
    (hΘe : ∀ i, Θ (e i) = ⟨PadicInt.toZModPow k (c i), PadicInt.toZModPow k (c' i), 0⟩) :
    ∃ T : F → ZMod (p ^ k), IsLocallyConstant (fun x : V => T x) ∧ ∀ x ∈ V, ∀ y ∈ V,
      T (x * y) = T x + T y +
        PadicInt.toZModPow k ((∑ i, c i * π i x) * ∑ i, c' i * π i y) := by
  classical
  have hLc := isHom_comb p π hπ c
  have hLc' := isHom_comb p π hπ c'
  have hcoef : ∀ (d : ι → ℤ_[p]) j, ∑ i, d i * π i (e j) = d j := by
    intro d j; simp [he]
  have hA : ∀ y : V, (Θ y).a = PadicInt.toZModPow k (∑ i, c i * π i y) := by
    have := zmodHom_ext_of_isAbelianPPowerBasis p hG (t := (heisenbergZModPowFst p k).comp Θ) (by exact hΘ.comp (heisenbergZModPowFst p k))
      (red_lc p hLc k) (fun j => by
        rw [homReductionModPow_apply, hcoef c j, MonoidHom.comp_apply, hΘe j]; rfl)
    intro y
    have h1 := DFunLike.congr_fun this y
    rw [homReductionModPow_apply, MonoidHom.comp_apply] at h1
    exact Multiplicative.ofAdd.injective h1
  have hB : ∀ y : V, (Θ y).b = PadicInt.toZModPow k (∑ i, c' i * π i y) := by
    have := zmodHom_ext_of_isAbelianPPowerBasis p hG (t := (heisenbergZModPowSnd p k).comp Θ) (by exact hΘ.comp (heisenbergZModPowSnd p k))
      (red_lc p hLc' k) (fun j => by
        rw [homReductionModPow_apply, hcoef c' j, MonoidHom.comp_apply, hΘe j]; rfl)
    intro y
    have h1 := DFunLike.congr_fun this y
    rw [homReductionModPow_apply, MonoidHom.comp_apply] at h1
    exact Multiplicative.ofAdd.injective h1
  refine ⟨fun y => if hy : y ∈ V then (Θ ⟨y, hy⟩).c else 0, ?_, fun x hx y hy => ?_⟩
  · have h1 : (fun x : V => (if hy : (x : F) ∈ V then (Θ ⟨x, hy⟩).c else 0)) =
        fun x : V => (Θ x).c := by
      funext x
      rw [dif_pos x.2]
    rw [h1]
    exact hΘ.comp (fun z : heisenbergZModPow₂ p k => z.c)
  · simp only [dif_pos (V.mul_mem hx hy), dif_pos hx, dif_pos hy]
    rw [show (⟨x * y, V.mul_mem hx hy⟩ : V) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul,
      Hs_mul_c, hA, hB, map_mul]

theorem pres_heis_free [IsTopologicalGroup F] [CompactSpace F] {V : Subgroup F}
    (hV : IsOpen (V : Set F)) (hF : IsFreeProP p V) : Heis p V := by
  classical
  obtain ⟨h, a, hF⟩ := hF
  have hG := gen_of_free p hF
  obtain ⟨π, hπ, he, hrep⟩ := exists_dual_homs p hG
  refine ⟨h, π, 0, ⟨hπ, fun b => exists_coords_eq_of_dual_homs p hV π hπ he b,
    fun lam hlam => ⟨fun i => lam (a i), hrep lam hlam⟩⟩, Or.inl rfl, fun c c' _ k => ?_⟩
  obtain ⟨Θ, ⟨hΘl, hΘe⟩, -⟩ := hF (heisenbergZModPow₂ p k) (Hs_pgroup p k)
    (fun i => ⟨PadicInt.toZModPow k (c i), PadicInt.toZModPow k (c' i), 0⟩)
  exact pres_T_of_Theta p hG π hπ he c c' k Θ hΘl hΘe

end Group
end
end AbsoluteGrothendieck.ScaledProcyclicMoments.Presentations₂
