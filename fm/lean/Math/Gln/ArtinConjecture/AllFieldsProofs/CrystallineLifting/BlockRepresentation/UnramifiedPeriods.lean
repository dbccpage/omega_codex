import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.BlockRepresentation.CharacterPeriods

open PadicHodge

noncomputable section

namespace ArtinAllFieldsProofs.BlockFrobeniusNormalForm
variable {p : ℕ} [Fact p.Prime]

theorem diagonalRep_fin_one_val (χ : Γ p → (Qp p)ˣ) (g : Γ p) :
    (dgL (fun _ : Fin 1 => χ) g).val = Matrix.scalar (Fin 1) (χ g : Qp p) := by
  ext i j; fin_cases i; fin_cases j; simp [dgL]

theorem per_unr {H : Subgroup (Γ p)} {f : ℕ} {u : Γ p → (Qp p)ˣ} {g : Γ p} (hr : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f)
    (hρ : IsRepL H (dgL fun _ : Fin 1 => u)) (hi : ∀ g ∈ H, Deg g 0 0 → u g = 1) (hg : g ∈ H) (hd : Deg g 0 f) :
    ∃ w, Per H f u w (u g : Qp p) := by
  refine exists_period_of_frobeniusMatrix ?_
  rw [← diagonalRep_fin_one_val u g]
  exact (EichlerShimuraIwahori.laws_holds p).unr 1 H _ f g hr hρ (fun a ha da => Units.ext (by rw [diagonalRep_fin_one_val, hi a ha da]; simp)) hg hd

theorem norm_rep {H : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ} (h : IsRepL H (dgL fun _ : Fin 1 => χ)) :
    ∀ g ∈ H, ‖(χ g : Qp p)‖ = 1 := by
  obtain ⟨ho, hm, hc⟩ := h
  have e : ∀ a ∈ H, ∀ b ∈ H, (χ (a * b) : Qp p) = χ a * χ b := fun a ha b hb => by
    have := congrArg (fun M : GL (Fin 1) (Qp p) => M.val 0 0) (hm a ha b hb)
    simpa [dgL, Matrix.mul_apply] using this
  have e1 : (χ 1 : Qp p) = 1 := by
    have := e 1 H.one_mem 1 H.one_mem
    rw [one_mul] at this
    exact (mul_eq_left₀ (χ 1).ne_zero).1 this.symm
  refine PeriodModulesAndTowers.FontainePeriodRegularity.norm_char H (H.isClosed_of_isOpen ho).isCompact _ e e1 ?_
  refine (((continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 1))).comp_continuousOn hc).congr fun g _ => ?_
  show (χ g : Qp p) = (Matrix.diagonal fun _ : Fin 1 => (χ g : Qp p)) 0 0
  simp

theorem norm_eps (g : Γ p) : ‖((epsL g : (Qp p)ˣ) : Qp p)‖ = 1 := by
  have e : ∀ x : ℤ_[p], ‖algebraMap ℤ_[p] (Qp p) x‖ = ‖x‖ := fun x => by
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p), norm_algebraMap', PadicInt.algebraMap_apply, PadicInt.norm_def]
  show ‖algebraMap ℤ_[p] (Qp p) _‖ = 1
  rw [e]
  exact PadicInt.isUnit_iff.1 (Units.isUnit _)

end ArtinAllFieldsProofs.BlockFrobeniusNormalForm
