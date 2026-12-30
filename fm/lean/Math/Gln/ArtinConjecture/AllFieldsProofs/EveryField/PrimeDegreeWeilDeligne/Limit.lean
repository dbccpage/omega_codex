import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrimeDegreeWeilDeligne.WildInertiaKernel
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PrimeDegreeInertia
open PadicHodge

variable {p : ℕ} [hp : Fact p.Prime]

theorem closed_eval (x : PadicHodge.Qp p) (S : Set (PadicHodge.Qp p)) : IsClosed {g : PadicHodge.Γ p | g x ∈ S} := by
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun g hg => ?_)
  let E := IntermediateField.adjoin ℚ_[p] ({x} : Set (PadicHodge.Qp p))
  have : FiniteDimensional ℚ_[p] E := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  refine ⟨(g⁻¹ * ·) ⁻¹' (E.fixingSubgroup : Set (PadicHodge.Γ p)), fun k hk hS => hg ?_,
    (IntermediateField.fixingSubgroup_isOpen E).preimage (continuous_const_mul _), by simp⟩
  have e : (g⁻¹ * k) x = x := hk ⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩
  have := congrArg g e
  rw [← AlgEquiv.mul_apply, mul_inv_cancel_left] at this
  exact show g x ∈ S from this ▸ hS

theorem closed_deg : IsClosed {g : PadicHodge.Γ p | Deg g 0 0} := by
  have : {g : PadicHodge.Γ p | Deg g 0 0} =
      ⋂ x ∈ {x : PadicHodge.Qp p | ‖x‖ ≤ 1}, {g : PadicHodge.Γ p | g x ∈ {y | ‖y ^ p ^ 0 - x ^ p ^ 0‖ < 1}} := by
    ext g; simp [Deg]
  rw [this]
  exact isClosed_biInter fun x _ => closed_eval x _

theorem wd_limit {N : ℕ} (hN : N.Prime) (h2 : 2 < p) (hpN : p < N) {H : Subgroup (PadicHodge.Γ p)} {V : PadicHodge.LRep p N}
    {r r' : PadicHodge.Γ p → Matrix (Fin N) (Fin N) (PadicHodge.Qp p)} (hwd : IsWeilDeligneRepOf H V r 0) (hwd' : IsWeilDeligneRepOf H V r' 0)
    (hirr : Submodule.span (PadicHodge.Qp p) {M | ∃ γ ∈ H, ∃ a b, Deg γ a b ∧ r γ = M} = ⊤)
    (hdet : ∀ γ ∈ H, Deg γ 0 0 → (r' γ).det = 1)
    (hH : ∀ δ : PadicHodge.Γ p, Deg δ 0 0 → (∀ z : PadicHodge.Qp p, z ^ p = 1 → δ z = z) → δ ∈ H) :
    ∃ s ∈ H, Deg s 0 0 ∧ σF s (pb p) = pb p ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ ArtinAllFields.EF.EveryFieldAutomorphy.epsL s - 1 ∧ r s = 1 := by
  obtain ⟨α, h0, hα, hσ⟩ := alpha_exists (p := p)
  obtain ⟨u, hu⟩ := TotallyRealModularity.FontaineLaffaille.h.prim (p := p) (pow_ne_zero 2 hp.out.ne_zero)
  have hd : ∀ γ ∈ H, Deg γ 0 0 → (r γ).det = 1 := fun γ h d => (det_eq hwd hwd' h d).trans (hdet γ h d)
  obtain ⟨ρ, hρ, U, hU, hr1⟩ := wd_hom hwd
  have Hc : IsClosed (H : Set (PadicHodge.Γ p)) := H.isClosed_of_isOpen hwd.1.1
  have kc : IsClosed {g : PadicHodge.Γ p | g ∈ H ∧ Deg g 0 0 ∧ r g = 1} := by
    refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun g hg => ?_)
    by_cases hF : g ∈ H ∧ Deg g 0 0
    · refine ⟨(g⁻¹ * ·) ⁻¹' (U : Set (PadicHodge.Γ p)), fun k hk hK => hg ⟨hF.1, hF.2, ?_⟩,
        hU.preimage (continuous_const_mul _), by simp⟩
      have dv : Deg (g⁻¹ * k) 0 0 := deg0_mul (deg0_inv hF.2) hK.2.1
      let a : weil H := ⟨g, hF.1, 0, 0, hF.2⟩
      let b : weil H := ⟨g⁻¹ * k, mul_mem (inv_mem hF.1) hK.1, 0, 0, dv⟩
      have e := congrArg Units.val (map_mul ρ a b)
      rw [Units.val_mul, hρ, hρ, hρ] at e
      change r (g * (g⁻¹ * k)) = r g * r (g⁻¹ * k) at e
      rw [mul_inv_cancel_left, hK.2.2, hr1 _ hk dv, mul_one] at e
      exact e.symm
    · exact ⟨((H : Set (PadicHodge.Γ p)) ∩ {g | Deg g 0 0})ᶜ, fun k hk hK => hk ⟨hK.1, hK.2.1⟩,
        (Hc.inter closed_deg).isOpen_compl, hF⟩
  let K : ℕ → Set (PadicHodge.Γ p) := fun n =>
    ({g : PadicHodge.Γ p | g ∈ H ∧ Deg g 0 0 ∧ r g = 1} ∩ {g | g (α n) ∈ ({α n} : Set (PadicHodge.Qp p))}) ∩
      {g | g u ∈ ({u} : Set (PadicHodge.Qp p))ᶜ}
  have Kc : ∀ n, IsClosed (K n) := fun n => (kc.inter (closed_eval _ _)).inter (closed_eval _ _)
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun n g ⟨⟨a, b⟩, c⟩ => ⟨⟨a, by
      have b' : g (α (n + 1)) = α (n + 1) := b
      change g (α n) = α n
      rw [← hα n, map_pow, b']⟩, c⟩)
    (fun n => by
      obtain ⟨s, a, b, c, d, v, hv, hsv⟩ := wd_element hN h2 hpN hwd hirr hd hH α h0 hα n
      refine ⟨s, ⟨⟨a, b, c⟩, d⟩, fun e => hsv ?_⟩
      have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
      obtain ⟨i, -, rfl⟩ := hu.eq_pow_of_pow_eq_one hv
      rw [map_pow, show s u = u from e])
    (Kc 0).isCompact Kc
  have hs' := Set.mem_iInter.1 hs
  obtain ⟨⟨⟨a, b, c⟩, -⟩, e⟩ := hs' 0
  exact ⟨s, a, b, hσ s fun n => (hs' n).1.2, fun h => e ((eps_iff s 2).1 h u hu.pow_eq_one), c⟩

end ArtinAllFieldsProofs.PrimeDegreeInertia
