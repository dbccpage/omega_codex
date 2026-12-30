import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Disc.NearbyPoints
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Disc.ChangeOfCentre

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Disc

open Filter Topology Matrix MumfordTateTateForms.LG

variable {ι : ℂ ≃+* ℂ_[2]} {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {w v v' : Fin n → ℂ}
  {r : ℝ} {x : Fin n → ℂ_[2]}

variable (Φ) in
def period (i j : Fin (g + g)) : BaseFunction Φ := fun τ => Φ.per τ i j

theorem period_mem (hF : Φ.Fam l) (i j) : period Φ i j ∈ AnalyticFunctionRing hF := isAnalytic_restrict hF (hF.an.2.1 i j)

theorem exists_gaussManin_iterate_period_eq_sum_regular (h : MumfordTateTateForms.LG.Std Φ K₀ l) (β : Fin n →₀ ℕ) (i) : ∃ C : Fin (g + g) → BaseFunction Φ,
    (∀ k, C k ∈ RegK Φ K₀) ∧ ∀ j, dy Φ β (period Φ i j) = ∑ k, C k * period Φ k j := by
  have hF := h.fam
  simp only [coordDeriv_eq_foldr_single hF β (period_mem hF _ _)]
  induction β.toMultiset.toList with
  | nil => exact ⟨fun k => if k = i then 1 else 0, fun k => by by_cases e : k = i <;> simp [e], by simp⟩
  | cons ν L ih =>
    obtain ⟨C, hC, e⟩ := ih
    obtain ⟨c, hc⟩ := hF.conn ν
    have conn (s j) : dy Φ (.single ν 1) (period Φ s j) = ∑ k, (fun τ : Φ.T => (c s k).1 τ) * period Φ k j :=
      funext fun τ => (coordDeriv_single_restrict hF ν (Φ.per · s j) τ).trans (by rw [hc τ τ.2, Finset.sum_apply]; rfl)
    refine ⟨fun k => dy Φ (.single ν 1) (C k) + ∑ s, C s * fun τ : Φ.T => (c s k).1 τ,
      fun k => add_mem (coordDeriv_mem_regular h _ (hC k)) (sum_mem fun s _ => mul_mem (hC s) (reg_mem h _)), fun j => ?_⟩
    rw [List.foldr_cons, e, coordDeriv_sum hF _ _ _ fun k _ => mul_mem (regularSubring_le_analyticSubring hF (hC k)) (period_mem hF k j)]
    simp only [coordDeriv_single_mul hF ν (regularSubring_le_analyticSubring hF (hC _)) (period_mem hF _ _), conn, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]

namespace IsRadius

variable [Fact l.Prime] {γ γ' : Mx g ℤ_[l]} {T T' : Mx g ℂ}

section

variable (D : IsRadius ι Φ w r) (h : MumfordTateTateForms.LG.Std Φ K₀ l) (c : Carries ι Φ w v γ T) (near : ‖ι ∘ Φ.y v - ι ∘ Φ.y w‖ < r)
include D h c near

theorem continuation_regular (hx : ‖x - ι ∘ Φ.y v‖ < r) {G : Fn n} (hG : G ∈ Φ.Reg) :
    Φ.val ι.toRingHom v x G = Φ.val ι.toRingHom w x G := by
  have mem := reg_mem h ⟨G, hG⟩
  rw [← val_res h.fam _ c.mem, ← val_res h.fam _ D.mem x G]
  exact (continuation h.fam D.mem c.mem near (regularSubring_le_analyticSubring h.fam mem) (regularSubring_le_analyticSubring h.fam mem) (D.base _ mem)
    fun β => val_of_regular h.fam D.mem c.regular c.mem (coordDeriv_mem_regular h β mem)).2 x hx

theorem continuation_periods : (∀ i j, Converges ι Φ v r (Φ.per · i j)) ∧
    ∀ x, ‖x - ι ∘ Φ.y v‖ < r → sumMatrix ι Φ v x Φ.per * T = sumMatrix ι Φ w x Φ.per := by
  have hF := h.fam
  have sums (i j) : Φ.val ι.toRingHom w (ι ∘ Φ.y v) (Φ.per · i j) = ι ((Φ.per v * T) i j) :=
    ι.symm_apply_eq.1 (congrFun₂ ((transport_eq hF D.mem near D.per).symm.trans c.transport) i j)
  have key (i j) : (Converges ι Φ v r fun y => (Φ.per y * T) i j) ∧ ∀ x, ‖x - ι ∘ Φ.y v‖ < r →
      Φ.val ι.toRingHom v x (fun y => (Φ.per y * T) i j) = Φ.val ι.toRingHom w x (Φ.per · i j) := by
    have an (s) (_ : s ∈ Finset.univ) : cst Φ (T s j) * period Φ i s ∈ AnalyticFunctionRing hF :=
      mul_mem (const_mem_analyticSubring hF _) (period_mem hF i s)
    have eq (τ) (hτ : τ ∈ Φ.T) : MumfordTateTateForms.LG.ext Φ (∑ s, cst Φ (T s j) * period Φ i s) τ = (Φ.per τ * T) i j := by
      rw [extendZero_apply_of_mem _ τ hτ, Finset.sum_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    refine (continuation hF D.mem c.mem near (period_mem hF i j) (sum_mem an)
      ((converges_restrict hF D.mem).2 (D.per i j)) fun β => ?_).imp (·.congr hF c.mem eq) fun e x hx =>
        ((val_congr hF c.mem eq).symm.trans (e x hx)).trans (val_res hF _ D.mem x (Φ.per · i j))
    obtain ⟨C, hC, e⟩ := exists_gaussManin_iterate_period_eq_sum_regular h β i
    rw [coordDeriv_sum hF _ _ _ an, val_congr (G := fun y => ∑ k, (MumfordTateTateForms.LG.ext Φ (C k) * (Φ.per · k j) : Fn n) y) hF D.mem
      fun τ hτ => by simp only [e, Pi.mul_apply, extendZero_apply_of_mem _ τ hτ, Finset.sum_apply, period],
      val_sum hF D.mem near _ fun k => (D.base _ (hC k)).mul hF D.mem D.pos (D.per k j)]
    simp only [(D.base _ (hC _)).val_mul hF D.mem near (D.per _ _), sums, coordDeriv_const_mul hF, e,
      val_of_regular hF D.mem c.regular c.mem (hC _), Finset.sum_apply, Pi.mul_apply, constFunction_apply_point, period,
      Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have per (i j) : Converges ι Φ v r (Φ.per · i j) := by
    simpa only [mul_nonsing_inv_cancel_right _ _ c.isUnit_det_deRham] using
      converges_matrix_mul (A := fun y => Φ.per y * T) (B := fun _ => T⁻¹) hF c.mem D.pos (fun i j => (key i j).1)
        (fun _ _ => .const _) i j
  refine ⟨per, fun x hx => ?_⟩
  rw [← sumMatrix_const (ι := ι) (Φ := Φ) (w := v) (x := x) T,
    ← sumMatrix_mul (B := fun _ => T) hF c.mem hx per fun _ _ => .const _]
  exact Matrix.ext fun i j => congrArg ι.symm ((key i j).2 x hx)

theorem continuation_cover (ν : ℕ) : ∃ σ : LevelRing Φ K₀ (l ^ ν) ≃+* LevelRing Φ K₀ (l ^ ν), MumfordTateTateForms.LG.Over Φ K₀ σ ∧ ∀ f,
    Converges ι Φ v r (MumfordTateTateForms.LG.ext Φ (σ f).1) ∧ ∀ x, ‖x - ι ∘ Φ.y v‖ < r →
      Φ.val ι.toRingHom v x (MumfordTateTateForms.LG.ext Φ (σ f).1) = Φ.val ι.toRingHom w x (MumfordTateTateForms.LG.ext Φ f.1) := by
  have hF := h.fam
  have cover := D.cover hF (odd_level_pow h ν)
  obtain ⟨ψ, hψ⟩ := exists_sumHom hF D.mem near cover
  obtain ⟨σ, hσ, e⟩ := exists_automorphism h (level_pow_ne_zero h ν)
    ((ι.toRingHom.comp (Pi.evalRingHom _ ⟨v, c.mem⟩)).comp (Subring.subtype _)) ψ
    fun f hf => (hψ f).trans (val_of_regular hF D.mem c.regular c.mem hf)
  refine ⟨σ, hσ, fun f => continuation hF D.mem c.mem near (levelRing_le_analyticFunctionRing hF f.2) (levelRing_le_analyticFunctionRing hF (σ f).2) (cover _ f.2)
    fun β => ?_⟩
  obtain ⟨f', hf', comm⟩ := exists_levelRing_baseDeriv_equivariant h ν β f
  rw [← hf', ← comm σ hσ, ← hψ, e]
  rfl

theorem continuation_sends (hx : ‖x - ι ∘ Φ.y v‖ < r) :
    Φ.Sends (Φ.val ι.toRingHom w x) (Φ.val ι.toRingHom v x) γ := fun ν m m' hm => by
  have hF := h.fam
  obtain ⟨σ, hσ, e⟩ := D.continuation_cover h c near ν
  obtain ⟨U, -, hU, -⟩ := levelRing_aut_symplectic_similitude_law h (level_pow_ne_zero h ν) σ hσ
  have key (x) (hx : ‖x - ι ∘ Φ.y v‖ < r) (i) :
      Φ.val ι.toRingHom w x (Φ.Y (l ^ ν) m i) = Φ.val ι.toRingHom v x (Φ.Y (l ^ ν) (U *ᵥ m) i) := by
    rw [← val_Y hF _ D.mem, ← val_Y hF _ c.mem, ← hU, (e _).2 x hx]
  obtain ⟨a, ha⟩ := c.sends ν m m' hm
  simp only [key (ι ∘ Φ.y v) (by simpa using D.pos)] at ha
  rw [show Φ.val ι.toRingHom v (ι ∘ Φ.y v) = _ from LevelRing.C.val_self (io := ι.toRingHom) h c.mem] at ha
  obtain ⟨k, hk⟩ := (thetaJet_periodic hF (level_pow_ne_zero h ν)).2 m' (U *ᵥ m) fun s =>
    (((LevelRing.C.pt_ev ι.toRingHom c.mem).sep h ν _).2 m' a ha s).symm
  refine ⟨ι (MumfordTateTateForms.ee (1 / (l ^ ν : ℕ)) ^ k), fun i => ?_⟩
  rw [key x hx, ← val_const_mul]
  refine val_congr hF c.mem fun τ hτ => ?_
  simpa only [thetaJet_zero, Pi.mul_apply, Pi.pow_apply, ze] using congrFun (hk i 0) ⟨τ, hτ⟩

end

theorem cocycle (D : IsRadius ι Φ w r) {Z : LevelRing.Lin n g} {b : Fin g → ℕ} (hS : LevelRing.Std Φ Z b) (hF : Φ.Fam l)
    (near : ‖ι ∘ Φ.y v - ι ∘ Φ.y w‖ < r) (near' : ‖ι ∘ Φ.y v' - ι ∘ Φ.y w‖ < r) (c : Carries ι Φ w v γ T)
    (c' : Carries ι Φ w v' γ' T') : Carries ι Φ v v' (γ' * γ⁻¹) (T' * T⁻¹) := by
  have h := standing hS hF
  have hx : ‖ι ∘ Φ.y v' - ι ∘ Φ.y v‖ < r := by
    rw [← sub_add_sub_cancel _ (ι ∘ Φ.y w)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt near' (by rwa [norm_sub_rev]))
  obtain ⟨per, sums⟩ := D.continuation_periods h c near
  obtain ⟨δ, S, d⟩ := exists_carries hS hF c.mem c'.mem hx (fun ν f hf => by
      obtain ⟨σ, -, e⟩ := D.continuation_cover h c near ν
      simpa only [σ.apply_symm_apply] using (e (σ.symm ⟨f, hf⟩)).1)
    per fun G hG => (D.continuation_regular h c near hx hG).trans (c'.regular G hG)
  have tate : γ' = δ * γ := sends_unique h c'.point (LevelRing.C.pt_ev ι.toRingHom c'.mem) c'.sends
    (LevelRing.C.sends_mul (D.continuation_sends h c near hx) d.sends)
  have deRham : T' = S * T := ((isUnit_iff_isUnit_det _).2 (hF.per_unit c'.mem)).mul_left_cancel (by
    rw [← Matrix.mul_assoc, ← d.transport, ← c'.transport, transport_eq hF D.mem near' D.per,
      transport_eq hF c.mem hx per, sums _ hx])
  rwa [tate, deRham, mul_nonsing_inv_cancel_right _ _ c.isUnit_det_tate,
    mul_nonsing_inv_cancel_right _ _ c.isUnit_det_deRham]

end IsRadius

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Disc
