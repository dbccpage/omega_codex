import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Heisenberg.Marking

namespace AbsoluteGrothendieck.NodalSurfaceGroup.HeisenbergCochains
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {k : ℕ} {L : F → Fin 4 → ℤ_[p]}

def tb (G : CuspidalGraphOfGroups F k 0) : GraphFlag k 0 → F
  | Sum.inl (e, false) => G.t e
  | Sum.inl (e, true) => (G.t e)⁻¹
  | Sum.inr _ => 1

def dF (G : CuspidalGraphOfGroups F k 0) (W : F → F → ℤ_[p]) (c : Fin (G.r + 1) → F → ℤ_[p]) (b : GraphFlag k 0) : ℤ_[p] :=
  c (G.vx b) (G.y b) + c (G.vx (flip b)) (G.y (flip b)) + 2 * W (tb G b) (G.y b)

theorem tb_conj_mul_flip_eq_one {G : CuspidalGraphOfGroups F k 0} (hS : G.Str p (nl F)) (b : GraphFlag k 0) :
    tb G b * G.y b * (tb G b)⁻¹ * G.y (flip b) = 1 := by
  rcases b with ⟨e, _ | _⟩ | j
  · exact hS.2.1 e
  · change (G.t e)⁻¹ * G.y (Sum.inl (e, true)) * (G.t e)⁻¹⁻¹ * G.y (Sum.inl (e, false)) = 1
    rw [eq_inv_of_mul_eq_one_right (hS.2.1 e)]
    group
  · exact j.elim0

theorem sum_flag_defect_eq_two_mul_sum_edge {G : CuspidalGraphOfGroups F k 0} (hS : G.Str p (nl F)) (hL : IsCharacterQuadruple L) (c : Fin (G.r + 1) → F → ℤ_[p]) :
    ∑ b, dF G (PulledBackHeisenbergForm L) c b = 2 * ∑ e, dl G (PulledBackHeisenbergForm L) c e := by
  rw [sum_flags_eq_sum_edges, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h3 := characterQuadruple_edge_eq_neg hL (hS.2.1 e)
  simp only [dF, dl, MarkedGraphOfGroups.flip, tb, CuspidalGraphOfGroups.vo, CuspidalGraphOfGroups.vt, PulledBackHeisenbergForm, characterQuadruple_map_inv hL, h3, Bool.not_true, Bool.not_false]
  simp [wf]
  ring

def trc {G : CuspidalGraphOfGroups F k 0} (L : F → Fin 4 → ℤ_[p]) (φ : F ≃* F) (I : CuspidalGraphOfGroups.Iso G G) (f : Fin (G.r + 1) → F)
    (c : Fin (G.r + 1) → F → ℤ_[p]) (v : Fin (G.r + 1)) (x : F) : ℤ_[p] :=
  c (I.σ v) ((f v)⁻¹ * φ x * f v) + 2 * PulledBackHeisenbergForm L (f v) (φ x)

theorem co_trc_transport {G : CuspidalGraphOfGroups F k 0} (hL : IsCharacterQuadruple L) (φ : F ≃* F) (hφ : Continuous φ) (I : CuspidalGraphOfGroups.Iso G G)
    (f : Fin (G.r + 1) → F) (hf : ∀ (v : Fin (G.r + 1)) (d : F), d ∈ G.D v ↔ (f v)⁻¹ * φ d * f v ∈ G.D (I.σ v))
    (c : Fin (G.r + 1) → F → ℤ_[p]) (hc : ∀ v : Fin (G.r + 1), IsCochainWithCoboundary (PulledBackHeisenbergForm L) (G.D v) (c v)) (v : Fin (G.r + 1)) :
    IsCochainWithCoboundary (fun x y : F => PulledBackHeisenbergForm L (φ x) (φ y)) (G.D v) (trc L φ I f c v) := by
  refine ⟨((hc _).1.comp ((continuous_const.mul hφ).mul continuous_const).continuousOn
    fun d hd => (hf v d).1 hd).add (continuous_const.mul
      (wf_cont continuous_const ((characterQuadruple_continuous hL).comp hφ))).continuousOn, fun x hx y hy => ?_⟩
  unfold trc
  rw [map_mul, show (f v)⁻¹ * (φ x * φ y) * f v = ((f v)⁻¹ * φ x * f v) * ((f v)⁻¹ * φ y * f v) by group,
    (hc _).2 _ ((hf v x).1 hx) _ ((hf v y).1 hy)]
  simp only [PulledBackHeisenbergForm, characterQuadruple_map_mul hL, characterQuadruple_map_inv hL]
  simp [wf]
  ring

theorem trc_apply_flag_generator {G : CuspidalGraphOfGroups F k 0} (hS : G.Str p (nl F)) (hL : IsCharacterQuadruple L) (φ : F ≃* F) (I : CuspidalGraphOfGroups.Iso G G) {u : ℤ_[p]}
    (f : Fin (G.r + 1) → F) (c : Fin (G.r + 1) → F → ℤ_[p]) (hc : ∀ v : Fin (G.r + 1), IsCochainWithCoboundary (PulledBackHeisenbergForm L) (G.D v) (c v))
    (b : GraphFlag k 0) (h : ∃ d ∈ G.D (I.σ (G.vx b)),
      IsPadicPower₄ p (G.y (I.τ b)) u ((f (G.vx b) * d)⁻¹ * φ (G.y b) * (f (G.vx b) * d))) :
    ∃ s w : F, IsPadicPower₄ p (G.y (I.τ b)) u w ∧ φ (G.y b) = s * w * s⁻¹ ∧ trc L φ I f c (G.vx b) (G.y b) =
      u * c (G.vx (I.τ b)) (G.y (I.τ b)) + 2 * wf (L s) (u • L (G.y (I.τ b))) := by
  obtain ⟨d, hd, hw⟩ := h
  obtain ⟨k1, k2⟩ := cochain_padicPow hL (hS.1 _).1 (hc (I.σ (G.vx b))) (I.hvx b ▸ G.hy (I.τ b)) hw
  have k3 := characterQuadruple_padicPow hL hw
  refine ⟨f (G.vx b) * d, _, hw, by group, ?_⟩
  have k4 : L (φ (G.y b)) = u • L (G.y (I.τ b)) := by
    rw [← k3, characterQuadruple_map_mul hL, characterQuadruple_map_mul hL, characterQuadruple_map_inv hL]
    abel
  have k5 := co_conj hL (hc _) hd k1
  rw [show d * ((f (G.vx b) * d)⁻¹ * φ (G.y b) * (f (G.vx b) * d)) * d⁻¹ =
    (f (G.vx b))⁻¹ * φ (G.y b) * f (G.vx b) by group, k2] at k5
  unfold trc
  rw [k5, I.hvx, PulledBackHeisenbergForm, PulledBackHeisenbergForm, k3, k4, characterQuadruple_map_mul hL]
  simp [wf]
  ring

end
end AbsoluteGrothendieck.NodalSurfaceGroup.HeisenbergCochains
