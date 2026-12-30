import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Statement

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ClosedGroupSteps
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M M' : Mod X}

theorem isModPowerKernel_up {k : ℕ} (h : M.IsModPowerKernel k M'.V) : M.up.IsModPowerKernel k M'.up.V := by
  intro v
  rw [M'.hV, h, ← M.hV]
  exact and_congr_right fun hv => by rw [M.hab v hv]

theorem sc_pi {k : ℕ} (h : M.IsModPowerKernel k M'.V) {π : M'.B →ₗ[ℤ_[p]] M.B} (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v))
    (v : X.P.F) (hv : v ∈ M'.up.V) : M.up.ab v = π (M'.up.ab v) := by
  rw [M.hab v ((isModPowerKernel_up h v).1 hv).1, M'.hab v hv]
  exact hπ _ ((M'.hV v).1 hv)

def sc_up {z : Pt M} {z' : Pt M'} (s : Step z z') : Up.L0.Step z.up z'.up where
  k := s.k
  hV := isModPowerKernel_up s.hV
  π := s.π
  hπ := sc_pi s.hV s.hπ
  ι := s.ι
  hc := s.hc
  φ := s.φ
  φ_norm := s.φ_norm
  mapCompEmbedding := s.mapCompEmbedding
  φ_θ := s.φ_θ

theorem sc_pt {z : Pt M} {z' : Pt M'} (s : Step z z') (N : ℕ) : (sc_up s).pt N = (s.pt N).up := rfl

theorem sc_cl {z : Pt M} {x : z.G.CC} (h : z.Cl x) : z.up.RepresentsMarkedClass x :=
  lt_of_lt_of_le h (Nat.sub_le _ _)

theorem sc_eta (z : Pt M) (x : z.G.CC) : z.up.eta x = z.eta x := rfl

theorem sc_bound {z : Pt M} {w : Up.L0.Pt M.up} (e : w = z.up) {ι : Type} (g : ι → Fin (M.d + 1)) (b : ℝ)
    (h : ∀ x, w.RepresentsMarkedClass x → ∀ i j, ‖w.eta x i (g j)‖ ≤ b) (x : z.G.CC) (hx : z.Cl x) (i : Fin M.h) (j : ι) :
    ‖z.eta x i (g j)‖ ≤ b := by
  subst e
  exact h x (sc_cl hx) i j

theorem sc_HI (p : ℕ) [Fact p.Prime] (hU : Up.L0.OldEtaComponentsGrowthBound p) : OldEtaComponentsGrowthBound p := by
  intro X M
  obtain ⟨c, hc⟩ := hU X.P M.up
  refine ⟨c, fun z M' z' s => (hc z.up M'.up z'.up (sc_up s)).mono fun N hN => ?_⟩
  exact sc_bound (sc_pt s N) s.ι ((p : ℝ) ^ ((s.k : ℝ) + c)) hN

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ClosedGroupSteps
