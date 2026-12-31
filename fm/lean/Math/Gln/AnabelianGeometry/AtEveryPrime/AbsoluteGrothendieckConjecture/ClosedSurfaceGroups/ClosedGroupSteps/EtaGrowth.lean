import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupSteps.EtaGrowth
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.MarkedGroupStatements

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ClosedGroupSteps
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X}

theorem isModPowerKernel_up_atEveryPrime {k : ℕ} (h : M.IsModPowerKernel k M'.V) : M.up.IsModPowerKernel k M'.up.V := by
  intro v
  rw [M'.hV, h, ← M.hV]
  exact and_congr_right fun hv => by rw [M.hab v hv]

theorem sc_pi_atEveryPrime {k : ℕ} (h : M.IsModPowerKernel k M'.V) {π : M'.B →ₗ[ℤ_[p]] M.B} (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v))
    (v : X.P.F) (hv : v ∈ M'.up.V) : M.up.ab v = π (M'.up.ab v) := by
  rw [M.hab v ((isModPowerKernel_up_atEveryPrime h v).1 hv).1, M'.hab v hv]
  exact hπ _ ((M'.hV v).1 hv)

def sc_up_atEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') : Up.L0.StepAtEveryPrime z.up z'.up where
  k := s.k
  hV := isModPowerKernel_up_atEveryPrime s.hV
  π := s.π
  hπ := sc_pi_atEveryPrime s.hV s.hπ
  ι := s.ι
  hc := s.hc
  φ := s.φ
  φ_norm := s.φ_norm
  mapCompEmbedding := s.mapCompEmbedding
  φ_θ := s.φ_θ

theorem sc_pt_atEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (N : ℕ) : (sc_up_atEveryPrime s).pt N = (s.pt N).up := rfl

theorem sc_cl_atEveryPrime {z : PtAtEveryPrime M} {x : z.G.CC} (h : z.Cl x) : z.up.RepresentsMarkedClass x :=
  lt_of_lt_of_le h (Nat.sub_le _ _)

theorem sc_bound_atEveryPrime {z : PtAtEveryPrime M} {w : Up.L0.PtAtEveryPrime M.up} (e : w = z.up) {ι : Type} (g : ι → Fin (M.d + 1)) (b : ℝ)
    (h : ∀ x, w.RepresentsMarkedClass x → ∀ i j, ‖w.eta x i (g j)‖ ≤ b) (x : z.G.CC) (hx : z.Cl x) (i : Fin M.h) (j : ι) :
    ‖z.eta x i (g j)‖ ≤ b := by
  subst e
  exact h x (sc_cl_atEveryPrime hx) i j

theorem sc_HI_atEveryPrime (p : ℕ) [Fact p.Prime] (hU : Up.L0.OldEtaComponentsGrowthBoundAtEveryPrime p) : OldEtaComponentsGrowthBoundAtEveryPrime p := by
  intro X M
  obtain ⟨c, hc⟩ := hU X.P M.up
  refine ⟨c, fun z M' z' s => (hc z.up M'.up z'.up (sc_up_atEveryPrime s)).mono fun N hN => ?_⟩
  exact sc_bound_atEveryPrime (sc_pt_atEveryPrime s N) s.ι ((p : ℝ) ^ ((s.k : ℝ) + c)) hN

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ClosedGroupSteps
