import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.BandUnits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.Decomposition

noncomputable section
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Wild

open Filter FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders NumberField Real
open Grand (Chain Exponent HasField Fld)
open FormsAsCovers.Tests.Hecke (Good link)
open Summit.Hecke (guide)

attribute [-simp] Grand.Chain.val_apply

variable {n M : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero M] [IsGauss (Fld n)] (G : Good n M) (E : AddSubgroup (Exponent (base n))) {Q : Type}

def regular : AddSubmonoid (Exponent (base n)) where
  carrier := {φ | φ ∈ E ∧ ∀ ⦃c : Chain (base n)⦄, c.IsFixed ∧ IsFinite c → 0 ≤ c.val φ}
  zero_mem' := by simp
  add_mem' a b := ⟨add_mem a.1 b.1, fun _ h => by simpa using add_nonneg (a.2 h) (b.2 h)⟩

abbrev fast : Exponent (base n) := anomalyExponent (n := base n) G.b

structure Witness (s : Option ℝ) where
  κ : Type
  [finite : Finite κ]
  (u z : regular E)
  w : κ → regular E
  ε : ℝ
  pos : 0 < ε
  C : ℕ
  le ⦃c : Chain (base n)⦄ : c.IsFixed ∧ IsFinite c → ∀ i, (1 + ε) * c.val u ≤ c.val (w i) + C * guide G s c
  leg : z.1 = fast G ∨ z.1 = (fast G).exponentFieldMirror

attribute [instance] Witness.finite

theorem val_legs {c : Chain (base n)} (h : c.IsFixed ∧ IsFinite c) :
    c.val (fast G) = c.zFin G.v * step G.v ∧ c.val (fast G).exponentFieldMirror = c.fieldMirror.zFin G.v * step G.v := by
  have a := Period.Local.zeros_fieldAnomaly G h.1; have b := Period.Local.zeros_fieldAnomaly G h.1.isFixed_fieldMirror
  rw [val_anomalyExponent, val_fmirror_anomalyExponent]
  exact ⟨(a.1.trans (max_eq_left (a.2.1 h.2.1))).symm, (b.1.trans (max_eq_left (b.2.1 (by rw [Chain.fieldMirror_z, h.2.2])))).symm⟩

abbrev orders (c : Q → Chain (base n)) : Exponent (base n) →+ Q → ℝ := .mk' (fun φ q => (c q).val φ) fun _ _ => funext fun _ => map_add ..

theorem eventually_abs_band_le_thetaUnit {ψ : ℝ → ℝ} (k : Continuous ψ) (s : HasCompactSupport ψ) :
    ∀ᶠ C : ℕ in atTop, ∀ ⦃c : Chain (base n)⦄, c.IsFixed ∧ IsFinite c → |band c ψ| ≤ C * c.val (thetaUnit _ 0) := by
  obtain ⟨B, -, l⟩ := exists_le_profile (le_two (base n)) k s
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop B] with C big c h
  refine tsum_of_norm_bounded (f := fun σ => graph c σ * ψ σ) ((hasSum_thetaUnit h.1 h.2 0).mul_left _) fun σ => ?_
  have := graph_nonneg c σ; have p := profile_pos (le_two (base n)) σ
  grw [norm_mul, norm_of_nonneg this, norm_eq_abs, l, sub_zero, mul_left_comm, big]

end FormsAsCovers.Summit.Far.Wild
