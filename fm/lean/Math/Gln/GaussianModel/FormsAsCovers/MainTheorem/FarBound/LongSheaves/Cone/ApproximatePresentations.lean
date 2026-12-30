import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.ApproximatelyExactProduct

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open QuaternionForms Submodule
open scoped ENNReal NNReal

variable {R M N : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (G : Gauge R) {e f y μ C : ℝ≥0}

structure Near (e : ℝ≥0) (U V U' V' : Submodule R M) : Prop where
  hi : G U U' ≤ e
  lo : G V V' ≤ e
  onto : G U' (U ⊔ V') ≤ e
  inj : G (U ⊓ V') V ≤ e

variable {G}

section
variable {U V W U' V' U'' V'' : Submodule R M}

theorem via (a : G U V ≤ e) (b : G V W ≤ f) : G U W ≤ ↑(e + f) := (G.triangle ..).trans (add_le_add a b)

theorem via_sup (a : G U V ≤ e) (b : G U' V' ≤ f) : G (U ⊔ U') (V ⊔ V') ≤ ↑(e + f) := (G.sup_sup ..).trans (add_le_add a b)

theorem via_inf (a : G U V ≤ e) (b : G U' V' ≤ f) : G (U ⊓ U') (V ⊓ V') ≤ ↑(e + f) := (G.inf_inf ..).trans (add_le_add a b)

theorem via_le (l : U ≤ V) : G U V ≤ (0 : ℝ≥0) := (G.eq_zero l).le

theorem worse {x : ℝ≥0∞} (a : x ≤ e) (l : e ≤ f := by first | exact le_of_eq (by ring1) | (rw [← NNReal.coe_le_coe]; push_cast; linarith)) : x ≤ f := a.trans (ENNReal.coe_le_coe.2 l)

theorem Near.mono (h : Near G e U V U' V') (l : e ≤ f) : Near G f U V U' V' := ⟨worse h.1 l, worse h.2 l, worse h.3 l, worse h.4 l⟩

theorem Near.of (a : G U U' ≤ e) (b : G U' U ≤ e) (c : G V V' ≤ e) (d : G V' V ≤ e) : Near G e U V U' V' := ⟨a, c, (G.anti_right le_sup_left).trans b, (G.mono_left inf_le_right).trans d⟩

theorem Near.trans (a : Near G e U V U' V') (b : Near G f U' V' U'' V'') : Near G (2 * (e + f)) U V U'' V'' :=
  have := e.coe_nonneg; have := f.coe_nonneg
  ⟨worse (via a.hi b.hi), worse (via a.lo b.lo), worse (via b.onto (via (via_sup (via a.onto (via_sup (via_le le_rfl) b.lo)) (via_le le_rfl)) (via_le (sup_right_idem ..).le))),
    worse (via (via (via_le (le_inf inf_le_left le_rfl)) (via_inf (via_le le_rfl) (via (via_inf a.hi (via_le le_rfl)) b.inj))) a.inj)⟩

theorem Near.right (a : Near G e U V U' V') (b : Near G e U V U'' V'') (hi : G U' U'' ≤ e) (lo : G V' V'' ≤ e) : Near G (4 * e) U' V' U'' V'' :=
  have := e.coe_nonneg
  ⟨worse hi, worse lo, worse (via b.onto (via_sup a.hi (via_le le_rfl))), worse (via (via_inf (via a.onto (via_sup (via_le le_rfl) ((G.self_inf ..).trans_le lo))) (via_le le_rfl))
    (via (via_le (by rw [inf_comm U, inf_sup_assoc_of_le _ inf_le_right, inf_comm])) (via (via_sup (via b.inj a.lo) (via_le (inf_le_left (b := V'')))) (via_le (sup_idem _).le))))⟩

end

variable (G μ y) in
structure AveragingRow (M : Type) [AddCommGroup M] [Module R M] (N : Type) [AddCommGroup N] [Module R N] where
  row : SupHom (Submodule R N) (Submodule R M)
  span : Submodule R N → Submodule R N
  full : Sublattice (Submodule R N)
  top : Submodule R N
  high ⦃U⦄ : U ≤ top → G (row U) (row ⊥) ≤ μ * (G (span U) ⊥ + y)

namespace AveragingRow
variable (m : AveragingRow G y μ M N) {Γ Z Γ' Z' : Submodule R N × Submodule R N} {U V U' V' : Submodule R N}

structure Low (C : ℝ≥0) (Z : Submodule R N × Submodule R N) : Prop where
  finite : G Z.2 ⊥ ≠ ∞
  le ⦃U : Submodule R N⦄ ⦃z : ℝ≥0⦄ : U ∈ m.full → G Z.1 U ≤ z → μ * G Z.2 ⊥ ≤ G (m.row U) (m.row ⊥) + ↑(μ * (C * (y + z)))

structure Like (Z : Submodule R N × Submodule R N) (U : Submodule R N) : Prop where
  full : U ∈ m.full
  le : U ≤ m.top
  large : G Z.1 U ≤ y
  small : G (m.span U) Z.2 ≤ y

variable {m}

theorem Like.high (h : m.Like Z U) : G (m.row U) (m.row ⊥) ≤ μ * G Z.2 ⊥ + ↑(μ * (2 * y)) :=
  (m.high h.le).trans ((mul_le_mul_right (add_le_add_left ((G.triangle ..).trans (add_le_add_left h.small _)) _) _).trans_eq (by push_cast; ring))

theorem split (l : V ≤ U) : G (m.row U) (m.row V) + G (m.row V) (m.row ⊥) = G (m.row U) (m.row ⊥) := G.add_of_le (OrderHomClass.mono m.row l) (OrderHomClass.mono m.row bot_le)

theorem Low.cancel (k : m.Low C Z) {W z} (le : m.row V ≤ W) (full : V ∈ m.full) (large : G Z.1 V ≤ (z : ℝ≥0)) (size : G W (m.row ⊥) ≤ μ * G Z.2 ⊥ + e) : G W (m.row V) ≤ ↑(e + μ * (C * (y + z))) := by
  refine ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (a := μ) nofun k.finite) ((add_le_add_right (k.le full large) _).trans ?_)
  rw [← add_assoc, G.add_of_le le (OrderHomClass.mono m.row bot_le)]; exact (add_le_add_left size _).trans_eq (by push_cast; ring)

theorem Low.fills (k : m.Low C Z) (h : m.Like Z U) (full : V ∈ m.full) (large : G Z.1 V ≤ ↑(3 * y)) : G (m.row U) (m.row V) ≤ ↑((2 + 5 * C) * (μ * y)) :=
  (G.anti_right (OrderHomClass.mono m.row inf_le_right)).trans (worse (k.cancel (OrderHomClass.mono m.row inf_le_left) (m.full.inf_mem h.full full) (inf_idem Z.1 ▸ via_inf h.large large) h.high))

theorem near (a : m.Low C Γ) (b : m.Low C Z) (c : m.Low C Γ') (u : m.Like Γ U) (v : m.Like Z V) (u' : m.Like Γ' U') (v' : m.Like Z' V') (le : Z.1 ≤ Γ.1) (le' : Z'.2 ≤ Γ'.2)
    (first : Near G y Γ.1 Z.1 Γ'.1 Z'.1) (last : Near G y Γ.2 Z.2 Γ'.2 Z'.2) : Near G ((6 + 9 * C) * (μ * y)) (m.row U) (m.row V) (m.row U') (m.row V') := by
  have more : (2 + 5 * C) * (μ * y) ≤ (6 + 9 * C) * (μ * y) := by gcongr <;> norm_num
  have := y.coe_nonneg
  refine ⟨worse (a.fills u u'.full (worse (via first.hi u'.large))) more, worse (b.fills v v'.full (worse (via first.lo v'.large))) more,
    worse ((G.anti_right (m.row.map_sup' U V').le).trans <| c.fills u' (m.full.sup_mem u.full v'.full) (worse (via first.onto (via_sup u.large v'.large)))) more, ?_⟩
  have mono := OrderHomClass.mono m.row
  refine (G.anti_right (mono (inf_le_right (a := U ⊓ V')))).trans (worse (b.cancel (e := (6 + 4 * C) * (μ * y)) (z := 4 * y) ((mono inf_le_left).trans (mono.map_inf_le ..))
    (m.full.inf_mem (m.full.inf_mem u.full v'.full) v.full) (worse (via (via_le (le_inf (le_inf le le_rfl) le_rfl)) (via_inf (via_inf u.large (via first.lo v'.large)) v.large))) ?_))
  have sizes : G Γ.2 ⊥ + G Z'.2 ⊥ ≤ y + G Z.2 ⊥ + (y + G Γ'.2 ⊥) := by
    rw [← gauge_square G .id, Submodule.map_id]
    exact add_le_add ((G.triangle ..).trans (add_le_add_left last.inj _)) ((G.triangle ..).trans (add_le_add_left ((G.sup_le_add ..).trans (add_le_of_le_of_nonpos last.hi (G.eq_zero le').le)) _))
  have modular : G (m.row U ⊓ m.row V') (m.row ⊥) + G (m.row (U ⊔ V')) (m.row ⊥) = G (m.row U) (m.row ⊥) + G (m.row V') (m.row ⊥) := by
    rw [← split (le_sup_right : V' ≤ U ⊔ V'), SupHomClass.map_sup, G.sup_self, ← G.add_of_le (inf_le_left : m.row U ⊓ m.row V' ≤ _) (le_inf (mono bot_le) (mono bot_le)), G.self_inf]; ring
  refine ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (a := μ) nofun c.finite) ((add_le_add_right (c.le (m.full.sup_mem u.full v'.full) (via first.onto (via_sup u.large v'.large))) _).trans ?_)
  rw [← add_assoc, modular]; refine (add_le_add_left (add_le_add u.high v'.high) _).trans ?_
  rw [add_add_add_comm, ← mul_add]; exact (add_le_add_left (add_le_add_left (mul_le_mul_right sizes _) _) _).trans_eq (by push_cast; ring)

end AveragingRow
end FormsAsCovers.Summit.Far.Wide
