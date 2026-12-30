import Gln.GaussianModel.AllRanks.Limit.ToricClasses.Majorant
import Gln.GaussianModel.AllRanks.Limit.StandingHypotheses

noncomputable section

namespace Grand.Limit.Build

theorem HasOrder.hasOrder_fieldMirror {n k : ℕ} [HasField n] {c : Chain n} (h : HasOrder k c) : HasOrder k c.fieldMirror ∧ maj k c.fieldMirror ≤ 1 * maj k c :=
  h.map fun φ s => ⟨Exponent.exponentFieldMirror φ, (Test.sobolev_realPartFourierTransform_le ..).trans s, c.fieldMirror_G _⟩

structure Orders (n : ℕ) [HasField n] where
  (weak strong unit : ℕ)
  scale : ℝ
  le : weak ≤ strong
  pos : 0 < scale
  approx : ∀ ε > 0, ∃ Δ, IsPolytope Δ ∧ ∀ c : Chain n, HasOrder weak c → |maj strong c - Δ c.val| ≤ ε * maj weak c
  exponent (φ : Test (Fin n) ℝ) : ∃ ψ, size strong ψ ≤ φ.gauge unit * scale ∧ ∀ c : Chain n, c.G φ = c.val ψ
  nonempty : ∃ c : Chain n, c.IsFixed ∧ HasOrder weak c ∧ c.val ≠ 0

namespace Orders

variable {n : ℕ} [HasField n] (o : Orders n)

@[ext] structure Place where
  chain : Chain n
  fixed : chain.IsFixed
  weak : HasOrder o.weak chain
  ne_zero : chain.val ≠ 0

def IsLimit (u : o.Place → ℝ) : Prop := ∀ ε > 0, ∃ Δ, IsPolytope Δ ∧ ∀ p, |u p - Δ p.chain.val| ≤ ε * maj o.weak p.chain

variable {o} {u v : o.Place → ℝ}

theorem Place.strong (p : o.Place) : HasOrder o.strong p.chain := (p.weak.mono o.le).1

theorem IsLimit.comp (h : o.IsLimit u) {f : o.Place → o.Place} {g : Exponent n →+ Exponent n} (hv : ∀ p, (f p).chain.val = p.chain.val.comp g) {C : ℝ}
    (hw : ∀ p, maj o.weak (f p).chain ≤ C * maj o.weak p.chain) : o.IsLimit fun p => u (f p) := fun ε hε => by
  obtain ⟨δ, hδ, l⟩ := exists_pos_mul_lt hε C
  obtain ⟨Δ, a, b⟩ := h δ hδ
  exact ⟨_, a.comp g, fun p => (hv p ▸ b (f p)).trans (by nlinarith [hw p, p.weak.nonneg])⟩

theorem IsLimit.smul (h : o.IsLimit u) {c : ℝ} (hc : 0 ≤ c) : o.IsLimit fun p => c * u p := fun ε hε => by
  obtain ⟨δ, hδ, l⟩ := exists_pos_mul_lt hε c
  obtain ⟨Δ, a, b⟩ := h δ hδ
  refine ⟨_, a.comp (DistribSMul.toAddMonoidHom _ c), fun p => ?_⟩
  have e : p.chain.val.comp (DistribSMul.toAddMonoidHom _ c) = c • p.chain.val := by ext; simp
  simp only [e, a.map_smul hc, ← mul_sub, abs_mul, abs_of_nonneg hc]
  nlinarith [b p, p.weak.nonneg]

instance : Divisors o.Place where
  majorant p := o.scale * maj o.strong p.chain
  units := LinearMap.range (LinearMap.pi fun p : o.Place => p.chain.G)
  cone := {u | o.IsLimit u ∧ ∃ M, ∀ p, |u p| ≤ M * (o.scale * maj o.strong p.chain)}
  nonempty := let ⟨c, f, a, b⟩ := o.nonempty; ⟨c, f, a, b⟩
  majorant_pos p := mul_pos o.pos (p.strong.pos p.ne_zero)
  majorant_mem := ⟨.smul (fun ε hε => (o.approx ε hε).imp fun _ h => ⟨h.1, fun p => h.2 _ p.weak⟩) o.pos.le,
    1, fun p => by rw [one_mul, abs_of_nonneg (mul_nonneg o.pos.le p.strong.nonneg)]⟩
  unit_mem := by
    rintro _ ⟨φ, rfl⟩
    obtain ⟨ψ, s, e⟩ := o.exponent φ
    exact ⟨fun ε hε => ⟨_, isPolytope_unit ψ, fun p => by simpa [e] using mul_nonneg hε.le p.weak.nonneg⟩,
      φ.gauge o.unit, fun p => by simpa [e, mul_assoc] using p.strong.abs_le s⟩
  exists_le h := h.2
  add_mem := fun {u v} ⟨a, M, b⟩ ⟨a', M', b'⟩ => ⟨fun ε hε => let ⟨_, x, y⟩ := a _ (half_pos hε); let ⟨_, x', y'⟩ := a' _ (half_pos hε)
    ⟨_, x.add x', fun p => (dist_add_add_le (u p) (v p) _ _).trans ((add_le_add (y p) (y' p)).trans_eq (by ring))⟩, M + M', fun p => (abs_add_le (u p) (v p)).trans (by linarith [b p, b' p])⟩
  smul_mem := fun {u c} hc ⟨a, M, b⟩ => ⟨a.smul hc, c * M, fun p => by simpa [abs_of_nonneg hc, mul_assoc] using mul_le_mul_of_nonneg_left (b p) hc⟩
  sup_mem := fun {u v} ⟨a, M, b⟩ ⟨a', M', b'⟩ => ⟨fun ε hε => let ⟨_, x, y⟩ := a _ hε; let ⟨_, x', y'⟩ := a' _ hε
    ⟨_, x.sup x', fun p => (abs_max_sub_max_le_max ..).trans (max_le (y p) (y' p))⟩,
    M + M', fun p => abs_max_le_max_abs_abs.trans ((max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)).trans (by linarith [b p, b' p]))⟩
  limit_mem {u} h := by
    refine ⟨fun ε hε => ?_, let ⟨v, ⟨_, M, b⟩, e⟩ := h 1 one_pos; ⟨M + 1, fun p => by linarith [b p, e p, abs_sub_abs_le_abs_sub (u p) (v p)]⟩⟩
    obtain ⟨v, ⟨a, -⟩, e⟩ := h _ (div_pos (half_pos hε) o.pos)
    obtain ⟨Δ, x, y⟩ := a _ (half_pos hε)
    simp only [← mul_assoc, div_mul_cancel₀ _ o.pos.ne'] at e
    exact ⟨Δ, x, fun p => (abs_sub_le _ (v p) _).trans (by nlinarith [e p, y p, (p.weak.mono o.le).2])⟩

theorem convex_comp {f : o.Place → o.Place} {g : Exponent n →+ Exponent n} (hv : ∀ p, (f p).chain.val = p.chain.val.comp g)
    (hw : ∀ k, ∃ C, ∀ p, HasOrder k p.chain → maj k (f p).chain ≤ C * maj k p.chain) (h : IsConvex u) : IsConvex fun p => u (f p) := by
  obtain ⟨a, M, b⟩ : o.IsLimit u ∧ ∃ M, ∀ p, |u p| ≤ M * (o.scale * maj o.strong p.chain) := h
  obtain ⟨C, hC⟩ := hw o.strong
  refine ⟨let ⟨_, x⟩ := hw o.weak; a.comp hv fun p => x p p.weak, |M| * C, fun p => (b _).trans ?_⟩
  exact (mul_le_mul (le_abs_self M) (mul_le_mul_of_nonneg_left (hC p p.strong) o.pos.le) (majorant_pos (f p)).le (abs_nonneg M)).trans_eq (by ring)

instance : MulAction (linearGL n) o.Place where
  smul g p := ⟨g.1 • p.chain, p.fixed.smul g.2, let ⟨_, h⟩ := exists_majorant_smul g.1 o.weak; (h _ p.weak).1,
    fun e => p.ne_zero (AddMonoidHom.ext fun φ => by rw [← inv_smul_smul g.1 φ, ← Chain.smul_val, e]; rfl)⟩
  one_smul _ := Place.ext (one_smul (GL (Fin n) 𝔸) _)
  mul_smul g h _ := Place.ext (mul_smul g.1 h.1 _)

def Place.mirror (p : o.Place) : o.Place := ⟨p.chain.fieldMirror, p.fixed.isFixed_fieldMirror, p.weak.hasOrder_fieldMirror.1, fun e => p.ne_zero (AddMonoidHom.ext fun φ =>
  (p.chain.fmirror_fmirror ▸ p.chain.fieldMirror.fieldMirror_G φ.val).trans (DFunLike.congr_fun e (Exponent.exponentFieldMirror φ)))⟩

theorem val_smul (g : linearGL n) (p : o.Place) : (g • p).chain.val = p.chain.val.comp (DistribSMul.toAddMonoidHom _ g.1⁻¹) :=
  AddMonoidHom.ext (p.chain.smul_val g.1)

theorem val_mirror (p : o.Place) : p.mirror.chain.val = p.chain.val.comp Exponent.exponentFieldMirror.toAddMonoidHom := AddMonoidHom.ext fun _ => p.chain.fieldMirror_G _

variable (o) in
abbrev places : FixedPlaces n o.Place where
  chain := Place.chain
  chain_injective _ _ := Place.ext
  mem_units := LinearMap.mem_range.trans (exists_congr fun _ => eq_comm)
  order := o.unit
  abs_G_le φ p := let ⟨_, s, e⟩ := o.exponent φ; e _ ▸ (p.strong.abs_le s).trans_eq (mul_assoc ..)
  abs_mirror_G_le φ p := let ⟨_, s, e⟩ := o.exponent φ
    e _ ▸ (congrArg abs (p.chain.mirror_G _)).trans_le ((p.strong.abs_le (φ := Exponent.mirror _) ((Test.sobolev_mirror_le ..).trans s)).trans_eq (mul_assoc ..))
  isFixed := Place.fixed
  chain_smul _ _ := rfl
  convex_act g := convex_comp (val_smul g) fun k => (exists_majorant_smul g.1 k).imp fun _ h _ a => (h _ a).2
  mirror := Place.mirror
  chain_mirror _ := rfl
  convex_mirror := convex_comp val_mirror fun _ => ⟨1, fun _ a => a.hasOrder_fieldMirror.2⟩

end Orders

end Grand.Limit.Build
