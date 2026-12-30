import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.CharacterApproximation.SmallReadingScales
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.CharacterApproximation.PolynomialInQuotients

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo Rel mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG E.Cx
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F}
theorem Tame.kron {b : Base} {ι κ : ExponentialSizeIndexSets b} {et} {t : ComplexMatrixFamily κ ι} (h : Tame et t) (ν : ExponentialSizeIndexSets b) :
    Tame (ι := ι.mul ν) (κ := κ.mul ν) et fun j => t j ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) ℂ) :=
  let ⟨s, C, h⟩ := h; ⟨ExponentialSizeIndexSets.Sim.mul s (.refl ν), C, fun ε e => (h ε e).mono fun j a => by
    have p := a.1.kron_one (ν := ν.ι j)
    have q := a.2.kron_one (ν := ν.ι j)
    rw [one_kronecker_one, mul_assoc, ← Nat.cast_mul, ← card_prod] at p q
    exact ⟨p, q⟩⟩
theorem kronecker_one_map_complex {ι ν : Type} [DecidableEq ν] {F : Type} [Field F] (σ : F →+* ℂ) (t : Matrix ι ι F) : (t ⊗ₖ (1 : Matrix ν ν F)).map σ = t.map σ ⊗ₖ 1 := by
  ext; simp [one_apply, apply_ite σ]
def QuotientPolynomialApproximation.kron {b : Base} {ι : ExponentialSizeIndexSets b} {σ : K →+* ℂ} {et r} {R s : ComplexMatrixFamily ι ι} {τ : Type} [Fintype τ] {D T} (x : QuotientPolynomialApproximation σ et r R s (τ := τ) D T) (ν : ExponentialSizeIndexSets b) :
    QuotientPolynomialApproximation (ι := ι.mul ν) σ et r (fun j => R j ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) ℂ)) (fun j => s j ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) ℂ)) D
      fun j a => T j a ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) K) :=
  { x with
    β := fun j => { toFun := fun g => x.β j g ⊗ₖ 1, map_one' := by simp, map_zero' := by simp, map_add' := by simp [add_kronecker]
                    map_mul' := by simp [← mul_kronecker_mul] }
    eq := x.eq.mono fun j ⟨a, u, g, e, d, i⟩ => ⟨a, u.kronecker isUnit_one, fun y => by simp [g, smul_kronecker], by simp [e], d, fun a h => by
      simp [kronecker_one_map_complex, ← mul_kronecker_mul, i a h]⟩
    near := x.near.imp fun _ h ε e => (h ε e).mono fun j ⟨π, a₁, a₂, a₃, a₄, a₅, a₆⟩ => ⟨π, a₁, a₂, a₃, a₄, by
      change (((_ : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix _ _ ℂ)).rank : ℝ) ≤ _
      rw [MumfordTateTateForms.N.rk_kron, rank_one, card_prod, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]; gcongr, by
      have p := a₆.kron_one (ν := ν.ι j)
      rwa [one_kronecker_one, mul_assoc, ← Nat.cast_mul, ← card_prod] at p⟩ }
theorem Eye.congr {b : Base} {dg : Degree A} {W : BoundedHeightWordSystem dg b (cF K)} {m : LevelwiseModuleStructure W.L} {σ et r} (E : Eye m σ et r) {ι κ : ExponentialSizeIndexSets b} {t t' : ComplexMatrixFamily κ ι} (h : Tame et t)
    (e : ∀ᶠ j in (b.U : Filter ℕ), t j = t' j) : E.act t' = E.act t :=
  (E.act_off _ _ h (.of_up (e.mono fun j e => by simpa [e] using Rel.of_rank (0 : Matrix (κ.ι j) (ι.ι j) ℂ) 1 _))).2
def uJ (ι : ExponentialSizeIndexSets c.b) (o : BoxSides c.b (Fin n)) (a : ℕ → Fin n → ℕ) : Mat (fun _ => K) (ι.mul (c.Gx.mul o.ix)) (ι.mul (c.Gx.mul o.ix)) := fun j =>
  (1 : Matrix (ι.ι j) (ι.ι j) K) ⊗ₖ ((1 : Matrix (c.Gx.ι j) (c.Gx.ι j) K) ⊗ₖ jm (o.e j) (∏ i, (1 + MvPowerSeries.X i) ^ a j i))
theorem nearlyInvertible_characterJet {ι o a} : c.S.AsymptoticMatrixCondition (uJ (c := c) ι o a) := PeriodBoundConeSystems.IsQuasiIsomorphism₂.unit (.of_forall fun j => isUnit_one.kronecker (isUnit_one.kronecker
  ((MvPowerSeries.isUnit_iff_constantCoeff.2 (by simp)).map (jH (o.e j)))))
def Cx.Chr (c : Cx A Φ K l k δ Ax) : Prop := ∀ v, c.WindowInRange v → ∀ z ∈ c.Z, ∀ (d : JD c z 0) s D (x : Scl v s D) (m : SignedMove) (μ : ℕ → ℕ) i, m.IsAdmissibleMove δ → Le' (c := c) 4 (μ ·) (D ·) →
  Nonempty (QuotientPolynomialApproximation (ι := x.t.I₀ n (FrameProductIndex v) c.Gx) (algebraMap K ℂ) x.et x.r (rd v z _)
    (fun j => both v ℂ (shE m fun j => Φ.E⁻¹ *ᵥ Pi.single i (μ j : ℤ)) j ⊗ₖ (1 : Matrix ((c.Gx.mul (x.t.o n).ix).ι j) _ ℂ)) (τ := Fin c.gens.κ ⊕ Fin n) D
    fun j a => onM (d.mo _) (moveMonomialMatrix v m (c.τ * D) fun _ => a ∘ .inl) j * uJ _ _ (fun _ => a ∘ .inr) j)
def CharacterApproximationStatement : Prop := All fun c => c.Chr
variable {s D : ℕ → ℕ} {e : BoxSides c.b c.V} (x : Scl v s D)
theorem Scl.fil (t : Thin v e s) : Fil e (x.t.O n) := ⟨c.good e ((t.1.and x.num).mono fun j a i => (a.1 _).symm ▸ a.2.2.2.2.2.2.1), t.1.mono fun j a u => a _, fun i => by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using x.big.const_sub 1) tendsto_const_nhds (t.1.mono fun j a => ?_) (.of_forall fun j => ?_)
  · have p := Nat.cast_pos (α := ℝ).2 (x.t.pos j)
    have q := (Nat.cast_le (α := ℝ)).2 (Nat.lt_mul_div_succ (x.t.ρ j * x.t.m j) (e.pos j (.inl i))).le
    rw [show s j = e.e j (.inl i) from (a (.inl i)).symm, ← Nat.cast_mul, one_sub_div p.ne']
    exact div_le_div_of_nonneg_right (by rw [mul_add, mul_one, Nat.cast_add] at q; linarith) p.le
  · exact div_le_one_of_le₀ (Nat.cast_le.2 (Nat.mul_div_le _ _)) (Nat.cast_nonneg _)⟩
theorem Scl.le {f : ℕ → ℝ} {i : ℕ} (h : ∀ᶠ j in c.UU, f j * c.τ j ^ (i + 3) ≤ D j) : Le' (c := c) i f x.et := (h.and x.num).mono fun j ⟨a, _, b, _, _, p, _⟩ => by
  rw [b, le_div_iff₀ (by positivity), mul_assoc, ← pow_add]; exact a
theorem Scl.nums : Ord (x.t.o n) x.t.m ∧ Le' (c := c) 3 (x.t.m ·) x.et ∧ (∀ i ≤ 3, Le' (c := c) i (c.wt (Rc.pw v 1) ·) x.et) ∧ Le' (c := c) 1 (c.b.H₀ · ^ 2) x.et ∧
    Le' (c := c) 0 x.r (D ·) := ⟨x.num.mono fun j a => ⟨Nat.pos_of_mul_pos_left (x.t.pos j), (a.1 ▸ Nat.div_le_self _ _ : _ ≤ D j).trans a.2.2.2.1, fun _ => le_rfl⟩,
  x.le (x.num.mono fun j a => by rw [a.1]; exact_mod_cast Nat.div_mul_le_self _ _), fun i l => x.le (x.num.mono fun j a => by
    exact_mod_cast (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right a.2.2.2.2.1 (by omega))).trans a.2.2.2.2.2.2.1), x.le (x.num.mono fun j a => a.2.2.2.2.2.2.2),
  x.num.mono fun j a => by rw [a.2.2.1, pow_zero, mul_one]; exact div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (Nat.one_le_cast.2 a.2.2.2.2.1))⟩

end TranscendenceDegreeOne.E
