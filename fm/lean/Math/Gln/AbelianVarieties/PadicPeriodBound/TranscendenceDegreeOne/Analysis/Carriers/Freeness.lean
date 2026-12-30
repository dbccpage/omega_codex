import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.SmallerModulus
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.FullContainment
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.GradedReading

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetTheory (NameSampleSpace Ren coord variableMap₂ Loc Indep FunOf pair finsetBoxSum)
open JetModuleSystems MumfordTateTateForms.LG Classical Cx Function
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
open JetTheory.FiniteVariables
variable {v : Win c.F} {σ σ' σ₁ σ₂ τ : Type} [Fintype σ] [Fintype σ'] [Fintype σ₁] [Fintype σ₂] [Fintype τ] {Γ Δ : ℕ → Type} {Y : Vr Γ} {Y' : Vr Δ} {N N' m M R R' D s μ : ℕ → ℕ}
  {ν ν' : σ → ℕ → ℕ} {ρ : ∀ j, σ → c.LevelRowIndex j} {B : σ → Prop} {h h' : c.IntegralMapPair} {p : σ → LetterRow g δ × ℕ} {X X' : Set ℕ} {f f' : ℕ → ℕ} {b i a x x' : ℕ} {y y' : Lt}
variable {e e' e₀ : BoxSides c.b c.V} {s' s₀ M' : ℕ → ℕ} {w w' : c.S.X (P v)} {q : SignedMove}
attribute [local instance] Und.met Und.had Und.cone
variable {S : Set (c.S.X (P v))} {F : c.S.X (P v) → CarrierSpace v e} {cp : TT g → ℕ} {o : ℕ}
theorem reading_boxSum {X Y : Type*} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y] {K : Set X} {r : X → Y} (k : See K r) {u : ℕ → X} {n : ℕ}
    (m : ∀ a < n, u a ∈ K) : r (boxSum u n) = boxSum (fun a => r (u a)) n := by
  induction n with
  | zero => exact k.isoOn.zero k.cn
  | succ n ih => rw [boxSum, boxSum, (k.isoOn.2 _ (k.cn.boxSum fun a l => m a (by omega)) _ (m n (by omega))).2, ih fun a l => m a (by omega)]
theorem nilpotentShift_family_property {z z' : TT g → Lt} {U} (o : ∀ t t', (z' t).c ≠ (z t').c) (q : Sml c m) : IsSmallMatrixFamily (c := c) fun _ j => 1 + nS c z z' U m j :=
  sl_nil (((nilpotentShift_mul_self_eq_zero_and_abs_lt o q).and (bd_one (c := c))).mono fun _ ⟨q, o⟩ t => ⟨q.1, fun x y => (q.2 x y).trans_le (o t).1⟩)
theorem Rl.box (r : Rl S F s M) (a : w ∈ S) (a' : w' ∈ S) : F (w ⊞₂ w') = F w ⊞₂ F w' := (r.see.isoOn.2 w a w' a').2
abbrev NN (c : Cx A Φ K l k δ Ax) (R' : ℕ → ℕ) (i : ℕ) := AuxiliaryLevelNumber (c := c) R' i
theorem LevelScaleCondition.nn (I : c.WindowInRange v) (L : LevelScaleCondition v o e s M R R') (hi : i ≤ 2 * δ) : IsPowerInCellRange (c := c) (NN c R' i) ∧ ∀ᶠ j in c.UU, NN c R' i j = NN c R' (i + 1) j * R' j * R' j ∧
    R' j ^ (2 * δ + 1) ∣ NN c R' i j ∧ NN c R' (i + 1) j < l ^ c.ν j := by
  have := (L.num I).1.and ((L.num I).2 0)
  refine ⟨this.mono fun j q => Nat.div_dvd_of_dvd ((pow_dvd_pow _ (by omega)).trans q.1.2.1), this.mono fun j ⟨⟨a, ⟨w, e⟩, b⟩, p, _⟩ => ?_⟩
  have t : ∀ i d, 8 * δ + 8 = 2 * i + d → NN c R' i j = R' j ^ d * w := fun i d q => by rw [NN, AuxiliaryLevelNumber, e, q, pow_add, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos p _)]
  obtain ⟨d, q⟩ : ∃ d, 8 * δ + 8 = 2 * (i + 1) + d := ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
  exact ⟨by rw [t _ d q, t i (d + 2) (by omega)]; ring, t i (d + 2) (by omega) ▸ dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _,
    Nat.div_lt_self (NeZero.pos _) (Nat.one_lt_pow (by omega) (b.trans (Nat.le_of_dvd p a)))⟩
variable (v) in
def FreenessStageCondition (R' : ℕ → ℕ) (i : ℕ) : Prop := ∀ e s M R, LevelScaleCondition v i e s M R R' → ∀ x μ B, Cell (c := c) R' (NN c R' i) μ → k1 v (NN c R' i) μ i i x B ∈ CarrierDomain v e s M
abbrev freenessAuxTerm (i : ℕ) (cp : TT g → ℕ) (x : ℕ) (t : TT g) : SignedMove := [(1, ⟨i + 1, i + 1, x⟩, ⟨i, i, cp t⟩)]
def copyIndexAt (x : ℕ) {T : Type} [Fintype T] (t : T) : ℕ := x + 1 + equivFin T t
theorem freshCopy_injective : Injective (copyIndexAt x (T := τ)) := fun _ _ e => (equivFin τ).injective (Fin.ext (Nat.add_left_cancel e))
theorem freshCopy_bounds (t : τ) : x < copyIndexAt x t ∧ copyIndexAt x t < x + 1 + card τ := ⟨by rw [copyIndexAt]; omega, Nat.add_lt_add_left (Fin.is_lt _) _⟩
variable (z : CarrierHypotheses v)
include z
theorem rowCarrier_mem_hull (i : Injective p) : kw v N ν p B ∈ K₁ v := cellPoint_mem₂ z.H z.I sl_one (inj i)
section
variable (r : Rl S F s M) (ji : Injective p) (mm : kw v N ν p B ∈ S)
include r ji mm
theorem Rl.km (a : Cen h) (a' : IsSmallMatrixFamily h) : Ca.km v N ν (ra c p) B h ∈ S ∧ F (Ca.km v N ν (ra c p) B h) = Tm v e h (F (kw v N ν p B)) := by
  have t := carrierMove_carrier_one (N := N) (ν := ν) (B := B) z.H z.I z.Mo a' (inj ji)
  rw [← t]; exact r.cen h _ mm a (by rw [t]; exact cellPoint_mem₂ z.H z.I a' (inj ji))
theorem Rl.ch {u} (a : IsBoundedMultiplier₂ c u) (o : ∀ x ∈ X, x < b) (t : InClosedConvexHull (fun a => Ca.km v N ν (ra c p) B (sh c X (sp b a) u)) w) :
    w ∈ S ∧ InClosedConvexHull (fun a => Tm v e (sh c X (sp b a) u) (F (kw v N ν p B))) (F w) := by
  have k := fun n => r.km z ji mm (sh_cen a (spareCopy_notMem (a := n) o)) (sh_sl a (spareCopy_notMem o))
  simpa only [(k _).2] using t.map r.see fun n => (k n).1
theorem Rl.off {u} (a : IsBoundedMultiplier₂ c u) (o : ∀ x ∈ X, f x ∉ X) (q : ∀ α, (p α).2 ∉ X) : Tm v e (sh c X f u) (F (kw v N ν p B)) = F (kw v N ν p B) := by
  rw [← (r.km z ji mm (sh_cen a o) (sh_sl a o)).2, cellPoint_shift_of_notMem z.H z.I (sh_sl a o) ji q]
omit r mm in
theorem free (d : IsPowerInCellRange (c := c) N) (o : ∀ x ∈ X, x < b) (q : ∀ α, (p α).2 ∈ X) : InClosedConvexHull (fun a => Ca.km v N ν (ra c p) B (sh c X (sp b a) 1)) 0 := by
  have := drop (ν := ν) (B := B) z.H z.I (i₁ := Empty.elim) (i₂ := id) ⟨by rintro (⟨⟨⟩⟩ | x) (⟨⟨⟩⟩ | y) e; exact congrArg _ e, fun α => ⟨.inr α, rfl⟩⟩ d ji (fun α => o _ (q α)) o isEmptyElim q
  rwa [kw, carrier_eq_zero_of_isEmpty z.H z.I] at this
theorem Rl.free (d : IsPowerInCellRange (c := c) N) (o : ∀ x ∈ X, x < b) (q : ∀ α, (p α).2 ∈ X) : InClosedConvexHull (fun a => Tm v e (sh c X (sp b a) 1) (F (kw v N ν p B))) 0 :=
  r.see.isoOn.zero r.see.cn ▸ (r.ch z ji mm boundedMultiplier_one o (Ca.free z ji d o q)).2
end

end TranscendenceDegreeOne.E.Ca
