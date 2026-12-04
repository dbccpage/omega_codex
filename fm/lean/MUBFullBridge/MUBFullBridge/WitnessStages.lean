import MUBFullBridge.MatrixEvidence
import MUBFullBridge.WitnessGramBounds

/-! Per-cell tests for the proposed kernel basis, right inverse and integer error
radii at both stages of the equal-sign calculation. All reported upper bounds are
rechecked from signed entries before transfer to the complex operator norm. -/

namespace MUBFullBridge.WitnessStages

open WitnessMatrixBounds MatrixEvidence CompactCover
open scoped BigOperators Matrix Matrix.Norms.L2Operator

def table (d : Dense) (m n : Nat) : Grid m n := fun i j => d.get i.val j.val

def selectedTable (p : Payload) : Grid 16 28 :=
  fun i j => p.h20.get ((p.selected[i.val]?).getD 20) j.val

def weightTable (p : Payload) : Fin 16 → Nat :=
  fun i => (p.bounds.weights[i.val]?).getD 0

/-- The integer test cross-multiplies the correction cost. The positive
denominator rejects any proposed right inverse whose defect reaches one. -/
def correctionCheck (s delta pinv g ap aw err : Nat) : Bool :=
  let defect := ap*s + delta*pinv
  decide (defect < s^2 ∧ pinv*(aw*s + delta*(s+g)) ≤ err*(s^2-defect))

def firstCheck (p : Payload) (r : Row) : Bool :=
  let a := table p.a0 4 12
  let w := table p.w 12 8
  let pa := table p.pA 12 4
  let b := p.bounds
  gramCheck scale r.gW w &&
    centeredGramCheck scale b.pA pa &&
    inverseCheck scale b.rhoAP a pa &&
    kernelCheck scale b.rhoAW a w &&
    correctionCheck scale b.deltaA b.pA r.gW b.rhoAP b.rhoAW r.eW

def secondCheck (p : Payload) (r : Row) : Bool :=
  let a := selectedTable p
  let v := table p.v 28 12
  let ph := table p.pH 28 16
  let b := p.bounds
  gramCheck scale r.gV v &&
    (decide (energy ph ≤ (b.pH:Int)^2) || weightedGramCheck ph b.pH (weightTable p)) &&
    inverseCheck scale b.rhoHP a ph &&
    kernelCheck scale b.rhoHV a v &&
    correctionCheck scale r.dH b.pH r.gV b.rhoHP b.rhoHV r.eV

noncomputable section

abbrev Euc (n : Nat) := EuclideanSpace ℂ (Fin n)

theorem gram_op_upper {m n : Nat} [NeZero n] (A : Matrix (Fin m) (Fin n) ℂ)
    {g : ℝ} (h : ‖Aᴴ*A-1‖ ≤ g) : ‖A‖ ≤ 1+g := by
  have h' := norm_add_le (Aᴴ*A-1) (1 : Matrix (Fin n) (Fin n) ℂ)
  rw [sub_add_cancel, Matrix.l2_opNorm_conjTranspose_mul_self, norm_one] at h'
  have hg := (norm_nonneg _).trans h
  by_contra! bad
  nlinarith only [mul_pos (sub_pos.mpr bad) (show 0 < ‖A‖ + (1+g) by positivity),
    h', h, sq_nonneg g, hg]

private theorem correction_numerators {s d p g ap aw e : Nat} (hs : 0 < s)
    (h : correctionCheck s d p g ap aw e = true) :
    let delta := (d:ℝ)/s
    let pinv := (p:ℝ)/s
    let eta := (ap:ℝ)/s + delta*pinv
    eta < 1 ∧
    pinv * ((aw:ℝ)/s+delta*(1+(g:ℝ)/s)) / (1-eta) ≤ (e:ℝ)/s := by
  dsimp
  obtain ⟨h1,h2⟩ : ap*s+d*p < s^2 ∧ p*(aw*s + d*(s+g)) ≤ e*(s^2-(ap*s+d*p)) :=
    of_decide_eq_true h
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have h1' : (ap:ℝ)*s+d*p < (s:ℝ)^2 := by exact_mod_cast h1
  have h2' : (p:ℝ)*(aw*s + d*(s+g)) ≤ e*((s:ℝ)^2-(ap*s+d*p)) := by
    have hc : (↑(p*(aw*s+d*(s+g))) : ℝ) ≤ ↑(e*(s^2-(ap*s+d*p))) := by exact_mod_cast h2
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sub h1.le] using hc
  have heta : (ap:ℝ)/s + (d:ℝ)/s*((p:ℝ)/s) < 1 := by
    field_simp
    nlinarith only [h1']
  refine ⟨heta, (div_le_iff₀ (sub_pos.mpr heta)).mpr ?_⟩
  field_simp
  nlinarith only [h2']

/-- Measured-stage conclusion at a physical operator `actual`. The only
moving-operator input is its distance from the decoded rounded central matrix. -/
def Corrected {m n k : Nat} (actual : Matrix (Fin m) (Fin n) ℂ)
    (basis : Matrix (Fin n) (Fin k) ℂ) (err : ℝ) : Prop :=
  Function.Surjective (Matrix.toEuclideanLin actual) ∧
    ∃ T : Euc k →ₗ[ℂ] Euc n,
      (∀ x, Matrix.toEuclideanLin actual (T x) = 0) ∧
      (∀ x, ‖T x - Matrix.toEuclideanLin basis x‖ ≤ err * ‖x‖)

private theorem corrected_of_integer_bounds {m n k : Nat} [NeZero k]
    {s delta pinv gram ap aw err : Nat} (hs : 0 < s)
    {a : Grid m n} {p : Grid n m} {w : Grid n k}
    (hgram : gramCheck s gram w = true) (hp : ‖eval s p‖ ≤ (pinv:ℝ)/s)
    (hap : inverseCheck s ap a p = true) (haw : kernelCheck s aw a w = true)
    (cost : correctionCheck s delta pinv gram ap aw err = true)
    (actual : Matrix (Fin m) (Fin n) ℂ) (ha : ‖actual-eval s a‖ ≤ (delta:ℝ)/s) :
    Corrected actual (eval s w) ((err:ℝ)/s) := by
  obtain ⟨heta, he⟩ := correction_numerators hs cost
  exact correct_measured_kernel actual (eval s a) (eval s p) (eval s w) ha hp
    (gram_op_upper _ (gramCheck_sound hs hgram)) (inverseCheck_sound hs hap)
    (kernelCheck_sound hs haw) le_rfl heta he

theorem firstCheck_sound (p : Payload) (r : Row) (h : firstCheck p r = true)
    (actual : Matrix (Fin 4) (Fin 12) ℂ)
    (ha : ‖actual - eval scale (table p.a0 4 12)‖ ≤ (p.bounds.deltaA:ℝ)/scale) :
    Corrected actual (eval scale (table p.w 12 8)) ((r.eW:ℝ)/scale) := by
  simp only [firstCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hg,hp⟩,hi⟩,hk⟩,hc⟩ := h
  exact corrected_of_integer_bounds (by decide : 0 < scale) hg
    (centeredGramCheck_sound (by decide) hp) hi hk hc actual ha

theorem secondCheck_sound (p : Payload) (r : Row) (h : secondCheck p r = true)
    (actual : Matrix (Fin 16) (Fin 28) ℂ)
    (ha : ‖actual - eval scale (selectedTable p)‖ ≤ (r.dH:ℝ)/scale) :
    Corrected actual (eval scale (table p.v 28 12)) ((r.eV:ℝ)/scale) := by
  simp only [secondCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hg,hp⟩,hi⟩,hk⟩,hc⟩ := h
  have hn : ‖eval scale (table p.pH 28 16)‖ ≤ (p.bounds.pH:ℝ)/scale := by
    rcases hp with hf|hw
    · exact grid_op_le _ (by decide) hf
    · exact weightedGramCheck_sound (by decide) hw
  exact corrected_of_integer_bounds (by decide : 0 < scale) hg hn hi hk hc actual ha

end
end MUBFullBridge.WitnessStages
