import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeSystemStatements
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.RankLemmas
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.RelativeBounds
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.IntegerSingularValues

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N
variable {b : Base} {ι κ μ ν ν' : ExponentialSizeIndexSets b}

theorem ExponentialSizeIndexSets.pos (ι : ExponentialSizeIndexSets b) (j) : (0 : ℝ) < card (ι.ι j) := Nat.cast_pos.2 card_pos
theorem ExponentialSizeIndexSets.Lil.iff {f : ℕ → ℝ} : ι.Lil f ↔ ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), |f j| ≤ ε * card (ι.ι j) := by
  rw [ExponentialSizeIndexSets.Lil, Metric.tendsto_nhds]
  simp only [Real.dist_eq, sub_zero, abs_div, abs_of_pos (ι.pos _), div_lt_iff₀ (ι.pos _)]
  refine ⟨fun h ε hε => (h ε hε).mono fun _ => le_of_lt, fun h ε hε => (h (ε / 2) (by positivity)).mono fun j a => ?_⟩
  have := mul_pos hε (ι.pos j); linarith
theorem ExponentialSizeIndexSets.Lil.of_abs {f g : ℕ → ℝ} (h : κ.Lil g) (c : ℝ) (hc : 0 < c)
    (l : ∀ᶠ j in (b.U : Filter ℕ), |f j| * card (κ.ι j) ≤ c * |g j| * card (ι.ι j)) : ι.Lil f := ExponentialSizeIndexSets.Lil.iff.2 fun ε hε => by
  filter_upwards [l, ExponentialSizeIndexSets.Lil.iff.1 h (ε / c) (by positivity)] with j l a
  refine le_of_mul_le_mul_right (l.trans ?_) (κ.pos j)
  calc c * |g j| * card (ι.ι j) ≤ c * (ε / c * card (κ.ι j)) * card (ι.ι j) := by gcongr
    _ = _ := by field_simp
theorem ExponentialSizeIndexSets.Lil.abs_le {f g : ℕ → ℝ} (h : ι.Lil g) (l : ∀ᶠ j in (b.U : Filter ℕ), |f j| ≤ |g j|) : ι.Lil f :=
  h.of_abs 1 one_pos (l.mono fun j l => by rw [one_mul]; gcongr)
theorem ExponentialSizeIndexSets.Lil.zero : ι.Lil fun _ => 0 := by simpa [ExponentialSizeIndexSets.Lil] using tendsto_const_nhds
theorem ExponentialSizeIndexSets.Lil.congr {f g : ℕ → ℝ} (h : ι.Lil g) (l : ∀ j, f j = g j) : ι.Lil f := funext l ▸ h
theorem ExponentialSizeIndexSets.Lil.of_le {f g : ℕ → ℝ} (h : ι.Lil g) (l : ∀ᶠ j in (b.U : Filter ℕ), 0 ≤ f j ∧ f j ≤ g j) : ι.Lil f := h.abs_le (l.mono fun _ a => by rw [abs_of_nonneg a.1]; exact a.2.trans (le_abs_self _))
theorem ExponentialSizeIndexSets.Lil.add {f g : ℕ → ℝ} (h : ι.Lil f) (h' : ι.Lil g) : ι.Lil fun j => f j + g j := by simpa [ExponentialSizeIndexSets.Lil, add_div] using Tendsto.add h h'
def ExponentialSizeIndexSets.Sim (ι κ : ExponentialSizeIndexSets b) : Prop := ι.Lil fun j => card (ι.ι j) - card (κ.ι j)
theorem ExponentialSizeIndexSets.Sim.refl (ι : ExponentialSizeIndexSets b) : ι.Sim ι := ExponentialSizeIndexSets.Lil.zero.congr fun _ => sub_self _
theorem ExponentialSizeIndexSets.Sim.of_eq (h : ∀ᶠ j in (b.U : Filter ℕ), card (ι.ι j) = card (κ.ι j)) : ι.Sim κ := ExponentialSizeIndexSets.Lil.zero.abs_le (h.mono fun _ a => by rw [a, sub_self])
theorem ExponentialSizeIndexSets.Sim.le (h : ι.Sim κ) : ∀ᶠ j in (b.U : Filter ℕ), (card (κ.ι j) : ℝ) ≤ 2 * card (ι.ι j) ∧ (card (ι.ι j) : ℝ) ≤ 2 * card (κ.ι j) :=
  (ExponentialSizeIndexSets.Lil.iff.1 h (1 / 2) (by norm_num)).mono fun j a => by
    have := abs_le.1 a; have := ι.pos j; constructor <;> linarith
theorem ExponentialSizeIndexSets.Sim.symm (h : ι.Sim κ) : κ.Sim ι := ExponentialSizeIndexSets.Lil.of_abs h 2 two_pos (h.le.mono fun j a => by
  rw [abs_sub_comm]; nlinarith [a.2, abs_nonneg ((card (ι.ι j) : ℝ) - card (κ.ι j))])
theorem ExponentialSizeIndexSets.Sim.isNegligibleSize (h : ι.Sim κ) {f} (a : κ.Lil f) : ι.Lil f := a.of_abs 2 two_pos (h.le.mono fun j a => by nlinarith [a.1, abs_nonneg (f j)])
theorem ExponentialSizeIndexSets.Sim.trans (h : ι.Sim κ) (h' : κ.Sim μ) : ι.Sim μ := (ExponentialSizeIndexSets.Lil.add h (h.isNegligibleSize h')).congr fun _ => by ring
theorem ExponentialSizeIndexSets.Sim.mul (h : ι.Sim κ) (h' : ν.Sim ν') : (ι.mul ν).Sim (κ.mul ν') := by
  have a : (ι.mul ν).Lil fun j => ((card (ι.ι j) : ℝ) - card (κ.ι j)) * card (ν.ι j) :=
    ExponentialSizeIndexSets.Lil.of_abs h 1 one_pos (.of_forall fun j => by rw [abs_mul, abs_of_pos (ν.pos j), card_prod]; push_cast; apply le_of_eq; ring)
  have c : (ι.mul ν).Lil fun j => ((card (ν.ι j) : ℝ) - card (ν'.ι j)) * card (κ.ι j) :=
    ExponentialSizeIndexSets.Lil.of_abs h' 2 two_pos (h.le.mono fun j l => by
      rw [abs_mul, abs_of_pos (κ.pos j), card_prod]; push_cast
      nlinarith [mul_le_mul_of_nonneg_left l.1 (mul_nonneg (abs_nonneg ((card (ν.ι j) : ℝ) - card (ν'.ι j))) (ν.pos j).le)])
  exact (a.add c).congr fun j => by simp only [card_prod]; push_cast; ring
theorem ExponentialSizeIndexSets.Lil.mul {f} (h : ι.Lil f) (ν : ExponentialSizeIndexSets b) : (ι.mul ν).Lil (fun j => f j * card (ν.ι j)) ∧ (ν.mul ι).Lil fun j => f j * card (ν.ι j) := by
  constructor <;> exact h.of_abs 1 one_pos (.of_forall fun j => by
    rw [abs_mul, abs_of_pos (ν.pos j), card_prod]; push_cast; apply le_of_eq; ring)
abbrev ExponentialSizeIndexSets.one (b : Base) : ExponentialSizeIndexSets b := { ι := fun _ => Unit, small := ⟨0, .of_forall fun _ => by simp⟩ }

section
variable {k : ℕ → Type} [∀ j, Field (k j)] {θ θ' θ'' : Mat k κ ι}
theorem rk_le (θ : Mat k κ ι) (j) : ((θ j).rank : ℝ) ≤ card (ι.ι j) ∧ ((θ j).rank : ℝ) ≤ card (κ.ι j) :=
  ⟨Nat.cast_le.2 (rank_le_card_width _), Nat.cast_le.2 (rank_le_card_height _)⟩
theorem IsQuasiIsomorphism₂.sim (h : IsQuasiIsomorphism₂ θ) : ι.Sim κ := ExponentialSizeIndexSets.Lil.abs_le h (.of_forall fun j => by
  have := rk_le θ j; refine le_trans (abs_le.2 ⟨?_, ?_⟩) (le_abs_self _) <;> linarith)
theorem IsQuasiIsomorphism₂.iff : IsQuasiIsomorphism₂ θ ↔ ι.Sim κ ∧ ι.Lil fun j => card (ι.ι j) - (θ j).rank := by
  refine ⟨fun h => ⟨h.sim, ExponentialSizeIndexSets.Lil.of_le h (.of_forall fun j => ?_)⟩, fun ⟨s, h⟩ => ?_⟩
  · have := rk_le θ j; constructor <;> linarith
  · exact ((h.add h).add (s.isNegligibleSize s.symm)).congr fun _ => by ring
theorem IsQuasiIsomorphism₂.of_rank {k' : ℕ → Type} [∀ j, Field (k' j)] {φ : Mat k' κ ι} (h : IsQuasiIsomorphism₂ θ)
    (l : ∀ᶠ j in (b.U : Filter ℕ), (θ j).rank ≤ (φ j).rank) : IsQuasiIsomorphism₂ φ := ExponentialSizeIndexSets.Lil.of_le h (l.mono fun j a => by
  have := rk_le φ j; have := (Nat.cast_le (α := ℝ)).2 a; constructor <;> linarith)
theorem IsQuasiIsomorphism₂.map {k' : ℕ → Type} [∀ j, Field (k' j)] (f : ∀ j, k j →+* k' j) : IsQuasiIsomorphism₂ (k := k') (fun j => (θ j).map (f j)) ↔ IsQuasiIsomorphism₂ θ := by simp only [IsQuasiIsomorphism₂, rk_map]
theorem IsQuasiIsomorphism₂.unit {θ : Mat k ι ι} (h : ∀ᶠ j in (b.U : Filter ℕ), IsUnit (θ j)) : IsQuasiIsomorphism₂ θ := ExponentialSizeIndexSets.Lil.zero.abs_le (h.mono fun j a => by rw [rank_of_isUnit _ a]; apply le_of_eq; congr 1; ring)
theorem IsQuasiIsomorphism₂.one : IsQuasiIsomorphism₂ (k := k) (ι := ι) (κ := ι) fun _ => 1 := IsQuasiIsomorphism₂.unit (.of_forall fun _ => isUnit_one)
theorem IsQuasiIsomorphism₂.mul {φ : Mat k μ κ} (h' : IsQuasiIsomorphism₂ φ) (h : IsQuasiIsomorphism₂ θ) : IsQuasiIsomorphism₂ (fun j => φ j * θ j) := IsQuasiIsomorphism₂.iff.2 ⟨h.sim.trans h'.sim, ((IsQuasiIsomorphism₂.iff.1 h).2.add (h.sim.isNegligibleSize (IsQuasiIsomorphism₂.iff.1 h').2)).of_le (.of_forall fun j => by
  have := (rk_le (fun j => φ j * θ j) j).1; have := (Nat.cast_le (α := ℝ)).2 (sylvester_rank_inequality (φ j) (θ j))
  push_cast at this; constructor <;> linarith)⟩
theorem IsQuasiIsomorphism₂.of_mul {φ : Mat k μ κ} (h : IsQuasiIsomorphism₂ (fun j => φ j * θ j)) (s : ι.Sim κ) : IsQuasiIsomorphism₂ φ ∧ IsQuasiIsomorphism₂ θ := by
  refine ⟨IsQuasiIsomorphism₂.iff.2 ⟨s.symm.trans h.sim, (ExponentialSizeIndexSets.Lil.add s.symm (s.symm.isNegligibleSize (IsQuasiIsomorphism₂.iff.1 h).2)).of_le (.of_forall fun j => ?_)⟩,
    IsQuasiIsomorphism₂.iff.2 ⟨s, (IsQuasiIsomorphism₂.iff.1 h).2.of_le (.of_forall fun j => ?_)⟩⟩
  · have := rk_le φ j; have := (Nat.cast_le (α := ℝ)).2 (rank_mul_le_left (φ j) (θ j)); constructor <;> linarith
  · have := rk_le θ j; have := (Nat.cast_le (α := ℝ)).2 (rank_mul_le_right (φ j) (θ j)); constructor <;> linarith
theorem IsQuasiIsomorphism₂.kron {c : Mat k ν' ν} (h : IsQuasiIsomorphism₂ θ) (h' : IsQuasiIsomorphism₂ c) : IsQuasiIsomorphism₂ (ι := ι.mul ν) (κ := κ.mul ν') fun j => θ j ⊗ₖ c j := IsQuasiIsomorphism₂.iff.2 ⟨h.sim.mul h'.sim, (((IsQuasiIsomorphism₂.iff.1 h).2.mul ν).1.add ((IsQuasiIsomorphism₂.iff.1 h').2.mul ι).2).of_le (.of_forall fun j => by
  have a := (rk_le θ j).1; have e := (rk_le c j).1
  rw [rk_kron, card_prod]; push_cast
  exact ⟨sub_nonneg.2 (mul_le_mul a e (Nat.cast_nonneg _) (ι.pos j).le), by nlinarith [mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 e)]⟩)⟩
theorem IsQuasiIsomorphism₂.mx {e : ∀ j, ι.ι j → κ.ι j} (h : ∀ᶠ j in (b.U : Filter ℕ), Function.Injective (e j)) (s : ι.Sim κ) :
    IsQuasiIsomorphism₂ (k := k) fun j => mx (k j) (e j) := IsQuasiIsomorphism₂.iff.2 ⟨s, ExponentialSizeIndexSets.Lil.zero.abs_le (h.mono fun j a => by rw [rank_functionMatrix_of_injective a, sub_self])⟩
theorem IsQuasiIsomorphism₂.equiv (e : ∀ j, ι.ι j ≃ κ.ι j) : IsQuasiIsomorphism₂ (k := k) fun j => MumfordTateTateForms.N.mx (k j) (e j) := IsQuasiIsomorphism₂.mx (.of_forall fun j => (e j).injective) (.of_eq (.of_forall fun j => card_congr (e j)))
theorem IsQuasiIsomorphism₂.nr (h : IsQuasiIsomorphism₂ θ) (n : IsNearMatrix θ θ') : IsQuasiIsomorphism₂ θ' := IsQuasiIsomorphism₂.iff.2 ⟨h.sim, ((IsQuasiIsomorphism₂.iff.1 h).2.add n).of_le (.of_forall fun j => by
  have := rk_le θ' j; have := (Nat.cast_le (α := ℝ)).2 (rk_add (θ j - θ' j) (θ' j))
  rw [sub_add_cancel] at this; push_cast at this; constructor <;> linarith)⟩
theorem IsQuasiIsomorphism₂.tri {d : ∀ j, ι.ι j → ℕ} {d' : ∀ j, κ.ι j → ℕ} (h : IsQuasiIsomorphism₂ θ) (t : ∀ᶠ j in (b.U : Filter ℕ), Tri (d' j) (d j) (θ' j) (θ j)) : IsQuasiIsomorphism₂ θ' := h.of_rank (t.mono fun _ a => rk_tri a)
theorem IsQuasiIsomorphism₂.inv (h : IsQuasiIsomorphism₂ θ) : ∃ φ : Mat k ι κ, IsQuasiIsomorphism₂ φ ∧ IsNearMatrix (fun _ => 1) (fun j => φ j * θ j) ∧ IsNearMatrix (fun _ => 1) fun j => θ j * φ j := by
  choose φ a c using fun j => exists_quasiInverse_rank_le (θ j)
  have n : IsNearMatrix (fun _ => 1) (fun j => φ j * θ j) := (IsQuasiIsomorphism₂.iff.1 h).2.of_le (.of_forall fun j => by
    have := (Nat.cast_le (α := ℝ)).2 (a j); rw [← rk_neg, neg_sub]; push_cast at this; exact ⟨Nat.cast_nonneg _, by linarith⟩)
  refine ⟨φ, ((IsQuasiIsomorphism₂.one.nr n).of_mul h.sim).1, n, (h.sim.symm.isNegligibleSize h).of_le (.of_forall fun j => ?_)⟩
  have := rk_le θ j; have := (Nat.cast_le (α := ℝ)).2 (c j); rw [← rk_neg, neg_sub]; push_cast at this
  exact ⟨Nat.cast_nonneg _, by linarith⟩
theorem IsNearMatrix.of_eq (h : ∀ᶠ j in (b.U : Filter ℕ), θ j = θ' j) : IsNearMatrix θ θ' := ExponentialSizeIndexSets.Lil.zero.abs_le (h.mono fun j a => by simp [a])
theorem IsNearMatrix.symm (h : IsNearMatrix θ θ') : IsNearMatrix θ' θ := ExponentialSizeIndexSets.Lil.congr h fun j => by rw [← rk_neg, neg_sub]
theorem IsNearMatrix.trans (h : IsNearMatrix θ θ') (h' : IsNearMatrix θ' θ'') : IsNearMatrix θ θ'' := (ExponentialSizeIndexSets.Lil.add h h').of_le (.of_forall fun j => ⟨Nat.cast_nonneg _, by
  have := rk_add (θ j - θ' j) (θ' j - θ'' j); rw [sub_add_sub_cancel] at this; exact_mod_cast this⟩)
theorem IsNearMatrix.mul {φ φ' : Mat k μ κ} (s : ι.Sim κ) (h' : IsNearMatrix φ φ') (h : IsNearMatrix θ θ') : IsNearMatrix (fun j => φ j * θ j) fun j => φ' j * θ' j := (ExponentialSizeIndexSets.Lil.add (s.isNegligibleSize h') h).of_le (.of_forall fun j => ⟨Nat.cast_nonneg _, by
  have := (rk_add ((φ j - φ' j) * θ j) (φ' j * (θ j - θ' j))).trans (add_le_add (rank_mul_le_left _ _) (rank_mul_le_right _ _))
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] at this; exact_mod_cast this⟩)
theorem IsNearMatrix.kron {c c' : Mat k ν' ν} (h : IsNearMatrix θ θ') (h' : IsNearMatrix c c') :
    IsNearMatrix (ι := ι.mul ν) (κ := κ.mul ν') (fun j => θ j ⊗ₖ c j) fun j => θ' j ⊗ₖ c' j := ((ExponentialSizeIndexSets.Lil.mul h ν).1.add (ExponentialSizeIndexSets.Lil.mul h' ι).2).of_le (.of_forall fun j => ⟨Nat.cast_nonneg _, by
  have e : θ j ⊗ₖ c j - θ' j ⊗ₖ c' j = (θ j - θ' j) ⊗ₖ c j + θ' j ⊗ₖ (c j - c' j) := by ext x y; simp [kroneckerMap]; ring
  have := rk_add ((θ j - θ' j) ⊗ₖ c j) (θ' j ⊗ₖ (c j - c' j))
  rw [← e, rk_kron, rk_kron, mul_comm (θ' j).rank] at this
  exact_mod_cast this.trans (add_le_add (Nat.mul_le_mul_left _ (rank_le_card_width _)) (Nat.mul_le_mul_left _ (rank_le_card_width _)))⟩)
theorem IntegralTripleSystem.Sol.nr {F : Fld} {c : IntegralTripleSystem F κ ι} {f : ∀ j, 𝓞 (F.L j) →+* k j} (h : c.Sol f θ) (h' : c.Sol f θ') : IsNearMatrix θ θ' := ExponentialSizeIndexSets.Lil.iff.2 fun ε hε => by
  filter_upwards [h (ε / 5) (by positivity), h' (ε / 5) (by positivity)] with j a a'
  rw [abs_of_nonneg (Nat.cast_nonneg _)]; have := sol_unique a a'; linarith
end

end PeriodBoundConeSystems
