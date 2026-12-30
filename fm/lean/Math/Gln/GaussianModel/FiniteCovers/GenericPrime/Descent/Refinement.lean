import Gln.GaussianModel.FiniteCovers.GenericPrime.Descent.RandomMarkings
import Gln.GaussianModel.FiniteCovers.GenericPrime.Descent.TruncatedMarks
import Gln.GaussianModel.FiniteCovers.IsolatedValues.RepresentationMarks

noncomputable section
namespace FiniteCoverTheory.Generic.Descent
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives Isolation Entropy MeasureTheory Filter Probes
open Set hiding pair_comm
open scoped BigOperators
variable {Z : Flow} (c : Comb) (n : ℕ) [NeZero n] {z : Z}

abbrev Piece := Fin c.J × Fin n

def start (p : Piece c n) : ℝ := c.ξ p.1 + (p.2 : ℕ) * (c.ℓ / n)

def piece (p : Piece c n) : Set Z := Z.pos ⁻¹' Ioo (start c n p) (start c n p + c.ℓ / n)

instance : Nonempty (Piece c n) :=
  have : Nonempty (Fin c.J) := not_isEmpty_iff.1 fun _ => by have := c.total; simp at this; have := c.two_le; omega
  inferInstance

instance instNeZeroHMulNatOfNatHPow : NeZero (2 * n ^ 9) := ⟨by have := NeZero.pos n; positivity⟩

def pieceOf (z : Z) : Piece c n := Classical.epsilon (z ∈ piece c n ·)

theorem stepwise_pieceOf : Stepwise (pieceOf c n : Z → _) :=
  (Stepwise.pi (f := fun p z => z ∈ piece c n p) fun _ => .pos_mem ..).comp Classical.epsilon

theorem length_pos : 0 < c.ℓ / n := div_pos c.ℓ_pos (mod_cast NeZero.pos n)

variable {c n} {p : Piece c n}

theorem start_mem (p : Piece c n) : c.ξ p.1 ≤ start c n p ∧ start c n p + c.ℓ / n ≤ c.ξ p.1 + c.ℓ := by
  have l := length_pos c n
  have : ((p.2 : ℕ) : ℝ) + 1 ≤ n := mod_cast p.2.2
  exact ⟨le_add_of_nonneg_right (by positivity), by rw [start]; nlinarith [mul_div_cancel₀ c.ℓ (NeZero.ne (n : ℝ))]⟩

theorem mem_of_piece (h : z ∈ piece c n p) : Z.pos z ∈ c.interval p.1 := ⟨(start_mem p).1.trans_lt h.1, h.2.trans_le (start_mem p).2⟩

theorem pieceOf_eq (h : z ∈ piece c n p) : pieceOf c n z = p := by
  have k : z ∈ piece c n (pieceOf c n z) := Classical.epsilon_spec (p := (z ∈ piece c n ·)) ⟨p, h⟩
  have l {p q} (h : z ∈ piece c n p) (k : z ∈ piece c n q) : p.2 ≤ q.2 := by
    have := h.1.trans k.2
    rw [start, start, c.eq_of_mem (mem_of_piece h) (mem_of_piece k)] at this
    exact Nat.le_of_lt_succ (mod_cast (by nlinarith [length_pos c n] : ((p.2 : ℕ) : ℝ) < (q.2 : ℕ) + 1))
  exact Prod.ext (c.eq_of_mem (mem_of_piece k) (mem_of_piece h)) ((l k h).antisymm (l h k))

theorem indicator_piece : (piece c n p).indicator c.profile = (strip (c.h p.1) (start c n p) (c.ℓ / n) : Z → ℝ) :=
  indicator_congr fun _ h => c.profile_eq (mem_of_piece h)

variable (c n)

theorem isPartition_piece : IsPartition (c.profile : Z → ℝ) .univ (piece c n) := by
  refine ⟨fun _ => isOpen_Ioo.preimage (by fun_prop), fun p _ q _ e => disjoint_left.2 fun z h k => e ((pieceOf_eq h).symm.trans (pieceOf_eq k)), ?_⟩
  filter_upwards [ae_all_iff.2 fun p => ae_pos_ne Z (start c n p)] with z ne h
  obtain ⟨i, a, b⟩ := c.exists_of_profile h
  have l := length_pos c n
  have x0 : 0 ≤ (Z.pos z - c.ξ i) / (c.ℓ / n) := div_nonneg (by linarith) l.le
  refine ⟨(i, ⟨_, (Nat.floor_lt x0).2 (by rw [div_lt_iff₀ l, mul_div_cancel₀ _ (NeZero.ne _)]; linarith)⟩), by simp, (ne _).lt_of_le' ?_, ?_⟩ <;> simp only [start]
  · linarith [(le_div_iff₀ l).1 (Nat.floor_le x0)]
  · linarith [(div_lt_iff₀ l).1 (Nat.lt_floor_add_one ((Z.pos z - c.ξ i) / _))]

theorem mass_piece (p) : ∫ z : Z, c.profile z * (if pieceOf c n z = p then 1 else 0) ≤ (n : ℝ)⁻¹ := by
  rw [(isPartition_piece c n).integral_eq c.isOpenProfile.profile.integrable (c := fun q => if q = p then 1 else 0) fun q _ z h _ => by rw [pieceOf_eq h]]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [indicator_piece, Cheapness.mass_strip (length_pos c n), ← mul_div_assoc, ← one_div]
  gcongr; exact c.mass_le_one _

variable {L : Lin} [World L]

theorem carries_bar {ι : Type} [Fintype ι] [DecidableEq ι] (y : L.SubspaceFlag) (i : ι) :
    Carries (2 * n) (fun t : ι → Fin (2 * n ^ 9) => y (threshold n (t i))) (bar n y) := fun f x e => by
  rw [map_bar, pair_bar, e, mul_zero, sub_zero, ← (Lens.apply (A := fun _ => Fin (2 * n ^ 9)) i).uniform]; rfl

variable [Sheaves L] [Places L] [Linear Z] {P : Plane L Z} {y : Z → L.SubspaceFlag} (h : CellIn P.ConstW y)

def coarse (m : Mark P) (h : CellIn P.ConstW m.y) : Family P c.profile c.Thresholds where
  M := c.marking fun _ => m
  m z := bar c.b (m.y z)
  ψ_eq _ := rfl
  const t z := by
    unfold Comb.marking; dsimp only
    apply Finset.inf_induction (p := fun X : L.Sub Unit => P.Const X) P.Const.top fun _ a _ b => P.Const.inf a b
    intros; split_ifs; exacts [(h.isIn z _).1, P.Const.top]
  constW z := (h.isIn z).comp isLat_constW _
  carries {z} k := by
    obtain ⟨i, k⟩ := c.exists_of_profile k
    have : NeZero c.b := ⟨by have := c.two_le; omega⟩
    simp only [c.marking_N k, c.mass_profile]
    intro _ _ _ _ f x e; exact carries_bar c.b (m.y z) i f x e

def fine : Family P c.profile (Piece c n → Fin (2 * n ^ 9)) :=
  have k (z) := (h.isIn z).smul isLat_constW (n / c.b)
  { M t := ⟨c.profile, fun z => ((n / c.b : ℝ) • y z) (threshold n (t (pieceOf c n z))), c.isOpenProfile,
      h.stepwise.map₂ (stepwise_pieceOf c n) fun y p => ((n / c.b : ℝ) • y) (threshold n (t p)), fun z => P.rat_of_const (k z _).1, fun z => (k z _).2⟩
    m z := (c.b / n : ℝ) • bar n ((n / c.b : ℝ) • y z)
    ψ_eq _ := rfl
    const _ z := (k z _).1
    constW z := ((k z).comp isLat_constW _).smul isLat_constW _
    carries {z} _ _ _ _ _ f x e := by
      have := NeZero.ne (n : ℝ)
      rw [Flag.map_smul, pair_smul_right _ _ (by positivity), carries_bar n _ (pieceOf c n z) f x e, c.mass_profile, ← mul_assoc]
      congr 1; field_simp }

theorem d2_fine (l : c.b ≤ n) (z) : d2 ((fine c n h).m z) (clip c.b (y z)) ≤ toleranceBound n := by
  have := NeZero.ne (n : ℝ)
  have := c.b_pos
  rw [show clip c.b (y z) = (c.b / n : ℝ) • clip n ((n / c.b : ℝ) • y z) by
    rw [smul_clip _ (by positivity), Flag.smul_smul _ (by positivity) (by positivity)]; field_simp; simp]
  exact (d2_smul _ _ (by positivity)).trans_le ((mul_le_of_le_one_left (d2_nonneg ..) (div_le_one_of_le₀ (mod_cast l) n.cast_nonneg)).trans
    (d2_bar_clip_le_tol _ (by simp) (NeZero.pos n)))

theorem constW_aut {τ : Aut L} (a : P.Const (Aut.graph τ)) (o : On P.sitesᶜ (Aut.graph τ)) {y : L.SubspaceFlag} (h : y.In P.ConstW) : (τ • y).In P.ConstW :=
  fun t => ⟨In.aut (P := P.Const) (fun t => (h t).1) a t, In.aut (P := On _) (fun t => (h t).2) o t⟩

theorem var_fine_aut {τ : Aut L} (o : On P.sitesᶜ (Aut.graph τ)) (k : CellIn P.ConstW fun z => τ • y z) : (fine c n k).var = (fine c n h).var :=
  Finset.expect_congr rfl fun t _ => Marking.var_smul (γ := τ) o rfl fun z _ => congr($(aut_smul τ (y z) (n / c.b)) _)

theorem nearBdl_fine {r : Z → Z} {K Q : ℝ} {w : ℕ} (cells : HasCells P r K) (s : Stepwise r) (k : 0 ≤ K) {Φ : Z → L.SubspaceFlag} (φ : ∀ z, (Φ z).In P.ConstW)
    (h : CellIn P.ConstW fun z => Φ (r z)) (B : c.Bounded Q) (l : n ≤ Q) (hw : (w : ℝ) ∈ Icc (2 * c.b + 2 : ℝ) Q) (t) :
    NearBoundedHeightSubbundle (Q * Q * (6 * (K + 1) * (Q ^ 2) ^ 4)) 0 (((fine c n h).M t).poly w) := by
  have F := P.fibred (w := w) c.isOpenProfile (by rw [c.mass_profile]; linarith [hw.1])
  have part := isPartition_piece (Z := Z) c n
  have q := B.large
  rw [Marking.poly, (fine c n h).ψ_eq, F.cellwise_eq_inf (Marking.stepwise _) (Marking.inW _) part]
  refine (NearBoundedHeightSubbundle.finsetInf (R := 6 * (K + 1) * (Q ^ 2) ^ 4) (ε := 0) fun p _ => ?_).mono (by simp; gcongr; exact B.J) (by simp)
  have N (z) := (φ z).smul isLat_constW (n / c.b) (threshold n (t p))
  have b := (B.pow two_ne_zero).bounds (w := w) ⟨by linarith [hw.1, c.b_pos], by nlinarith [hw.2]⟩ p.1
  have := start_mem p
  have := length_pos c n
  have := c.ℓ_le_half
  obtain ⟨a, b⟩ := cells.ht_le_pow s k _ N (ξ := start c n p) (ℓ := c.ℓ / n) (w := w) ⟨⟨le_trans (by nlinarith [c.h_pos p.1]) b.1.1, b.1.2⟩, b.2, ⟨by
    rw [sq, mul_inv, div_eq_mul_inv]; gcongr; exacts [c.ℓ_pos.le, B.ℓ, mod_cast NeZero.pos n], by linarith⟩, by
      rw [← Real.le_log_iff_exp_le (by positivity), Real.log_pow]; have := B.abs_le p.1; have := B.one_le_log; grind⟩
  rw [(F.restrict (part.isOpen p)).cellwise_congr (Marking.stepwise _) (Marking.inW _) (s.comp fun z => ((n / c.b : ℝ) • Φ z) (threshold n (t p)))
    (fun z => (N _).2) (.of_forall fun z e => by simp only [fine, pieceOf_eq (mem_of_indicator_ne_zero e)]), indicator_piece]
  exact .of_isBundle_of_height_le a b le_rfl

end FiniteCoverTheory.Generic.Descent
