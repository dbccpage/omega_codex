import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.Representatives

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MvPolynomial Module Vl
open MumfordTateTateForms.N (mx)
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {b : Base} {V : Type} [Fintype V] {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {ι κ μ ν ν' : ExponentialSizeIndexSets b}
  {a a' a'' : MonomialBoxLevel b V} {φ φ' : LaurentMatrixFamily V k κ ι} {θ θ' : Mat k (amb κ a) (amb ι a)}
abbrev MonomialBoxLevel.sd (a : MonomialBoxLevel b V) : BoxSides b (Option V) := ⟨a.s, a.pos, a.small⟩
def RepresentsSeriesMatrix (a : MonomialBoxLevel b V) (φ : LaurentMatrixFamily V k κ ι) (θ : Mat k (amb κ a) (amb ι a)) : Prop := ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), Rep ε (a.s j) (φ j) (θ j)
def LevelSeriesMatrixCondition (a : MonomialBoxLevel b V) (m : ℕ → ℕ) (φ : LaurentMatrixFamily V k κ ι) : Prop := ∃ w : ℕ → ℝ, (amb ι a).Lil (fun j => w j * bv (a.s j)) ∧
  ∀ᶠ j in (b.U : Filter ℕ), ∃ W, IsSmallSubspace (w j) W ∧ MapsOrderModulo (m j) (a.s j none) (φ j) W
abbrev Pole (a : MonomialBoxLevel b V) (φ : LaurentMatrixFamily V k κ ι) := LevelSeriesMatrixCondition a (a.s · none) φ
abbrev Nul (a : MonomialBoxLevel b V) (φ : LaurentMatrixFamily V k κ ι) := LevelSeriesMatrixCondition a 0 φ
theorem levelSize_pos (a : MonomialBoxLevel b V) (j) : 0 < bv (a.s j) := Nat.cast_pos.2 (Finset.prod_pos fun _ _ => a.pos j _)
theorem card_ambient_index (j) : (card ((amb ι a).ι j) : ℝ) = a.s j none * card (ι.ι j) * bv (a.s j) := by rw [card_prod, Nat.cast_mul, card_box]; ring
theorem sim_ambient_of_sim (h : ι.Sim κ) : (amb ι a).Sim (amb κ a) := h.mul (.refl _)
theorem sim_of (h : (ι.mul ν).Sim (κ.mul ν)) : ι.Sim κ := Tendsto.congr (fun j => by
  simp only [card_prod, Nat.cast_mul, ← sub_mul]; exact mul_div_mul_right _ _ (ν.pos j).ne') h
theorem RepresentsSeriesMatrix.iff : RepresentsSeriesMatrix a φ θ ↔ ∃ w u : ℕ → ℝ, (amb ι a).Lil (fun j => w j * bv (a.s j)) ∧ (amb ι a).Lil u ∧
    ∀ᶠ j in (b.U : Filter ℕ), R0 (a.s j) (w j) (u j) (φ j) (θ j) := by
  refine ⟨fun h => ?_, fun ⟨w, u, p, q, h⟩ ε e => ?_⟩
  · obtain ⟨m, t, p⟩ := exists_diag b.U b.le _ fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
    have z : (amb ι a).Lil fun j => 1 / ((m j : ℝ) + 1) * card ((amb ι a).ι j) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp t).congr fun j => (mul_div_cancel_right₀ _ ((amb ι a).pos j).ne').symm
    exact ⟨_, _, z.congr fun j => by rw [card_ambient_index, mul_assoc], z, p.mono fun j p => rep_iff.1 (p _ le_rfl)⟩
  · filter_upwards [h, ExponentialSizeIndexSets.Lil.iff.1 p ε e, ExponentialSizeIndexSets.Lil.iff.1 q ε e] with j h p q
    exact rep_iff.2 (h.le (le_of_mul_le_mul_right (((le_abs_self _).trans p).trans_eq (by rw [card_ambient_index, mul_assoc ε])) (levelSize_pos a j)) ((le_abs_self _).trans q))
theorem LevelSeriesMatrixCondition.of_ge {m d : ℕ → ℕ} (s : ι.Sim κ) (t : Tendsto (fun j => d j / a.n j) b.U (𝓝 0))
    (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ i' i, SeriesOrderGe (a.s j none - m j - d j) (φ j i' i)) : LevelSeriesMatrixCondition a m φ :=
  ⟨_, (sim_ambient_of_sim s).isNegligibleSize (Tendsto.congr (fun j => by
    rw [card_ambient_index, mul_div_mul_right _ _ (levelSize_pos a j).ne', mul_div_mul_right _ _ (κ.pos j).ne']; rfl) t), h.mono fun _ => exists_small_subspace_of_order_ge⟩
theorem LevelSeriesMatrixCondition.of_ge₀ {m : ℕ → ℕ} (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ i' i, SeriesOrderGe (a.s j none - m j) (φ j i' i)) : LevelSeriesMatrixCondition a m φ :=
  ⟨_, ExponentialSizeIndexSets.Lil.zero.congr fun _ => by simp, h.mono fun _ h => exists_small_subspace_of_order_ge (d := 0) (by simpa using h)⟩
namespace RepresentsSeriesMatrix
theorem pole (h : RepresentsSeriesMatrix a φ θ) : Pole a φ := let ⟨w, _, p, _, h⟩ := iff.1 h; ⟨w, p, h.mono fun _ ⟨W, _, a, _, d, _⟩ => ⟨W, a, d⟩⟩
theorem nr (h : RepresentsSeriesMatrix a φ θ) (h' : RepresentsSeriesMatrix a φ θ') : IsNearMatrix θ θ' :=
  let ⟨_, _, p, q, h⟩ := iff.1 h; let ⟨_, _, p', q', h'⟩ := iff.1 h'
  ((q.add q').add (p.add p')).of_le ((h.and h').mono fun _ a => ⟨Nat.cast_nonneg _, (a.1.nr a.2).trans_eq (by ring)⟩)
theorem add (h : RepresentsSeriesMatrix a φ θ) (h' : RepresentsSeriesMatrix a φ' θ') : RepresentsSeriesMatrix a (fun j => φ j + φ' j) fun j => θ j + θ' j :=
  let ⟨_, _, p, q, h⟩ := iff.1 h; let ⟨_, _, p', q', h'⟩ := iff.1 h'
  iff.2 ⟨_, _, (p.add p').congr fun _ => add_mul _ _ _, q.add q', (h.and h').mono fun _ a => a.1.add a.2⟩
theorem eq (h : RepresentsSeriesMatrix a φ θ) (e : ∀ᶠ j in (b.U : Filter ℕ), φ j = φ' j ∧ θ j = θ' j) : RepresentsSeriesMatrix a φ' θ' := fun ε p =>
  ((h ε p).and e).mono fun _ c => c.2.1 ▸ c.2.2 ▸ c.1
theorem congr (h : RepresentsSeriesMatrix a φ θ) (z : Nul a fun j => φ' j - φ j) (n : IsNearMatrix θ θ') : RepresentsSeriesMatrix a φ' θ' :=
  let ⟨w, p, z⟩ := z
  (h.add (iff.2 ⟨w, _, p, n.symm, z.mono fun _ ⟨_, c, d⟩ => .small _ c d⟩)).eq (.of_forall fun _ => ⟨add_sub_cancel _ _, add_sub_cancel _ _⟩)
theorem of_nr (h : RepresentsSeriesMatrix a φ θ) (n : IsNearMatrix θ θ') : RepresentsSeriesMatrix a φ θ' := h.congr (.of_ge₀ (.of_forall fun _ _ _ => by simpa using SeriesOrderGe.zero)) n
theorem mul {χ : LaurentMatrixFamily V k μ κ} {η} (s : ι.Sim κ) (h' : RepresentsSeriesMatrix a χ η) (h : RepresentsSeriesMatrix a φ θ) : RepresentsSeriesMatrix a (fun j => χ j * φ j) fun j => η j * θ j :=
  let ⟨_, _, p, q, h⟩ := iff.1 h; let ⟨_, _, p', q', h'⟩ := iff.1 h'
  iff.2 ⟨_, _, (((sim_ambient_of_sim s).isNegligibleSize p').add p).congr fun _ => add_mul _ _ _, ((sim_ambient_of_sim s).isNegligibleSize q').add q, (h.and h').mono fun _ a => a.2.mul a.1⟩
theorem poly {t : PM k (Option V) κ ι} (h : ∀ ε > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), ∀ i' i v, ((t j i' i).degreeOf (some v) : ℝ) ≤ ε * a.s j (some v)) :
    RepresentsSeriesMatrix a (fun j => (t j).map (pl V _)) fun j => truncatedMulMatrix _ _ (t j) := fun ε e => (h (ε / (card V + 1)) (by positivity)).mono fun j h =>
  rep_iff.2 ((R0.poly (by positivity) (a.pos j) h).le (by positivity) (by
    rw [← mul_assoc]; gcongr; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith))
theorem cst (c : Mat k κ ι) : RepresentsSeriesMatrix a (fun j => (c j).map (cst V _)) fun j => c j ⊗ₖ (1 : Matrix (Box (a.s j)) _ _) :=
  (poly (t := fun j => (c j).map C) fun ε e => .of_forall fun j _ _ _ => by rw [map_apply, degreeOf_C, Nat.cast_zero]; positivity).eq
    (.of_forall fun _ => ⟨Matrix.ext fun _ _ => polynomialSeries_C _, mulCoeffMatrix_map_C _⟩)
theorem one : RepresentsSeriesMatrix a (fun _ => 1 : LaurentMatrixFamily V k ι ι) fun _ => 1 := (cst fun _ => 1).eq (.of_forall fun _ => ⟨by simp, one_kronecker_one⟩)
theorem kron (h : RepresentsSeriesMatrix a φ θ) (ν : ExponentialSizeIndexSets b) : RepresentsSeriesMatrix a (ι := ι.mul ν) (κ := κ.mul ν) (fun j => φ j ⊗ₖ (1 : Matrix (ν.ι j) _ _)) fun j => bk fun _ => θ j :=
  let ⟨_, _, p, q, h⟩ := iff.1 h
  have s : (amb (ι.mul ν) a).Sim ((amb ι a).mul ν) := .of_eq (.of_forall fun _ => by simp only [card_prod]; ring)
  (iff.2 ⟨_, _, (s.isNegligibleSize (p.mul ν).1).congr fun _ => by simp; ring, (s.isNegligibleSize (q.mul ν).1).congr fun _ => by simp; ring,
    h.mono fun _ h => .bd fun _ => h⟩).eq (.of_forall fun _ => ⟨by ext1; simp [blockDiagonal_apply, one_apply], rfl⟩)
variable {χ : LaurentMatrixFamily V k ι κ} (h : RepresentsSeriesMatrix a φ θ) (s : ι.Sim κ) (i : ∀ᶠ j in (b.U : Filter ℕ), χ j * φ j = 1) (p : Pole a χ)
include h s i p
theorem qi : IsQuasiIsomorphism₂ θ :=
  let ⟨_, _, p', q, h⟩ := iff.1 h; let ⟨_, p, z⟩ := p
  IsQuasiIsomorphism₂.iff.2 ⟨sim_ambient_of_sim s, (q.add (((sim_ambient_of_sim s).isNegligibleSize p).add p')).of_le ((h.and (i.and z)).mono fun j ⟨h, i, _, c, d⟩ =>
    ⟨sub_nonneg.2 (rk_le θ j).1, (h.rank i c d).trans_eq (by ring)⟩)⟩
theorem inv {η : Mat k (amb ι a) (amb κ a)} (n : IsNearMatrix (fun _ => 1) fun j => θ j * η j) : RepresentsSeriesMatrix a χ η :=
  let ⟨_, _, p', q, h⟩ := iff.1 h; let ⟨_, p, z⟩ := p
  iff.2 ⟨_, _, (p.add ((sim_ambient_of_sim s.symm).isNegligibleSize p')).congr fun _ => add_mul _ _ _, ((sim_ambient_of_sim s.symm).isNegligibleSize q).add n,
    (h.and (i.and z)).mono fun _ ⟨h, i, _, c, d⟩ => h.inv i c d fun x z => by
      rwa [sub_mulVec, one_mulVec, sub_eq_zero, ← mulVec_mulVec, eq_comm] at z⟩
end RepresentsSeriesMatrix
theorem LaurentMatrixAdmissible.spec (h : LaurentMatrixAdmissible a φ) : Reps a φ (epsilon (Reps a φ)) := epsilon_spec h
theorem LaurentMatrixAdmissible.sim (h : LaurentMatrixAdmissible a φ) : ι.Sim κ := sim_of h.spec.1.sim
theorem RepresentsSeriesMatrix.admissible_iff_of_represents (h : RepresentsSeriesMatrix a φ θ) : LaurentMatrixAdmissible a φ ↔ IsQuasiIsomorphism₂ θ := ⟨fun ⟨_, q, r⟩ => q.nr (RepresentsSeriesMatrix.nr r h), fun q => ⟨θ, q, h⟩⟩
theorem LaurentMatrixAdmissible.pole (h : LaurentMatrixAdmissible a φ) : Pole a φ := RepresentsSeriesMatrix.pole h.spec.2
theorem LaurentMatrixAdmissible.one : LaurentMatrixAdmissible a (fun _ => 1 : LaurentMatrixFamily V k ι ι) := ⟨_, .one, RepresentsSeriesMatrix.one⟩
theorem LaurentMatrixAdmissible.mul {χ : LaurentMatrixFamily V k μ κ} (h' : LaurentMatrixAdmissible a χ) (h : LaurentMatrixAdmissible a φ) : LaurentMatrixAdmissible a fun j => χ j * φ j := ⟨_, h'.spec.1.mul h.spec.1, RepresentsSeriesMatrix.mul h.sim h'.spec.2 h.spec.2⟩
theorem LaurentMatrixAdmissible.congr (h : LaurentMatrixAdmissible a φ) (z : Nul a fun j => φ' j - φ j) : LaurentMatrixAdmissible a φ' := ⟨_, h.spec.1, RepresentsSeriesMatrix.congr h.spec.2 z (.of_eq (.of_forall fun _ => rfl))⟩
theorem null_sub_of_eventually_eq (e : ∀ᶠ j in (b.U : Filter ℕ), φ j = φ' j) : Nul a fun j => φ' j - φ j := .of_ge₀ (e.mono fun _ e _ _ => by simpa [e] using SeriesOrderGe.zero)
theorem LaurentMatrixAdmissible.cst {c : Mat k κ ι} (h : IsQuasiIsomorphism₂ c) : LaurentMatrixAdmissible a fun j => (c j).map (cst V _) := ⟨_, h.kron .one, RepresentsSeriesMatrix.cst c⟩
theorem LaurentMatrixAdmissible.inv {χ : LaurentMatrixFamily V k ι κ} (h : LaurentMatrixAdmissible a φ) (i : ∀ᶠ j in (b.U : Filter ℕ), χ j * φ j = 1) (p : Pole a χ) : LaurentMatrixAdmissible a χ :=
  let ⟨η, q, _, n⟩ := h.spec.1.inv; ⟨η, q, RepresentsSeriesMatrix.inv h.spec.2 h.sim i p n⟩
theorem functionMatrix_mul {R α β γ : Type} [CommRing R] [Fintype β] (f : β → γ) (g : α → β) : mx R f * mx R g = mx R (f ∘ g) := by
  ext; simp [mx, mul_apply]
theorem functionMatrix_kronecker {R α β γ : Type} [CommRing R] [DecidableEq γ] (f : α → β) : mx R f ⊗ₖ (1 : Matrix γ γ R) = mx R (Prod.map f id) := by
  ext x y; simp [mx, one_apply, Prod.ext_iff, ite_and]; split_ifs <;> rfl
theorem functionMatrix_id₂ {R α : Type} [CommRing R] [DecidableEq α] : mx R (fun a : α => a) = 1 := by ext; simp [mx, one_apply]
theorem mul_functionMatrix {R α β γ : Type} [CommRing R] [Fintype β] (t : Matrix γ β R) (g : α → β) : t * mx R g = t.submatrix id g := by
  ext; simp [mx, mul_apply]
theorem permMatrix_mul_eq_submatrix {R α β γ : Type} [CommRing R] [Fintype β] (e : β ≃ γ) (t : Matrix β α R) : mx R e * t = t.submatrix e.symm id := by
  ext; simp [mx, mul_apply, ← e.symm_apply_eq]
def sw (α β γ : Type) : (α × β) × γ ≃ (α × γ) × β := ⟨fun x => ((x.1.1, x.2), x.1.2), fun x => ((x.1.1, x.2), x.1.2), fun _ => rfl, fun _ => rfl⟩
theorem quasiIso_swap₂ : IsQuasiIsomorphism₂ (swM k ι ν μ) := IsQuasiIsomorphism₂.equiv (ι := (ι.mul ν).mul μ) (κ := (ι.mul μ).mul ν) fun _ => sw _ _ _
theorem block_const_mul_swap (j) : bk (fun _ => θ j) * swM k ι a.ix ν j = swM k κ a.ix ν j * θ j ⊗ₖ (1 : Matrix (ν.ι j) _ _) :=
  (mul_functionMatrix _ _).trans (Eq.trans (by ext; simp [bk, sw, one_apply]) (permMatrix_mul_eq_submatrix (sw _ _ _) _).symm)
theorem quasiIso_block (h : IsQuasiIsomorphism₂ θ) : IsQuasiIsomorphism₂ (ι := amb (ι.mul ν) a) (κ := amb (κ.mul ν) a) fun j => bk fun _ => θ j :=
  (IsQuasiIsomorphism₂.of_mul ((quasiIso_swap₂.mul (h.kron .one)).nr (.of_eq (.of_forall fun j => (block_const_mul_swap j).symm))) (quasiIso_swap₂ (k := k)).sim).1
theorem LaurentMatrixAdmissible.kron (h : LaurentMatrixAdmissible a φ) (ν : ExponentialSizeIndexSets b) : LaurentMatrixAdmissible a (ι := ι.mul ν) (κ := κ.mul ν) fun j => φ j ⊗ₖ (1 : Matrix (ν.ι j) _ _) :=
  ⟨_, quasiIso_block h.spec.1, RepresentsSeriesMatrix.kron h.spec.2 ν⟩
def Den (a : MonomialBoxLevel b V) (D : ∀ j, MvPolynomial (Option V) (k j)) : Prop := (∀ᶠ j in (b.U : Filter ℕ), D j ≠ 0) ∧
  ∀ ε > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), ∀ v, ((D j).degreeOf v : ℝ) ≤ ε * a.s j v
abbrev scale₃ (ι : ExponentialSizeIndexSets b) {R : ℕ → Type} [∀ j, Zero (R j)] (f : ∀ j, R j) : Mat R ι ι := fun j => diagonal fun _ => f j
section
variable {D : ∀ j, MvPolynomial (Option V) (k j)} (h : Den a D)
include h
theorem Den.sm : a.sd.HasLittleODegrees (scale₃ ι D) := fun ε e => (h.2 ε e).mono fun j h i' i v => by
  rw [scale₃, diagonal_apply]; split_ifs; exacts [h v, by rw [degreeOf_zero, Nat.cast_zero]; positivity]
theorem Den.rp : RepresentsSeriesMatrix a (scale₃ ι fun j => pl V _ (D j)) fun j => truncatedMulMatrix _ _ (scale₃ ι D j) :=
  (RepresentsSeriesMatrix.poly fun ε e => (h.sm ε e).mono fun _ h _ _ _ => h _ _ _).eq (.of_forall fun _ => ⟨diagonal_map (map_zero _), rfl⟩)
theorem Den.pole : Pole a (scale₃ ι fun j => (pl V _ (D j))⁻¹) := .of_ge (d := fun j => (D j).degreeOf none) (.refl _)
  (Metric.tendsto_nhds.2 fun ε e => (h.2 (ε / 2) (by positivity)).mono fun j h => by
    have p : 0 < a.n j := Nat.cast_pos.2 (a.pos j none)
    rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity), div_lt_iff₀ p]; exact (h none).trans_lt (mul_lt_mul_of_pos_right (half_lt_self e) p))
  (h.1.mono fun j n i' i => by rw [scale₃, diagonal_apply]; split_ifs; exacts [(polynomialSeries_ne_zero_and_orderGe_inv n).2.le (by simp), .zero])
theorem Den.left : ∀ᶠ j in (b.U : Filter ℕ), scale₃ ι (fun j => (pl V _ (D j))⁻¹) j * scale₃ ι (fun j => pl V _ (D j)) j = 1 :=
  h.1.mono fun j n => by simp [inv_mul_cancel₀ (polynomialSeries_ne_zero_and_orderGe_inv n).1]
theorem Den.qi : IsQuasiIsomorphism₂ (ι := amb ι a) (κ := amb ι a) fun j => truncatedMulMatrix _ _ (scale₃ ι D j) := h.rp.qi (.refl _) h.left h.pole
theorem Den.ok : LaurentMatrixAdmissible a (scale₃ ι fun j => pl V _ (D j)) ∧ LaurentMatrixAdmissible a (scale₃ ι fun j => (pl V _ (D j))⁻¹) :=
  ⟨h.rp.admissible_iff_of_represents.2 h.qi, (h.rp.admissible_iff_of_represents.2 h.qi).inv h.left h.pole⟩
theorem Den.admissible_polynomial_smul_iff : (LaurentMatrixAdmissible a fun j => pl V _ (D j) • φ j) ↔ LaurentMatrixAdmissible a φ :=
  ⟨fun o => (h.ok.2.mul o).congr (null_sub_of_eventually_eq (h.1.mono fun j n => by ext1; simp [inv_mul_cancel_left₀ (polynomialSeries_ne_zero_and_orderGe_inv n).1])),
    fun o => (h.ok.1.mul o).congr (null_sub_of_eventually_eq (.of_forall fun j => by ext1; simp))⟩
end
variable (S : Sys W b k)
theorem op_congr {θ θ' : Mat k κ ι} (h : IsQuasiIsomorphism₂ θ) (e : ∀ᶠ j in (b.U : Filter ℕ), θ j = θ' j) : S.op θ' = S.op θ := S.op_nr _ _ h (.of_eq e)
theorem op_comm {κ' : ExponentialSizeIndexSets b} {A : Mat k μ κ} {B : Mat k κ ι} {A' : Mat k μ κ'} {B' : Mat k κ' ι} (p : IsQuasiIsomorphism₂ A) (q : IsQuasiIsomorphism₂ B) (p' : IsQuasiIsomorphism₂ A') (q' : IsQuasiIsomorphism₂ B')
    (n : IsNearMatrix (fun j => A j * B j) fun j => A' j * B' j) (x) : S.op A (S.op B x) = S.op A' (S.op B' x) := by
  rw [← S.op_mul _ _ p q, ← S.op_mul _ _ p' q', S.op_nr _ _ (p.mul q) n]
theorem op_bij {θ : Mat k κ ι} (h : IsQuasiIsomorphism₂ θ) : Function.Bijective (S.op θ) := let ⟨η, q, _, n⟩ := h.inv
  ⟨(S.op_iso θ h).1.injective, fun y => ⟨S.op η y, by rw [← S.op_mul _ _ h q, S.op_nr _ _ .one n, S.op_one]⟩⟩
theorem inv_eq {f : S.X ι → S.X κ} (h : f.Bijective) {x y} : inv S f y = x ↔ y = f x :=
  ⟨fun e => e ▸ (@Function.rightInverse_invFun _ _ ⟨0⟩ _ h.2 y).symm, fun e => e ▸ @Function.leftInverse_invFun _ _ ⟨0⟩ _ h.1 x⟩
theorem mv_eq (h : RepresentsSeriesMatrix a φ θ) (q : IsQuasiIsomorphism₂ θ) : mv S a φ = S.op θ := S.op_nr _ _ q (h.nr (h.admissible_iff_of_represents.2 q).spec.2)
theorem mv_iso (h : LaurentMatrixAdmissible a φ) : Iso (mv S a φ) := S.op_iso _ h.spec.1
theorem mv_bij (h : LaurentMatrixAdmissible a φ) : Function.Bijective (mv S a φ) := op_bij S h.spec.1
theorem mv_one (x : S.X (amb ι a)) : mv S a (fun _ => 1) x = x := by rw [mv_eq S .one .one, S.op_one]
theorem mv_mul {χ : LaurentMatrixFamily V k μ κ} (h' : LaurentMatrixAdmissible a χ) (h : LaurentMatrixAdmissible a φ) (x) : mv S a (fun j => χ j * φ j) x = mv S a χ (mv S a φ x) := by
  rw [mv_eq S (.mul h.sim h'.spec.2 h.spec.2) (h'.spec.1.mul h.spec.1)]; exact S.op_mul _ _ h'.spec.1 h.spec.1 x
theorem mv_congr (h : LaurentMatrixAdmissible a φ) (z : Nul a fun j => φ' j - φ j) : mv S a φ' = mv S a φ :=
  mv_eq S (RepresentsSeriesMatrix.congr h.spec.2 z (.of_eq (.of_forall fun _ => rfl))) h.spec.1
theorem mv_comm {κ' : ExponentialSizeIndexSets b} {A : LaurentMatrixFamily V k μ κ} {B : LaurentMatrixFamily V k κ ι} {A' : LaurentMatrixFamily V k μ κ'} {B' : LaurentMatrixFamily V k κ' ι} (p : LaurentMatrixAdmissible a A) (q : LaurentMatrixAdmissible a B) (p' : LaurentMatrixAdmissible a A') (q' : LaurentMatrixAdmissible a B')
    (e : ∀ᶠ j in (b.U : Filter ℕ), A j * B j = A' j * B' j) (x) : mv S a A (mv S a B x) = mv S a A' (mv S a B' x) := by
  rw [← mv_mul S p q, ← mv_mul S p' q', mv_congr S (p.mul q) (null_sub_of_eventually_eq e)]
theorem mv_cst {c : Mat k κ ι} (h : IsQuasiIsomorphism₂ c) : mv S a (fun j => (c j).map (cst V _)) = S.op fun j => c j ⊗ₖ (1 : Matrix (Box (a.s j)) _ _) :=
  mv_eq S (.cst c) (h.kron .one)
theorem move_indexMatrix (e : ∀ j, ι.ι j ≃ κ.ι j) : LaurentMatrixAdmissible a (k := k) (fun j => mx _ (e j)) ∧
    mv S a (fun j => mx _ (e j)) = S.op (ι := amb ι a) (κ := amb κ a) fun j => mx _ fun y => (e j y.1, y.2) := by
  have z : ∀ j, (mx (k j) (e j)).map (cst V _) = mx _ (e j) := fun j => by ext1; simp [mx, apply_ite (cst V _)]
  have p := LaurentMatrixAdmissible.cst (a := a) (IsQuasiIsomorphism₂.equiv (k := k) e); have q := mv_cst (a := a) S (IsQuasiIsomorphism₂.equiv e)
  simp only [z, functionMatrix_kronecker] at p q; exact ⟨p, q⟩
theorem move_rename₂ (h : LaurentMatrixAdmissible a φ) (g x) : S.ren g (mv S a φ x) = mv S a φ (S.ren g x) := S.rename_operator_comm g _ h.spec.1 x
theorem mv_rat {D} {t : PM k (Option V) κ ι} (d : Den a D) (z : Nul a fun j => pl V _ (D j) • φ j - (t j).map (pl V _))
    (h : ∀ ε > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), ∀ i' i v, ((t j i' i).degreeOf (some v) : ℝ) ≤ ε * a.s j (some v)) :
    (LaurentMatrixAdmissible a φ ↔ IsQuasiIsomorphism₂ (ι := amb ι a) (κ := amb κ a) fun j => truncatedMulMatrix _ _ (t j)) ∧ (LaurentMatrixAdmissible a φ → ∀ x,
      S.op (fun j => truncatedMulMatrix _ _ (scale₃ κ D j)) (mv S a φ x) = S.op (κ := amb κ a) (fun j => truncatedMulMatrix _ _ (t j)) x) := by
  have r := (RepresentsSeriesMatrix.poly h).congr z (.of_eq (.of_forall fun _ => rfl))
  refine ⟨d.admissible_polynomial_smul_iff.symm.trans r.admissible_iff_of_represents, fun o x => ?_⟩
  rw [← mv_eq S d.rp d.qi, ← mv_mul S d.ok.1 o, ← mv_eq S r (r.admissible_iff_of_represents.1 (d.admissible_polynomial_smul_iff.2 o))]
  exact congrArg (mv S a · x) (funext fun j => by ext1; simp)
section
variable {P : LaurentMatrixFamily V k μ κ} {Q : LaurentMatrixFamily V k μ ι} (p : LaurentMatrixAdmissible a P)
include p
theorem leftQuotient_eq {x y} : gate S a P Q x = y ↔ mv S a Q x = mv S a P y := inv_eq S (mv_bij S p)
theorem move_leftQuotient (x) : mv S a P (gate S a P Q x) = mv S a Q x := ((leftQuotient_eq S p).1 rfl).symm
theorem leftQuotient_move (h : LaurentMatrixAdmissible a φ) (z : Nul a fun j => Q j - P j * φ j) : gate S a P Q = mv S a φ :=
  funext fun x => (leftQuotient_eq S p).2 (by rw [mv_congr S (p.mul h) z, mv_mul S p h])
theorem operator_eq_of_left_inverse {P' : LaurentMatrixFamily V k κ μ} (q : LaurentMatrixAdmissible a Q) (i : ∀ᶠ j in (b.U : Filter ℕ), P' j * P j = 1) (o : Pole a P') :
    gate S a P Q = mv S a fun j => P' j * Q j := funext fun x => by
  rw [mv_mul S (p.inv i o) q, ← move_leftQuotient S p, mv_comm S (p.inv i o) p .one .one (i.mono fun _ i => by rw [i, one_mul]), mv_one, mv_one]
theorem leftQuotient_operator (q : LaurentMatrixAdmissible a Q) : ∃ θ, IsQuasiIsomorphism₂ θ ∧ gate S a P Q = S.op θ := let ⟨η, r, _, n⟩ := p.spec.1.inv
  ⟨_, r.mul q.spec.1, funext fun x => (leftQuotient_eq S p).2 (by
    rw [S.op_mul _ _ r q.spec.1, mv, mv, ← S.op_mul _ _ p.spec.1 r, S.op_nr _ _ .one n, S.op_one])⟩
theorem leftQuotient_iso (q : LaurentMatrixAdmissible a Q) : Iso (gate S a P Q) ∧ Function.Bijective (gate S a P Q) ∧ ∀ g x, S.ren g (gate S a P Q x) = gate S a P Q (S.ren g x) :=
  let ⟨θ, r, e⟩ := leftQuotient_operator S p q; e ▸ ⟨S.op_iso θ r, op_bij S r, fun g => S.rename_operator_comm g θ r⟩
end

end JetModuleSystems.S
