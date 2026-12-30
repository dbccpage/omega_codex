import Gln.GaussianModel.AllRanks.ThetaLift.SingularConstantTerms
import Gln.GaussianModel.AllRanks.ThetaLift.TwoVariableTestFunctions

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Edge
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open MeasureTheory hiding integral
open RamanujanBound.Cusp.Bounded (Grows spread)
open Module (finrank)
open scoped ENNReal Classical
variable {n : ℕ} {E ι κ R : Type} [Field E] [NumberField E] [Fintype ι] [Fintype κ] {Φ : (ι → Adele E) → (κ → Adele E) → ℂ}

def Rapid₂ (Φ : (ι → Adele E) → (κ → Adele E) → ℂ) : Prop := Rapid fun z : ι ⊕ κ → Adele E => Φ (z ∘ .inl) (z ∘ .inr)

def Bruhat₂ (Φ : (ι → Adele E) → (κ → Adele E) → ℂ) : Prop := Bruhat fun z : ι ⊕ κ → Adele E => Φ (z ∘ .inl) (z ∘ .inr)

theorem Rapid₂.swap (r : Rapid₂ Φ) : Rapid₂ fun y x => Φ x y := rapid_comp r (fun z i => z i.swap) (by fun_prop) Sum.swap (by simp)

theorem Bruhat₂.swap (b : Bruhat₂ Φ) : Bruhat₂ fun y x => Φ x y := bruhat_reindex b (.sumComm ..)

theorem Rapid₂.exists_bound (r : Rapid₂ Φ) : ∃ A, Rapid A ∧ ∀ x η, ‖transform (Φ x) η‖ ≤ ‖A x‖ :=
  ⟨_, rapid_integral (Rapid.of_le r (Complex.continuous_ofReal.comp' r.1.norm) zero_le_one (by simp)), fun x η => (norm_integral_le_integral_norm _).trans (by
    simpa only [norm_mul, Circle.norm_coe, mul_one, integral_complex_ofReal, Complex.norm_real, Sum.elim_comp_inl, Sum.elim_comp_inr] using Real.le_norm_self _)⟩

theorem Bruhat₂.part (b : Bruhat₂ Φ) : Rapid₂ fun x => transform (Φ x) := by
  obtain ⟨A, r, p⟩ := Rapid₂.exists_bound b.1
  obtain ⟨B, s, q⟩ := (Rapid₂.swap (Φ := fun ξ η => transform (fun z => Φ (z ∘ .inl) (z ∘ .inr)) (Sum.elim ξ η)) (by simpa only [Rapid₂, Sum.elim_comp_inl_inr] using b.2)).exists_bound
  have le (x η) : ‖transform (Φ x) η‖ ^ 2 ≤ ‖A x * B η‖ := by
    have c : Bruhat fun x => transform (Φ x) η := by simpa [transform] using bruhat_integral (Bruhat.modulate b (Sum.elim 0 (-η)))
    rw [sq, norm_mul]; gcongr
    exacts [p x η, by simpa only [transform_elim b.1, Sum.elim_comp_inl, Sum.elim_comp_inr, c.inversion, neg_neg] using q η (-x)]
  obtain ⟨-, ⟨N, ne, u⟩, v⟩ := rapid_mul r s
  refine ⟨?_, ⟨N, ne, fun z h => u z (norm_pos_iff.1 ((pow_pos (norm_pos_iff.2 h) 2).trans_le (le ..)))⟩, fun k => ?_⟩
  · obtain ⟨b', i, l⟩ := rapid_dominated b.1
    have c : Continuous fun p : (ι ⊕ κ → Adele E) × (κ → Adele E) => Φ (p.1 ∘ .inl) p.2 * psi (-(p.1 ∘ .inr ⬝ᵥ p.2)) :=
      (b.1.1.comp (f := fun p : (ι ⊕ κ → Adele E) × (κ → Adele E) => Sum.elim (p.1 ∘ .inl) p.2)
        (continuous_pi (Sum.rec (fun i => (continuous_apply (Sum.inl i)).fst') fun i => (continuous_apply i).snd'))).mul (by fun_prop)
    exact continuous_of_dominated (fun z => (c.comp (.prodMk_right z)).aestronglyMeasurable)
      (fun z => .of_forall fun y => by rw [norm_mul, Circle.norm_coe, mul_one]; exact l _ y) i (.of_forall fun y => c.comp (.prodMk_left y))
  · obtain ⟨C, v⟩ := v (k * 2)
    exact ⟨√C, fun z => Real.le_sqrt_of_sq_le (by grw [mul_pow, ← pow_mul, le, v])⟩

theorem Rapid₂.exists_sum (r : Rapid₂ Φ) : ∃ A, Rapid A ∧ ∀ x, ∑' v, ‖Φ x (rat v)‖ₑ = ‖A x‖ₑ := by
  obtain ⟨N, ne, h⟩ := rapid_split r
  have key (k) : ∃ b, Summable b ∧ 0 ≤ b ∧ ∀ v x, ‖(‖Φ x (rat v)‖ : ℂ)‖ ≤ b v * ∏ i, envelope N k (x i) :=
    have ⟨b, _, s, p, l⟩ := h k; ⟨_, s, fun _ => p _, fun v x => by simpa using l x (rat v)⟩
  obtain ⟨b, s, p, l⟩ := key 0
  replace l (v x) := (l v x).trans (mul_le_of_le_one_right (p v) (prod_envelope_le_one x))
  refine ⟨fun x => ∑' v, ‖Φ x (rat v)‖, .of_envelope (continuous_tsum (fun v => Complex.continuous_ofReal.comp (r.1.comp (f := (Sum.elim · (rat v)))
    (continuous_pi (Sum.rec continuous_apply fun _ => continuous_const))).norm) s l |>.congr fun _ => by simp [Complex.ofReal_tsum]) ne fun k => ?_,
    fun x => by simpa [Complex.ofReal_tsum, ← ofReal_norm] using tsum_enorm_eq (fun _ => norm_nonneg _) (s.of_norm_bounded (l · x)).hasSum⟩
  obtain ⟨b, s, p, l⟩ := key k
  exact ⟨_, tsum_nonneg p, fun x => by simpa only [Complex.ofReal_tsum] using tsum_of_norm_bounded (s.hasSum.mul_right _) (l · x)⟩

theorem Rapid₂.exists_mass {G : Mat n n E → (Fin n → Adele E) → ℂ} (r : Rapid₂ fun y : Fin n × Fin n → Adele E => G (of y.curry)) : ∃ Ψ : Mat n n E → ℂ, IsRapid Ψ ∧
    ∀ g h : GA n E, ∑' (v) (t : Matrix (Fin n) (Fin n) E), ‖G (g⁻¹.1 * rationalMatrix t * h.1) (rat v)‖ₑ = ‖Ψ 0‖ₑ + mass Ψ g h := by
  obtain ⟨A, s, e⟩ := r.exists_sum
  refine ⟨fun X => A fun p => X p.1 p.2, s, fun g h => ?_⟩
  have e (X : Mat n n E) : ∑' v, ‖G X (rat v)‖ₑ = ‖A fun p => X p.1 p.2‖ₑ := e fun p => X p.1 p.2
  rw [ENNReal.tsum_comm, ENNReal.tsum_eq_add_tsum_ite 0]; simp only [e, mass, rationalMatrix_zero, mul_zero, zero_mul]

def join (X : Matrix (Fin n) (Fin n) R) (v : Fin n → R) : Matrix (Fin n) (Fin (n + 1)) R := of fun a => Fin.snoc (X a) (v a)

def block [One R] (A : Matrix (Fin n) (Fin n) R) (b c : Fin n → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R := of (Fin.snoc (fun a => Fin.snoc (A a) (b a)) (Fin.snoc c 1))

section
variable [CommRing R] (A B X : Matrix (Fin n) (Fin n) R) (a b c d v : Fin n → R)

theorem join_mul : join X v * block A b c = join (X * A + vecMulVec v c) (v + X *ᵥ b) := Matrix.ext fun i j => by
  cases j using Fin.lastCases <;> simp [join, block, Matrix.mul_apply, Fin.sum_univ_castSucc, vecMulVec, mulVec, dotProduct, add_comm]

theorem block_mul (z : b ⬝ᵥ c = 0) : block A a b * block B c d = block (A * B + vecMulVec a d) (A *ᵥ c + a) (b ᵥ* B + d) := Matrix.ext fun i j => by
  rw [dotProduct] at z
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [block, Matrix.mul_apply, Fin.sum_univ_castSucc, vecMulVec, mulVec, vecMul, dotProduct, z]

theorem block_one : block (1 : Matrix (Fin n) (Fin n) R) 0 0 = 1 := Matrix.ext fun i j => by
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [block, one_apply, eq_comm (a := Fin.last n)]

def parabolic (i : Bool) (x : Fin n → R) (h : GL (Fin n) R) : GL (Fin (n + 1)) R :=
  bif i then ⟨block h.1 x 0, block h⁻¹.1 (-(h⁻¹.1 *ᵥ x)) 0, by simp [block_mul, mulVec_neg, block_one], by simp [block_mul, block_one]⟩
  else ⟨block h.1 0 (x ᵥ* h.1), block h⁻¹.1 0 (-x), by simp [block_mul, block_one], by simp [block_mul, neg_vecMul, block_one]⟩

theorem val_parabolic_true (x : Fin n → R) (h) : (parabolic true x h).1 = block h.1 x 0 := rfl

theorem val_parabolic_false (x : Fin n → R) (h) : (parabolic false x h).1 = block h.1 0 (x ᵥ* h.1) := rfl

theorem det_parabolic (i) (x : Fin n → R) (h) : (parabolic i x h).det = h.det := Units.ext <| by
  cases i
  · rw [GeneralLinearGroup.val_det_apply, det_succ_column _ (.last n)]; simp [val_parabolic_false, block, Fin.sum_univ_castSucc, submatrix]; rfl
  · rw [GeneralLinearGroup.val_det_apply, det_succ_row _ (.last n)]; simp [val_parabolic_true, block, Fin.sum_univ_castSucc, submatrix]; rfl

theorem continuous_parabolic [TopologicalSpace R] [IsTopologicalRing R] (i) : Continuous fun p : (Fin n → R) × GL (Fin n) R => parabolic i p.1 p.2 := by
  have key {A : (Fin n → R) × GL (Fin n) R → Matrix (Fin n) (Fin n) R} {b c} (u : Continuous A) (v : Continuous b) (w : Continuous c) :
      Continuous fun p => block (A p) (b p) (c p) := continuous_matrix fun i j => by
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp only [block, of_apply, Fin.snoc_last, Fin.snoc_castSucc] <;> fun_prop
  cases i <;> refine Units.continuous_iff.2 ⟨key ?_ ?_ ?_, key ?_ ?_ ?_⟩ <;> fun_prop

end

def face (i : Bool) (F : Mat n (n + 1) E → ℂ) (X : Mat n n E) : ℂ := if i then ∫ v, F (join X v) else F (join X 0)

variable {F : Mat n (n + 1) E → ℂ} {φ : GA n E → ℂ}

theorem IsBruhat.join (b : IsBruhat F) : Bruhat₂ fun (y : Fin n × Fin n → Adele E) v => F (join (of y.curry) v) := by
  rw [Bruhat₂]
  convert bruhat_reindex (κ := Fin n × Fin n ⊕ Fin n) b ⟨fun p => Edge.join (of fun i j => .inl (i, j)) .inr p.1 p.2, Sum.elim (fun p => (p.1, p.2.castSucc)) (·, .last n),
    fun ⟨i, j⟩ => by cases j using Fin.lastCases <;> simp [Edge.join], by rintro (_ | _) <;> simp [Edge.join]⟩ using 3
  exact Matrix.ext fun i j => by cases j using Fin.lastCases <;> simp [Edge.join]

theorem IsBruhat.face (b : IsBruhat F) (i) : IsBruhat (face i F) := by cases i; exacts [bruhat_slice b.join 0, bruhat_integral b.join]

theorem IsRapid.hasSum_join (r : IsRapid F) (g) : HasSum (fun p : (Fin n → E) × Matrix (Fin n) (Fin n) E => F (join (rationalMatrix p.2) (rat p.1) * g.1)) (theta F 1 g) := by
  let e : (Fin n → E) × Matrix (Fin n) (Fin n) E ≃ Matrix (Fin n) (Fin (n + 1)) E := ⟨fun p => join p.2 p.1, fun t => (fun i => t i (.last n), fun i j => t i j.castSucc),
    fun p => by simp [join], fun t => Matrix.ext fun i j => by cases j using Fin.lastCases <;> simp [join]⟩
  have this (p) : rationalMatrix (e p) = join (rationalMatrix p.2) (rat p.1) := Matrix.ext fun i j => by cases j using Fin.lastCases <;> simp [e, join, rationalMatrix_apply]
  simpa only [theta, inv_one, Units.val_one, Matrix.one_mul, Function.comp_def, this] using e.hasSum_iff.2 (r.right g).summable.hasSum

theorem pairs_series {X : Type} [Countable X] {a : (Fin n → E) → X → GA n E → ℂ} (w : (Fin n → E) → X → Fin n → E) {Θ : (Fin n → Adele E) → GA n E → ℂ} {z}
    (top : ∀ h, ∑' (v) (t), ‖a v t h‖ₑ ≠ ⊤) (fin : ∫⁻ h, ‖φ h‖ₑ * ∑' (v) (t), ‖a v t h‖ₑ ∂vol n E < ⊤)
    (e : ∀ x h z, HasSum (fun p : _ × X => a p.1 p.2 h * psi (rat (w p.1 p.2) ⬝ᵥ x)) z → Θ x h = z) (p : Pairs φ (fun h => ∑' t : {t | w 0 t = 0}, a 0 t h) z)
    (q : ∀ v ≠ 0, Pairs φ (fun h => ∑' t : {t | w v t = 0}, a v t h) 0) : Pairs φ (fun h => ∫ x, Θ x h ∂cell E (Fin n)) z := by
  have all (v) : Pairs φ (fun h => ∑' t : {t | w v t = 0}, a v t h) (if v = 0 then z else 0) := by split_ifs with o; exacts [o ▸ p, q v o]
  have le (h) : ∑' v, ‖φ h * ∑' t : {t | w v t = 0}, a v t h‖ₑ ≤ ‖φ h‖ₑ * ∑' (v) (t), ‖a v t h‖ₑ := by
    simp only [enorm_mul, ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun v => enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (‖a v · h‖ₑ)))
  have mean (h) : ∫ x, Θ x h ∂cell E (Fin n) = ∑' (v) (t : {t | w v t = 0}), a v t h := by
    have s : Summable fun p : _ × X => ‖a p.1 p.2 h‖ := tsum_enorm_ne_top_iff_summable_norm.1 (ENNReal.tsum_prod'.trans_ne (top h))
    have l (x) (p : _ × X) : ‖a p.1 p.2 h * psi (rat (w p.1 p.2) ⬝ᵥ x)‖ ≤ ‖a p.1 p.2 h‖ := by rw [norm_mul, Circle.norm_coe, mul_one]
    have u := hasSum_integral_of_le (μ := cell E (Fin n)) (fun _ => Continuous.measurable (by fun_prop)) s (.of_forall l)
    have o (v : Fin n → E) : ∫ x, (psi (rat v ⬝ᵥ x) : ℂ) ∂cell E (Fin n) = if v = 0 then 1 else 0 := by simpa using integral_cell_psi v 0
    simp only [e _ h _ (s.of_norm_bounded (l _)).hasSum, ← u.tsum_eq, u.summable.tsum_prod]
    exact tsum_congr fun v => ((tsum_subtype _ (a v · h)).trans (tsum_congr fun t => by simp [integral_const_mul, o, Set.indicator])).symm
  constructor <;> simp only [mean] <;> conv in φ _ * _ => rw [← tsum_mul_left]
  · exact ⟨.tsum fun v => (all v).1.1, (lintegral_mono fun h => enorm_tsum_le_tsum_enorm.trans (le h)).trans_lt fin⟩
  · rw [integral_tsum (fun v => (all v).1.1) ((lintegral_tsum fun v => (all v).1.1.enorm).symm.trans_lt ((lintegral_mono le).trans_lt fin)).ne]
    simp only [(all _).eq, tsum_ite_eq]

theorem IsBruhat.sum_add {Ψ : Mat n n E → ℂ} (b : IsBruhat Ψ) (Y : Mat n n E) : ∑' t, Ψ (rationalMatrix t + Y) = ∑' t, hat Ψ (rationalMatrix t) * psi (rationalMatrix t * Y).trace := by
  have c : IsBruhat fun X => Ψ (X + Y) := Bruhat.translate b fun p => Y p.1 p.2
  refine c.sum_eq.trans (tsum_congr fun t => (transform_translate (fun y => Ψ (of y.curry)) (fun p => Y p.1 p.2) _).trans ?_)
  rw [dotProduct_comm, dotProduct, Fintype.sum_prod_type_right]; rfl

theorem IsRapid.mass_ne_top {m} {Ψ : Mat m n E → ℂ} (r : IsRapid Ψ) (g h) : mass Ψ g h ≠ ⊤ :=
  have ⟨_, l⟩ := r.mass_le le_rfl; ne_top_of_le_ne_top ENNReal.ofReal_ne_top (l g h)

namespace IsTame
variable (c : IsTame φ) (l : 2 ≤ n)
include c l

theorem add_lt_top (z : ℂ) {B : GA n E → ℝ≥0∞} (i : ∫⁻ h, ‖φ h‖ₑ * B h ∂vol n E < ⊤) : ∫⁻ h, ‖φ h‖ₑ * (‖z‖ₑ + B h) ∂vol n E < ⊤ := by
  simp only [mul_add, ← enorm_mul]
  rw [lintegral_add_left (c.measurable.mul_const z).enorm]; exact ENNReal.add_lt_top.2 ⟨(c.pairs_const l z).1.2, i⟩

theorem pairs_true (b : IsBruhat F) : Pairs φ (fun h => ∫ x, theta F 1 (parabolic true x h) ∂cell E (Fin n)) (∫ h, φ h * face true F h.1 ∂.haar) := by
  have : NeZero n := .of_gt l
  let G (X : Mat n n E) := transform fun v => F (join X v)
  obtain ⟨Ψ, r, e⟩ := Rapid₂.exists_mass (G := G) b.join.part
  replace e := e 1
  simp only [inv_one, Units.val_one, one_mul] at e
  refine pairs_series (a := fun v t h => G (rationalMatrix t * h.1) (rat v)) (fun v t => v ᵥ* t) (by simp [e, r.mass_ne_top])
    (by simpa only [e] using c.add_lt_top l _ (r.right_lt_top (c.below _ _) le_rfl)) (fun x h z s => ?_) ((c.pairs_theta l (b.face true).rapid).congr (fun h => ?_) rfl) fun v ne => ?_
  · have u := (Equiv.prodComm ..).hasSum_iff.2 (b.rapid.hasSum_join (parabolic true x h))
    replace s := (Equiv.prodComm ..).hasSum_iff.2 s
    rw [← u.tsum_eq, ← s.tsum_eq, u.summable.tsum_prod, s.summable.tsum_prod]
    refine tsum_congr fun t => ?_
    have : Bruhat fun v => F (join (rationalMatrix t * h.1) v) := bruhat_slice b.join.swap fun p => (rationalMatrix t * h.1) p.1 p.2
    simpa [val_parabolic_true, join_mul, transform_translate fun v => F (join (rationalMatrix t * h.1) v), rat_vecMul, dotProduct_comm (_ *ᵥ x), dotProduct_mulVec, G] using
      (this.translate (rationalMatrix t *ᵥ x)).sum_rat
  · rw [tsum_subtype _ fun t => G (rationalMatrix t * h.1) _]; simp [face, G, transform_zero]
  · exact c.pairs_rows l (Φ := (G · (rat v))) (rapid_slice b.join.part _) (by simp +contextual [← vecMul_vecMul])
      fun t z o => ne (vecMul_injective_iff_isUnit.2 (rows_eq_top.1 o) (z.trans (zero_vecMul _).symm))

theorem pairs_false (b : IsBruhat F) : Pairs φ (fun h => ∫ x, theta F 1 (parabolic false x h) ∂cell E (Fin n)) (∫ h, φ h * face false F h.1 ∂.haar) := by
  have : NeZero n := .of_gt l
  let G (X : Mat n n E) (v) := hat (fun X => F (join X v)) X
  have g : Rapid₂ fun y : Fin n × Fin n → Adele E => G (of y.curry) :=
    rapid_comp b.join.swap.part.swap (fun z i => z (i.map Prod.swap id)) (by fun_prop) (Sum.map Prod.swap id) (by simp)
  obtain ⟨Ψ, r, e⟩ := g.exists_mass
  replace e (g) := e g 1
  simp only [Units.val_one, mul_one] at e
  have B (v) : IsBruhat fun X => F (join X v) := bruhat_slice b.join v
  have d := c.power (-n)
  refine pairs_series (a := fun v t h => power (-n) h * G (h⁻¹.1 * rationalMatrix t) (rat v)) (fun v t => t *ᵥ v) (fun h => ?_) ?_
    (fun x h z s => ?_) ((c.pairs_theta l (b.face false).rapid).congr (fun h => ?_) rfl) fun v ne => ?_
  · simp only [enorm_mul, ENNReal.tsum_mul_left, e]; have := r.mass_ne_top h 1; finiteness
  · simpa only [enorm_mul, ENNReal.tsum_mul_left, e, mul_assoc, mul_left_comm] using d.add_lt_top l (Ψ 0) (r.left_lt_top (d.below _ _) le_rfl)
  · have u := b.rapid.hasSum_join (parabolic false x h)
    rw [← u.tsum_eq, ← s.tsum_eq, u.summable.tsum_prod, s.summable.tsum_prod]
    refine tsum_congr fun v => ?_
    have := ((B (rat v)).slide 1⁻¹ h).sum_add (vecMulVec (rat v) x)
    simp only [hat_slide (Φ := fun X => F (join X (rat v)))] at this
    simpa [val_parabolic_false, join_mul, add_mul, vecMulVec_mul, mul_vecMulVec, rat_mulVec, Edge.power, G] using this
  · rw [tsum_mul_left, tsum_subtype _ fun t => G (h⁻¹.1 * rationalMatrix t) _]; simpa [face, G, theta, Edge.power] using (B 0).theta_eq 1 h
  · simp only [tsum_mul_left]
    refine (d.pairs_columns l (Φ := (G · (rat v))) (rapid_slice g _) (by simp +contextual [← mulVec_mulVec]) fun t z o => ?_).move
    exact ne (mulVec_injective_iff_isUnit.2 (vecMul_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 o)) (z.trans (mulVec_zero _).symm))

theorem pairs_face (b : IsBruhat F) (i) : Pairs φ (fun h => ∫ x, theta F 1 (parabolic i x h) ∂cell E (Fin n)) (∫ h, φ h * face i F h.1 ∂.haar) := by
  cases i; exacts [c.pairs_false l b, c.pairs_true l b]

end IsTame
end Grand.Edge
