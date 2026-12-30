import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.Transfer
import Gln.GaussianModel.FiniteCovers.CostFunction.Statement

noncomputable section
namespace FiniteCoverTheory.Cost.Tests
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Function Plane.Band Entropy

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {G : Gauss P.c.C} [Fact (G.sites ⊆ P.sitesᶜ)]
  {Ω U I A S X α : Type} {a D N E : ℕ} {ν : ℝ}

theorem spills_cellwiseNegFlag [AddCommGroup X] {B : P.Band} (M : Model G (Ω × S)) (l : Lens Ω ((U × A) × X)) (k : S → X) {v : Z → U × A → α} (h : Stepwise v) :
    M.gates (spills (l.trans (.prod .snd .id)) k) • cellwiseNegFlag B ((M.restrict .fst).restrict (l.trans .fst)) ν v =
      cellwiseNegFlag B ((M.restrict .fst).restrict (l.trans .fst)) ν v :=
  Model.Uses.fixed (l := Lens.fst.trans (l.trans .fst)) (.cells (cellIn_neg _ ν h) fun z _ s => (aut_smul ..).trans (congrArg _ (s.neg _))) (by simp)

variable [NeZero E] [Fintype U] [Fintype I] [DecidableEq I] {u : U → I → ℕ}

theorem given_pushed {ζ B K} {d : U → I → Coord a → ℤ} (h : IsShift ζ E u d) (m : Mild a ζ B) (lt : ∀ s i, u s i < E) {φ : I → Fin D → ℝ}
    {f : DigitLevelRegister I a E → Fin D → ℤ} {k : U → Fin D → ℤ} (hf : ∀ s j, |f s j - ∑ i, coord (s.vec i) origin * -φ i j| ≤ 2)
    (hk : ∀ s j, |k s j - ∑ i, u s i * φ i j| ≤ 2) (b : ∀ i j, |φ i j| ≤ K) (small : Fintype.card I * (8 / E ^ 2 * K) ≤ 1) :
    given (fun s : U × DigitLevelRegister I a E => f s.2 + k s.1) (goal d) ≤ carry I (Coord a) B + carry Unit (Fin D) B := by
  have := m.ge
  refine (((h.near_offset m lt id (.refl (goal d)) fun _ _ e => e).int (B := B) (fun s (_ : Unit) => f s.2 + k s.1) (by linarith)
    fun s s' x _ j => ?_).given_le fun _ _ x => congrFun x.2 ()).trans_eq (by rw [zero_add])
  have : |∑ i, coord (offset ζ u s i - offset ζ u s' i) origin * φ i j| ≤ 1 :=
    (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (8 / E ^ 2 * K) fun i _ => by
      rw [abs_mul]; exact mul_le_mul ((abs_coord_le ..).trans (x.2 i)) (b i j) (abs_nonneg _) (by positivity)).trans (by rwa [nsmul_eq_mul]))
  simp only [offset, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, coord_monom, smul_eq_mul, mul_one, sub_mul, Finset.sum_sub_distrib, abs_le] at this
  simp only [mul_neg, Finset.sum_neg_distrib, abs_le] at hf hk
  simp only [Pi.add_apply, Int.cast_add, abs_le]; constructor <;> linarith [hf s.2 j, hf s'.2 j, hk s.1 j, hk s'.1 j]

theorem fits_of_pushed [Linear Z] [NeZero N] [Nonempty U] {T : Target P} (M : Model G (((Fin D → ZMod N) × U) × DigitLevelRegister I a E)) {Y : T.B.BandFlag} {B K c ε : ℝ}
    {d : Z → U → I → Coord a → ℤ} {f : Z → DigitLevelRegister I a E → Fin D → ℤ} {φ : I → Fin D → Z → ℝ} (sd : Stepwise d) (sf : Stepwise f) (ch : T.FunctionalBoundedBy c Y) (n : ‖Y‖ ≤ c)
    (near : d2 Y (cellwiseNegFlag T.B M ν fun z s => (goal (d z) (s.1.2, s.2), fun j => s.1.1 j - f z s.2 j)) ≤ ε) (p : 0 ≤ ν) (lt : ∀ s i, u s i < E)
    (h : ∀ z, T.B.ψ z ≠ 0 → IsShift (T.χ z) E u (d z) ∧ Mild a (T.χ z) B ∧ (∀ i j, |φ i j z| ≤ K) ∧ ∀ s j, |f z s j - ∑ i, coord (s.vec i) origin * -φ i j z| ≤ 2)
    (small : Fintype.card I * (8 / E ^ 2 * K) ≤ 1) (e : ν * √(carry I (Coord a) B + carry Unit (Fin D) B) ≤ ε / 2) :
    T.Fits c ε fun z => {y | ∃ k : U → Fin D → ℤ, (∀ s j, |k s j - ∑ i, u s i * φ i j z| ≤ 2) ∧ y = ν • (M.restrict .fst).neg fun s j => s.1 j + k s.2 j} := by
  have st := sd.map₂ sf fun d f (s : ((Fin D → ZMod N) × U) × DigitLevelRegister I a E) => (goal d (s.1.2, s.2), fun j => s.1.1 j - f s.2 j)
  replace near := (d2_remove_le M ν _ _).trans near
  rw [remove_cellwiseNegFlag M st p] at near
  refine ⟨remove M ν Y, _, ?_, ((ch.add (.const (M.constW_neg Prod.fst ν))).add (.const (M.constW_flag Prod.snd ν))).mono (by simp), ?_, near, ?_⟩
  · simp only [GaussianFoundations.Flag.smul_add (h := p)]
    exact cellIn_add (cellIn_add (constIn_neg M ν st) (.const (M.constW_neg _ ν))) (.const (M.constW_flag _ ν))
  · have e : M.neg (fun s => (s.2, s.1)) = 0 := M.neg_of_injective Prod.swap_injective
    have := d2_remove_le M ν Y (cellwiseNegFlag T.B M ν fun _ s => (s.2, s.1))
    rw [remove_cellwiseNegFlag M (.const _) p, neg_remove M (·) fun _ => injective_id, cellwiseNegFlag, e, Model.neg_of_injective (k := (·)) _ injective_id] at this
    exact le_trans (by simpa [cells, T.B.fibred.cellFlag_const] using this) n
  rintro z n _ ⟨k, hk, rfl⟩
  obtain ⟨shift, mild, b, hf⟩ := h z n
  have g := ((Lens.prod (.snd : Lens ((Fin D → ZMod N) × U) U) .id).uniform.given_eq _ _).trans_le (given_pushed shift mild lt hf hk b small)
  rw [d2_smul _ _ p, ← neg_remove M _ (f := fun s => goal (d z) (s.1.2, s.2)) fun _ _ _ e => by simpa [goal] using e]
  grw [GaussianFoundations.Flag.d2_add_le, GaussianFoundations.Flag.d2_add_le, M.d2_neg, M.d2_flag_le]
  refine (mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt (le_trans ?_ g)) (Real.sqrt_le_sqrt (le_trans ?_ g))) p).trans (by linarith)
  all_goals
    refine given_mono (fun s s' x y => Prod.ext (Prod.ext_iff.1 x).1 (funext fun j => ?_)) fun _ _ x => (Prod.ext_iff.1 x).1
    have a := congrFun (Prod.ext_iff.1 x).2 j
    have b := congrArg (Int.cast (R := ZMod N)) (congrFun y j)
    simp at a b ⊢; first | linear_combination a - b | linear_combination a + b

end FiniteCoverTheory.Cost.Tests
