import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.FramesAtMarks.EquivariantSurjection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.FramesAtMarks.AnnihilatingPolynomial
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.LieElements.Part01

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem polynomial_two_of_additive₂ {f : X.F} (c : Continuous f) (m : ∀ x y, f (x * y) = f x + f y) : IsKilledByIteratedDifferences ⊤ 2 f := unipotent_top_succ_iff.2 ⟨c, fun x => by
  convert unipotent_const (X := X) (f x) using 1
  funext y; simp [m]⟩
variable (X) in
theorem sd_co : ∃ l : X.I → X.Q →* Multiplicative ℤ_[p], (∀ i, Continuous (l i)) ∧ ∀ f : X.F, IsKilledByIteratedDifferences ⊤ 2 f → ∀ y, f y = ∑ i, ((l i y).toAdd : ℚ_[p]) • (f (X.z i) - f 1) + f 1 := by
  choose l a b using fun i => exists_continuous_hom_padicInt_eq X.pro X.fr (Pi.single i 1)
  refine ⟨l, a, fun f h y => ?_⟩
  let g : X.F := fun y => ∑ i, ((l i y).toAdd : ℚ_[p]) • (f (X.z i) - f 1)
  have c : Continuous g := continuous_finsetSum _ fun i _ => (continuous_subtype_val.comp (continuous_toAdd.comp (a i))).smul continuous_const
  have m : ∀ x y, g (x * y) = g x + g y := fun x y => by simp [g, add_smul, Finset.sum_add_distrib]
  refine mem_closed_submonoid_of_generators₂ X.pro X.fr ⟨⟨{y | f y = g y + f 1}, fun {x y} (s : _ = _) (t : _ = _) => show _ = _ by
    rw [m]; linear_combination apply_mul_add_of_second_difference_zero h.2 x y + s + t⟩, show _ = _ by simp [g]⟩ (isClosed_eq h.1 (c.add continuous_const)) (fun k => show _ = _ from ?_) y
  simp only [g, b]
  rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi.symm]) (by simp)]
  simp
def sdG (F : X.F) (x : X.Q) : X.F := (fun y => F (x * y)) - fun y => F (y * x)
theorem polynomial_two_commutatorForm {F : X.F} (h : IsKilledByIteratedDifferences ⊤ 3 F) (x) : IsKilledByIteratedDifferences ⊤ 2 (sdG F x) := by
  simpa [sdG] using show IsKilledByIteratedDifferences ⊤ 2 _ from (evP ⊤ 2).sub_mem ((unipotent_top_succ_iff.1 h).2 x) (unipotent_top_mul_right_sub h x)
theorem commutatorForm_one_right (F : X.F) (x) : sdG F x 1 = 0 := by simp [sdG]
theorem commutatorForm_antisymm (F : X.F) (x y) : sdG F x y = -sdG F y x := by simp [sdG]
theorem commutatorForm_mul_right {F : X.F} (h : IsKilledByIteratedDifferences ⊤ 3 F) (x y z) : sdG F x (y * z) = sdG F x y + sdG F x z := by simpa [commutatorForm_one_right] using apply_mul_add_of_second_difference_zero (polynomial_two_commutatorForm h x).2 y z
theorem commutatorForm_inv_right {F : X.F} (h : IsKilledByIteratedDifferences ⊤ 3 F) (x y) : sdG F x y⁻¹ = -sdG F x y := by
  have := commutatorForm_mul_right h x y y⁻¹
  rw [mul_inv_cancel, commutatorForm_one_right] at this
  linear_combination -this
theorem apply_conj_eq_sub_commutatorForm {F : X.F} (h : IsKilledByIteratedDifferences ⊤ 3 F) (s y) : F (s⁻¹ * y * s⁻¹⁻¹) = F y - sdG F s y := by
  have := commutatorForm_mul_right h s⁻¹ y s
  rw [commutatorForm_antisymm F _ y, commutatorForm_inv_right h, commutatorForm_antisymm F y] at this
  simp only [sdG, Pi.sub_apply, inv_mul_cancel, mul_inv_cancel, inv_inv, mul_assoc, mul_one] at this ⊢
  linear_combination this
def isCoderivationLevelThree (T : X.F → X.F) : Prop := (∀ c f, IsKilledByIteratedDifferences ⊤ c f → IsKilledByIteratedDifferences ⊤ c (T f)) ∧ (∀ f g, IsKilledByIteratedDifferences ⊤ 3 f → IsKilledByIteratedDifferences ⊤ 3 g → T (f - g) = T f - T g) ∧
  ∀ f, IsKilledByIteratedDifferences ⊤ 3 f → ∀ x y, T f (x * y) = T (fun v => f (v * y)) x + T (fun v => f (x * v)) y
theorem isCoderivationLevelThree_of_evOp {T : X.F → X.F} (t : EvOp T) : isCoderivationLevelThree T := ⟨fun c f => t.pl ⊤ c f isOpen_univ, fun f g a b => by
  obtain ⟨L, e⟩ := t.lin
  rw [e _ (sub_mem (mem_evalDomain_of_polynomial a) (mem_evalDomain_of_polynomial b)), e _ (mem_evalDomain_of_polynomial a), e _ (mem_evalDomain_of_polynomial b), map_sub], fun _ h => evOp_apply_mul unipotent_an_holds t h⟩
theorem sd_add {T T' : X.F → X.F} (t : isCoderivationLevelThree T) (t' : isCoderivationLevelThree T') (e : ∀ f, IsKilledByIteratedDifferences ⊤ 2 f → T f = T' f) {F} (h : IsKilledByIteratedDifferences ⊤ 3 F) : IsKilledByIteratedDifferences ⊤ 2 (T F - T' F) :=
  polynomial_two_of_additive₂ ((t.1 _ _ h).1.sub (t'.1 _ _ h).1) fun x y => by
    have a := congrFun (e _ (unipotent_top_mul_right_sub h y)) x
    have b := congrFun (e _ ((unipotent_top_succ_iff.1 h).2 x)) y
    rw [t.2.1 _ _ (unipotent_top_mul_right h y) h, t'.2.1 _ _ (unipotent_top_mul_right h y) h] at a
    rw [t.2.1 _ _ (unipotent_top_mul_left h x) h, t'.2.1 _ _ (unipotent_top_mul_left h x) h] at b
    simp only [Pi.sub_apply, t.2.2 _ h, t'.2.2 _ h] at a b ⊢
    linear_combination a + b
theorem sd_key {T T' N N' : X.F → X.F} (t : isCoderivationLevelThree T) (t' : isCoderivationLevelThree T') (n : isCoderivationLevelThree N) (n' : isCoderivationLevelThree N') (e : ∀ f, IsKilledByIteratedDifferences ⊤ 2 f → T f = T' f) (z : ∀ f, IsKilledByIteratedDifferences ⊤ 2 f → N' f = 0) {w}
    (d : ∀ f, IsKilledByIteratedDifferences ⊤ 3 f → N f - N' f = sdG f w) {F} (h : IsKilledByIteratedDifferences ⊤ 3 F) (y) : (T (N F) - N (T F)) y - (T' (N' F) - N' (T' F)) y = T (sdG F y) w := by
  have a : IsKilledByIteratedDifferences ⊤ 2 (N' F) := by simpa using sd_add n' (isCoderivationLevelThree_of_evOp ev_op_zero) z h
  have b := congrFun (z _ (sd_add t t' e h)) y
  have c := congrFun (d _ (t.1 _ _ h)) y
  have g := congrFun (t.2.1 _ _ (n.1 _ _ h) (n'.1 _ _ h)) y
  rw [n'.2.1 _ _ (t.1 _ _ h) (t'.1 _ _ h)] at b
  rw [d _ h, sdG, t.2.1 _ _ (unipotent_top_mul_left h _) (unipotent_top_mul_right h _)] at g
  rw [← e _ a, sdG, t.2.1 _ _ (unipotent_top_mul_left h _) (unipotent_top_mul_right h _)]
  simp only [sdG, Pi.sub_apply, t.2.2 _ h, Pi.zero_apply] at b c g ⊢
  linear_combination -g - c - b
theorem sd_free {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I] (a : I → ℚ_[p])
    (h : ∀ i, FreeAlgebra.ι ℚ_[p] i * ∑ k, a k • FreeAlgebra.ι ℚ_[p] k - (∑ k, a k • FreeAlgebra.ι ℚ_[p] k) * FreeAlgebra.ι ℚ_[p] i = 0) (j) : a j = 0 := by
  obtain ⟨i, n⟩ := exists_ne j
  have := congrArg (fun t => FreeAlgebra.lift ℚ_[p] (Pi.single i !![0, 1; 0, 0] + Pi.single j !![0, 0; 1, 0] : I → Matrix (Fin 2) (Fin 2) ℚ_[p]) t 0 0) (h i)
  simpa [Pi.single_apply, Finset.sum_add_distrib, n, Matrix.mul_apply] using this
theorem commutatorForm_nondegenerate (a : X.I → ℚ_[p]) (h : ∀ F : X.F, IsKilledByIteratedDifferences ⊤ 3 F → ∀ i, ∑ k, a k • sdG F (X.z i) (X.z k) = 0) (j) : a j = 0 := by
  have o : ∑ k, a k • FreeAlgebra.ι ℚ_[p] k ∈ freeAlgebraHomogeneousPart X 1 := Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (generator_mem_homogeneousPart_one k)
  refine sd_free a (congrFun (onePunctureLie_FM_of_AN_RP unipotent_an_holds unipotent_rp_holds p X 1 _ (fun i => sub_mem (freeAlgebraHomogeneousPart_mul_mem (generator_mem_homogeneousPart_one i) o rfl) (freeAlgebraHomogeneousPart_mul_mem o (generator_mem_homogeneousPart_one i) rfl)) (Sy_iff_ev_eq_rightDifferenceAction.2 fun F b i => ?_))) j
  rw [eval_eq_wordEvalLinearMap, map_zero, Pi.zero_apply, ← h F b i, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul]
  refine congrArg (a k • ·) ?_
  simp [rightDifferenceAction_i, sdG]
  ring
section
variable {A : Fr p} {g : ℕ} (e : HandleIndex g ≃ A.I) {ψ : X.E →* A.E} {a : X.E} (ha : ∀ G : A.F, IsKilledByIteratedDifferences ⊤ 2 G → ∀ y, G (A.κ (ψ a) y) = G y)
include ha
theorem sd_pow {G : A.F} (b : IsKilledByIteratedDifferences ⊤ 2 G) (n : ℕ) (y) : G (A.κ (ψ (a ^ n)) y) = G y := by
  induction n with
  | zero => simp
  | succ n i => rw [pow_succ', map_mul, map_mul, MulAut.mul_apply, ha G b, i]
theorem sd_kill {t h} {G : A.F} (b : IsKilledByIteratedDifferences ⊤ 2 G) : eu (X := syA e ψ t h) (.single a 1) G = 0 := by
  rw [framesAtMarks_euA e ψ t h _ _ b]
  funext y
  simpa [eu] using show ActionLogarithm₂ (ψ a) G y = 0 from Tendsto.limUnder_eq (by simpa only [← map_pow ψ, sd_pow ha b, sub_self, mul_zero] using tendsto_const_nhds)
theorem sd_lim {t h} {F : A.F} (b : IsKilledByIteratedDifferences ⊤ 3 F) (y) : Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ * (F (A.κ (ψ (a ^ p ^ k)) y) - F y)) atTop
    (nhds (eu (X := syA e ψ t h) (.single a 1) F y - sdG F y (t a))) := by
  have k : ∀ n : ℕ, sdG F y (t (a ^ n)) = n * sdG F y (t a) := fun n => by
    induction n with
    | zero =>
      have := h.2.2 1 1
      simp only [mul_one, map_one, MulAut.one_apply, left_eq_mul] at this
      simp [this, commutatorForm_one_right]
    | succ n i => rw [pow_succ', h.2.2, commutatorForm_mul_right b, ha _ (polynomial_two_commutatorForm b y), i]; push_cast; ring
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [show eu (X := syA e ψ t h) (.single a 1) F = ActionLogarithm₂ (X := syA e ψ t h) a F by simp [eu]]
  refine ((ev_lim unipotent_an_holds (X := syA e ψ t h) a (mem_evalDomain_of_polynomial (c := 3) ⟨b.1, b.2⟩) y).sub_const _).congr fun n => ?_
  show _ * (F ((t _)⁻¹ * A.κ (ψ _) y * (t _)⁻¹⁻¹) - _) - _ = _
  rw [apply_conj_eq_sub_commutatorForm b, sd_pow ha (polynomial_two_commutatorForm b _), commutatorForm_antisymm, k]
  push_cast
  field_simp
  ring
theorem sd_dif {t h t' h'} {F : A.F} (b : IsKilledByIteratedDifferences ⊤ 3 F) : eu (X := syA e ψ t h) (.single a 1) F - eu (X := syA e ψ t' h') (.single a 1) F = sdG F (t' a * (t a)⁻¹) := funext fun y => by
  rw [commutatorForm_antisymm, commutatorForm_mul_right b, commutatorForm_inv_right b]
  show eu (X := syA e ψ t h) _ F y - eu (X := syA e ψ t' h') _ F y = _
  linear_combination tendsto_nhds_unique (sd_lim e ha (h := h) b y) (sd_lim e ha (h := h') b y)
end
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
