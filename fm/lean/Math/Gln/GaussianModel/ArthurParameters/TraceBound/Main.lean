import Gln.GaussianModel.ArthurParameters.TraceBound.Eigenforms
import Gln.GaussianModel.ArthurParameters.TraceBound.SpectralGap
import Gln.GaussianModel.ArthurParameters.TraceBound.TemperedFactor
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Main
import Gln.GaussianModel.ArthurParameters.DualGroup.Main
import Gln.GaussianModel.ArthurParameters.Satake.Main
import Gln.GaussianModel.ArthurParameters.Satake.Spherical

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Bound
open Cartan Word Chevalley Ground RamanujanBound Chow Trace _root_.ArthurParameters.Carrier
open scoped MatrixGroups LaurentSeries
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
open NumberField IsDedekindDomain Filter
open Satake (Mat correspondenceCycle dual moment positive)
variable [Cut.Bound] {m : Type} [Fintype m] [DecidableEq m] {V : DualRep C m} {P : Matrix m m ℂ} (rank : ∀ i, ∃ j ≠ i, C.A i j ≠ 0)
include rank

theorem gaps [Nonempty ι] (cut : Satake.IsCut V P) : Gaps G V P (Fintype.card C.Weyl + (positive C).card + 1) := fun p k prime => by
  have := Fact.mk prime
  have fact (k : Type) [Field k] [CharP k p] : Fact (ringChar k).Prime := ⟨(ringChar.eq k p).symm ▸ prime⟩
  replace fact := fact (AlgebraicClosure (ZMod p))
  obtain ⟨l, ample, hl⟩ := exists_ample G
  obtain ⟨D, x, cuts⟩ := cut l ample
  obtain ⟨ξ, h⟩ : ∃ ξ, G.Contracts ξ := ⟨_, G.eventually_contracts.exists.choose_spec⟩
  obtain ⟨K, Q, carrier⟩ := exists_carrier rank cuts.nodes (List.ne_nil_of_mem (cuts.nodes (.inl (Classical.arbitrary ι)))) h p
  choose N precise using fun i => Limit.exists_precise (AlgebraicClosure (ZMod p)) G (half D i ++ (half D i).reverse) ξ
  obtain ⟨j, hj⟩ : ∃ j, k + (Fintype.card C.Weyl + (positive C).card + 1) = j + 1 := ⟨_, rfl⟩
  let X : ∀ i, Mat (half D i) (half D i) := Bool.rec x (dual x)
  let spread (i) := G.coneSpread (half D i ++ (half D i).reverse) (AlgebraicClosure (ZMod p)) (half D i).length ξ
  let c (i) : ℝ := Fintype.card (Satake.Sub (half D i)) ^ 2 * (10 ^ 4 * (1 + 2 * K * spread i)) ^ (j + 1)
  use ∏ i, c i
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop Q, eventually_all.2 fun i => eventually_ge_atTop (N i * p)] with q lt large fine g length
  have killed : ∀ i, Satake.KilledBy l (X i) q g (k + Fintype.card C.Weyl) := Bool.rec (cuts.killed lt length).1 (cuts.killed lt length).2
  choose R kills using fun i => killed i (j + 1) (by omega) _ rfl
  obtain ⟨r₀, carrier⟩ := carrier (4 * (R false + R true))
  obtain ⟨α, β, pos, norm, char, char'⟩ := cuts.character lt
  refine ⟨_, eventually_all.2 kills, r₀, fun F _ _ v mem e deep a b le ab => ?_⟩
  obtain rfl := (ground_q mem).trans e
  have := locallyFinite_ground mem
  obtain ⟨𝔖, _, E, M, A, roomy, lef, small⟩ := carrier (ground mem) (ground_p mem) large (deep.trans (ground_r mem).ge)
  obtain ⟨_, ne, top⟩ := cuts.moment_eq
  obtain ⟨y, mass, positive, profile, eigen⟩ := exists_eigenform A (l := l) (x := X) (fun i => hl _ _ _ (sides _ D h i).F rfl) (Bool.rec cuts.1 cuts.1.dual)
    (Bool.rec (fun _ => rfl) fun _ => (bend_dual_dual_eq_bend cuts.hom.keeps _).symm) ne (Bool.rec (fun j l => (cuts.moment_lt j l).1) fun j l => (cuts.moment_lt j l).2) (Bool.rec top.1 top.2)
    fun i => ⟨N i, Nat.le_of_mul_le_mul_right (by rw [pow_sub_one_mul (Local.f_pos _).ne', ← Local.q_eq, ← Ground.p, ground_p]; exact fine i) (ground mem).F₀.p_pos, precise i _ rfl⟩
  have one : 1 ≤ α * β / (ground mem).q ^ D.length := (one_le_div (by positivity)).2 norm
  have bound : A.carrier.bound y j ≤ a := by
    refine (Finset.prod_le_prod₀ (g := fun i => c i * (bif i then 1 else (ground mem).q : ℕ) ^ (j + 1)) (fun _ _ => by have := A.carrier.s_pos; positivity)
      fun i _ => ?_).trans (le.trans_eq' (by simp only [hj, Fintype.prod_bool, Bool.cond_true, Bool.cond_false, Nat.cast_one]; ring))
    have u : (1 : ℝ) ≤ (bif i then 1 else (ground mem).q : ℕ) := Nat.one_le_cast.2 (by cases i; exacts [lt.le, le_rfl])
    have := A.carrier.s_pos
    rw [mul_assoc _ (_ ^ (j + 1)), ← mul_pow]
    refine mul_le_mul (mass i) (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity) (by positivity)
    change 10 ^ 4 * (1 + A.a i * spread i / A.s) ≤ _
    linear_combination 10 ^ 4 * (u + (spread i : ℝ) * small i)
  generalize hr : α * β / (ground mem).q ^ D.length = r at one
  obtain ⟨t, between, gap⟩ := exists_gap mem A (fun s => List.mem_append_left _ (cuts.nodes s)) lef y _ (ℓ := D.length) (k := j)
    (fun i => (positive i).imp fun _ => .imp_left (by omega)) profile ((congrArg _ ((sides _ D h false).F.class_detector (D := D) rfl).1).trans_le (by simp [M.dim_eq]))
    (bound.trans (le_mul_of_one_le_right (le.trans' (by positivity)) one)) (mul_lt_mul_of_pos_right ab (by positivity))
  refine ⟨t / r, ⟨(lt_div_iff₀ (by positivity)).2 between.1, (div_lt_iff₀ (by positivity)).2 between.2⟩, fun g near spec eq => ?_⟩
  obtain ⟨H, _, _, ρ, φ, form⟩ := spec.exists_form
  have : Finite (v.adicCompletionIntegers F ⧸ Ideal.span {(base (ground mem)).t}) :=
    (fun 𝔊 : Ground => (inferInstance : Finite (𝔊.F.O ⧸ Ideal.span {(base 𝔊).t}))) (ground mem)
  obtain ⟨f, hf⟩ := exists_equivariant mem 𝔖 form
  obtain ⟨f, coupling⟩ := eigen f (j := j) (z := fun i g => bif i then α * (V.torus g * P).trace else β * (V.torus g⁻¹ * P).trace)
    (fun c => QuotientGroup.induction_on c fun c => norm_ne_zero_iff.1 (by rw [hf, form.unitary, form.norm]; simp)) (e ▸ Satake.isForm form _ hf)
    (Bool.rec char' (hasCharacter_dual_dual cuts.hom.keeps char)) fun i => ⟨R i, by cases i <;> omega, _, near i⟩
  refine gap H g ρ φ form f (coupling.trans ?_)
  rw [← (eq_div_iff (by positivity)).1 eq, ← hr, Bool.cond_true, Bool.cond_false, cuts.trace_inv spec]
  push_cast
  rw [← Complex.conj_mul']; ring

theorem arthur (change : G.BaseChange) : G.Arthur := by
  cases isEmpty_or_nonempty ι
  · let V : DualRep C Unit := ⟨0, 0, 0, isEmptyElim, isEmptyElim, isEmptyElim⟩
    refine arthur_of_traceBound (V := V) (σ := 1) (r := 0) change isEmptyElim (fun _ => Subsingleton.elim ..) fun N P _ _ _ _ =>
      ⟨‖((V.pow (Fin N)).torus 1 * P).trace‖, 1, fun q l g _ => ⟨0, fun _ _ _ _ _ _ _ _ => ?_⟩⟩
    rw [Subsingleton.elim g 1]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (Real.one_le_sqrt.2 (mod_cast l)))
  obtain ⟨_, _, _, V, _, faithful, self, h⟩ := Satake.exists_tuned C
  refine arthur_of_traceBound (r := Fintype.card (C.times C).Weyl + (positive (C.times C)).card + 1) change faithful self fun N P p => ?_
  obtain ⟨S, e, h⟩ := h N P p
  refine traces_sum S (fun Q m => ⟨(h Q m).2.1, traces_of_gaps (h Q m).2.2 fun _ _ _ _ _ => gaps ?_⟩) e
  rintro (i | i) <;> obtain ⟨j, ne, h⟩ := rank i
  exacts [⟨.inl j, by simpa, h⟩, ⟨.inr j, by simpa, h⟩]

end ArthurParameters.Bound
