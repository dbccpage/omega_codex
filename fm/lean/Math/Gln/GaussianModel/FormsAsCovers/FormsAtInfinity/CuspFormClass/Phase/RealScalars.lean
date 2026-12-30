import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.AdelicAction
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.LatticeBalls
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.CubeEdges
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.JointPlaces

namespace FormsAsCovers.Infinity.Phase
open GaussianFoundations Grand Grand.𝔸 Grand.Limit FormsAsCovers.Graph
open Real (exp)
open FormsAsCovers.Powers.Joint (detGL)
open RamanujanBound.Cusp (GA)
variable {n : ℕ} {t u : ℝ}

noncomputable abbrev expIdele (t : ℝ) : 𝔸ˣ := idele (.mk0 (exp t) (Real.exp_ne_zero t)) 1

theorem expIdele_neg : expIdele (-t) = (expIdele t)⁻¹ := Units.ext (by simp [idele_inv, val_idele, Real.exp_neg])

theorem decay_dilate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : Test (Fin n) E) :
    Test.decay (Test.dilate (expIdele t) φ) ≤ Test.decay φ * exp (max t 0 * (n + 1 / 2)) := Test.decay_le fun x => by
  grw [Test.dilate_apply, φ.norm_le_decay, mul_assoc]; gcongr
  rw [← expIdele_neg, idele_smul, Scalar.weight, Scalar.weight, real_vec, ← neg_mul_neg (max t 0), Real.exp_mul, ← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.2 (by positivity))
  rw [mul_one_add, norm_smul, Units.val_mk0, Real.norm_of_nonneg (Real.exp_nonneg _)]
  gcongr <;> simp

theorem chebNorm_stretch (φ : Test (Fin n) ℝ) (l : max t 0 * (n + 1 / 2) ≤ u) (l' : n * t + max (-t) 0 * (n + 1 / 2) ≤ u) :
    (stretch n t • φ).chebNorm ≤ φ.chebNorm * exp u := by
  have e : stretch n t • φ = Test.dilate (expIdele t) φ := DFunLike.ext _ _ fun x => congrArg φ <| by
    change (stretch n t)⁻¹.1.mulVec x = (expIdele t)⁻¹.1 • x
    rw [stretch_eq, ← map_inv]; exact funext (Matrix.mulVec_diagonal _ _)
  have hat : Test.hat (Test.dilate (expIdele t) φ) = exp (n * t) • Test.dilate (expIdele (-t)) (Test.hat φ) :=
    (Test.transform_dilate (expIdele t) (Test.toComplex φ)).trans (by rw [expIdele_neg]; simp [inorm_idele, Real.exp_nat_mul, Test.hat_eq])
  grw [e, Test.chebNorm_le (N := φ.level) (by simpa using Test.level_dilate_dvd (a := expIdele t) one_ne_zero (by simp [val_idele]) (by simp [idele_inv, val_idele]) φ)
    φ.level_ne_zero, Test.chebNorm, mul_assoc, Test.cheb_eq, Test.cheb_eq, hat, map_smul_eq_mul, decay_dilate, decay_dilate,
    Real.norm_of_nonneg (Real.exp_nonneg _), mul_left_comm (exp _), ← Real.exp_add, l, l', add_mul]

variable [HasField n]

variable (n) in
noncomputable def realScalarAdelic (t : ℝ) : GA (frank n) (Fld n) := Matrix.GeneralLinearGroup.scalar _ (Units.map (adeleInclusion n).toMonoidHom (expIdele t))

theorem realScalarAdelic_neg : realScalarAdelic n (-t) = (realScalarAdelic n t)⁻¹ := by simp only [realScalarAdelic, expIdele_neg, map_inv]

theorem resGL_realScalarAdelic : resGL n (realScalarAdelic n t) = stretch n t := by rw [stretch_eq, ← ideleGL_adeleInclusion, ideleGL_eq]; rfl

theorem detGL_realScalarAdelic : detGL n (realScalarAdelic n t) = stretch (base n) (frank n * t) := by
  rw [Powers.Joint.detGL_eq, ← resGL_realScalarAdelic]
  refine congrArg (resGL (base n)) (congrArg (Matrix.GeneralLinearGroup.scalar (Fin 1)) ?_)
  refine Eq.trans (b := Units.map (adeleInclusion n).toMonoidHom (expIdele (frank n * t))) ?_ (Units.ext (adeleInclusion_base _).symm)
  rw [realScalarAdelic, Matrix.GeneralLinearGroup.det_scalar, ← map_pow]
  exact congrArg _ (Units.ext (by simp [val_idele, Real.exp_nat_mul]))

theorem exists_big {L : Lin} [World L] [Arith L] [NeZero n] {J : Joined L n} {P : Type} [PairPlaces n P] {S} (r : Realises P J.numbers S) :
    ∃ Q : P → ℝ, IsConvex Q ∧ 0 < deg (cl Q ^ (2 * frank n - 1 + 1)) ∧ ∃ C, ∀ {F : P → P} {g : GL (Fin n) 𝔸} {R : ℝ}, (∀ p, (pair (F p)).chain = g • (pair p).chain) →
      (∀ φ : Test (Fin n) ℝ, (g⁻¹ • φ).chebNorm ≤ φ.chebNorm * R) → deg (cl (Q ∘ F) * cl Q ^ (2 * frank n - 1)) ≤ C * R := by
  obtain ⟨Δ, q, big⟩ : ∃ Δ, IsPolytope Δ ∧ 0 < J.𝓖.numbers.num (Chow.of Δ ^ (2 * frank n)) :=
    have ⟨e, _, _, pos⟩ := Graph.JointVariety.exists_cube J.𝓖
    ⟨_, Lower.isPolytope_cube e, (div_pos_iff_of_pos_right (by positivity)).1 pos⟩
  obtain ⟨⟨c, pc, same⟩, C, C₀, below⟩ := And.intro J.restrict J.exists_below
  have h := q.comp (-.inl _ (Exponent (base n)))
  have convex := ((isPoly_iff (P := P)).2 ⟨_, h, rfl⟩).convex
  refine ⟨_, convex, ?_, ?_⟩
  · have e := r.computes (D := fun _ : Fin (2 * frank n - 1 + 1) => _) fun _ => h.toric
    rw [Fin.prod_const, Fin.prod_const, ← Chow.map_of _ q.toric, ← map_pow (Chow.map _)] at e
    exact e ▸ (mul_pos pc (by rwa [Nat.sub_add_cancel (by have := fieldRank_pos n; omega)])).trans_eq (LinearMap.congr_fun same _).symm
  obtain ⟨B, B₀, size⟩ : ∃ B ≥ 0, ∀ φ, deg (cl (fun p : P => |(pair p).chain.val φ|) *
      cl (fun p : P => Δ ((pair p).val.comp (-.inl _ _))) ^ (2 * frank n - 1)) ≤ B * φ.val.chebNorm := by
    refine ⟨_, mul_nonneg C₀ (Place.num_nonneg J.numbers J.nonneg (pow_mem (Place.of_mem_nef h) (2 * frank n - 1))), fun φ => ?_⟩
    have e := r.computes (D := Fin.cons (fun G => |G (φ, 0)|) fun (_ : Fin (2 * frank n - 1)) G => Δ (G.comp (-.inl _ _)))
      (Fin.cases (below (φ, 0)).1 fun _ => h.toric)
    have l := (below (φ, 0)).le h
    rw [posPart_eq_self.2 (show (0 : Val (Joint n) → ℝ) ≤ _ from fun _ => abs_nonneg _)] at l
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.prod_const, show ∀ p : Pair n, p.val (φ, 0) = p.chain.val φ by simp [Pair.val]] at e
    exact e.trans_le (l.trans_eq (by rw [show (φ, (0 : Exponent (base n))).2.val.chebNorm = 0 from mul_eq_zero_of_right _ (map_zero _)]; ring))
  obtain ⟨s, ne, e⟩ := q
  refine ⟨∑ φ ∈ s, B * φ.val.chebNorm, fun {F g R} moves le => ?_⟩
  have unit (φ : Exponent n) : (fun p : P => (pair p).chain.val φ) ∈ units P := (PairPlaces.chains P).unit φ.val
  have eq : (fun p : P => Δ ((pair p).val.comp (-.inl _ _))) ∘ F = fun p => s.sup' ne fun φ => -(pair p).chain.val (g⁻¹ • φ) := by
    ext p; simp only [e, ← Chain.smul_val, ← moves]; exact Finset.sup'_congr ne rfl (by simp [Pair.val])
  rw [eq]
  refine ((Made.pow convex _).mono (IsConvex.sup' ne fun φ _ => .of_unit (neg_mem (unit (g⁻¹ • φ)))).isDivisor
    (.sum (s := s) fun φ => (IsDivisor.of_unit (unit (g⁻¹ • φ))).abs) fun p => Finset.sup'_le _ _ fun φ m => (neg_le_abs _).trans
      (Finset.single_le_sum (f := fun φ => |(pair p).chain.val (g⁻¹ • φ)|) (fun _ _ => abs_nonneg _) m)).trans ?_
  rw [← Finset.sum_fn, map_sum, Finset.sum_mul, map_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun φ _ => (size _).trans ((mul_le_mul_of_nonneg_left (le φ.val) B₀).trans_eq (mul_assoc ..).symm)

end FormsAsCovers.Infinity.Phase
