import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentationProperties

noncomputable section
open Matrix Filter
namespace ArtinSoluble.L.Op.OperatorSummands.HighestWeight₂
open Loc
variable {L δ δ' : Type} [Field L] [CharZero L] {N : ℕ} [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ']

variable (N) in
def co (t : Lˣ) : GL (Fin N) L := ⟨diagonal fun i => t.1 ^ i.1, diagonal fun i => (t.1 ^ i.1)⁻¹, by simp, by simp⟩

abbrev at' (g : Matrix (Fin N) (Fin N) L) : MvPolynomial (Fin N × Fin N) L →+* L := MvPolynomial.eval fun x => g x.1 x.2

open Polynomial in
theorem not_mem_span {P : MvPolynomial (Fin N × Fin N) L} {χ : GL (Fin N) L → L} {e : ℤ} (one : at' 1 P = 0) (he : ∀ t, χ (co N t) = t.1 ^ e)
    (hP : ∀ g b : GL (Fin N) L, b.1.BlockTriangular id → at' (g * b).1 P = χ b * at' g.1 P) :
    (fun t : Lˣ => t.1 ^ e) ∉ Submodule.span L (.range fun g t => at' (co N t * g).1 P) := by
  obtain ⟨a, n, rfl⟩ : ∃ a n : ℕ, e = a - n := ⟨e.toNat, (-e).toNat, by omega⟩
  have pw : ∀ t : Lˣ, t.1 ^ n * t.1 ^ (a - n : ℤ) = t.1 ^ a := fun t => by simp [zpow_sub₀, mul_div_cancel₀]
  have ext : ∀ {F G : L[X]}, (∀ t : Lˣ, F.eval t.1 = G.eval t.1) → F = G := fun h =>
    eq_of_infinite_eval_eq _ _ ((Set.finite_singleton 0).infinite_compl.mono fun t n => h (.mk0 t n))
  obtain ⟨F, hF⟩ : ∃ F : (MvPolynomial (Fin N × Fin N) L)[X], ∀ (g : GL (Fin N) L) (t : Lˣ), (F.map (at' g.1)).eval t.1 = t.1 ^ n * at' (co N t * g).1 P :=
    ⟨X ^ n * P.eval₂ (C.comp MvPolynomial.C) fun x => X ^ x.1.1 * C (.X x), fun g t => by
      rw [Polynomial.map_mul, eval_mul]; congr 1; · simp
      clear * -; induction P using MvPolynomial.induction_on <;> simp_all [co, mul_comm (G := L)]⟩
  have zero : F.coeff a = 0 := by
    obtain ⟨D, hD⟩ : ∃ D, ∀ g : Matrix (Fin N) (Fin N) L, at' g D = ∏ k, Highest.minor k g := ⟨∏ k, Highest.minor k (mvPolynomialX _ _ L), fun g => by
      simp only [map_prod, Highest.minor, RingHom.map_det]; congr! 2; ext; simp⟩
    refine (mul_eq_zero.1 (MvPolynomial.funext (p := D * _) fun x => ?_)).resolve_left fun e => by
      simpa [e, Highest.minor, submatrix_one _ Subtype.val_injective] using hD 1
    obtain ⟨g, rfl⟩ : ∃ g : Matrix (Fin N) (Fin N) L, x = fun x => g x.1 x.2 := ⟨.of x.curry, rfl⟩
    rw [map_mul, map_zero, mul_eq_zero, or_iff_not_imp_left, hD g]
    intro ne
    obtain ⟨b, up, low, dg⟩ := Highest.exists_mul_lower g
    simp only [← dg] at ne
    have d := (det_of_lowerTriangular (g * b) fun i j h => low i j h).trans_ne ne
    rw [det_mul, mul_ne_zero_iff] at d
    obtain ⟨g, rfl⟩ := (isUnit_iff_isUnit_det _).2 d.1.isUnit
    obtain ⟨b, rfl⟩ := (isUnit_iff_isUnit_det _).2 d.2.isUnit
    obtain ⟨l, rfl⟩ : ∃ l, g = l * b⁻¹ := ⟨g * b, by simp⟩
    rw [← Units.val_mul, inv_mul_cancel_right] at low ne
    replace up : b⁻¹.1.BlockTriangular id := by have := b.invertible; rw [coe_units_inv]; exact blockTriangular_inv_of_blockTriangular up
    obtain ⟨H, hH⟩ : ∃ H : L[X], ∀ t, H.eval t = at' (.of fun i j => l.1 i j * t ^ (i.1 - j.1)) P :=
      ⟨P.eval₂ C fun x => C (l.1 x.1 x.2) * X ^ (x.1.1 - x.2.1), fun t => by clear * -; induction P using MvPolynomial.induction_on <;> simp_all⟩
    have H0 : H.coeff 0 = 0 := by
      rw [coeff_zero_eq_eval_zero, hH]
      refine .trans (congrArg (at' · P) (Matrix.ext fun i j => ?_)) ((hP 1 (.mkOfDetNeZero (diagonal fun i => l.1 i i) (by rwa [det_diagonal]))
        (blockTriangular_diagonal _)).trans (mul_eq_zero_of_right _ one))
      obtain h | rfl | h := lt_trichotomy i j
      exacts [by simp [low i j h, h.ne], by simp, by simp [h.ne', Nat.sub_ne_zero_of_lt h]]
    rw [← coeff_map, ext (F := F.map (at' (l * b⁻¹).1)) (G := X ^ a * (C (χ b⁻¹) * H)) fun t => ?_]
    · simp [coeff_X_pow_mul', H0]
    have : (co N t * l * (co N t)⁻¹).1 = .of fun i j => l.1 i j * t.1 ^ (i.1 - j.1) := (Units.mul_inv_eq_iff_eq_mul _).2 (Matrix.ext fun i j => by
      simp only [Units.val_mul, co, diagonal_mul, mul_diagonal, of_apply]
      obtain h | h := lt_or_ge i j
      · simp [low i j h]
      · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h, mul_comm])
    rw [hF, ← mul_assoc (co N t), hP _ _ up, ← inv_mul_cancel_right (co N t * l) (co N t), hP _ (co N t) (blockTriangular_diagonal _), he, this, ← hH]
    simp only [eval_mul, eval_pow, eval_X, eval_C, ← pw]; ring
  rw [Finsupp.mem_span_range_iff_exists_finsupp]
  rintro ⟨c, e⟩
  simpa [zero] using congrArg (coeff · a) (ext (F := X ^ a) (G := ∑ g ∈ c.support, c g • F.map (at' g.1)) fun t => by
    rw [eval_pow, eval_X, ← pw, ← congrFun e t]
    simp only [Finsupp.sum, Finset.sum_apply, Finset.mul_sum, eval_finset_sum, eval_smul, hF, Pi.smul_apply, mul_smul_comm])

structure HasHighestWeight (a : Fin N → ℤ) (ξ : GL (Fin N) L →* Matrix δ δ L) (v : δ → L) : Prop where
  poly : ∃ (m : ℤ) (P : δ → δ → _), ∀ g i j, ξ g i j * g.1.det ^ m = at' g.1 (P i j)
  irred : ∀ W : Submodule L (δ → L), (∀ g, ∀ v ∈ W, ξ g *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤
  ne : v ≠ 0
  vec : ∀ b : GL (Fin N) L, b.1.BlockTriangular id → ξ b *ᵥ v = (∏ i, b.1 i i ^ a i) • v

variable {a : Fin N → ℤ} {ξ : GL (Fin N) L →* Matrix δ δ L} {ρ : GL (Fin N) L →* Matrix δ' δ' L} {v : δ → L} {w : δ' → L}

variable (ξ v) in
abbrev lc := Finsupp.linearCombination L fun g => ξ g *ᵥ v

theorem mul_lc (g c) : ξ g *ᵥ lc ξ v c = c.sum fun h x => x • ξ (g * h) *ᵥ v := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum, mulVec_sum, mulVec_smul]

theorem lc_map (g c) : lc ξ v (.mapDomain (g * ·) c) = ξ g *ᵥ lc ξ v c := by rw [mul_lc, Finsupp.linearCombination_mapDomain]; rfl

namespace HasHighestWeight
variable (h : HasHighestWeight a ξ v)
include h

theorem onto : LinearMap.range (lc ξ v) = ⊤ := (h.irred _ (by rintro g _ ⟨c, rfl⟩; exact ⟨_, lc_map g c⟩)).resolve_left fun e => h.ne (e.le ⟨.single 1 1, by simp⟩)

theorem ext {A A' : Matrix δ' δ L} (e : ∀ g, A *ᵥ ξ g *ᵥ v = A' *ᵥ ξ g *ᵥ v) : A = A' :=
  toLin'.injective (LinearMap.ext_on_range ((Finsupp.range_linearCombination L).symm.trans h.onto) e)

theorem coef (i) : ∀ᶠ m : ℤ in atTop, ∃ P, ∀ g : GL (Fin N) L, at' g.1 P = g.1.det ^ m * (ξ g *ᵥ v) i := by
  obtain ⟨m, P, e⟩ := h.poly
  refine (eventually_ge_atTop m).mono fun n le => ?_
  obtain ⟨n, rfl⟩ := Int.le.dest le
  refine ⟨∑ j, (mvPolynomialX _ _ L).det ^ n * P i j * .C (v j), fun g => ?_⟩
  simp only [map_sum, map_mul, map_pow, ← e, RingHom.map_det, mvPolynomialX_mapMatrix_eval, MvPolynomial.eval_C, mulVec, dotProduct, Finset.mul_sum,
    zpow_add₀ g.det_ne_zero, zpow_natCast]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem ker_le (k : HasHighestWeight a ρ w) : LinearMap.ker (lc ξ v) ≤ LinearMap.ker (lc ρ w) := by
  refine LinearMap.le_ker_iff_map.2 ((k.irred _ ?_).resolve_right fun top => ?_)
  · rintro g _ ⟨c, e : _ = _, rfl⟩; exact ⟨_, (lc_map g c).trans (by rw [e, mulVec_zero]), lc_map g c⟩
  obtain ⟨c, c0 : _ = _, c1⟩ := top.ge (Submodule.mem_top (x := w))
  obtain ⟨i, hi : v i ≠ 0⟩ := Function.ne_iff.1 h.ne
  obtain ⟨j, hj : w j ≠ 0⟩ := Function.ne_iff.1 k.ne
  obtain ⟨m, ⟨P, eP⟩, Q, eQ⟩ := ((h.coef i).and (k.coef j)).exists
  obtain ⟨R, e⟩ : ∃ R, ∀ g : GL (Fin N) L, at' g.1 R = g.1.det ^ m * ((ρ g *ᵥ w) j / w j - (ξ g *ᵥ v) i / v i) :=
    ⟨Q * .C (w j)⁻¹ - P * .C (v i)⁻¹, fun g => by simp only [map_sub, map_mul, eP, eQ, MvPolynomial.eval_C]; ring⟩
  have wt : ∀ t : Lˣ, (co N t).1.det ^ m * ∏ i, (co N t).1 i i ^ a i = t.1 ^ ∑ i : Fin N, i.1 * (m + a i) := fun t => by
    simp only [co, det_diagonal, diagonal_apply_eq]
    induction (Finset.univ : Finset (Fin N)) using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih =>
      simp only [Finset.prod_cons, Finset.sum_cons]
      rw [zpow_add₀ t.ne_zero, ← ih, _root_.zpow_mul, zpow_natCast, zpow_add₀ (by simp), mul_zpow]; ring
  refine not_mem_span (P := R) (χ := fun b => b.1.det ^ m * ∏ i, b.1 i i ^ a i) ((e 1).trans (by simp [hi, hj])) wt (fun g b u => ?_) ?_
  · rw [e, e]; simp only [map_mul, ← mulVec_mulVec, h.vec b u, k.vec b u, mulVec_smul, Pi.smul_apply, smul_eq_mul, Units.val_mul, det_mul, mul_zpow]; ring
  convert Submodule.sum_smul_mem _ (t := c.support) (fun g => c g / g.1.det ^ m) fun g _ =>
    Submodule.subset_span (R := L) (Set.mem_range_self (f := fun g t => at' (co N t * g).1 R) g) using 1
  ext t
  trans (co N t).1.det ^ m * ((ρ (co N t) *ᵥ lc ρ w c) j / w j - (ξ (co N t) *ᵥ lc ξ v c) i / v i)
  · rw [c0, c1, k.vec (co N t) (blockTriangular_diagonal _), ← wt]; simp [hj]
  simp only [mul_lc, Finsupp.sum, Finset.sum_apply, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum, e, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  have := zpow_ne_zero m g.det_ne_zero
  rw [Units.val_mul, det_mul, mul_zpow]; field_simp

theorem exists_map (k : HasHighestWeight a ρ w) : ∃ A : Matrix δ' δ L, ∀ g, A *ᵥ ξ g *ᵥ v = ρ g *ᵥ w := by
  obtain ⟨s, e⟩ := (lc ξ v).exists_rightInverse_of_surjective h.onto
  refine ⟨(lc ρ w ∘ₗ s).toMatrix', fun g => ?_⟩
  rw [← toLin'_apply, toLin'_toMatrix']
  exact (LinearMap.sub_mem_ker_iff.1 (h.ker_le k ((LinearMap.sub_mem_ker_iff (y := Finsupp.single g 1)).2
    ((LinearMap.congr_fun e (ξ g *ᵥ v)).trans (by simp))))).trans (by simp)

theorem conj (k : HasHighestWeight a ρ w) : ∃ (A : Matrix δ δ' L) (A' : Matrix δ' δ L), A * A' = 1 ∧ A' * A = 1 ∧ ∀ g, A * ρ g * A' = ξ g := by
  obtain ⟨A, e⟩ := k.exists_map h
  obtain ⟨A', e'⟩ := h.exists_map k
  refine ⟨A, A', h.ext fun _ => ?_, k.ext fun _ => ?_, fun g => h.ext fun x => ?_⟩ <;> simp only [← mulVec_mulVec, e, e', one_mulVec]
  simpa only [map_mul, ← mulVec_mulVec] using e (g * x)

theorem conj_rep (𝒱 : Weight N) (b : ℕ) (e : ∀ i, a i + b = 𝒱.wt i + i.1) :
    ∃ (A : Matrix δ 𝒱.d L) (A' : Matrix 𝒱.d δ L), A * A' = 1 ∧ A' * A = 1 ∧ ∀ g : GL (Fin N) L, A * 𝒱.rep g * A' = g.1.det ^ b • ξ g := by
  obtain ⟨ρ, eρ⟩ : ∃ ρ : GL (Fin N) L →* Matrix 𝒱.d 𝒱.d L, ∀ g, ρ g = g.1.det ^ (𝒱.shift - b) • 𝒱.ρ g.1 :=
    ⟨⟨⟨fun g => g.1.det ^ (𝒱.shift - b) • 𝒱.ρ g.1, by simp⟩, fun _ _ => by simp only [Units.val_mul, det_mul, mul_zpow, map_mul, smul_mul_smul_comm]⟩, fun _ => rfl⟩
  have rep : ∀ g, 𝒱.rep g = g.1.det ^ b • ρ g := fun g => by
    rw [eρ, smul_smul, ← zpow_natCast, ← zpow_add₀ g.det_ne_zero]; simp [Weight.rep]
  suffices k : HasHighestWeight a ρ fun i => 𝒱.vec i from (h.conj k).imp fun A => .imp fun A' c => ⟨c.1, c.2.1, fun g => by simp [rep, c.2.2]⟩
  refine ⟨⟨-(𝒱.shift - b), fun i j => (𝒱.poly i j).map (Int.castRingHom L), fun g i j => ?_⟩, fun W st => or_iff_not_imp_left.2 fun ne => ?_,
    by simpa [funext_iff] using 𝒱.vec_ne, fun g u => ?_⟩
  · rw [eρ, Matrix.smul_apply, smul_eq_mul, _root_.zpow_neg, mul_comm, inv_mul_cancel_left₀ (zpow_ne_zero _ g.det_ne_zero), MvPolynomial.eval_map]; rfl
  · obtain ⟨x, m, ne⟩ := W.ne_bot_iff.1 ne
    obtain ⟨i, hi : x i ≠ 0⟩ := Function.ne_iff.1 ne
    have : ∀ M : Matrix 𝒱.d 𝒱.d L, M *ᵥ x ∈ W := fun M => Submodule.span_induction (p := fun M _ => M *ᵥ x ∈ W)
      (by rintro _ ⟨g, rfl⟩; rw [rep, smul_mulVec]; exact W.smul_mem _ (st g x m)) (by simp) (fun _ _ _ _ a b => by rw [add_mulVec]; exact W.add_mem a b)
      (fun _ _ _ a => by rw [smul_mulVec]; exact W.smul_mem _ a) ((𝒱.span_rep L).ge trivial)
    refine eq_top_iff.2 fun y _ => ?_
    convert this (.of fun r c => if c = i then y r / x i else 0)
    ext r; simp [mulVec, dotProduct, hi]
  rw [eρ, smul_mulVec, show 𝒱.ρ g.1 *ᵥ _ = _ from 𝒱.poly_vec L g.1 u, smul_smul, det_of_upperTriangular u, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
  refine congrArg (· • _) (Finset.prod_congr rfl fun i m => ?_)
  rw [← zpow_natCast, ← zpow_add₀ ((Finset.prod_ne_zero_iff (f := fun i => g.1 i i)).1 (det_of_upperTriangular u ▸ g.det_ne_zero) i m), Weight.shift]
  have := 𝒱.highestWeightEq i; have := e i
  congr 1; omega

end HasHighestWeight

variable {I : Type} [Fintype I] [DecidableEq I] {α β γ : I → Type}

def tensorMatrix₂ (A : ∀ i, Matrix (α i) (β i) L) : Matrix (∀ i, α i) (∀ i, β i) L := .of fun x y => ∏ i, A i (x i) (y i)

theorem tensorMatrix_mul_tensorMatrix [∀ i, Fintype (β i)] (A : ∀ i, Matrix (α i) (β i) L) (B : ∀ i, Matrix (β i) (γ i) L) : tensorMatrix₂ A * tensorMatrix₂ B = tensorMatrix₂ fun i => A i * B i := by
  ext; simp [tensorMatrix₂, Matrix.mul_apply, Finset.prod_univ_sum, Finset.prod_mul_distrib]

theorem tensorMatrix_one_eq_one [∀ i, DecidableEq (α i)] : tensorMatrix₂ (fun i => (1 : Matrix (α i) (α i) L)) = 1 := by ext; simp [tensorMatrix₂, Matrix.one_apply, Finset.prod_boole, funext_iff]

theorem tensorMatrix_smul_eq_prod_smul (c : I → L) (A : ∀ i, Matrix (α i) (β i) L) : tensorMatrix₂ (fun i => c i • A i) = (∏ i, c i) • tensorMatrix₂ A := by ext; simp [tensorMatrix₂, Finset.prod_mul_distrib]

end ArtinSoluble.L.Op.OperatorSummands.HighestWeight₂
