import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ThreeCircles.AnalyticAlongPolydiscs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.CosetTiling
noncomputable section
namespace ArtinAllFields.EF.An.Circ
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc IsUltrametricDist
variable {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {s : Bool} {𝒱 : Weight N}

theorem pq (a b : ℕ) : (p : ℝ) ^ a * (p : ℝ)⁻¹ ^ (a + b) = (p : ℝ)⁻¹ ^ b := by
  rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ p0.ne', one_pow, one_mul]

theorem step1 {w} {φ : Mats K N → ℂ_[p]} (h : Nice s 𝒱 w φ) {y : Mats K N} (hy : InIdentityComponent y) {X : Type} {T : Finset X} {c : X → ℂ_[p]} (hc : ∀ x, ‖c x‖ ≤ 1)
    {u : X → Mats K N} (hu : ∀ x ∈ T, ∀ σ, Bd ((p : ℝ)⁻¹ ^ (deep K + 1)) (u x σ - 1)) {e : ℕ}
    (H : ∀ m : Emb p K × Fin N × Fin N → ℕ, ‖∑ x ∈ T, c x * ∏ t, (u x t.1 - 1) t.2.1 t.2.2 ^ m t‖ ≤ (p : ℝ)⁻¹ ^ ((deep K + 1) * e)) :
    ‖∑ x ∈ T, c x * φ (u x * y)‖ ≤ (p : ℝ)⁻¹ ^ e := by
  let U (ξ : Emb p K × Fin N × Fin N → ℂ_[p]) : Mats K N := fun σ => (.of fun i j => ξ (σ, i, j) * (p : ℂ_[p]) ^ deep K) + 1
  have an : MatrixAnalytic U := fun σ i j => ((IsPolydiscAnalytic.coord _).mul (.const _)).add (.const _)
  obtain ⟨Q, hQ⟩ := h.an (an.mul (.const y)) (fun ξ hξ => hy.mul fun σ => by
    simp only [U, add_sub_cancel_right]; exact fun i j => mul_le (hξ _) (by rw [norm_pow, norm_p])) _ (qe (p := p) e)
  let ξ (x) (t : Emb p K × Fin N × Fin N) := (u x t.1 - 1) t.2.1 t.2.2 / (p : ℂ_[p]) ^ deep K
  have eq (x) : U (ξ x) = u x := by ext σ i j; simp [U, ξ, div_mul_cancel₀ _ (pow_ne_zero (deep K) (pne (p := p)))]
  have le (x) (hx : x ∈ T) (t) : ‖ξ x t‖ ≤ (p : ℝ)⁻¹ := by
    rw [norm_div, norm_pow, norm_p, div_le_iff₀ (qe _), ← pow_succ']; exact hu x hx _ _ _
  refine le_left (b := ∑ x ∈ T, c x * Q.eval (ξ x)) ?_ ?_
  · simp only [← Finset.sum_sub_distrib, ← mul_sub]
    exact norm_sum_le_of_forall_le_of_nonneg (qe _).le fun x hx => mul_le (hc x) (by simpa only [eq] using hQ (ξ x) fun t => (le x hx t).trans q1.le)
  simp only [CompatibilityTheory.MvPolynomial.eval_eq', Finset.mul_sum, mul_left_comm (c _)]
  rw [Finset.sum_comm]
  refine norm_sum_le_of_forall_le_of_nonneg (qe _).le fun m _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le (cauchy (fun x hx => le_right ((hQ x hx).trans (qe1 _)) (h.le _)) m) ?_
  obtain l | l := le_total e (∑ t, m t)
  · refine norm_sum_le_of_forall_le_of_nonneg (qe _).le fun x hx => mul_le (hc x) (le_trans ?_ (qle l))
    rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun t _ => (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (le x hx t) _)
  simp only [ξ, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← mul_div_assoc, ← Finset.sum_div]
  rw [norm_div, ← pow_mul, norm_pow, norm_p, div_le_iff₀ (qe _), ← pow_add]
  exact (H m).trans (qle (by nlinarith))

variable (K s 𝒱)

theorem exists_gens : ∃ (J : Type) (_ : Fintype J) (z : J → K), (∀ j, ‖z j‖ ≤ 1) ∧ ∀ v : Emb p K → ℂ_[p], (∀ σ, ‖v σ‖ ≤ 1) →
    ∃ x : J → ℂ_[p], (∀ j, ‖x j‖ ≤ 1) ∧ ∀ σ, ∑ j, x j * embIn ℂ_[p] σ (z j) = v σ * (p : ℂ_[p]) ^ deep K := by
  have (τ : Emb p K) := Submodule.mem_span_set'.1 (mem_small (K := K) (c := fun σ => if σ = τ then (p : ℂ_[p]) ^ deep K else 0) fun σ => by
    split_ifs <;> simp [norm_p])
  choose n c g e using this
  choose z hz ez using fun τ i => (g τ i).2
  refine ⟨Σ τ, Fin (n τ), inferInstance, fun j => z j.1 j.2, fun j => (hz _ _).le, fun v hv =>
    ⟨fun j => v j.1 * (c j.1 j.2).1, fun j => mul_le (hv _) (c _ _).2, fun σ => ?_⟩⟩
  have (τ : Emb p K) : ∑ i, (c τ i).1 * embIn ℂ_[p] σ (z τ i) = if σ = τ then (p : ℂ_[p]) ^ deep K else 0 := by
    rw [← congrFun (e τ) σ, Finset.sum_apply]; simp only [ez]; rfl
  simp [Fintype.sum_sigma, mul_assoc, ← Finset.mul_sum, this]

variable {K} in
structure Hyp (h e : ℕ) (w : ℂ_[p]) {X : Type} (T : Finset X) (φ : X → Mats K N → ℂ_[p]) (u : X → Mats K N) : Prop where
  nice : ∀ x, Nice s 𝒱 w (φ x)
  bd : ∀ x ∈ T, ∀ σ, Bd ((p : ℝ)⁻¹ ^ h) (u x σ - 1)
  le : ∀ y, InIdentityComponent y → ∀ g ∈ Vec.cpt K N, ‖∑ x ∈ T, φ x (cj (mats g.val) (u x) * y)‖ ≤ (p : ℝ)⁻¹ ^ e

theorem step2 : ∃ h₀ a, ∀ h ≥ h₀, ∀ e w (X : Type) (T : Finset X) φ (u : X → Mats K N), Hyp s 𝒱 h (a * e) w T φ u → ∀ y, InIdentityComponent y →
    ∀ n : Mats K N, (∀ σ, Low (n σ)) → (∀ σ, Bd 1 (n σ)) → ‖∑ x ∈ T, φ x (cj n (u x) * y)‖ ≤ (p : ℝ)⁻¹ ^ e := by
  obtain ⟨J, _, z, z1, hz⟩ := exists_gens K
  obtain ⟨a, ha⟩ := three_circles_analytic p (Fin N × Fin N × J) (deep K + 1)
  refine ⟨(deep K + 1) * (N + 1) + deep K, a, fun h hh e w X T φ u H y hy n lo n1 => ?_⟩
  have ne := pow_ne_zero (deep K + 1) (pne (p := p))
  let G (t : Fin N × Fin N × J → ℂ_[p]) : Mats K N := fun σ => .of fun i j =>
    if i ≤ j then if i = j then 1 else 0 else ((p : ℂ_[p]) ^ (deep K + 1))⁻¹ * ∑ b, t (i, j, b) * embIn ℂ_[p] σ (z b)
  have an : MatrixAnalytic G := fun σ i j => by
    simp only [G, Matrix.of_apply]
    exact .ite _ (.const _) (.mul (.const _) (.sum fun b _ => .mul (.coord _) (.const _)))
  have det (t σ) : (G t σ).det = 1 := Low.det fun i j h => if_pos h
  choose t t1 ht using fun i j => hz (n · i j) fun σ => n1 σ i j
  have eq : G (fun b => p * t b.1 b.2.1 b.2.2) = n := by
    ext σ i j
    by_cases l : i ≤ j
    · exact (if_pos l).trans (lo σ i j l).symm
    simp only [G, Matrix.of_apply, if_neg l, mul_assoc, ← Finset.mul_sum, ht, inv_mul_eq_iff_eq_mul₀ ne]; ring
  rw [← eq]
  refine ha (fun t => ∑ x ∈ T, φ x (cj (G t) (u x) * y)) e (.sum fun x hx => (H.nice x).an ((an.cj (.const _) det).mul (.const _)) fun t ht => hy.mul fun σ => ?_)
    (fun _ _ => norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => (H.nice x).le _) (fun m => ?_) (fun b => p * t b.1 b.2.1 b.2.2) fun b => mul_le' norm_p.le (t1 _ _ _)
  · have r1 : 1 ≤ (p : ℝ) ^ (deep K + 1) := one_le_pow₀ p1.le
    refine (Bd.conj (A := G t σ) (fun i j => ?_) r1 (by rw [det, norm_one]) ((H.bd x hx σ).mono (qle hh))).mono (by rw [← pow_mul, pq])
    simp only [G, Matrix.of_apply]; split_ifs
    exacts [norm_one.trans_le r1, by simp, mul_le' (by simp [norm_p])
      (norm_sum_le_of_forall_le_of_nonneg zero_le_one fun b _ => mul_le (ht _) ((Vec.FarTwistSite.norm_embIn _ _).trans_le (z1 b)))]
  let g : Matrix (Fin N) (Fin N) K := .of fun i j => if i ≤ j then if i = j then 1 else 0 else ∑ b, (m (i, j, b) : K) * z b
  have d : g.det = 1 := Low.det (A := g) fun i j h => if_pos h
  have eq : G (fun b => (p : ℂ_[p]) ^ (deep K + 1) * m b) = mats g := by
    ext σ i j
    simp only [G, g, mats, Matrix.map_apply, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, inv_mul_cancel_left₀ ne,
      apply_ite (embIn ℂ_[p] σ), map_one, map_zero, map_sum, map_mul, map_natCast]
  have g1 : Bd 1 g := fun i j => by
    simp only [g, Matrix.of_apply]; split_ifs
    exacts [by simp, by simp, norm_sum_le_of_forall_le_of_nonneg zero_le_one fun b _ => mul_le (norm_natCast_le_one _ _) (z1 b)]
  simp only [eq]
  clear_value g
  obtain ⟨g, rfl⟩ := (Matrix.isUnit_iff_isUnit_det g).2 (by rw [d]; exact isUnit_one)
  exact H.le y hy g ⟨g1, by rw [Matrix.GeneralLinearGroup.val_det_apply, d, norm_one]⟩

variable [HasQuad K] (hp : 2 < p)
include hp

theorem step3 : ∃ h₀ a, ∀ h ≥ h₀, ∀ e w (X : Type) (T : Finset X) φ (u : X → Mats K N), ‖w‖ ≤ 1 → Hyp s 𝒱 h (a * e) w T φ u → ∀ y, InIdentityComponent y →
    (∀ σ, ∃ n b, IsLUDecomposition 1 (y σ) n b) → ‖∑ x ∈ T, top s 𝒱 w (u x) * φ x y‖ ≤ (p : ℝ)⁻¹ ^ e := by
  obtain ⟨h₀, a, S⟩ := step2 K s 𝒱
  obtain ⟨a', C⟩ := three_circles_analytic p Unit 2
  refine ⟨h₀ + N + deep K + 1, a * a', fun h hh e w X T φ u hw H y hy lu => ?_⟩
  choose n b lu using lu
  have (x) (hx : x ∈ T) (σ) := exists_isLU (qe (p := p) h).le (pow_lt_one₀ q0.le q1 (by omega)) ((H.bd x hx σ).of_sub (qe1 _)) fun i j _ => H.bd x hx σ i j
  choose! l β hl using this
  have dp : (p : ℝ)⁻¹ ^ h ≤ (p : ℝ)⁻¹ ^ deep K := qle (by omega)
  have om {v : Mats K N} (k : ∀ σ, Bd ((p : ℝ)⁻¹ ^ h) (v σ - 1)) : InIdentityComponent v := by simpa using InIdentityComponent.one.mul fun σ => (k σ).mono dp
  have n1 (σ) := (lu σ).bd.of_sub le_rfl
  have nu (σ) : IsUnit (n σ).det := (lu σ).low.det ▸ isUnit_one
  have om' {v : Mats K N} (k : ∀ σ, Bd ((p : ℝ)⁻¹ ^ deep K) (v σ - 1)) : InIdentityComponent (cj n v * y) :=
    hy.mul fun σ => (n1 σ).conj₁ (by rw [(lu σ).low.det, norm_one]) (k σ)
  let L (x) (z : ℂ_[p]) : Mats K N := fun σ => .of fun i j => z ^ (i.1 - j.1) * l x σ i j
  have bd (x) (hx : x ∈ T) {z : ℂ_[p]} (hz : ‖z‖ ≤ p) (σ) : Bd ((p : ℝ)⁻¹ ^ deep K) (L x z σ - 1) := fun i j => by
    rw [show (L x z σ - 1) i j = z ^ (i.1 - j.1) * (l x σ - 1) i j by by_cases h : i = j <;> simp [L, h], ← pq N]
    exact norm_mul_le_of_le ((norm_pow _ _).trans_le ((pow_le_pow_left₀ (norm_nonneg _) hz _).trans (pow_le_pow_right₀ p1.le (by omega))))
      (((hl x hx σ).bd i j).trans (qle (by omega)))
  have := C (fun t => ∑ x ∈ T, top s 𝒱 w (u x) * φ x (cj n (L x (1 + (p : ℂ_[p])⁻¹ * t ())) * y)) e
    (.sum fun x hx => .mul (.const _) ((H.nice x).an (((MatrixAnalytic.const n).cj (fun σ i j => (((IsPolydiscAnalytic.const 1).add (.mul (.const _) (.coord ()))).pow _).mul (.const _))
      fun _ σ => (lu σ).low.det).mul (.const y)) fun t ht => om' (bd x hx (add_le (norm_one.trans_le p1.le) (mul_le' (by simp [norm_p]) (ht ()))))))
    (fun _ _ => norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x hx => mul_le (norm_top hp hw (om (H.bd x hx))) ((H.nice x).le _))
    (fun m => ?_) (fun _ => -p) fun _ => by rw [norm_neg, norm_p]
  · refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun x hx => ?_)) this
    have z (σ) : L x 0 σ = 1 := by
      ext i j
      obtain ij | ij := le_or_gt i j
      · simp [L, (hl x hx σ).low i j ij, Nat.sub_eq_zero_of_le ij, Matrix.one_apply]
      · simp [L, ij.ne', Nat.sub_ne_zero_of_lt ij]
    rw [mul_neg, inv_mul_cancel₀ pne, add_neg_cancel, show cj n (L x 0) = 1 from funext fun σ => by rw [cj, z, mul_one]; exact Matrix.mul_nonsing_inv _ (nu σ), one_mul]
  obtain ⟨z, ez, z1⟩ : ∃ z : ℕ, 1 + (p : ℂ_[p])⁻¹ * ((p : ℂ_[p]) ^ 2 * m ()) = z ∧ ‖(z : ℂ_[p])‖ = 1 :=
    ⟨1 + p * m (), by rw [sq, mul_assoc, inv_mul_cancel_left₀ pne]; simp, by rw [norm_nat, Padic.norm_natCast_eq_one_iff]; simp⟩
  simp only [ez]
  have zK : ‖(z : K)‖ = 1 := by rw [← Vec.FarTwistSite.norm_embIn K.val, map_natCast, z1]
  let τ : Matrix (Fin N) (Fin N) ℂ_[p] := .diagonal fun i => (z : ℂ_[p]) ^ i.1
  have dia {L : Type} [NormedField L] {z : L} (h : ‖z‖ = 1) : Bd 1 (.diagonal fun i : Fin N => z ^ i.1) ∧ ‖(Matrix.diagonal fun i : Fin N => z ^ i.1).det‖ = 1 :=
    ⟨fun i j => by by_cases e : i = j <;> simp [e, h], by simp [h]⟩
  obtain ⟨g, hg, eg⟩ : ∃ g ∈ Vec.cpt K N, mats g.val = fun _ => τ :=
    ⟨Matrix.GeneralLinearGroup.mk'' (.diagonal fun i => (z : K) ^ i.1) (norm_pos_iff.1 (one_pos.trans_eq (dia zK).2.symm)).isUnit, dia zK,
      funext fun σ => (Matrix.diagonal_map (map_zero _)).trans (by simp only [τ, map_pow, map_natCast])⟩
  have ub (x hx σ) : Bd ((p : ℝ)⁻¹ ^ h) (cj (fun _ => τ) (u x) σ - 1) := (dia z1).1.conj₁ (dia z1).2 (H.bd x hx σ)
  have := S h (by omega) (a' * e) w X T φ (fun x => cj (fun _ => τ) (u x)) ⟨H.nice, ub, fun y hy g' hg' => ?_⟩ y hy n (fun σ => (lu σ).low) n1
  swap
  · have e (v : Mats K N) : cj (mats g'.val) (cj (fun _ => τ) v) = cj (mats (g' * g).val) v := by
      rw [Units.val_mul, mats_mul, eg]; funext σ; simp only [cj, Pi.mul_apply, Matrix.mul_inv_rev, mul_assoc]
    simp only [e, ← mul_assoc a]
    exact H.le y hy _ ((Vec.OverconvergentVectorExistence.compactSubgroupGL K N).mul_mem hg' hg)
  refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun x hx => ?_)) this
  have τu : IsUnit τ.det := (norm_pos_iff.1 (one_pos.trans_eq (dia z1).2.symm)).isUnit
  have inv {A : Matrix (Fin N) (Fin N) ℂ_[p]} (d : IsUnit A.det) (t : A.BlockTriangular id) : A⁻¹.BlockTriangular id :=
    have := A.invertibleOfIsUnitDet d; Matrix.blockTriangular_inv_of_blockTriangular t
  have tri {A B A' : Matrix (Fin N) (Fin N) ℂ_[p]} (a : A.BlockTriangular id) (b : B.BlockTriangular id) (c : A'.BlockTriangular id) (e : A * A' = 1) :
      (A * B * A').BlockTriangular id ∧ ∀ i, (A * B * A') i i = B i i :=
    ⟨(a.mul b).mul c, fun i => by rw [diag_mul (a.mul b) c, diag_mul a b, mul_right_comm, ← diag_mul a c, e]; simp⟩
  have t1 (σ) := tri (A := τ) (Matrix.blockTriangular_diagonal _) (hl x hx σ).up (inv τu (Matrix.blockTriangular_diagonal _)) (Matrix.mul_nonsing_inv _ τu)
  have t2 (σ) := tri (inv (lu σ).det (lu σ).up) (t1 σ).1 (lu σ).up (Matrix.nonsing_inv_mul _ (lu σ).det)
  have eq : cj n (cj (fun _ => τ) (u x)) * y = cj n (L x z) * y * fun σ => (b σ)⁻¹ * (τ * β x σ * τ⁻¹) * b σ := by
    funext σ
    have c : τ * l x σ = L x z σ * τ := by
      ext i j
      simp only [τ, L, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
      obtain ij | ij := le_or_gt j i
      · rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel ij]
      · simp [(hl x hx σ).low i j ij.le, ij.ne]
    simp only [cj, Pi.mul_apply]
    rw [(hl x hx σ).eq, ← mul_assoc τ, c, (lu σ).eq]
    simp only [mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (nu σ), Matrix.mul_nonsing_inv_cancel_left _ _ (lu σ).det]
  rw [eq, (H.nice x).mul (om' (bd x hx (z1.trans_le p1.le))) (eq ▸ om' fun σ => (ub x hx σ).mono dp) fun σ => (t2 σ).1,
    top_eq_chi_of_isLU hp hw (om (H.bd x hx)) (om fun σ => (hl x hx σ).bd) (hl x hx)]
  simp only [chi, fun σ => (t2 σ).2, fun σ => (t1 σ).2]

omit [HasQuad K] in
theorem step0 : ∃ a, ∀ e w (φ : Mats K N → ℂ_[p]), ‖w‖ ≤ 1 → Nice s 𝒱 w φ → (∀ y, InIdentityComponent y → (∀ σ, ∃ n b, IsLUDecomposition 1 (y σ) n b) → ‖φ y‖ ≤ (p : ℝ)⁻¹ ^ (a * e)) →
    ∀ y, InIdentityComponent y → ‖φ y‖ ≤ (p : ℝ)⁻¹ ^ e := by
  obtain ⟨a, C⟩ := three_circles_analytic p Unit 2
  obtain ⟨r, r1, hr⟩ := small_le K
  let D : Mats K N := fun _ => .diagonal fun j => (p : ℂ_[p]) ^ if j = 0 then 0 else 1
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ w, ‖w‖ ≤ 1 → ‖chi s 𝒱 w D‖ = (p : ℝ)⁻¹ ^ M := ⟨∑ _ : Emb p K, ∑ j, (if j = 0 then 0 else 1) * 𝒱.hw j, fun w hw => by
    simp only [chi, D, Matrix.diagonal_apply_eq, if_true, pow_zero, Finset.prod_const_one, weightPow_one hp hw, one_mul, ← pow_mul, Finset.prod_pow_eq_pow_sum, norm_pow, norm_p]⟩
  refine ⟨a * (M + 1), fun e w φ hw h H y hy => ?_⟩
  obtain rfl | e0 := e.eq_zero_or_pos
  · simpa using h.le y
  let Y (c t : ℂ_[p]) : Mats K N := fun σ => .of fun i j => if j = 0 then y σ i j else c * (1 : Matrix _ _ ℂ_[p]) i j + t * (y σ - 1) i j
  have om {c t} (hc : ‖c‖ ≤ 1) (ht : ‖t‖ ≤ 1) : InIdentityComponent (Y c t) := ⟨fun σ i j => by
    simp only [Y, Matrix.of_apply]; split_ifs
    exacts [hy.bd σ i j, add_le (mul_le hc (Bd.one i j)) (mul_le ht ((hy.bd σ).sub .one i j))], by simpa [Y] using hy.mem⟩
  have p1 : ‖(p : ℂ_[p])‖ ≤ 1 := norm_natCast_le_one _ _
  have key {t} (ht : ‖t‖ ≤ 1) : ‖φ (Y p (p * t))‖ = (p : ℝ)⁻¹ ^ M * ‖φ (Y 1 t)‖ := by
    have eq : Y p (p * t) = Y 1 t * D := by
      ext σ i j
      simp only [Y, D, Pi.mul_apply, Matrix.mul_diagonal, Matrix.of_apply]; split_ifs <;> ring
    rw [eq, h.mul (b := D) (om norm_one.le ht) (eq ▸ om p1 (mul_le p1 ht)) fun _ => Matrix.blockTriangular_diagonal _, norm_mul, hM w hw]
  have := C (fun t => φ (Y p (t ()))) ((M + 1) * e) (h.an (fun σ i j => .ite _ (.const _) (.add (.const _) (.mul (.coord ()) (.const _)))) fun t ht => om p1 (ht ()))
    (fun _ _ => h.le _) (fun m => ?_) (fun _ => p * 1) fun _ => by rw [mul_one, norm_p]
  · rw [key norm_one.le, show Y 1 1 = y by ext; simp [Y]] at this
    refine le_of_mul_le_mul_left (this.trans ?_) (qe _)
    rw [← pow_add]; exact qle (by nlinarith)
  have le : ‖(p : ℂ_[p]) * m ()‖ ≤ (p : ℝ)⁻¹ := mul_le' norm_p.le (norm_natCast_le_one _ _)
  have o := om norm_one.le (le.trans q1.le)
  beta_reduce
  rw [sq, mul_assoc, key (le.trans q1.le), ← mul_assoc a]
  refine (mul_le_of_le_one_left (norm_nonneg _) (qe1 _)).trans (H _ o fun σ => ?_)
  obtain ⟨n, b, k⟩ := exists_isLU (r := max r (p : ℝ)⁻¹) (le_max_of_le_right q0.le) (max_lt r1 q1) (o.bd σ) fun i j _ => by
    obtain rfl | j0 := eq_or_ne j 0
    · exact le_max_of_le_left (hr _ (o.mem i) σ)
    rw [Matrix.sub_apply]
    simp only [Y, Matrix.of_apply, if_neg j0, one_mul, add_sub_cancel_left]
    exact le_max_of_le_right (mul_le' le ((hy.bd σ).sub .one i j))
  exact ⟨n, b, { k with bd := k.bd.mono (max_lt r1 q1).le }⟩

theorem steps : ∃ h₀ a, ∀ h ≥ h₀, ∀ e w (X : Type) (T : Finset X) φ (u : X → Mats K N), ‖w‖ ≤ 1 → Hyp s 𝒱 h (a * e) w T φ u → ∀ y, InIdentityComponent y →
    ‖∑ x ∈ T, top s 𝒱 w (u x) * φ x y‖ ≤ (p : ℝ)⁻¹ ^ e := by
  obtain ⟨h₀, a, S⟩ := step3 K s 𝒱 hp
  obtain ⟨a', S'⟩ := step0 K s 𝒱 hp
  exact ⟨h₀ + deep K, a * a', fun h hh e w X T φ u hw H => S' e w _ hw
    (.sum fun x hx => (H.nice x).smul (norm_top hp hw (by simpa using InIdentityComponent.one.mul fun σ => (H.bd x hx σ).mono (qle (a := deep K) (by omega)))))
    (S h (by omega) _ w X T φ u hw (mul_assoc a a' e ▸ H))⟩

end ArtinAllFields.EF.An.Circ
