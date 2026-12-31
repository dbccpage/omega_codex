import Gln.Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.BigCell
import Gln.ForMathlib.Compatibility.Statements
section
open scoped Matrix Classical
open WeilDeligneTheory (Mat)
noncomputable section
namespace UnitaryTraceFormula.RationalDefiniteModel
open UnitaryBaseChange.UClH
variable {n d : ℕ}
abbrev RationalSubfield : Subfield ℂ := (algebraMap ℚ ℂ).fieldRange
theorem Qf_le_subfield (K : Subfield ℂ) : RationalSubfield ≤ K := by
  rintro _ ⟨q, rfl⟩
  exact SubfieldClass.ratCast_mem K q
theorem det_mem_subfield₂ (K : Subfield ℂ) {ι : Type} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ} (h : ∀ i j, G i j ∈ K) : G.det ∈ K := by
  rw [Matrix.det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => h _ _)
theorem inv_entry_mem_subfield (K : Subfield ℂ) {ι : Type} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ} (h : ∀ i j, G i j ∈ K) (i j : ι) : G⁻¹ i j ∈ K := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  refine mul_mem (inv_mem (det_mem_subfield₂ K h)) (det_mem_subfield₂ K fun a b => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  · exact h _ _
theorem mul_entry_mem_subfield (K : Subfield ℂ) {ι : Type} [Fintype ι] {X Y : Matrix ι ι ℂ} (h : ∀ i j, X i j ∈ K) (h' : ∀ i j, Y i j ∈ K) (i j : ι) :
    (X * Y) i j ∈ K := by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (h _ _) (h' _ _)
theorem exists_lowerUpper_row_mem_subfield (K : Subfield ℂ) (g : Matrix (Fin n) (Fin n) ℂ) (hg : ∀ i j, g i j ∈ K) (k : Fin n) (h : (g.toBlock (· < k) (· < k)).det ≠ 0) :
    ∃ y : Fin n → ℂ, (∀ i, k < i → y i = 0) ∧ y k = 1 ∧ (∀ j, j < k → ∑ i, y i * g i j = 0) ∧ ∀ i, y i ∈ K := by
  let G := g.toBlock (· < k) (· < k)
  let r : {j // j < k} → ℂ := fun j => g k j.1
  let x := r ᵥ* G⁻¹
  have hx : x ᵥ* G = r := by
    simp only [x]
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h), Matrix.vecMul_one]
  have xK : ∀ i, x i ∈ K := fun i => by
    show ∑ j, r j * G⁻¹ j i ∈ K
    exact sum_mem fun j _ => mul_mem (hg _ _) (inv_entry_mem_subfield K (fun a b => hg _ _) _ _)
  refine ⟨fun i => if h : i < k then - x ⟨i, h⟩ else if i = k then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp [not_lt.2 hi.le, hi.ne']
  · simp
  · intro j hj
    rw [← Fintype.sum_subtype_add_sum_subtype (· < k)]
    have h1 : ∑ i : {i // i < k}, (if h : i.1 < k then - x ⟨i.1, h⟩ else if i.1 = k then 1 else 0) * g i.1 j
        = - r ⟨j, hj⟩ := by
      rw [← hx]
      simp only [Matrix.vecMul, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.2, G, Matrix.toBlock]
    have h2 : ∑ i : {i // ¬ i < k}, (if h : i.1 < k then - x ⟨i.1, h⟩ else if i.1 = k then 1 else 0) * g i.1 j
        = g k j := by
      rw [Finset.sum_eq_single (⟨k, lt_irrefl k⟩ : {i // ¬ i < k})]
      · simp
      · intro b _ hb
        have : b.1 ≠ k := fun e => hb (Subtype.ext e)
        simp [b.2, this]
      · simp
    rw [h1, h2]
    simp [r]
  · intro i
    dsimp only
    split_ifs
    exacts [neg_mem (xK _), one_mem _, zero_mem _]
theorem luK (K : Subfield ℂ) (g : Matrix (Fin n) (Fin n) ℂ) (hg : ∀ i j, g i j ∈ K) (h : Gd g) :
    ∃ L : Matrix (Fin n) (Fin n) ℂ, (∀ i j, i < j → L i j = 0) ∧ (∀ i, L i i = 1) ∧ (L * g).BlockTriangular id ∧ ∀ i j, L i j ∈ K := by
  choose y h1 h2 h3 h4 using fun k => exists_lowerUpper_row_mem_subfield K g hg k (h k)
  refine ⟨Matrix.of y, fun i j hij => h1 i j hij, h2, fun i j hij => ?_, h4⟩
  simpa [Matrix.mul_apply] using h3 i j hij
theorem cell_mem {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* Mat d ℂ} {w v : Fin d → ℂ}
    (hv : ∀ b : GL (Fin n) ℂ, b.val.BlockTriangular id → ξ b *ᵥ v = (∏ i, b.val i i ^ a i) • v)
    (hw : ∀ L : GL (Fin n) ℂ, (∀ i j, i < j → L.val i j = 0) → (∀ i, L.val i i = 1) → w ᵥ* ξ L = w)
    (h1 : w ⬝ᵥ v = 1) (K : Subfield ℂ) (g : GL (Fin n) ℂ) (hg : ∀ i j, g.val i j ∈ K) (hG : Gd g.val) : cf ξ w v g ∈ K := by
  obtain ⟨L, l1, l2, l3, l4⟩ := luK K g.val hg hG
  rw [matrixCoefficient_bigCell hv hw g (lowerUnitriangularGL L l1 l2) l1 l2 l3, h1, mul_one]
  exact prod_mem fun i _ => zpow_mem (mul_entry_mem_subfield K l4 hg i i) _
theorem ev_map {σ : Type} (Q : MvPolynomial σ ℚ) (x : σ → ℚ) :
    MvPolynomial.eval (fun p => (x p : ℂ)) (MvPolynomial.map (algebraMap ℚ ℂ) Q) = ((MvPolynomial.eval x Q : ℚ) : ℂ) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
theorem rat_inf : (Set.range fun q : ℚ => (q : ℂ)).Infinite :=
  Set.infinite_range_of_injective (fun a b e => by simpa using e)
theorem rat_poly {f : GL (Fin n) ℂ → ℂ} {N : ℕ} {P : MvPolynomial (Fin n × Fin n) ℂ}
    (hP : ∀ g : GL (Fin n) ℂ, f g * g.val.det ^ N = MvPolynomial.eval (fun p => g.val p.1 p.2) P)
    (hq : ∀ g : GL (Fin n) ℂ, Gd g.val → (∀ i j, g.val i j ∈ RationalSubfield) → f g ∈ RationalSubfield) :
    ∃ Q : MvPolynomial (Fin n × Fin n) ℚ, P = MvPolynomial.map (algebraMap ℚ ℂ) Q := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have π1 : ∀ q : ℚ, π (q : ℂ) = q := fun q => LinearMap.congr_fun hπ q
  let Q : MvPolynomial (Fin n × Fin n) ℚ := ∑ m ∈ P.support, MvPolynomial.monomial m (π (MvPolynomial.coeff m P))
  have ev : ∀ x : Fin n × Fin n → ℚ, MvPolynomial.eval x Q = π (MvPolynomial.eval (fun p => (x p : ℂ)) P) := fun x => by
    rw [show MvPolynomial.eval x Q = ∑ m ∈ P.support, MvPolynomial.eval x (MvPolynomial.monomial m (π (MvPolynomial.coeff m P))) from map_sum _ _ _,
      CompatibilityTheory.MvPolynomial.eval_eq' (fun p => (x p : ℂ)) P, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    have : (∏ i, (x i : ℂ) ^ m i) = ((∏ i, x i ^ m i : ℚ) : ℂ) := by push_cast; rfl
    rw [this, mul_comm (MvPolynomial.coeff m P), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  refine ⟨Q, sub_eq_zero.1 ?_⟩
  have hz : (P - MvPolynomial.map (algebraMap ℚ ℂ) Q) * dP n = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range fun q : ℚ => (q : ℂ)) (fun _ => rat_inf) fun x hx => ?_
    choose x₀ hx₀ using fun p => hx p (Set.mem_univ _)
    obtain rfl : (fun p => (x₀ p : ℂ)) = x := funext hx₀
    let m : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (x₀ (i, j) : ℂ)
    have hm : (fun p : Fin n × Fin n => (x₀ p : ℂ)) = fun p => m p.1 p.2 := rfl
    rw [map_zero, map_mul, hm, ev_dP, ← hm]
    by_cases hd : m.det = 0
    · simp [hd]
    by_cases hg : Gd m
    · let u : GL (Fin n) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero m hd
      have mq : ∀ i j, u.val i j ∈ RationalSubfield := fun i j => ⟨x₀ (i, j), rfl⟩
      obtain ⟨r, hr⟩ := hq u hg mq
      have e : (fun p : Fin n × Fin n => u.val p.1 p.2) = fun p => (x₀ p : ℂ) := rfl
      have e1 := hP u
      rw [e] at e1
      have e2 : MvPolynomial.eval (fun p => (x₀ p : ℂ)) P = ((r * ((Matrix.of fun i j => x₀ (i, j) : Matrix (Fin n) (Fin n) ℚ).det) ^ N : ℚ) : ℂ) := by
        rw [← e1, ← hr]
        have : u.val.det = (((Matrix.of fun i j => x₀ (i, j) : Matrix (Fin n) (Fin n) ℚ).det : ℚ) : ℂ) := by
          have := RingHom.map_det (Rat.castHom ℂ) (Matrix.of fun i j => x₀ (i, j) : Matrix (Fin n) (Fin n) ℚ)
          exact (congrArg Matrix.det (by ext i j; simp [u, m])).trans this.symm
        rw [this]
        push_cast
        rfl
      rw [map_sub, ev_map, ev, e2, π1]
      simp
    · obtain ⟨k, hk⟩ := not_forall.1 hg
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (not_not.1 hk)]
      simp
  exact (mul_eq_zero.1 hz).resolve_right dP_ne
end UnitaryTraceFormula.RationalDefiniteModel
end
end
section
open scoped Matrix Classical
open WeilDeligneTheory (Mat)
noncomputable section
namespace UnitaryTraceFormula.RationalDefiniteModel
open UnitaryBaseChange.UClH
variable {n d : ℕ}
theorem val_mem {f : GL (Fin n) ℂ → ℂ} {N : ℕ} {Q : MvPolynomial (Fin n × Fin n) ℚ}
    (hP : ∀ g : GL (Fin n) ℂ, f g * g.val.det ^ N = MvPolynomial.eval (fun p => g.val p.1 p.2) (MvPolynomial.map (algebraMap ℚ ℂ) Q))
    (K : Subfield ℂ) (g : GL (Fin n) ℂ) (hg : ∀ i j, g.val i j ∈ K) : f g ∈ K := by
  have d0 : g.val.det ≠ 0 := isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit)
  rw [(eq_div_iff (pow_ne_zero N d0)).2 (hP g), MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
  refine div_mem (sum_mem fun m _ => mul_mem (Qf_le_subfield K ⟨_, rfl⟩) (prod_mem fun x _ => pow_mem (hg _ _) _))
    (pow_mem (det_mem_subfield₂ K hg) _)
theorem dens_q {φ : GL (Fin n) ℂ → ℂ} {N : ℕ} {P : MvPolynomial (Fin n × Fin n) ℂ}
    (hP : ∀ g : GL (Fin n) ℂ, φ g * g.val.det ^ N = MvPolynomial.eval (fun p => g.val p.1 p.2) P)
    (h0 : ∀ g : GL (Fin n) ℂ, (∀ i j, g.val i j ∈ RationalSubfield) → φ g = 0) (g : GL (Fin n) ℂ) : φ g = 0 := by
  have hz : P * (genericPolynomialMatrix₂ n).det = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range fun q : ℚ => (q : ℂ)) (fun _ => rat_inf) fun x hx => ?_
    choose x₀ hx₀ using fun p => hx p (Set.mem_univ _)
    obtain rfl : (fun p => (x₀ p : ℂ)) = x := funext hx₀
    let m : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (x₀ (i, j) : ℂ)
    have hm : (fun p : Fin n × Fin n => (x₀ p : ℂ)) = fun p => m p.1 p.2 := rfl
    rw [map_zero, map_mul, hm, ev_det]
    by_cases hd : m.det = 0
    · simp [hd]
    let u : GL (Fin n) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero m hd
    have := hP u
    rw [h0 u fun i j => ⟨x₀ (i, j), rfl⟩, zero_mul] at this
    have e : (fun p : Fin n × Fin n => u.val p.1 p.2) = fun p => m p.1 p.2 := rfl
    rw [e] at this
    rw [← this, zero_mul]
  have d0 : (genericPolynomialMatrix₂ n).det ≠ 0 := fun e => dP_ne (n := n) (by rw [dP, e, zero_mul])
  have hP0 : P = 0 := (mul_eq_zero.1 hz).resolve_right d0
  have := hP g
  rw [hP0, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ (isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit)))
abbrev RationalPointsGL (n : ℕ) : Type := {g : GL (Fin n) ℂ // ∀ i j, g.val i j ∈ RationalSubfield}
theorem span_rat {ξ : GL (Fin n) ℂ →* Mat d ℂ} (hA : UnitaryTraceComparison.Wt.Alg ξ) (hi : WeilDeligneTheory.Irred ξ) {v : Fin d → ℂ} (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range fun h : RationalPointsGL n => ξ h.1 *ᵥ v) = ⊤ := by
  by_contra hne
  obtain ⟨φ, φ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  let u : Fin d → ℂ := fun i => φ (Pi.single i 1)
  have hu : ∀ x, φ x = u ⬝ᵥ x := fun x => by
    rw [LinearMap.pi_apply_eq_sum_univ φ x]
    simp only [dotProduct, u, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]
  obtain ⟨N, P, hP⟩ := matrixCoefficient_regular ξ hA u v
  have hz := dens_q hP fun g hg => by
    have : φ (ξ g *ᵥ v) = 0 := hφ (Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩)
    rw [hu] at this
    exact this
  have ht : ∀ y ∈ Submodule.span ℂ (Set.range fun g => ξ g *ᵥ v), φ y = 0 := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      rw [hu]
      exact hz g
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]
  rw [orb_span hi hv] at ht
  exact φ0 (LinearMap.ext fun y => ht y Submodule.mem_top)
theorem frame {ι : Type} (u : ι → Fin d → ℂ) (hs : Submodule.span ℂ (Set.range u) = ⊤) :
    ∃ e : Fin d → ι, IsUnit (Matrix.of fun a b => u (e b) a : Matrix (Fin d) (Fin d) ℂ) := by
  obtain ⟨b, hb, hsp, li⟩ := exists_linearIndependent ℂ (Set.range u)
  let B := Module.Basis.mk li (by
    rw [Subtype.range_coe, hsp, hs])
  let σ := B.indexEquiv (Pi.basisFun ℂ (Fin d))
  let B' := B.reindex σ
  have mem : ∀ i, ∃ x, u x = B' i := fun i => hb (by
    simp only [B', B, Module.Basis.reindex_apply, Module.Basis.mk_apply]
    exact (σ.symm i).2)
  choose e he using mem
  refine ⟨e, ?_⟩
  have : (Matrix.of fun a b => u (e b) a : Matrix (Fin d) (Fin d) ℂ) = (Pi.basisFun ℂ (Fin d)).toMatrix B' := by
    ext a c
    simp [Module.Basis.toMatrix_apply, he]
  rw [this]
  let := (Pi.basisFun ℂ (Fin d)).invertibleToMatrix B'
  exact isUnit_of_invertible _
theorem model {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : ∃ A Ai : Mat d ℂ, A * Ai = 1 ∧ Ai * A = 1 ∧
    ∀ K : Subfield ℂ, ∀ g : GL (Fin n) ℂ, (∀ i j, g.val i j ∈ K) → ∀ i j, (A * ξ g * Ai) i j ∈ K := by
  obtain ⟨w, hw0, hw⟩ := ex_w h
  obtain ⟨hA, hi, v, hv0, hv⟩ := h
  have c := w_v hA hi hv0 hw0 hv hw
  let u : Fin d → ℂ := (w ⬝ᵥ v)⁻¹ • w
  have u0 : u ≠ 0 := smul_ne_zero (inv_ne_zero c) hw0
  have hu : ∀ L : GL (Fin n) ℂ, (∀ i j, i < j → L.val i j = 0) → (∀ i, L.val i i = 1) → u ᵥ* ξ L = u :=
    fun L a b => by rw [Matrix.smul_vecMul, hw L a b]
  have u1 : u ⬝ᵥ v = 1 := by simp only [u, smul_dotProduct, smul_eq_mul]; exact inv_mul_cancel₀ c
  obtain ⟨N, P, hP⟩ := matrixCoefficient_regular ξ hA u v
  obtain ⟨Q, rfl⟩ := rat_poly hP fun g hG hg => cell_mem hv hu u1 RationalSubfield g hg hG
  have val := val_mem hP
  obtain ⟨e, hD⟩ := frame _ (span_rat hA hi hv0)
  obtain ⟨e', hE⟩ := frame _ (span_rat (transposeRep_algebraic hA) (transposeRep_irreducible hi) u0)
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun a b => (ξ (e b).1 *ᵥ v) a
  let A : Matrix (Fin d) (Fin d) ℂ := (Matrix.of fun a b => (trR ξ (e' b).1 *ᵥ u) a)ᵀ
  have hAu : IsUnit A := (Matrix.isUnit_transpose _).2 hE
  have rowA : ∀ a, A a = u ᵥ* ξ (gT (e' a).1) := fun a => by
    show trR ξ (e' a).1 *ᵥ u = _
    rw [transposeRep_apply, Matrix.mulVec_transpose]
  have key : ∀ g, ∀ a b, (A * ξ g * D) a b = cf ξ u v (gT (e' a).1 * g * (e b).1) := fun g a b => by
    have : (fun i => (ξ g * D) i b) = ξ g *ᵥ (ξ (e b).1 *ᵥ v) := by ext i; rfl
    rw [Matrix.mul_assoc, Matrix.mul_apply', this, rowA, cf, map_mul, map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact (Matrix.dotProduct_mulVec _ _ _).symm
  have G : ∀ K : Subfield ℂ, ∀ g : GL (Fin n) ℂ, (∀ i j, g.val i j ∈ K) → ∀ a b, (A * ξ g * D) a b ∈ K := fun K g hg a b => by
    rw [key]
    refine val K _ ?_
    have e1 : ∀ i j, (gT (e' a).1).val i j ∈ K := fun i j => Qf_le_subfield K ((e' a).2 j i)
    have e2 : ∀ i j, (e b).1.val i j ∈ K := fun i j => Qf_le_subfield K ((e b).2 i j)
    exact mul_entry_mem_subfield K (mul_entry_mem_subfield K e1 hg) e2
  have hB : IsUnit (A * D) := hAu.mul hD
  have BB : (A * D) * (A * D)⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hB)
  have c1 : A * (D * (A * D)⁻¹) = 1 := by rw [← Matrix.mul_assoc]; exact BB
  refine ⟨A, D * (A * D)⁻¹, c1, mul_eq_one_comm.1 c1, fun K g hg i j => ?_⟩
  have e : A * ξ g * (D * (A * D)⁻¹) = (A * ξ g * D) * (A * D)⁻¹ := by simp only [Matrix.mul_assoc]
  have e1 : A * D = A * ξ 1 * D := by simp
  rw [e]
  refine mul_entry_mem_subfield K (G K g hg) (inv_entry_mem_subfield K fun a b => ?_) i j
  rw [e1]
  refine G K 1 (fun a b => ?_) a b
  rw [Units.val_one, Matrix.one_apply]
  split_ifs
  exacts [one_mem _, zero_mem _]
end UnitaryTraceFormula.RationalDefiniteModel
end
end
