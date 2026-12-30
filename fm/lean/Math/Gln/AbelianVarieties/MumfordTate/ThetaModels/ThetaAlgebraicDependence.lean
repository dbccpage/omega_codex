import Gln.AbelianVarieties.MumfordTate.ThetaModels.ThetaGaloisLaw

open Abc.ThetaFunction Abc.ComplexTorus Matrix Complex

namespace MumfordTateTateForms.Bridge

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def sp {R : Type} (x : Fin (g + g) → R) : (Fin g → R) × (Fin g → R) :=
  (fun i => x (Fin.castAdd g i), fun i => x (Fin.natAdd g i))

def spL (g : ℕ) : (Fin (g + g) → ℝ) ≃ₗ[ℝ] RealVector (Fin g) where
  toFun := sp
  invFun a := Fin.append a.1 a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Fin.append_castAdd_natAdd
  right_inv a := by
    ext i
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _

noncomputable def PP (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin (g + g)) ℂ :=
  of fun i => Fin.append (Ω i) (Pi.single i 1)

noncomputable def et (g : ℕ) : Matrix (Fin g) (Fin (g + g)) ℂ :=
  of fun i => Fin.append (Pi.single i (-(2 * Real.pi * I))) 0

def IntegralFormMatrix (g : ℕ) : Matrix (Fin (g + g)) (Fin (g + g)) ℤ :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 1 (-1) 0)

theorem periodMatrix_mulVec_eq_add (x) : PP Ω *ᵥ x = Ω *ᵥ (sp x).1 + (sp x).2 := by
  ext i
  simp only [PP, mulVec, dotProduct, of_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    sp, Pi.add_apply, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem et_mul (x) : et g *ᵥ x = (-(2 * Real.pi * I)) • (sp x).1 := by
  ext i
  simp only [et, mulVec, dotProduct, of_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    sp, Pi.smul_apply, Pi.zero_apply, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero, smul_eq_mul]

theorem standardForm_eq_dotProduct_sub_dotProduct (x y) : IntMatrixBilinearForm (IntegralFormMatrix g) x y = (sp x).1 ⬝ᵥ (sp y).2 - (sp x).2 ⬝ᵥ (sp y).1 := by
  simp only [IntMatrixBilinearForm, IntegralFormMatrix, Fin.sum_univ_add, reindex_apply, submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, sp, dotProduct]
  generalize (fun i => x (Fin.natAdd g i)) = a
  simp [one_apply, sub_eq_add_neg]

theorem isUnit_integralFormMatrix : IsUnit (IntegralFormMatrix g) := by
  refine IsUnit.of_mul_eq_one (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 (-1) 1 0)) ?_
  simp [IntegralFormMatrix, submatrix_mul_equiv, fromBlocks_multiply]

theorem periodMatrix_mulVec_ofReal_eq_periodPoint (x) : PP Ω *ᵥ rc x = periodPoint Ω (sp x) := periodMatrix_mulVec_eq_add _

theorem standardForm_ofReal_eq_realSymplectic (x y) : IntMatrixBilinearForm (IntegralFormMatrix g) (rc x) (rc y) = realSymplectic (sp x) (sp y) := by
  rw [standardForm_eq_dotProduct_sub_dotProduct, realSymplectic, ofReal_sub, ← complexOfReal_dotProduct, ← complexOfReal_dotProduct]
  rfl

theorem rq_eq {n : ℕ} (N : ℕ) (m : Fin n → ℤ) : rq N m = rc fun a => (m a : ℝ) / N := by
  ext; simp [rq, rc]

theorem intVecToComplex_eq_realVecToComplex {n : ℕ} (m : Fin n → ℤ) : zc m = rc fun a => (m a : ℝ) := by
  ext; simp [zc, rc]

theorem split_mem_realLattice_iff {x : Fin (g + g) → ℝ} : sp x ∈ realLattice g ↔ ∀ a, ∃ m : ℤ, x a = m := by
  rw [mem_realLattice_iff_exists_eq_int]
  constructor
  · rintro ⟨l, hl⟩ a
    induction a using Fin.addCases with
    | left i => exact ⟨_, congrFun (congrArg Prod.fst hl) i⟩
    | right i => exact ⟨_, congrFun (congrArg Prod.snd hl) i⟩
  · intro h
    choose m hm using h
    obtain rfl : x = fun a => (m a : ℝ) := funext hm
    exact ⟨sp m, rfl⟩

theorem exists_matrix {U : RealVector (Fin g) →ₗ[ℝ] RealVector (Fin g)}
    (h : ∀ l ∈ realLattice g, U l ∈ realLattice g) :
    ∃ M : Matrix (Fin (g + g)) (Fin (g + g)) ℤ, ∀ (m : Fin (g + g) → ℤ) (c : ℝ),
      U (sp fun a => (m a : ℝ) / c) = sp fun a => ((M *ᵥ m) a : ℝ) / c := by
  let V := (spL g).symm.toLinearMap ∘ₗ U ∘ₗ (spL g).toLinearMap
  have hV : ∀ x, sp (V x) = U (sp x) := fun x => (spL g).apply_symm_apply _
  choose M hM using fun a b => (split_mem_realLattice_iff (x := V (Pi.single b 1))).1 (by
    rw [hV]
    exact h _ (split_mem_realLattice_iff.2 fun a => ⟨if a = b then 1 else 0, by simp [Pi.single_apply]⟩)) a
  refine ⟨of M, fun m c => (hV _).symm.trans (congrArg _ ?_)⟩
  rw [← LinearMap.toMatrix'_mulVec V]
  ext a
  simp only [mulVec, dotProduct, LinearMap.toMatrix'_apply, hM, of_apply]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem y_eq (h : IsPeriodMatrix Ω) (β x) (c : ℂ) :
    exp (-(1 / 2) * ((et g *ᵥ rc x) ⬝ᵥ (PP Ω *ᵥ rc x))) * (th Ω β (PP Ω *ᵥ rc x) / c)
      = T Ω β (sp x) / c := by
  rw [T_eq h, periodMatrix_mulVec_ofReal_eq_periodPoint, et_mul, smul_dotProduct, mul_div_assoc, expPiI, qq]
  congr 2
  change _ * (_ * (complexOfReal (sp x).1 ⬝ᵥ _)) = _
  ring

theorem T_zero (h : IsPeriodMatrix Ω) (β) : T Ω β 0 = th Ω β 0 := by
  have : periodPoint Ω 0 = 0 := by
    ext; simp [periodPoint, complexOfReal, mulVec, dotProduct]
  rw [T_eq h, qq, this, dotProduct_zero, expPiI_zero, one_mul]

theorem fib {B J : Type} [Fintype B] [Fintype J] [DecidableEq J] (f : B → J) (κ : B → ℂ)
    (G : J → ℂ) : ∑ i, (∑ b, if f b = i then κ b else 0) * G i = ∑ b, κ b * G (f b) := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem fib4 {B J : Type} [Fintype B] [Fintype J] (f : B → J × J × J × J) (κ : B → ℂ)
    (hκ : ∀ b, κ b ∈ ComplexAlgebraicNumbers) : ∃ κ' : J × J × J × J → ℂ, (∀ s, κ' s ∈ ComplexAlgebraicNumbers) ∧ ∀ G : J → J → J → J → ℂ,
      ∑ r, ∑ s, ∑ t, ∑ u, κ' (r, s, t, u) * G r s t u =
        ∑ b, κ b * G (f b).1 (f b).2.1 (f b).2.2.1 (f b).2.2.2 := by
  classical
  refine ⟨fun s => ∑ b, if f b = s then κ b else 0,
    fun s => sum_mem fun b _ => by split_ifs; exacts [hκ b, zero_mem _], fun G => ?_⟩
  rw [← fib f κ fun s => G s.1 s.2.1 s.2.2.1 s.2.2.2]
  simp only [Fintype.sum_prod_type]

theorem exists_riemann_theta_relation (h : IsPeriodMatrix Ω) (i j : ThetaIndexType g) :
    ∃ (p q : ThetaIndexType g) (κ : ThetaIndexType g × ThetaIndexType g × ThetaIndexType g × ThetaIndexType g → ℂ), (∀ s, κ s ∈ ComplexAlgebraicNumbers) ∧ th Ω p 0 ≠ 0 ∧
      th Ω q 0 ≠ 0 ∧ ∀ z c a, th Ω i (z + c) * th Ω j (z - c) * (th Ω p a * th Ω q a)
      = ∑ r, ∑ s, ∑ t, ∑ u, κ (r, s, t, u) *
        (th Ω r z * th Ω s z * (th Ω t (a + c) * th Ω u (a - c))) := by
  classical
  have c4 := fun β : ThetaIndexType g => level_nsmul_characteristic_mem four_ne_zero β
  obtain ⟨p, p1, p2⟩ := support h (a := -(ratCharacteristic i + ratCharacteristic j))
    (by rw [smul_neg, smul_add]; exact neg_mem (add_mem (c4 i) (c4 j)))
  obtain ⟨q, q1, q2⟩ := support h (a := 0) (by simp)
  obtain ⟨κ, ι, k1, k2⟩ := four h ![i, j, p, q] (by
    convert add_mem p1 q1 using 1
    simp only [Fin.sum_univ_four, cons_val_zero, cons_val_one, cons_val]
    module)
  obtain ⟨κ', f1, f2⟩ := fib4 (fun b => (ι b 2, ι b 3, ι b 1, ι b 0)) κ k1
  refine ⟨p, q, κ', f1, p2, q2, fun z c a => ?_⟩
  rw [f2 fun r s t u => th Ω r z * th Ω s z * (th Ω t (a + c) * th Ω u (a - c))]
  have := k2 ![z + c, z - c, a, a]
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, cons_val_zero, cons_val_one, cons_val] at this
  rw [show (1 / 2 : ℂ) • (z + c + (z - c) + a + a) = z + a by module,
    show z + a - (z + c) = a - c by abel, show z + a - (z - c) = a + c by abel,
    add_sub_cancel_right] at this
  rw [← mul_assoc, this]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem exists_theta_pow_four_eq_sum_thetaNull_mul (h : IsPeriodMatrix Ω) (i : ThetaIndexType g) :
    ∃ (κ : LevelIndex (Fin g) 2 → ℂ) (ι : LevelIndex (Fin g) 2 → Fin 4 → ThetaIndexType g), (∀ s, κ s ∈ ComplexAlgebraicNumbers) ∧
      ∀ z, th Ω i z ^ 4 = ∑ b, κ b * (th Ω (ι b 1) 0 * th Ω (ι b 2) 0 * th Ω (ι b 3) 0) *
        th Ω (ι b 0) (z + z) := by
  obtain ⟨j, u, u1, u2, u3⟩ := even h i
  obtain ⟨κ, ι, k1, k2⟩ := four h ![j, i, i, i] (by
    convert add_mem (nsmul_mem u2 2) (level_nsmul_characteristic_mem four_ne_zero i) using 1
    simp only [Fin.sum_univ_four, cons_val_zero, cons_val_one, cons_val]
    module)
  refine ⟨fun b => u * κ b, ι, fun b => mul_mem u1 (k1 b), fun z => ?_⟩
  have := k2 ![-z, z, z, z]
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, cons_val_zero, cons_val_one, cons_val] at this
  rw [show (1 / 2 : ℂ) • (-z + z + z + z) = z by module, sub_neg_eq_add, sub_self] at this
  have v := u3 (-z)
  rw [neg_neg] at v
  calc _ = u * (th Ω j (-z) * th Ω i z * th Ω i z * th Ω i z) := by
        linear_combination th Ω i z ^ 3 * v
    _ = _ := by
        rw [this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring

theorem function_is_analytic (h : IsPeriodMatrix Ω) (β) : AnalyticOnNhd ℂ (th Ω β) Set.univ := fun z hz =>
  analyticAt_pi_iff.1 (analyticOnNhd_holomorphicCoordinate (Ω := fun _ => Ω)
    (z := fun z : Fin g → ℂ => (1 / 4 : ℂ) • z) isOpen_univ (fun _ _ => differentiableOn_const _)
      (by fun_prop) (fun _ _ => h) 4 z hz) β

theorem th_nz (h : IsPeriodMatrix Ω) (z) : ∃ β, th Ω β z ≠ 0 := by
  obtain ⟨Λ, -, tk⟩ := exists_embeddedTorus_thetaVector_four h
  exact Function.ne_iff.1 (tk.ne _)

theorem th_inj (h : IsPeriodMatrix Ω) {x y} {c : ℂ}
    (k : ∀ β, th Ω β (periodPoint Ω x) = c * th Ω β (periodPoint Ω y)) :
    x - y ∈ realLattice g := by
  obtain ⟨Λ, l1, tk⟩ := exists_embeddedTorus_thetaVector_four h
  have := nsmul_mem ((tk.inj _ _).1 ⟨c, funext k⟩) 4
  refine (l1 _).1 ?_
  convert this using 1
  rw [sub_eq_add_neg, periodMap_add, periodMap_neg]
  module

theorem theta_map_immersion (h : IsPeriodMatrix Ω) {z v} {c : ℂ}
    (k : ∀ β, fderiv ℂ (th Ω β) z v = c * th Ω β z) : v = 0 := by
  obtain ⟨Λ, -, tk⟩ := exists_embeddedTorus_thetaVector_four h
  have := tk.imm ((1 / 4 : ℂ) • z) ((1 / 4 : ℂ) • v) c (funext fun β => by
    have d := (hasFDerivAt_pi'.1 ((tk.diff ((1 / 4 : ℂ) • z)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul (1 / 4 : ℂ))) β).fderiv
    exact (congrArg (· v) d).symm.trans (k β))
  simpa using this

theorem th_dep (h : IsPeriodMatrix Ω) (o : ThetaIndexType g) (t : Option (Fin g) → ThetaIndexType g) :
    ∃ Q : MvPolynomial (Option (Fin g)) ℂ, Q ≠ 0 ∧
      ∀ z, th Ω o z ≠ 0 → MvPolynomial.eval (fun s => th Ω (t s) z / th Ω o z) Q = 0 := by
  obtain ⟨Λ, -, tk⟩ := exists_embeddedTorus_thetaVector_four h
  obtain ⟨C, c1, c2⟩ := tk.cpt
  obtain ⟨Q, q0, q1⟩ := Quotient.exists_relation_of_periodic (E := Fin g → ℂ) (by simp)
    (F := fun z s => th Ω (t s) z / th Ω o z)
    (fun s => Quotient.isLocalQuotient_div (fun a => function_is_analytic h _ a trivial)
      fun a => function_is_analytic h _ a trivial) (c1.image (continuous_const_smul (4 : ℂ))) fun z => by
      obtain ⟨w, w1, w2⟩ := c2 ((1 / 4 : ℂ) • z)
      refine ⟨(4 : ℂ) • w - z, ⟨w, w1, by simp⟩, fun y => ?_⟩
      obtain ⟨c, hc⟩ := (tk.inj ((1 / 4 : ℂ) • (y + ((4 : ℂ) • w - z))) ((1 / 4 : ℂ) • y)).2
        (by convert neg_mem w2 using 1; module)
      have c0 : c ≠ 0 := fun k => tk.ne _ (by rw [hc, k, zero_smul])
      ext s
      simp only [th, hc, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ c0]
  exact ⟨Q, q0, fun z hz => q1 z (continuousAt_pi.2 fun s =>
    (function_is_analytic h _ z trivial).continuousAt.div (function_is_analytic h _ z trivial).continuousAt hz)⟩

end MumfordTateTateForms.Bridge
