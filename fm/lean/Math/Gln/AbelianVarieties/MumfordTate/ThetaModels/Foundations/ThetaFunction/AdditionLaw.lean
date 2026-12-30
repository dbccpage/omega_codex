import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ComplexTorus.Basic
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ProjectiveModel.Basic
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.LowerLevel
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.Riemann

section
open Abc.AbelianVariety Abc.Galois Abc.ProjectiveModel Abc.ThetaFunction
namespace Abc.ComplexTorus

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgNumberField} {e : AlgNumbers →+* ℂ} {B : Variety M}
    {w : B.X ⟶ B.X}
  {j : RealVector (Fin g) →+ ValuedPoint B (e.comp (algebraMap M AlgNumbers))} {σ : RingAut ℂ}
section
section
open MvPolynomial

theorem additionLaw_thetaVector {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : RatVector (Fin g) →
    k} (h : IsThetaValues r e θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : HasCoarseSupport r θ) :
      HasAdditionLaws r (ratCoordinate (r ^ 2) e θ) := by
  have r0 : r ≠ 0 := by omega
  have m0 : r ^ 2 ≠ 0 := pow_ne_zero 2 r0
  have vT : ∀ a (b : LevelIndex (Fin g) (r ^ 2)), ratCoordinate (r ^ 2) e θ a b = ratTranslate e θ
    (r ^ 2 • a) (ratCharacteristic b) :=
    fun _ _ => rfl
  have : NeZero (r ^ 2) := ⟨m0⟩
  have dv : ∀ x : Fin (r ^ 2), ((r ^ 2 : ℕ) : ℤ) ∣ ((-x : Fin _) : ℕ) + (x : ℕ) := fun x => by
    rw [Fin.val_neg]
    split_ifs with q
    · simp [q]
    · rw [Nat.cast_sub x.2.le, sub_add_cancel]
  have ng : ∀ b : LevelIndex (Fin g) (r ^ 2),
    -ratCharacteristic (-b) - ratCharacteristic b ∈ integralLattice (Fin g) := fun b => by
    choose f hf using dv
    have m1 : ((r ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0
    have k : ∀ x : Fin (r ^ 2), -(((-x : Fin _) : ℕ) / ((r ^ 2 : ℕ) : ℚ)) - (x : ℕ) / (r ^ 2 : ℕ) =
        ((-f x : ℤ) : ℚ) := fun x => by
      have := congrArg (Int.cast : ℤ → ℚ) (hf x)
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at this
      rw [Int.cast_neg]
      field_simp
      linear_combination -this
    exact mem_integralLattice_iff_exists_intVector.2 ⟨(fun i => -f (b.1 i), fun i => -f (b.2 i)),
      Prod.ext (funext fun i => k _) (funext fun i => k _)⟩
  choose u u0 hu using fun b => exists_translate_eq_mul_of_sub_mem h (ng b)
  have vN : ∀ a (b : LevelIndex (Fin g) (r ^ 2)),
    ratTranslate e θ (-(r ^ 2 • a)) (ratCharacteristic b) =
      u (-b) * ratCoordinate (r ^ 2) e θ a (-b) := fun a b => by
    rw [vT, ← hu, neg_neg, ← translate_neg_neg h, neg_neg]
  obtain ⟨c, c1, c2⟩ := hs 0
  rw [zero_add] at c2
  have cd : Fintype.card (Unit ⊕ Unit ⊕ Fin r ⊕ Fin (r - 2)) = 2 * r := by simp; omega
  have rs : ∀ B : RatVector (Fin g), (r - 2) • B = r • B - 2 • B := fun B => by
    rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel hr]
  refine ⟨fun a q => ?_, fun i j l => ?_⟩
  · obtain ⟨b, b1, b2⟩ := hs (r ^ 2 • a)
    obtain ⟨z, hz⟩ := mem_integralLattice_iff_exists_intVector.1 (sq_nsmul_mem_integralLattice b1)
    obtain ⟨i, h1, -⟩ := exists_characteristic_eq_emod m0 hz
    obtain ⟨v, -, hv⟩ := exists_translate_eq_mul_of_sub_mem h h1
    have := hv (r ^ 2 • a)
    rw [← vT, q, Pi.zero_apply, mul_zero] at this
    exact mul_ne_zero (character_ne_zero h _) b2 this
  · obtain ⟨b, b1, b2⟩ :=
      hs (ratCharacteristic i - ratCharacteristic j + ∑ s, ratCharacteristic (l s))
    let o : Fin r := ⟨0, by omega⟩
    let γ : Fin r → RatVector (Fin g) :=
      Function.update (fun _ => c) o (ratCharacteristic i - ratCharacteristic j + ∑ s,
      ratCharacteristic (l s) + b)
    have g1 : ∏ s, θ (γ s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by
      rcases eq_or_ne s o with rfl | q
      · simpa [γ] using b2
      · simpa [γ, q] using c2
    obtain ⟨κ, ι, H⟩ := exists_riemann_relation_translate h r0 h₀ cd
      (Sum.elim (fun _ => ratCharacteristic j) (Sum.elim (fun _ =>
        -ratCharacteristic i) (Sum.elim γ fun s => -ratCharacteristic (l s))))
      (by
        rintro (_ | _ | s | s)
        · exact level_nsmul_characteristic_mem m0 j
        · exact smul_neg (r ^ 2) (ratCharacteristic i) ▸ neg_mem
            (level_nsmul_characteristic_mem m0 i)
        · rcases eq_or_ne s o with rfl | q
          · change r ^ 2 • γ o ∈ _
            rw [show γ o = _ from Function.update_self .., smul_add, smul_add, smul_sub,
              Finset.smul_sum]
            exact add_mem (add_mem (sub_mem (level_nsmul_characteristic_mem m0 i)
              (level_nsmul_characteristic_mem m0 j))
              (sum_mem fun s _ => level_nsmul_characteristic_mem m0 _))
                (sq_nsmul_mem_integralLattice b1)
          · change r ^ 2 • γ s ∈ _
            rw [show γ s = c from Function.update_of_ne q ..]
            exact sq_nsmul_mem_integralLattice c1
        · exact smul_neg (r ^ 2) (ratCharacteristic (l s)) ▸ neg_mem
            (level_nsmul_characteristic_mem m0 _))
      (by
        convert add_mem b1 (nsmul_mem c1 (Finset.univ \ {o}).card) using 1
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, γ,
          Finset.sum_update_of_mem (Finset.mem_univ o), Finset.sum_const, Finset.sum_neg_distrib,
          Finset.card_univ, Fintype.card_unit]
        module)
    refine ⟨∑ b, C ((∏ s, θ (γ s))⁻¹ * κ b * u (-ι b (.inr (.inl ()))) *
      ∏ s, θ (ratCharacteristic (ι b (.inr (.inr (.inr s)))))) * (X (.inl (ι b (.inl ()))) *
      X (.inl (-ι b (.inr (.inl ())))) * ∏ s, X (.inr (ι b (.inr (.inr (.inl s)))))), ?_,
      fun a b => ?_⟩
    · refine IsWeightedHomogeneous.sum _ _ _ fun b _ => IsWeightedHomogeneous.C_mul ?_ _
      rw [show ((2, r) : ℕ × ℕ) = (1, 0) + (1, 0) + ∑ _ : Fin r, (0, 1) by simp]
      exact ((isWeightedHomogeneous_X k _ _).mul (isWeightedHomogeneous_X k _ _)).mul
        (IsWeightedHomogeneous.prod _ _ (fun _ => ((0, 1) : ℕ × ℕ))
          fun s _ => isWeightedHomogeneous_X k _ _)
    · have := H (Sum.elim (fun _ => r ^ 2 • (a - b)) (Sum.elim (fun _ => -(r ^ 2 • (a + b)))
        (Sum.elim 0 fun _ => -(r ^ 2 • b)))) (-(r ^ 2 • b)) (by
          simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
          Finset.card_univ, Fintype.card_unit, Fintype.card_fin, Pi.zero_apply, rs]
          module)
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique,
        translate_neg_neg h,
        Pi.zero_apply, translate_at_zero h, sub_self, zero_sub, neg_neg,
        show r ^ 2 • (a - b) - -(r ^ 2 • b) = r ^ 2 • a by module,
        show -(r ^ 2 • (a + b)) - -(r ^ 2 • b) = -(r ^ 2 • a) by module, vN, ← vT] at this
      simp only [map_sum, map_mul, map_prod, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr]
      refine mul_left_cancel₀ g1 (Eq.trans ?_ (this.symm.trans (by ring)))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp

end

theorem thetaVector_eq_complex (m : ℕ) (a : RatVector (Fin g)) :
    ratCoordinate m (fun t => expPiI t) (fun a =>
      realTheta Ω (toRealVector a)) a = thetaCoordinate m Ω (toRealVector a) := by
  funext b
  simp only [ratCoordinate, thetaCoordinate, levelTranslate]
  congr 2
  · simp [ratSymplectic, realSymplectic, ratCharacteristic, realCharacteristic, toRealVector,
      dotProduct]
  · ext <;> simp [toRealVector, ratCharacteristic, realCharacteristic]

theorem mem_realLattice_iff_exists_eq_int {a : RealVector (Fin g)} :
    a ∈ realLattice g ↔ ∃ l, a = latticeVector l := by
  refine ⟨fun h => ?_, fun ⟨l, e⟩ => AddSubgroup.subset_closure ⟨l, e.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx.imp fun _ => Eq.symm
  | zero => exact ⟨0, latticeVector_zero.symm⟩
  | add x y _ _ p q =>
    obtain ⟨l, rfl⟩ := p
    obtain ⟨l', rfl⟩ := q
    exact ⟨_, (latticeVector_add l l').symm⟩
  | neg x _ p =>
    obtain ⟨l, rfl⟩ := p
    exact ⟨-l, by ext <;> simp [latticeVector]⟩

private theorem exists_lattice_of_thetaVector_four_eq_smul (h : IsPeriodMatrix Ω)
    {a a' : RealVector (Fin g)} {c : ℂ} (k : thetaCoordinate 4 Ω a = c • thetaCoordinate 4 Ω a') :
    ∃ l, a = a' + latticeVector l := by
  have k₁ : ∀ x, levelTranslate 1 ((4 : ℝ)⁻¹ • latticeVector x) (realTheta Ω) ((4 : ℝ) • a) =
      c * levelTranslate 1 ((4 : ℝ)⁻¹ • latticeVector x) (realTheta Ω) ((4 : ℝ) • a') := fun x => by
    obtain ⟨r, hr⟩ := exists_characteristic_integralLift_add (m := 4) x
    obtain ⟨l, hl⟩ := hr 0
    rw [show integralLift (0 : LevelIndex (Fin g) 4) = 0 from rfl, zero_add, zero_add] at hl
    have e := levelTranslate_levelTranslate 1 (realCharacteristic r) (latticeVector l) (realTheta Ω)
    rw [h.levelTranslate_latticeVector_realTheta, levelTranslate_one_smul,
      show realCharacteristic r + latticeVector l = (4 : ℝ)⁻¹ • latticeVector x by
      rw [hl, latticeVector_add, latticeVector_zsmul, smul_add, Int.cast_natCast,
        realCharacteristic_eq_smul_latticeVector]; simp [smul_smul]] at e
    have e1 := congrFun e ((4 : ℝ) • a)
    have e2 := congrFun e ((4 : ℝ) • a')
    have e3 : levelTranslate 1 (realCharacteristic r) (realTheta Ω)
      ((4 : ℝ) • a) = c * levelTranslate 1 (realCharacteristic r) (realTheta Ω) ((4 : ℝ) • a') :=
      congrFun k r
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    refine mul_left_cancel₀ (expPiI_ne_zero _) (e1.symm.trans ?_)
    rw [mul_left_comm, ← e2, e3, mul_left_comm]
  have k₂ : ∀ x a i, thetaCoordinate 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • latticeVector x) i =
      expPiI (realSymplectic (realCharacteristic i) ((4 : ℝ)⁻¹ • latticeVector x) : ℝ) * expPiI
        (-realSymplectic (latticeVector x) a : ℝ) *
        levelTranslate 1 ((4 : ℝ)⁻¹ • latticeVector (x + (2 : ℤ) • integralLift i)) (realTheta Ω)
          ((4 : ℝ) • a) := fun x a i => by
    rw [thetaCoordinate, levelTranslate, levelTranslate, realCharacteristic_eq_smul_latticeVector,
      latticeVector_add, latticeVector_zsmul, ← mul_assoc, ← expPiI_add, ← expPiI_add]
    congr 2
    · simp only [smul_add, smul_smul, realSymplectic_add_fst, realSymplectic_add_snd,
        realSymplectic_smul_fst, realSymplectic_smul_snd]
      push_cast
      ring
    · push_cast
      module
  have k₃ : ∀ x, expPiI (realSymplectic (latticeVector x) a : ℝ) • thetaCoordinate 2 Ω
    ((2 : ℝ) • a + (8 : ℝ)⁻¹ • latticeVector x) =
      (c * expPiI (realSymplectic (latticeVector x) a' : ℝ)) • thetaCoordinate 2 Ω
        ((2 : ℝ) • a' + (8 : ℝ)⁻¹ • latticeVector x) := fun x => by
    have z : ∀ t : ℝ, expPiI t * expPiI (-t : ℝ) = 1 :=
      fun t => by rw [← expPiI_add]; simp [expPiI_zero]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, k₂, k₁]
    linear_combination (expPiI (realSymplectic (realCharacteristic i)
      ((4 : ℝ)⁻¹ • latticeVector x) : ℝ) * c *
      levelTranslate 1 ((4 : ℝ)⁻¹ • latticeVector (x + (2 : ℤ) • integralLift i)) (realTheta Ω)
        ((4 : ℝ) • a')) *
        (z (realSymplectic (latticeVector x) a) - z (realSymplectic (latticeVector x) a'))
  obtain ⟨l, hl⟩ :=
    h.exists_lattice_of_thetaVector_eq_smul ((eq_inv_smul_iff₀ (expPiI_ne_zero _)).2 (k₃ 0) |>.trans
    (smul_smul _ _ _))
  rw [latticeVector_zero, smul_zero, add_zero, add_zero] at hl
  obtain rfl : a = a' + (2 : ℝ)⁻¹ • latticeVector l := by
    rw [← inv_smul_smul₀ (two_ne_zero (α := ℝ)) a, hl]
    module
  have k₄ : ∀ x, expPiI (realSymplectic (latticeVector x) a' : ℝ) * expPiI (8 * realSymplectic a'
    (latticeVector l) : ℝ) *
      expPiI (realSymplectic (latticeVector x) (latticeVector l) : ℝ) = c * expPiI
        (realSymplectic (latticeVector x) a' : ℝ) := fun x => by
    have := k₃ x
    rw [hl, add_right_comm, h.thetaCoordinate_add_latticeVector even_two, smul_smul] at this
    refine Eq.trans ?_ (smul_left_injective ℂ (h.thetaVector_ne_zero even_two two_ne_zero _) this)
    simp only [← expPiI_add, realSymplectic_add_fst, realSymplectic_add_snd,
      realSymplectic_smul_fst, realSymplectic_smul_snd]
    congr 1
    push_cast
    ring
  have k₅ : ∀ x : (Fin g → ℤ) × (Fin g → ℤ), ∃ z : ℤ, x.1 ⬝ᵥ l.2 - x.2 ⬝ᵥ l.1 = 2 * z := fun x => by
    have e0 := k₄ 0
    have e1 := k₄ x
    simp only [latticeVector_zero, show ∀ y : RealVector (Fin g), realSymplectic 0 y = 0 by
      simp [realSymplectic], Complex.ofReal_zero, expPiI_zero,
      mul_one, one_mul] at e0
    rw [← e0, mul_comm (expPiI _),
      mul_eq_left₀ (mul_ne_zero (expPiI_ne_zero _) (expPiI_ne_zero _))] at e1
    obtain ⟨z, hz⟩ :=
      exists_int_of_expPi_two_mul_eq_one (r := realSymplectic (latticeVector x)
      (latticeVector l) / 2) (by rw [mul_div_cancel₀ _ two_ne_zero, e1])
    rw [realSymplectic_latticeVector_eq_intCast, div_eq_iff two_ne_zero, mul_comm] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  choose p hp using fun i => k₅ (0, -Pi.single i 1)
  choose q hq using fun i => k₅ (Pi.single i 1, 0)
  refine ⟨(p, q), congrArg _ ?_⟩
  simp only [zero_dotProduct, neg_dotProduct, single_dotProduct, one_mul, zero_sub, neg_neg,
    sub_zero] at hp hq
  ext i <;> simp [latticeVector, hp, hq]

end

theorem additionLaw_thetaVector_four (h : IsPeriodMatrix Ω) :
    HasAdditionLaws 2 (thetaCoordinate 4 Ω) := by
  refine ⟨h.thetaVector_ne_zero (by decide) four_ne_zero, fun i i' l => ?_⟩
  obtain ⟨P, p1, p2⟩ :=
    (additionLaw_thetaVector (riemann_relations_theta h two_ne_zero) le_rfl two_ne_zero fun a => by
    obtain ⟨b, hb⟩ :=
      Function.ne_iff.1 (h.thetaVector_ne_zero even_two two_ne_zero (toRealVector ((2 : ℚ)⁻¹ • a)))
    rw [← thetaVector_eq_complex, ratCoordinate, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat,
      smul_inv_smul₀ two_ne_zero] at hb
    exact ⟨_, level_nsmul_characteristic_mem two_ne_zero b, right_ne_zero_of_mul hb⟩).law i i' l
  have c : ∀ b, Continuous fun a => thetaCoordinate 4 Ω a b := fun b =>
    (h.isHolomorphicSection_realTheta.levelTranslate h _).continuous.comp (continuous_const_smul _)
  refine ⟨P, p1, fun a b => (dense_isRationalVector.prod dense_isRationalVector).induction
    (P := fun x : RealVector _ × RealVector _ =>
    MvPolynomial.eval (Sum.elim (thetaCoordinate 4 Ω x.1) (thetaCoordinate 4 Ω x.2)) P =
      thetaCoordinate 4 Ω (x.1 + x.2) i * thetaCoordinate 4 Ω (x.1 - x.2) i' * ∏ t,
        thetaCoordinate 4 Ω x.2 (l t)) ?_
    (isClosed_eq ((MvPolynomial.continuous_eval P).comp (continuous_pi ?_)) ?_) (a, b)⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨x, rfl⟩ := exists_realVector_eq_of_rational hx
    obtain ⟨y, rfl⟩ := exists_realVector_eq_of_rational hy
    have := p2 x y
    simp only [thetaVector_eq_complex] at this
    rwa [show toRealVector (x + y) = toRealVector x + toRealVector y by ext <;> simp [toRealVector],
      show toRealVector (x - y) = toRealVector x - toRealVector y by
        ext <;> simp [toRealVector]] at this
  · rintro (s | s)
    exacts [(c s).comp continuous_fst, (c s).comp continuous_snd]
  · exact (((c i).comp (continuous_fst.add continuous_snd)).mul ((c i').comp
      (continuous_fst.sub continuous_snd))).mul (continuous_finsetProd _ fun t _ =>
        (c _).comp continuous_snd)

theorem exists_embeddedTorus_thetaVector_four (h : IsPeriodMatrix Ω) :
    ∃ Λ, (∀ a, periodPoint Ω a ∈ Λ ↔ a ∈ realLattice g) ∧
    IsTorusOver (RingHom.id ℂ) Λ (holomorphicCoordinate 4 Ω) := by
  obtain ⟨P, hP⟩ := h.exists_continuousLinearEquiv_periodMap
  obtain ⟨K, k1, k2⟩ := exists_isCompact_add_latticePoint (n := Fin g)
  have df : ∀ m, Differentiable ℂ (holomorphicCoordinate m Ω) := fun m => differentiableOn_univ.1
    (analyticOnNhd_holomorphicCoordinate (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ =>
      differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m).differentiableOn
  have mem : ∀ a, P a ∈ (realLattice g).map (P : RealVector (Fin g) →+ Fin g → ℂ) ↔
    a ∈ realLattice g := fun a =>
    AddSubgroup.mem_map_iff_mem (f := (P : RealVector (Fin g) →+ Fin g → ℂ)) P.injective
  refine ⟨_, fun a => hP ▸ mem a, df 4, fun z => ?_, fun z w => ?_, fun z t c k => ?_,
    ⟨P '' K, k1.image P.continuous, fun z => ?_⟩, fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, holomorphicVector_eq_smul h]
    exact smul_ne_zero (inv_ne_zero (expPiI_ne_zero _)) (h.thetaVector_ne_zero (by
      decide) four_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨b, rfl⟩ := P.surjective w
    rw [← map_sub, mem, mem_realLattice_iff_exists_eq_int, hP]
    refine ⟨fun ⟨c, k⟩ => ?_, fun ⟨l, k⟩ => ?_⟩
    · obtain ⟨l, rfl⟩ := exists_lattice_of_thetaVector_four_eq_smul h (a := a) (a' := b) (by
        rw [h.thetaCoordinate_eq_smul_holomorphicCoordinate, k, holomorphicVector_eq_smul h,
          smul_smul, smul_smul])
      exact ⟨l, add_sub_cancel_left _ _⟩
    · exact ⟨_, by rw [eq_add_of_sub_eq' k, holomorphicVector_eq_smul h,
        h.thetaCoordinate_add_latticeVector (by
          decide), h.thetaCoordinate_eq_smul_holomorphicCoordinate, smul_smul,
        smul_smul]⟩
  · let d : Fin 2 → Fin 4 := ![0, 2]
    let D : LevelIndex (Fin g) 2 → LevelIndex (Fin g) 4 :=
      fun b => (fun i => d (b.1 i), fun i => d (b.2 i))
    have e0 : ∀ x, ((d x : ℕ) : ℝ) / (4 : ℕ) = (x : ℕ) / (2 : ℕ) := fun x => by
      fin_cases x <;> norm_num [d]
    have e1 : ∀ b, realCharacteristic (D b) = realCharacteristic b :=
      fun b => Prod.ext (funext fun i => e0 _) (funext fun i => e0 _)
    have e2 : ∀ z, holomorphicCoordinate 2 Ω ((2 : ℂ) • z) = fun b =>
      holomorphicCoordinate 4 Ω z (D b) := fun z => funext fun b => by
      simp only [holomorphicCoordinate, e1, smul_smul]
      norm_num
    have d1 := ((df 2 ((2 : ℂ) • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul
      (2 : ℂ))).unique
      (funext e2 ▸ hasFDerivAt_pi.2 fun b => hasFDerivAt_pi'.1 (df 4 z).hasFDerivAt (D b) :
        HasFDerivAt (fun z => holomorphicCoordinate 2 Ω ((2 : ℂ) • z)) _ z)
    refine (smul_eq_zero.1 (h.eq_zero_of_fderiv_holThetaVector (z := (2 : ℂ) • z) (t := (2 : ℂ) • t)
      (c := c)
      ((DFunLike.congr_fun d1 t).trans ?_))).resolve_left two_ne_zero
    rw [e2]
    exact funext fun b => congrFun k (D b)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨x, hx, l, rfl⟩ := k2 a
    exact ⟨_, ⟨x, hx, rfl⟩, by
      rw [← map_sub, mem, add_sub_cancel_left]; exact mem_realLattice_iff_exists_eq_int.2 ⟨l, rfl⟩⟩

end Abc.ComplexTorus

end

section
open Abc.AbelianVariety Abc.Galois Abc.ThetaFunction
namespace Abc.ComplexTorus

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgNumberField} {e : AlgNumbers →+* ℂ} {B : Variety M}
    {w : B.X ⟶ B.X}
  {j : RealVector (Fin g) →+ ValuedPoint B (e.comp (algebraMap M AlgNumbers))} {σ : RingAut ℂ}

theorem additionLaw_of_algebraicTheta {k : Type} [Field k] {r : ℕ} {E : ℚ →
    k} {θ : RatVector (Fin g) → k} (h : IsThetaValues r E θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : HasCoarseSupport r θ) :
      HasAdditionLaws r (ratCoordinate (r ^ 2) E θ) := additionLaw_thetaVector h hr h₀ hs

end Abc.ComplexTorus

end
