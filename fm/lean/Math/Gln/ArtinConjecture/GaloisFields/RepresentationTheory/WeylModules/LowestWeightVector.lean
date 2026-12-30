import Gln.ArtinConjecture.GaloisFields.Families.SemilinearTransport.WeylData
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LowestWeightTensorModel
open ArtinGalois.Fam ArtinGaloisProofs.NormalizedDiagonalPreservesLattice ArtinGaloisProofs.CoefficientTransportOperators
variable {L : Type} [Field L] [CharZero L] {n : ℕ}

structure TensorLowestWeightVector (L : Type) [Field L] [CharZero L] (n : ℕ) where
  m : ℕ
  k : ℕ
  a : Fin n → ℤ
  v : TensorPowerDetModel L n m
  lw : ∀ b : GL (Fin n) L, (∀ i j, i < j → b.val i j = 0) → tensorPowerDetRep L n m k b v = (∏ i, b.val i i ^ a i) • v

abbrev TensorLowestWeightVector.ofW {a : Fin n → ℤ} (W : WeylData L n a) : TensorLowestWeightVector L n := ⟨W.m, W.k, a, W.v, W.lw⟩

variable (W1 W2 : TensorLowestWeightVector L n)

def pr2 (g : GL (Fin n) L) : (TensorPowerDetModel L n W1.m × TensorPowerDetModel L n W2.m) →ₗ[L] (TensorPowerDetModel L n W1.m × TensorPowerDetModel L n W2.m) :=
  (tensorPowerDetRep L n W1.m W1.k g).prodMap (tensorPowerDetRep L n W2.m W2.k g)

lemma pairRep_mul (g h : GL (Fin n) L) (x : TensorPowerDetModel L n W1.m × TensorPowerDetModel L n W2.m) :
    pr2 W1 W2 (g * h) x = pr2 W1 W2 g (pr2 W1 W2 h x) := by
  simp [pr2, map_mul]

def UpperTriangularPairOrbitSpan : Submodule L (TensorPowerDetModel L n W1.m × TensorPowerDetModel L n W2.m) :=
  Submodule.span L {x | ∃ u : GL (Fin n) L, (∀ i j, j < i → u.val i j = 0) ∧ x = pr2 W1 W2 u (W1.v, W2.v)}

def Stab (g : GL (Fin n) L) : Prop := ∀ x ∈ UpperTriangularPairOrbitSpan W1 W2, pr2 W1 W2 g x ∈ UpperTriangularPairOrbitSpan W1 W2

lemma stab_mul {g h : GL (Fin n) L} (hg : Stab W1 W2 g) (hh : Stab W1 W2 h) : Stab W1 W2 (g * h) :=
  fun x hx => by rw [pairRep_mul]; exact hg _ (hh x hx)

lemma stab_upper {g : GL (Fin n) L} (hg : ∀ i j, j < i → g.val i j = 0) : Stab W1 W2 g := by
  intro x hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨u, hu, rfl⟩
    refine Submodule.subset_span ⟨g * u, ?_, (pairRep_mul W1 W2 g u _).symm⟩
    exact Matrix.BlockTriangular.mul (b := id) (fun i j h => hg i j h) (fun i j h => hu i j h)
  · simp
  · intro y z _ _ hy hz; rw [map_add]; exact add_mem hy hz
  · intro r y _ hy; rw [map_smul]; exact Submodule.smul_mem _ r hy

lemma stab_simple {p q : Fin n} (hpq : p.val = q.val + 1) (h : p ≠ q) (t : L) : Stab W1 W2 (tv p q h t) := by
  have hqp : q < p := by rw [Fin.lt_def]; omega
  intro x hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨u, hu, rfl⟩
    rw [← pairRep_mul]
    have good : ∀ s : L, u.val p p + s * u.val q p ≠ 0 →
        pr2 W1 W2 (tv p q h s * u) (W1.v, W2.v) ∈ UpperTriangularPairOrbitSpan W1 W2 := by
      intro s hs
      set M : GL (Fin n) L := tv p q h s * u with hMdef
      have hM : ∀ i j, M.val i j = u.val i j + (if i = p then s * u.val q j else 0) := by
        intro i j
        show (Matrix.transvection p q s * u.val) i j = _
        by_cases hi : i = p
        · subst hi; simp
        · simp [hi]
      set r : L := M.val p q / M.val p p
      let u' : GL (Fin n) L := M * tv p q h (-r)
      have hpp : M.val p p ≠ 0 := by rw [hM, if_pos rfl]; exact hs
      have hu' : ∀ i j, j < i → u'.val i j = 0 := by
        intro i j hij
        show (M.val * Matrix.transvection p q (-r)) i j = 0
        by_cases hj : j = q
        · subst hj
          rw [Matrix.mul_transvection_apply_same]
          by_cases hi : i = p
          · subst hi; simp only [r]; field_simp; ring
          · have : p < i := by
              have h1 : i.val ≠ p.val := fun e => hi (Fin.ext e)
              rw [Fin.lt_def] at hij ⊢; omega
            rw [hM, hM, if_neg hi, if_neg hi, hu _ _ hij, hu _ _ this]; simp
        · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hj, hM, hu _ _ hij]
          by_cases hi : i = p
          · subst hi
            have : j < q := by
              have h1 : j.val ≠ q.val := fun e => hj (Fin.ext e)
              rw [Fin.lt_def] at hij ⊢; omega
            simp [hu _ _ this]
          · simp [hi]
      have e : tv p q h s * u = u' * tv p q h r := by
        apply Units.ext
        show M.val = M.val * Matrix.transvection p q (-r) * Matrix.transvection p q r
        rw [mul_assoc, Matrix.transvection_mul_transvection_same _ _ h]; simp
      rw [show M = u' * tv p q h r from e, pairRep_mul]
      have hb : ∀ i j, i < j → (tv p q h r).val i j = 0 := fun i j hij => by
        rw [transvectionUnit_val]
        simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hij.ne, zero_add]
        exact Matrix.single_apply_of_ne _ _ _ _ _ (by rintro ⟨rfl, rfl⟩; exact lt_asymm hij hqp)
      have hd : ∀ i, (tv p q h r).val i i = 1 := fun i => by
        rw [transvectionUnit_val]
        simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq]
        rw [Matrix.single_apply_of_ne _ _ _ _ _ (by rintro ⟨rfl, rfl⟩; exact h rfl), add_zero]
      have e1 := W1.lw _ hb
      have e2 := W2.lw _ hb
      simp only [hd, _root_.one_zpow, Finset.prod_const_one, one_smul] at e1 e2
      refine Submodule.subset_span ⟨u', hu', ?_⟩
      congr 1
      simp [pr2, e1, e2]
    by_contra hn
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    obtain ⟨P1, h1⟩ := exists_polynomial_transvection W1.k p q h (tensorPowerDetRep L n W1.m W1.k u W1.v) (f.comp (LinearMap.inl L _ _))
    obtain ⟨P2, h2⟩ := exists_polynomial_transvection W2.k p q h (tensorPowerDetRep L n W2.m W2.k u W2.v) (f.comp (LinearMap.inr L _ _))
    have hP : ∀ s, f (pr2 W1 W2 (tv p q h s * u) (W1.v, W2.v)) = (P1 + P2).eval s := by
      intro s
      rw [Polynomial.eval_add, ← h1, ← h2, pairRep_mul]
      simp [pr2, ← map_add]
    have hz : P1 + P2 = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono (s := {s : L | u.val p p + s * u.val q p ≠ 0}) ?_ ?_
      · intro s hs
        show (P1 + P2).eval s = 0
        rw [← hP]
        exact (Submodule.eq_bot_iff _).1 hf _ (Submodule.mem_map_of_mem (good s hs))
      · have hp0 : u.val p p ≠ 0 := by
          have hd : u.val.det ≠ 0 := (Matrix.isUnits_det_units u).ne_zero
          rw [Matrix.det_of_upperTriangular (fun i j h => hu i j h), Finset.prod_ne_zero_iff] at hd
          exact hd p (Finset.mem_univ p)
        refine Set.Finite.infinite_compl (s := {s : L | u.val p p + s * u.val q p = 0}) (Set.Subsingleton.finite ?_)
        intro s hs s' hs'
        simp only [Set.mem_setOf_eq] at hs hs'
        by_cases hq : u.val q p = 0
        · rw [hq] at hs; simp [hp0] at hs
        · exact mul_right_cancel₀ hq (by linear_combination hs - hs')
    exact hf0 (by rw [hP, hz, Polynomial.eval_zero])
  · simp
  · intro y z _ _ hy hz; rw [map_add]; exact add_mem hy hz
  · intro r y _ hy; rw [map_smul]; exact Submodule.smul_mem _ r hy

lemma stab_transvection₂ (i j : Fin n) (h : i ≠ j) (t : L) : Stab W1 W2 (tv i j h t) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · refine stab_upper W1 W2 fun a b hab => ?_
    rw [transvectionUnit_val]
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hab.ne', zero_add]
    exact Matrix.single_apply_of_ne _ _ _ _ _ (by rintro ⟨rfl, rfl⟩; exact lt_asymm hab hlt)
  · induction hd : i.val - j.val using Nat.strong_induction_on generalizing i j t with
    | _ d ih =>
      rw [Fin.lt_def] at hgt
      by_cases hs : i.val = j.val + 1
      · exact stab_simple W1 W2 hs h t
      · let k : Fin n := ⟨j.val + 1, by have := i.isLt; omega⟩
        have hik : i ≠ k := fun e => hs (congrArg Fin.val e)
        have hkj : k ≠ j := fun e => by simpa [k] using congrArg Fin.val e
        have a1 : ∀ s, Stab W1 W2 (tv i k hik s) := fun s =>
          ih (i.val - (j.val + 1)) (by omega) i k hik s (by show k.val < i.val; simp only [k]; omega) rfl
        have a2 : ∀ s, Stab W1 W2 (tv k j hkj s) := fun s => stab_simple W1 W2 rfl hkj s
        have e : tv i j h t = tv i k hik t * tv k j hkj 1 * tv i k hik (-t) * tv k j hkj (-1) := by
          apply Units.ext
          simp only [Units.val_mul, transvectionUnit_val, Matrix.transvection, mul_add, add_mul, one_mul, mul_one,
            Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, Ne, hik.symm, h.symm, hkj.symm,
            not_false_eq_true, add_zero, zero_add, zero_mul, mul_neg, neg_mul, mul_zero]
          simp only [show ∀ (a b : Fin n) (x : L), Matrix.single a b (-x) = -Matrix.single a b x from
            fun a b x => by ext a' b'; simp only [Matrix.single_apply, Matrix.neg_apply]; split_ifs <;> simp]
          abel
        rw [e]
        exact stab_mul W1 W2 (stab_mul W1 W2 (stab_mul W1 W2 (a1 t) (a2 1)) (a1 (-t))) (a2 (-1))

lemma stab_all (g : GL (Fin n) L) : Stab W1 W2 g := by
  have key : ∃ g' : GL (Fin n) L, g'.val = g.val ∧ Stab W1 W2 g' := by
    refine Matrix.diagonal_transvection_induction_of_det_ne_zero
      (fun M => ∃ g' : GL (Fin n) L, g'.val = M ∧ Stab W1 W2 g') g.val
      (Matrix.isUnits_det_units g).ne_zero ?_ ?_ ?_
    · intro D hD
      exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hD, rfl,
        stab_upper W1 W2 fun i j h => Matrix.diagonal_apply_ne _ h.ne'⟩
    · intro T
      exact ⟨tv T.i T.j T.hij T.c, rfl, stab_transvection₂ W1 W2 _ _ _ _⟩
    · rintro A B _ _ ⟨g1, rfl, h1⟩ ⟨g2, rfl, h2⟩
      exact ⟨g1 * g2, rfl, stab_mul W1 W2 h1 h2⟩
  obtain ⟨g', e, h⟩ := key
  rw [← Units.ext e]; exact h

lemma v_mem : (W1.v, W2.v) ∈ UpperTriangularPairOrbitSpan W1 W2 :=
  Submodule.subset_span ⟨1, fun i j h => Matrix.one_apply_ne h.ne', by simp [pr2]⟩

def UpperTriangularOrbitSpan₂ : Submodule L (TensorPowerDetModel L n W1.m) :=
  Submodule.span L {x | ∃ u : GL (Fin n) L, (∀ i j, j < i → u.val i j = 0) ∧ x = tensorPowerDetRep L n W1.m W1.k u W1.v}

lemma orbitSpan_eq_map_fst : UpperTriangularOrbitSpan₂ W1 = (UpperTriangularPairOrbitSpan W1 W1).map (LinearMap.fst L _ _) := by
  rw [UpperTriangularPairOrbitSpan, Submodule.map_span, UpperTriangularOrbitSpan₂]
  congr 1
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩

lemma tensorPowerDetRep_mem_US (g : GL (Fin n) L) (x : TensorPowerDetModel L n W1.m) (hx : x ∈ UpperTriangularOrbitSpan₂ W1) : tensorPowerDetRep L n W1.m W1.k g x ∈ UpperTriangularOrbitSpan₂ W1 := by
  rw [orbitSpan_eq_map_fst] at hx ⊢
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨_, stab_all W1 W1 g z hz, rfl⟩

lemma vector_mem_upperTriangularOrbitSpan : W1.v ∈ UpperTriangularOrbitSpan₂ W1 :=
  Submodule.subset_span ⟨1, fun i j h => Matrix.one_apply_ne h.ne', by simp⟩

end ArtinGaloisProofs.LowestWeightTensorModel
