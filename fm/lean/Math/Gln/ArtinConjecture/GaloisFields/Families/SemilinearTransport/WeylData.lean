import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.WeightSupport
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientTransportOperators
open ArtinGalois.Fam ArtinGaloisProofs.NormalizedDiagonalPreservesLattice
variable {L : Type} [Field L] [CharZero L] {n : ℕ}

def gT (g : GL (Fin n) L) : GL (Fin n) L :=
  ⟨g.valᵀ, (g⁻¹).valᵀ, by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩

def bil {m : ℕ} (w : TensorPowerDetModel L n m) : TensorPowerDetModel L n m →ₗ[L] L := ∑ d, co d w • co d

lemma bil_apply {m : ℕ} (w x : TensorPowerDetModel L n m) : bil w x = ∑ d, co d w * co d x := by
  simp [bil]

lemma bil_rep {m : ℕ} (k : ℕ) (g : GL (Fin n) L) (w x : TensorPowerDetModel L n m) :
    bil w (tensorPowerDetRep L n m k g x) = bil (tensorPowerDetRep L n m k (gT g) w) x := by
  simp only [bil_apply, co_rep, gT, Matrix.det_transpose, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun d' _ => by ring

variable {a : Fin n → ℤ} (c : L →+* L)

def cj (W : WeylData L n a) : TensorPowerDetModel L n W.m := ∑ d, c (co d W.v) • StandardTensor d

lemma coord_conjugateVector (W : WeylData L n a) (d : Fin W.m → Fin n) : co d (cj c W) = c (co d W.v) := by
  simp [cj, co_Et]

lemma conjugateVector_eigenvector (hc : ∀ x, c (c x) = x) (W : WeylData L n a) (b : GL (Fin n) L)
    (hb : ∀ i j, i < j → b.val i j = 0) :
    tensorPowerDetRep L n W.m W.k b (cj c W) = (∏ i, b.val i i ^ a i) • cj c W := by
  let b' : GL (Fin n) L := Matrix.GeneralLinearGroup.map c b
  have hv : ∀ i j, b'.val i j = c (b.val i j) := fun i j => rfl
  have h1 := W.lw b' fun i j h => by rw [hv, hb i j h, map_zero]
  have key : ∀ d, co d (tensorPowerDetRep L n W.m W.k b (cj c W)) = (∏ i, b.val i i ^ a i) * co d (cj c W) := by
    intro d
    have h2 := congrArg c (congrArg (co d) h1)
    have hdet : c b'.val.det = b.val.det := by
      rw [RingHom.map_det]; congr 1; ext i j; exact hc _
    simp only [co_rep, map_smul, smul_eq_mul, _root_.map_mul, map_zpow₀, hdet, map_sum, map_prod, hv, hc] at h2
    simpa only [co_rep, coord_conjugateVector] using h2
  rw [expand (tensorPowerDetRep L n W.m W.k b (cj c W))]
  conv_rhs => rw [expand (cj c W), Finset.smul_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [key, smul_smul]

def psi (W : WeylData L n a) : TensorPowerDetModel L n W.m →ₗ[L] L := bil (cj c W)

lemma psi_upper (hc : ∀ x, c (c x) = x) (W : WeylData L n a) (u : GL (Fin n) L)
    (hu : ∀ i j, j < i → u.val i j = 0) (x : TensorPowerDetModel L n W.m) :
    psi c W (tensorPowerDetRep L n W.m W.k u x) = (∏ i, u.val i i ^ a i) * psi c W x := by
  rw [psi, bil_rep, conjugateVector_eigenvector c hc W (gT u) fun i j h => hu j i h]
  simp [bil_apply, gT, Finset.mul_sum, mul_assoc]

def Pos : Prop := ∀ (ι : Type) [Fintype ι] (x : ι → L), ∑ i, c (x i) * x i = 0 → ∀ i, x i = 0

lemma psi_v (hp : Pos c) (W : WeylData L n a) : psi c W W.v ≠ 0 := by
  intro h
  simp only [psi, bil_apply, coord_conjugateVector] at h
  exact W.ne (by rw [expand W.v]; simp [hp _ (fun d => co d W.v) h])

def tv (i j : Fin n) (h : i ≠ j) (t : L) : GL (Fin n) L :=
  ⟨Matrix.transvection i j t, Matrix.transvection i j (-t),
    by rw [Matrix.transvection_mul_transvection_same _ _ h]; simp,
    by rw [Matrix.transvection_mul_transvection_same _ _ h]; simp⟩

lemma transvectionUnit_val (i j : Fin n) (h : i ≠ j) (t : L) : (tv i j h t).val = Matrix.transvection i j t := rfl

variable (W1 W2 : WeylData L n a)

def pr2 (g : GL (Fin n) L) : (TensorPowerDetModel L n W1.m × TensorPowerDetModel L n W2.m) →ₗ[L] (TensorPowerDetModel L n W1.m × TensorPowerDetModel L n W2.m) :=
  (tensorPowerDetRep L n W1.m W1.k g).prodMap (tensorPowerDetRep L n W2.m W2.k g)

lemma productRep_mul (g h : GL (Fin n) L) (x : TensorPowerDetModel L n W1.m × TensorPowerDetModel L n W2.m) :
    pr2 W1 W2 (g * h) x = pr2 W1 W2 g (pr2 W1 W2 h x) := by
  simp [pr2, map_mul]

def UpperTriangularOrbitSpan : Submodule L (TensorPowerDetModel L n W1.m × TensorPowerDetModel L n W2.m) :=
  Submodule.span L {x | ∃ u : GL (Fin n) L, (∀ i j, j < i → u.val i j = 0) ∧ x = pr2 W1 W2 u (W1.v, W2.v)}

def Stab (g : GL (Fin n) L) : Prop := ∀ x ∈ UpperTriangularOrbitSpan W1 W2, pr2 W1 W2 g x ∈ UpperTriangularOrbitSpan W1 W2

lemma stab_mul {g h : GL (Fin n) L} (hg : Stab W1 W2 g) (hh : Stab W1 W2 h) : Stab W1 W2 (g * h) :=
  fun x hx => by rw [productRep_mul]; exact hg _ (hh x hx)

lemma stab_upper {g : GL (Fin n) L} (hg : ∀ i j, j < i → g.val i j = 0) : Stab W1 W2 g := by
  intro x hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨u, hu, rfl⟩
    refine Submodule.subset_span ⟨g * u, ?_, (productRep_mul W1 W2 g u _).symm⟩
    exact Matrix.BlockTriangular.mul (b := id) (fun i j h => hg i j h) (fun i j h => hu i j h)
  · simp
  · intro y z _ _ hy hz; rw [map_add]; exact add_mem hy hz
  · intro r y _ hy; rw [map_smul]; exact Submodule.smul_mem _ r hy

lemma exists_polynomial_transvection {m : ℕ} (k : ℕ) (p q : Fin n) (h : p ≠ q) (x : TensorPowerDetModel L n m) (f : TensorPowerDetModel L n m →ₗ[L] L) :
    ∃ P : Polynomial L, ∀ t, f (tensorPowerDetRep L n m k (tv p q h t) x) = P.eval t := by
  refine ⟨∑ d, Polynomial.C (f (StandardTensor d)) * ∑ d', (∏ r, (Polynomial.C ((1 : Matrix (Fin n) (Fin n) L) (d r) (d' r)) +
    Polynomial.X * Polynomial.C (Matrix.single p q (1 : L) (d r) (d' r)))) * Polynomial.C (co d' x), fun t => ?_⟩
  conv_lhs => rw [expand (tensorPowerDetRep L n m k (tv p q h t) x)]
  rw [map_sum, Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_smul, co_rep, transvectionUnit_val, Matrix.det_transvection_of_ne _ _ h, _root_.one_zpow, one_mul, smul_eq_mul,
    mul_comm, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun d' _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  simp [Matrix.transvection, Matrix.single_apply]

lemma stab_simple {p q : Fin n} (hpq : p.val = q.val + 1) (h : p ≠ q) (t : L) : Stab W1 W2 (tv p q h t) := by
  have hqp : q < p := by rw [Fin.lt_def]; omega
  intro x hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨u, hu, rfl⟩
    rw [← productRep_mul]
    have good : ∀ s : L, u.val p p + s * u.val q p ≠ 0 →
        pr2 W1 W2 (tv p q h s * u) (W1.v, W2.v) ∈ UpperTriangularOrbitSpan W1 W2 := by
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
      rw [show M = u' * tv p q h r from e, productRep_mul]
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
      rw [Polynomial.eval_add, ← h1, ← h2, productRep_mul]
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

lemma stab_transvection (i j : Fin n) (h : i ≠ j) (t : L) : Stab W1 W2 (tv i j h t) := by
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
      exact ⟨tv T.i T.j T.hij T.c, rfl, stab_transvection W1 W2 _ _ _ _⟩
    · rintro A B _ _ ⟨g1, rfl, h1⟩ ⟨g2, rfl, h2⟩
      exact ⟨g1 * g2, rfl, stab_mul W1 W2 h1 h2⟩
  obtain ⟨g', e, h⟩ := key
  rw [← Units.ext e]; exact h

theorem weyl_iso (hc : ∀ x, c (c x) = x) (hp : Pos c) :
    ∃ (F : TensorPowerDetModel L n W1.m →ₗ[L] TensorPowerDetModel L n W2.m) (G : TensorPowerDetModel L n W2.m →ₗ[L] TensorPowerDetModel L n W1.m),
      (∀ x ∈ W1.S, F x ∈ W2.S ∧ G (F x) = x ∧ ∀ g, F (tensorPowerDetRep L n W1.m W1.k g x) = tensorPowerDetRep L n W2.m W2.k g (F x)) ∧
      ∀ y ∈ W2.S, G y ∈ W1.S ∧ F (G y) = y ∧ ∀ g, G (tensorPowerDetRep L n W2.m W2.k g y) = tensorPowerDetRep L n W1.m W1.k g (G y) := by
  set Φ : (TensorPowerDetModel L n W1.m × TensorPowerDetModel L n W2.m) →ₗ[L] L :=
    psi c W2 W2.v • (psi c W1).comp (LinearMap.fst L _ _) - psi c W1 W1.v • (psi c W2).comp (LinearMap.snd L _ _) with hΦ
  have hkill : ∀ x ∈ UpperTriangularOrbitSpan W1 W2, Φ x = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y ⟨u, hu, rfl⟩
      simp [hΦ, pr2, psi_upper c hc _ u hu]
      ring
    · simp
    · intro y z _ _ hy hz; simp [hy, hz]
    · intro r y _ hy; simp [hy]
  have hle : UpperTriangularOrbitSpan W1 W2 ≤ W1.S.prod W2.S := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨u, -, rfl⟩
    exact ⟨W1.stab u _ W1.vS, W2.stab u _ W2.vS⟩
  have hv : (W1.v, W2.v) ∈ UpperTriangularOrbitSpan W1 W2 :=
    Submodule.subset_span ⟨1, fun i j h => Matrix.one_apply_ne h.ne', by simp [pr2]⟩
  have k1 : ∀ x, (x, 0) ∈ UpperTriangularOrbitSpan W1 W2 → x = 0 := by
    intro x hx
    rcases W1.irr ((UpperTriangularOrbitSpan W1 W2).comap (LinearMap.inl L _ _)) (fun z hz => (hle hz).1)
      (fun g z hz => by
        have := stab_all W1 W2 g _ hz
        simpa [Submodule.mem_comap, pr2] using this) with h | h
    · exact (Submodule.mem_bot L).1 (h ▸ (show x ∈ (UpperTriangularOrbitSpan W1 W2).comap (LinearMap.inl L _ _) from hx))
    · have := hkill _ (show (W1.v, 0) ∈ UpperTriangularOrbitSpan W1 W2 from h.ge W1.vS)
      simp [hΦ, psi_v c hp] at this
  have k2 : ∀ x, (0, x) ∈ UpperTriangularOrbitSpan W1 W2 → x = 0 := by
    intro x hx
    rcases W2.irr ((UpperTriangularOrbitSpan W1 W2).comap (LinearMap.inr L _ _)) (fun z hz => (hle hz).2)
      (fun g z hz => by
        have := stab_all W1 W2 g _ hz
        simpa [Submodule.mem_comap, pr2] using this) with h | h
    · exact (Submodule.mem_bot L).1 (h ▸ (show x ∈ (UpperTriangularOrbitSpan W1 W2).comap (LinearMap.inr L _ _) from hx))
    · have := hkill _ (show (0, W2.v) ∈ UpperTriangularOrbitSpan W1 W2 from h.ge W2.vS)
      simp [hΦ, psi_v c hp] at this
  set P1 : UpperTriangularOrbitSpan W1 W2 →ₗ[L] TensorPowerDetModel L n W1.m := (LinearMap.fst L _ _).comp (UpperTriangularOrbitSpan W1 W2).subtype
  set P2 : UpperTriangularOrbitSpan W1 W2 →ₗ[L] TensorPowerDetModel L n W2.m := (LinearMap.snd L _ _).comp (UpperTriangularOrbitSpan W1 W2).subtype
  have r1 : LinearMap.range P1 = W1.S := by
    refine (W1.irr _ ?_ ?_).resolve_left ?_
    · rintro _ ⟨z, rfl⟩; exact (hle z.2).1
    · rintro g _ ⟨z, rfl⟩; exact ⟨⟨_, stab_all W1 W2 g z.1 z.2⟩, rfl⟩
    · intro h; exact W1.ne ((Submodule.mem_bot L).1 (h ▸ ⟨⟨_, hv⟩, rfl⟩))
  have r2 : LinearMap.range P2 = W2.S := by
    refine (W2.irr _ ?_ ?_).resolve_left ?_
    · rintro _ ⟨z, rfl⟩; exact (hle z.2).2
    · rintro g _ ⟨z, rfl⟩; exact ⟨⟨_, stab_all W1 W2 g z.1 z.2⟩, rfl⟩
    · intro h; exact W2.ne ((Submodule.mem_bot L).1 (h ▸ ⟨⟨_, hv⟩, rfl⟩))
  have i1 : LinearMap.ker P1 = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun z hz => ?_
    have h1 : z.1.1 = 0 := hz
    exact Subtype.ext (Prod.ext h1 (k2 z.1.2 (by rw [← h1]; exact z.2)))
  have i2 : LinearMap.ker P2 = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun z hz => ?_
    have h1 : z.1.2 = 0 := hz
    exact Subtype.ext (Prod.ext (k1 z.1.1 (by rw [← h1]; exact z.2)) h1)
  obtain ⟨Q1, hQ1⟩ := LinearMap.exists_leftInverse_of_injective P1 i1
  obtain ⟨Q2, hQ2⟩ := LinearMap.exists_leftInverse_of_injective P2 i2
  have f1 : ∀ z : UpperTriangularOrbitSpan W1 W2, (P2.comp Q1) z.1.1 = z.1.2 := fun z =>
    congrArg (fun w : UpperTriangularOrbitSpan W1 W2 => w.1.2) (LinearMap.congr_fun hQ1 z)
  have f2 : ∀ z : UpperTriangularOrbitSpan W1 W2, (P1.comp Q2) z.1.2 = z.1.1 := fun z =>
    congrArg (fun w : UpperTriangularOrbitSpan W1 W2 => w.1.1) (LinearMap.congr_fun hQ2 z)
  refine ⟨P2.comp Q1, P1.comp Q2, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨z, rfl⟩ := r1.ge hx
    show (P2.comp Q1) z.1.1 ∈ W2.S ∧ (P1.comp Q2) ((P2.comp Q1) z.1.1) = z.1.1 ∧ ∀ g,
      (P2.comp Q1) (tensorPowerDetRep L n W1.m W1.k g z.1.1) = tensorPowerDetRep L n W2.m W2.k g ((P2.comp Q1) z.1.1)
    rw [f1, f2]
    refine ⟨(hle z.2).2, rfl, fun g => ?_⟩
    exact f1 ⟨_, stab_all W1 W2 g z.1 z.2⟩
  · obtain ⟨z, rfl⟩ := r2.ge hy
    show (P1.comp Q2) z.1.2 ∈ W1.S ∧ (P2.comp Q1) ((P1.comp Q2) z.1.2) = z.1.2 ∧ ∀ g,
      (P1.comp Q2) (tensorPowerDetRep L n W2.m W2.k g z.1.2) = tensorPowerDetRep L n W1.m W1.k g ((P1.comp Q2) z.1.2)
    rw [f2, f1]
    refine ⟨(hle z.2).1, rfl, fun g => ?_⟩
    exact f2 ⟨_, stab_all W1 W2 g z.1 z.2⟩

end ArtinGaloisProofs.CoefficientTransportOperators
end
