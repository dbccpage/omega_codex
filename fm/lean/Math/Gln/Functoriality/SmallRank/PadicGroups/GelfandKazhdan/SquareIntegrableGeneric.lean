import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.SemidefiniteForms
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.ParabolicSubgroups
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.GelfandKazhdan
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals Polynomial
theorem eig {V : Type} [AddCommGroup V] [Module ℂ V] {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hB : IsPositiveSemidefiniteForm B) (h0 : B ≠ 0)
    (T : Module.End ℂ V) {θ : ℝ} (hT : ∀ y y', B (T y) (T y') = θ * B y y') (k : ℕ) : ∀ p : ℂ[X], p.Monic →
    p.natDegree = k → (∀ w y, B w (aeval T p y) = 0) → ∃ x, p.eval x = 0 ∧ ‖x‖ ^ 2 = θ := by
  induction k with
  | zero =>
    intro p m d h
    rw [m.natDegree_eq_zero.1 d] at h
    exact (h0 (LinearMap.ext fun w => LinearMap.ext fun y => by simpa using h w y)).elim
  | succ k ih =>
    intro p m d h
    obtain ⟨x, hx⟩ := Complex.exists_root (f := p) (natDegree_pos_iff_degree_pos.1 (by omega))
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 hx
    have mq : q.Monic := (monic_X_sub_C x).of_mul_monic_left m
    by_cases c : ∀ w y, B w (aeval T q y) = 0
    · obtain ⟨z, a, b⟩ := ih q mq (by rw [(monic_X_sub_C x).natDegree_mul mq, natDegree_X_sub_C] at d; omega) c
      exact ⟨z, by simp [a], b⟩
    push Not at c
    obtain ⟨w, y, c⟩ := c
    have e : ∀ w, B w (T (aeval T q y)) = x * B w (aeval T q y) := fun w => by
      simpa [sub_eq_zero] using h w y
    generalize aeval T q y = z at c e
    have := hT z z
    rw [e, hB.symm z (T z), e, map_mul, ← hB.symm, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq] at this
    exact ⟨x, hx, by exact_mod_cast mul_right_cancel₀ (fun k => c (hB.rad k w)) this⟩
variable {F : Type} [Field F] [NumberField F] {m : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin m) (Fv F v)) V} {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
def xt (c : Fin m) (u : Fin c → Fv F v) : Fin m → Fv F v := fun a => if h : (a : ℕ) < c then u ⟨a, h⟩ else 0
theorem xt_eq_zero_of_le {c a : Fin m} (h : c ≤ a) (u : Fin c → Fv F v) : xt c u a = 0 := dif_neg (not_lt.2 h)
theorem xt_map_add (c : Fin m) (u w : Fin c → Fv F v) : xt c (u + w) = xt c u + xt c w := by
  funext a; simp only [xt, Pi.add_apply]; split_ifs <;> simp
theorem dotProduct_extendByZero (c : Fin m) (u : Fin c → Fv F v) (f : Fin m → Fv F v) :
    f ⬝ᵥ xt c u = ∑ i : Fin c, f (Fin.castLE c.2.le i) * u i := by
  refine (Finset.sum_of_injOn (Fin.castLE c.2.le) (Fin.castLE_injective _).injOn (by simp) (fun a _ h => ?_)
    fun i _ => by simp [xt]).symm
  rw [xt_eq_zero_of_le (not_lt.1 fun k => h ⟨⟨a, k⟩, by simp, rfl⟩), mul_zero]
theorem one_add_vecMulVec_extendByZero_mul (c : Fin m) (u w : Fin c → Fv F v) :
    (1 + vecMulVec (xt c u) (Pi.single c 1)) * (1 + vecMulVec (xt c w) (Pi.single c 1)) =
      1 + vecMulVec (xt c (u + w)) (Pi.single c 1) := by
  simp [mul_add, add_mul, vecMulVec_mul_vecMulVec, xt_eq_zero_of_le, xt_map_add, add_vecMulVec, add_assoc]
theorem extendByZero_zero₂ (c : Fin m) : xt c (0 : Fin c → Fv F v) = 0 := by funext a; simp [xt]
def xc (c : Fin m) (u : Fin c → Fv F v) : GL (Fin m) (Fv F v) :=
  ⟨1 + vecMulVec (xt c u) (Pi.single c 1), 1 + vecMulVec (xt c (-u)) (Pi.single c 1),
    by simp [one_add_vecMulVec_extendByZero_mul, extendByZero_zero₂], by simp [one_add_vecMulVec_extendByZero_mul, extendByZero_zero₂]⟩
theorem columnUnipotent_val (c : Fin m) (u : Fin c → Fv F v) (a b) :
    (xc c u).val a b = (1 : Matrix _ _ (Fv F v)) a b + if b = c then xt c u a else 0 := by
  simp [xc, vecMulVec_apply, Pi.single_apply]
theorem uniT_xc (c : Fin m) (u : Fin c → Fv F v) : UniT (xc c u) := fun a b l => by
  rw [columnUnipotent_val]; split_ifs with e
  · rw [xt_eq_zero_of_le (e ▸ l), add_zero]
  · simp
theorem continuous_columnUnipotent₃ (c : Fin m) : Continuous (xc (v := v) c) := by
  have : ∀ a b, Continuous fun u : Fin c → Fv F v => (xc c u).val a b := fun a b => by
    simp only [columnUnipotent_val, xt]; split_ifs <;> fun_prop
  exact cont_gl this fun a b => (this a b).comp continuous_neg
def MM (c : ℕ) (g : GL (Fin m) (Fv F v)) : Prop :=
  ∀ a b : Fin m, c ≤ a ∨ c ≤ b → g.val a b = (1 : Matrix _ _ (Fv F v)) a b
def IsIdentityOutsideCorner (r : ℕ) (g : GL (Fin m) (Fv F v)) : Prop :=
  ∀ a b : Fin m, r ≤ a + 1 ∨ r ≤ b → g.val a b = (1 : Matrix _ _ (Fv F v)) a b
def IsUnipotentTrivialOnFirstColumns (r : ℕ) (h : GL (Fin m) (Fv F v)) : Prop :=
  UniT h ∧ ∀ a b : Fin m, (b : ℕ) < r → h.val a b = (1 : Matrix _ _ (Fv F v)) a b
theorem det_res (c : Fin m) {g : Matrix (Fin m) (Fin m) (Fv F v)}
    (h : ∀ a b : Fin m, (c : ℕ) ≤ a ∨ (c : ℕ) ≤ b → g a b = (1 : Matrix _ _ (Fv F v)) a b) :
    (g.submatrix (Fin.castLE c.2.le) (Fin.castLE c.2.le)).det = g.det := by
  let e : Fin c ≃ {a : Fin m // (a : ℕ) < c} :=
    ⟨fun i => ⟨Fin.castLE c.2.le i, i.2⟩, fun a => ⟨a.1, a.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [twoBlockTriangular_det g (fun a => (a : ℕ) < c) fun i hi j hj => by
      rw [h i j (.inl (not_lt.1 hi)), one_apply_ne (by rintro rfl; exact hi hj)],
    show toSquareBlockProp g (fun a => ¬ (a : ℕ) < c) = 1 from Matrix.ext fun a b => by
      simp [toSquareBlockProp_def, h a.1 b.1 (.inl (not_lt.1 a.2)), one_apply, Subtype.ext_iff], det_one, mul_one,
    ← det_submatrix_equiv_self e]
  rfl
theorem MM.res {c : Fin m} {g : GL (Fin m) (Fv F v)} (h : MM c g) : ∃ a : GL (Fin c) (Fv F v),
    (∀ i j, a.val i j = g.val (Fin.castLE c.2.le j) (Fin.castLE c.2.le i)) ∧ a.val.det = g.val.det ∧
    ∀ u, g * xc c u = xc c (u ᵥ* a.val) * g := by
  have d := (det_transpose _).trans (det_res c h)
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ (d ▸ g.det_ne_zero), fun _ _ => rfl, d, fun u => Units.ext ?_⟩
  have e1 : Pi.single c 1 ᵥ* g.val = Pi.single c 1 := funext fun b => by
    simp [h c b (.inl le_rfl), one_apply, Pi.single_apply, eq_comm]
  simp only [Units.val_mul, xc, mul_add, add_mul, mul_one, one_mul, mul_vecMulVec, vecMulVec_mul, e1]
  congr 2
  funext a
  rw [mulVec, dotProduct_extendByZero, xt]
  split_ifs with k
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · exact Finset.sum_eq_zero fun i _ => by
      rw [h a _ (.inl (not_lt.1 k)), one_apply_ne (by rintro rfl; exact k i.2), zero_mul]
theorem MM.ext (c : Fin m) (a : GL (Fin c) (Fv F v)) : ∃ g : GL (Fin m) (Fv F v), MM c g ∧
    ∀ i j, a.val i j = g.val (Fin.castLE c.2.le j) (Fin.castLE c.2.le i) := by
  let g : Matrix (Fin m) (Fin m) (Fv F v) := of fun x y =>
    if h : (x : ℕ) < c ∧ (y : ℕ) < c then a.val ⟨y, h.2⟩ ⟨x, h.1⟩ else (1 : Matrix _ _ (Fv F v)) x y
  have h : ∀ a b : Fin m, (c : ℕ) ≤ a ∨ (c : ℕ) ≤ b → g a b = (1 : Matrix _ _ (Fv F v)) a b :=
    fun a b k => dif_neg (by omega)
  have e : g.submatrix (Fin.castLE c.2.le) (Fin.castLE c.2.le) = a.valᵀ := Matrix.ext fun i j => dif_pos ⟨i.2, j.2⟩
  exact ⟨GeneralLinearGroup.mkOfDetNeZero g (by rw [← det_res c h, e, det_transpose]; exact a.det_ne_zero), h,
    fun i j => (congrFun (congrFun e j) i).symm⟩
theorem IsUnipotentTrivialOnFirstColumns.dec {c : Fin m} {h : GL (Fin m) (Fv F v)} (H : IsUnipotentTrivialOnFirstColumns c h) : ∃ u h', IsUnipotentTrivialOnFirstColumns (c + 1) h' ∧ h = xc c u * h' ∧
    ∀ a b, c ≤ a → h'.val a b = h.val a b := by
  have e : ∀ u a b, (xc c u * h).val a b = h.val a b + xt c u a * h.val c b := fun u a b => by
    simp [xc, add_mul, vecMulVec_mul, vecMulVec_apply]
  refine ⟨fun i => h.val (Fin.castLE c.2.le i) c, (xc c _)⁻¹ * h, ⟨(uniT_xc _ _).inv.mul H.1, fun a b l => ?_⟩,
    (mul_inv_cancel_left _ _).symm, fun a b l => (e (-_) a b).trans (by rw [xt_eq_zero_of_le l, zero_mul, add_zero])⟩
  refine (e (-_) a b).trans ?_
  by_cases k : b = c
  · subst k
    rw [H.1 b b le_rfl, one_apply_eq, mul_one, xt]
    split_ifs with k
    · rw [one_apply_ne (by rintro rfl; omega)]; simp
    · rw [add_zero, H.1 a b (not_lt.1 k)]
  · have : (b : ℕ) < c := by have : (b : ℕ) ≠ c := fun z => k (Fin.ext z); omega
    rw [H.2 a b this, H.2 c b this, one_apply_ne (Ne.symm k), mul_zero, add_zero]
theorem supA_xc_eq_dotProduct {c : Fin m} (i : Fin c) (hi : (i : ℕ) + 1 = c) (u : Fin c → Fv F v) :
    supA (xc c u).val = u ⬝ᵥ Pi.single i 1 := by
  have := superdiagonalSum_one (ι := Fin m) (A := Fv F v)
  rw [superdiagonalSum_fin] at this ⊢
  simp only [columnUnipotent_val, ite_add_zero_aux, Finset.sum_add_distrib, this, zero_add]
  rw [Finset.sum_eq_single (Fin.castLE c.2.le i) (fun a _ e => Finset.sum_eq_zero fun b _ => by
      split_ifs with x y
      · exact (e (Fin.ext (by simp; omega))).elim
      all_goals rfl) (by simp), Finset.sum_eq_single c (fun a _ e => by simp [e]) (by simp)]
  simp [hi, xt]
theorem exists_row {d : ℕ} (i : Fin d) {η : Fin d → Fv F v} (h : η ≠ 0) :
    ∃ a : GL (Fin d) (Fv F v), a.val *ᵥ Pi.single i 1 = η := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  refine ⟨GeneralLinearGroup.mkOfDetNeZero (((1 : Matrix _ _ (Fv F v)).updateCol j η).submatrix id (Equiv.swap i j)) ?_, ?_⟩
  · rw [det_permute', ← cramer_apply, cramer_one]
    exact mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap i j)) with e | e <;> simp [e]) hj
  · funext k; simp
structure SemidefiniteFormStage (ψ : AddChar (Fv F v) Circle) (π : Representation ℂ (GL (Fin m) (Fv F v)) V) (r : ℕ)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop where
  psd : IsPositiveSemidefiniteForm B
  ne : B ≠ 0
  inv : ∀ g, IsIdentityOutsideCorner r g → ∀ y y', B (π g y) (π g y') = (‖g.val.det‖ ^ (m - r) : ℝ) * B y y'
  eq : ∀ h, IsUnipotentTrivialOnFirstColumns r h → ∀ w y, B w (π h y) = ψ (supA h.val) * B w y
def CasselmanExponentBound (π : Representation ℂ (GL (Fin m) (Fv F v)) V) : Prop := ∀ c : Fin m, ∃ p : ℂ[X], p.Monic ∧
  (∀ x, p.eval x = 0 → ‖x‖ ^ 2 ≤ ((qv v)⁻¹ ^ (c : ℕ)) ^ (m - c)) ∧ ∀ y, aeval (π (tμ m v (om m c))) p y ∈
    Submodule.span ℂ {x | ∃ u ∈ unipotentRadicalGL (om m c) (Fv F v), ∃ y', x = π u y' - y'}
theorem SemidefiniteFormStage.step (hc : Continuous ψ) (h1 : ψ ≠ 1) (hs : Smooth π) (ca : CasselmanExponentBound π) {c : Fin m} (c1 : 1 ≤ (c : ℕ))
    (H : SemidefiniteFormStage ψ π (c + 1) B) : ∃ B', SemidefiniteFormStage ψ π c B' := by
  have mq : ∀ g : GL (Fin m) (Fv F v), MM c g → IsIdentityOutsideCorner (c + 1) g := fun g h a b k => h a b (by omega)
  have S : SemidefiniteFourierData ψ π B (xc c) := ⟨hc, h1, hs, continuous_columnUnipotent₃ c, fun u w => Units.ext (one_add_vecMulVec_extendByZero_mul c u w).symm, H.psd, fun u y y' => by
    rw [H.inv _ (fun a b k => ?_), (uniT_xc c u).det]; · simp
    rw [columnUnipotent_val]; split_ifs with e
    · rw [xt_eq_zero_of_le (show (c : ℕ) ≤ a by subst e; omega), add_zero]
    · simp⟩
  let i : Fin c := ⟨c - 1, by omega⟩
  have hi : (i : ℕ) + 1 = c := by simp only [i]; omega
  have T : Tr π B (xc c) (Pi.single i 1) := fun s hs => by
    obtain ⟨M, hM⟩ := exists_principalCongruenceSubgroupGL hs
    filter_upwards [normClosedBall_mem_nhds (pow_pos (inv_residueCard_pos₂ v) (M + 1))] with l hl
    obtain ⟨k, hk, e⟩ := Cong.exists_gl (v := v) (Nat.succ_pos M)
      (g := 1 + vecMulVec (Pi.single (Fin.castLE c.2.le i) 1) (xt c l)) fun a b => by
        rw [add_sub_cancel_left, vecMulVec_apply, norm_mul, xt, Pi.single_apply]
        have := (pow_pos (inv_residueCard_pos₂ v) (M + 1)).le
        split_ifs <;> simp only [norm_one, norm_zero, one_mul, zero_mul, mul_zero, this]
        exact (norm_le_pi_norm l _).trans hl
    have mk : MM c k := fun a b z => by
      rw [e, Matrix.add_apply, vecMulVec_apply]
      rcases z with z | z
      · rw [Pi.single_eq_of_ne (by rintro rfl; simp at z; omega)]; simp
      · rw [xt_eq_zero_of_le z]; simp
    obtain ⟨a, a1, a2, a3⟩ := mk.res
    have n1 := norm_det_K (principalCongruenceSubgroupGL_le₄ _ hk)
    have ea : a.val = 1 + vecMulVec l (Pi.single i 1) := Matrix.ext fun x y => by
      simp [a1, e, vecMulVec_apply, xt, one_apply, Pi.single_apply, eq_comm, mul_comm]
    exact ⟨k, hM k (principalCongruenceSubgroupGL_anti M.le_succ hk), a, ⟨a3, fun y y' => by simp [H.inv k (mq k mk), n1]⟩, a2 ▸ n1,
      by rw [ea, add_mulVec, vecMulVec_mulVec, one_mulVec]; simp, fun u => by simp [ea, vecMul_add, vecMul_vecMulVec]⟩
  obtain ⟨B', p, D⟩ := S.der T
  refine ⟨B', p, fun h0 => ?_, fun g hg y y' => ?_, fun h hh w y => ?_⟩
  · have tr := S.der_zero D h0 fun η hη => by
      obtain ⟨a, ha⟩ := exists_row i hη
      obtain ⟨g, mg, e⟩ := MM.ext c a
      obtain ⟨a', a1, -, a3⟩ := mg.res
      obtain rfl : a' = a := Units.ext (Matrix.ext fun x y => (a1 x y).trans (e x y).symm)
      exact ⟨g, a', _, pow_ne_zero _ (norm_ne_zero_iff.2 g.det_ne_zero), ⟨a3, H.inv g (mq g mg)⟩, ha⟩
    obtain ⟨p, p1, p2, p3⟩ := ca c
    have mt : MM c (tμ m v (om m c)) := fun a b z => by
      by_cases e : a = b
      · subst e; simp [tμ, diagonalGL_val, show om m c a = 0 from if_neg (by omega)]
      · simp [tμ, diagonalGL_val, e]
    obtain ⟨x, x1, x2⟩ := eig H.psd H.ne _ (H.inv _ (mq _ mt)) _ p p1 rfl fun w y =>
      (Submodule.span_le (p := LinearMap.ker (B w))).2 (by
        rintro _ ⟨u, hu, y', rfl⟩
        rw [mem_unipotentRadicalGL] at hu
        obtain ⟨z, h', a1, a2, a3⟩ := IsUnipotentTrivialOnFirstColumns.dec (c := c) (h := u) ⟨fun a b l => hu a b (by
          have : (b : ℕ) ≤ a := l
          simp only [om]; split_ifs <;> omega), fun a b l => hu a b (by simp only [om]; split_ifs <;> omega)⟩
        have : supA h'.val = 0 := by
          rw [superdiagonalSum_fin]
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ite_eq_right_iff.2 fun e => ?_
          have ne : a ≠ b := by rintro rfl; omega
          rcases lt_or_ge (a : ℕ) c with l | l
          · rw [a1.2 a b (by omega), one_apply_ne ne]
          · rw [a3 a b l, hu a b (by simp only [om]; split_ifs <;> omega), one_apply_ne ne]
        simp [a2, tr, H.eq h' a1, this]) (p3 y)
    have := p2 x x1
    have s : ∑ a, om m c a = c := by
      simp only [om, Finset.sum_boole]
      rw [show Finset.univ.filter (fun a : Fin m => (a : ℕ) < c) = Finset.Iio c from by ext; simp, Fin.card_Iio]
    rw [x2, norm_det_tμ, s, _root_.zpow_neg, zpow_natCast, ← inv_pow] at this
    have l1 : (qv v)⁻¹ ^ (c : ℕ) < 1 := pow_lt_one₀ (inv_residueCard_pos₂ v).le (inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ v)) (by omega)
    exact (pow_lt_pow_right_of_lt_one₀ (pow_pos (inv_residueCard_pos₂ v) _) l1 (by have := c.2; omega)).not_ge this
  · have mg : MM c g := fun a b k => hg a b (by omega)
    obtain ⟨a, a1, a2, a3⟩ := mg.res
    rw [S.der_conj D ⟨a3, H.inv g (mq g mg)⟩ (funext fun j => by
      simp [a1, hg _ _ (.inl (show (c : ℕ) ≤ (Fin.castLE c.2.le i : Fin m) + 1 from hi.ge)), one_apply, Pi.single_apply,
        eq_comm]), a2, ← pow_succ, show m - (c + 1) + 1 = m - c by have := c.2; omega]
  · obtain ⟨u, h', a1, rfl, -⟩ := IsUnipotentTrivialOnFirstColumns.dec hh
    rw [map_mul, Module.End.mul_apply, S.der_tr D, S.der_eq D (H.eq h' a1), superdiagonalSum_mul (uniT_xc c u) a1.1, supA_xc_eq_dotProduct i hi,
      AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]
theorem generic (hc : Continuous ψ) (h1 : ψ ≠ 1) (hs : Smooth π) (ca : CasselmanExponentBound π) (p : IsPositiveSemidefiniteForm B) (h0 : B ≠ 0)
    (inv : ∀ g y y', B (π g y) (π g y') = B y y') : ∃ l ≠ 0, IsEquivariantFunctional π (UpperUnipotentGroup m v) (fun g => ψ (supA g.val)) l := by
  have : ∀ k, k ≤ m - 1 → ∃ B, SemidefiniteFormStage ψ π (m - k) B := fun k => by
    induction k with
    | zero => exact fun _ => ⟨B, p, h0, fun g _ y y' => by simp [inv], fun h hh w y => by
        rw [show h = 1 from Units.ext (Matrix.ext fun a b => hh.2 a b b.2)]; simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨B, H⟩ := ih (by omega)
      exact SemidefiniteFormStage.step hc h1 hs ca (c := ⟨m - (k + 1), by omega⟩) (by simp; omega)
        (by rwa [show m - k = m - (k + 1) + 1 by omega] at H)
  obtain ⟨B, H⟩ := this _ le_rfl
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 H.ne
  exact ⟨B w, hw, fun u hu y => H.eq u ⟨hu, fun a b l => hu a b (by show (b : ℕ) ≤ a; omega)⟩ w y⟩
end LocalHarmonicAnalysis.GelfandKazhdan
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Ms
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {d : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V} {B B' : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
  {x : (Fin d → Fv F v) → G} {ξ : Fin d → Fv F v}
theorem volume_ball_residueCard_zpow (k : ℤ) : (integralVectorHaar d v).real (NormClosedBall v d (qv v ^ k)) = qv v ^ (d * k) := by
  rw [Measure.real, NormClosedBall, vectorVolume_ball, ENNReal.toReal_ofReal (zpow_pos (residueCard_pos₃ v) _).le]
variable (S : SemidefiniteFourierData ψ π B x)
include S
theorem re_II_nonneg (η) {R : ℝ} (h : 0 < R) (y) : 0 ≤ (FormFourierCoefficient ψ π B x η (NormClosedBall v d R) y y).re := by
  obtain ⟨z, -, e⟩ := S.sq (ξ := η) R y
  have := S.psd.pos z
  rw [e, Complex.re_ofReal_mul] at this
  exact nonneg_of_mul_nonneg_right this (lt_of_le_of_ne measureReal_nonneg
    (by exact_mod_cast (vol_pos (normClosedBall_mem_nhds h) (vec_ball_compact R)).symm))
theorem re_le (u y) : (B y (π (x u) y)).re ≤ (B y y).re := by
  have := S.psd.pos (y - π (x u) y)
  simp only [map_sub, LinearMap.sub_apply, S.inv, S.psd.symm y (π (x u) y), Complex.sub_re, Complex.conj_re] at this
  linarith
theorem shells (n1 : ‖ξ‖ = 1) {j : ℕ} (hj : 0 < j) : ∃ C : ℝ, ∀ (y) (b : ℤ → ℝ), (∀ m : ℤ, ∀ᶠ R in atTop, ∀ η,
    ‖η - (unif v ^ m).val • ξ‖ ≤ qv v ^ (-m - j) → (FormFourierCoefficient ψ π B x η (NormClosedBall v d R) y y).re = qv v ^ (d * m) * b m) →
    ∀ s : Finset ℤ, ∑ m ∈ s, b m ≤ C * (B y y).re := by
  obtain ⟨C, hC⟩ := S.perp_bd
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt C (one_lt_residueCard₇ v)
  have q := residueCard_pos₃ v
  refine ⟨qv v ^ (d * (c + j : ℤ)), fun y b h s => ?_⟩
  obtain ⟨k, hk⟩ := (s.finite_toSet.image Neg.neg).bddAbove
  obtain ⟨R, hR, R0⟩ := (((eventually_all_finset s).2 fun m _ => h m).and (eventually_gt_atTop 0)).exists
  let A : ℤ → Set (Fin d → Fv F v) := fun m => (· + -((unif v ^ m).val • ξ)) ⁻¹' NormClosedBall v d (qv v ^ (-m - j))
  have mA : ∀ m, MeasurableSet (A m) := fun m => (measurable_add_const _) (meas_ball _)
  have nA : ∀ m, ∀ η ∈ A m, ‖η‖ = qv v ^ (-m) := fun m η h => by
    have e : ‖(unif v ^ m).val • ξ‖ = qv v ^ (-m) := by rw [norm_smul, n1, norm_unif_zpow, mul_one]
    have l : ‖η + -((unif v ^ m).val • ξ)‖ < ‖(unif v ^ m).val • ξ‖ :=
      lt_of_le_of_lt h (e ▸ zpow_lt_zpow_right₀ (one_lt_residueCard₇ v) (by omega))
    rw [← e, ← neg_add_cancel_right η ((unif v ^ m).val • ξ),
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l.ne, max_eq_right l.le]
  have sub : ∀ m ∈ s, A m ⊆ NormClosedBall v d (qv v ^ k) := fun m hm η h =>
    (nA m η h).trans_le (zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (hk ⟨m, hm, rfl⟩))
  have ct : Continuous fun η => FormFourierCoefficient ψ π B x η (NormClosedBall v d R) y y := continuous_parametric_integral_of_continuous
    (f := fun η u => (ψ (u ⬝ᵥ η) : ℂ)⁻¹ * B y (π (x u) y))
    ((S.lψ (by fun_prop)).continuous.mul (((S.lc y).comp (B y)).continuous.comp continuous_snd)) (vec_ball_compact R)
  have it : IntegrableOn (fun η => FormFourierCoefficient ψ π B x η (NormClosedBall v d R) y y) (NormClosedBall v d (qv v ^ k)) (integralVectorHaar d v) :=
    ct.continuousOn.integrableOn_compact (vec_ball_compact _)
  have it' : IntegrableOn (fun η => (FormFourierCoefficient ψ π B x η (NormClosedBall v d R) y y).re) (NormClosedBall v d (qv v ^ k)) (integralVectorHaar d v) := it.re
  have cD : IsCompact (NormClosedBall v d R ∩ perp ψ d (qv v ^ k)) := (vec_ball_compact R).inter_right (S.perp_closed _)
  have e1 := congrArg Complex.re (S.four (ξ := 0) (D := NormClosedBall v d R) (vec_ball_compact R) (qv v ^ k) y y)
  simp only [zero_add] at e1
  rw [← show ∫ η in NormClosedBall v d (qv v ^ k), (FormFourierCoefficient ψ π B x η (NormClosedBall v d R) y y).re ∂integralVectorHaar d v = Complex.re _ from integral_re it,
    Complex.re_ofReal_mul, volume_ball_residueCard_zpow] at e1
  have e2 : (FormFourierCoefficient ψ π B x 0 (NormClosedBall v d R ∩ perp ψ d (qv v ^ k)) y y).re ≤ qv v ^ (d * (c - k : ℤ)) * (B y y).re := by
    have i1 := (S.cont 0 y y).continuousOn.integrableOn_compact (μ := integralVectorHaar d v) cD
    rw [FormFourierCoefficient, ← show ∫ u in _, ((ψ (u ⬝ᵥ 0) : ℂ)⁻¹ * B y (π (x u) y)).re ∂integralVectorHaar d v = Complex.re _ from integral_re i1]
    refine (setIntegral_mono (g := fun _ => (B y y).re) i1.re (integrableOn_const cD.measure_lt_top.ne)
      fun u => by simpa using re_le S u y).trans ?_
    rw [setIntegral_const, smul_eq_mul, ← volume_ball_residueCard_zpow]
    refine mul_le_mul_of_nonneg_right (measureReal_mono (fun u hu => (hC _ (zpow_pos q _) u hu.2).trans ?_)
      (vec_ball_compact _).measure_lt_top.ne) (S.psd.pos y)
    rw [zpow_sub₀ q.ne', zpow_natCast]; gcongr
  have e3 : ∑ m ∈ s, qv v ^ (-(d * j : ℤ)) * b m ≤ _ := calc
    _ = ∑ m ∈ s, ∫ η in A m, (FormFourierCoefficient ψ π B x η (NormClosedBall v d R) y y).re ∂integralVectorHaar d v := Finset.sum_congr rfl fun m hm => by
      rw [setIntegral_congr_fun (mA m) (g := fun _ => qv v ^ (d * m) * b m) fun η h =>
        hR m hm η (by rw [sub_eq_add_neg]; exact h), setIntegral_const, smul_eq_mul, Measure.real,
        measure_preimage_add_right, ← Measure.real, volume_ball_residueCard_zpow, ← mul_assoc, ← zpow_add₀ q.ne']
      congr 2; ring
    _ = _ := (integral_biUnion_finset s (fun m _ => mA m) (fun m _ m' _ e => disjoint_left.2 fun η a b =>
      e (neg_injective (zpow_right_injective₀ q (one_lt_residueCard₇ v).ne' ((nA m η a).symm.trans (nA m' η b)))))
      fun m hm => it'.mono_set (sub m hm)).symm
    _ ≤ _ := setIntegral_mono_set it' (.of_forall fun η => re_II_nonneg S η R0 y)
      (LE.le.eventuallyLE (iUnion₂_subset sub))
  rw [e1, ← Finset.mul_sum, _root_.zpow_neg, inv_mul_le_iff₀ (zpow_pos q _)] at e3
  refine e3.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 (by positivity)) (by positivity)).trans_eq ?_)
  rw [← mul_assoc, ← mul_assoc, ← zpow_add₀ q.ne', ← zpow_add₀ q.ne']
  congr 2; ring
theorem bessel (H : Der ψ π B x ξ B') (n1 : ‖ξ‖ = 1) {j : ℕ} (hj : 0 < j) {z : ℤ → G} {θ : ℤ → ℝ} (t0 : ∀ m, θ m ≠ 0)
    (hz : ∀ m, ∃ a, IsScalingConjugation₂ π B x (z m) a (θ m) ∧ a.val *ᵥ ξ = (unif v ^ m).val • ξ ∧ ‖a.val.det‖ = qv v ^ (-(d * m))) :
    ∃ C : ℝ, ∀ y, (∀ l, ‖l‖ ≤ qv v ^ (-j : ℤ) → ∃ k a, IsScalingConjugation₂ π B x k a 1 ∧ π k y = y ∧ ‖a.val.det‖ = 1 ∧
      a.val *ᵥ ξ = ξ + l ∧ ∀ u, u ᵥ* a.val = u + (u ⬝ᵥ l) • ξ) →
      ∀ s : Finset ℤ, ∑ m ∈ s, (θ m)⁻¹ * (B' (π (z m) y) (π (z m) y)).re ≤ C * (B y y).re := by
  obtain ⟨C, hC⟩ := shells S n1 hj
  refine ⟨C, fun y hy => hC y _ fun m => ?_⟩
  obtain ⟨a, a1, a2, a3⟩ := hz m
  have q := residueCard_pos₃ v
  filter_upwards [H a⁻¹ (π (z m) y) (π (z m) y)] with R hR η hη
  rw [S.conj a1 (Lat_cpt a⁻¹ R).measurableSet, show (· ᵥ* a.val) ⁻¹' Lat a⁻¹ R = NormClosedBall v d R from Set.ext fun u => by
    simp [GelfandKazhdan.Lat, vecMul_vecMul], a2, a3] at hR
  have e : η = (unif v ^ m).val • (ξ + (unif v ^ (-m)).val • (η - (unif v ^ m).val • ξ)) := by
    rw [smul_add, smul_smul, ← Units.val_mul, ← _root_.zpow_add]; simp
  have hl : ‖(unif v ^ (-m)).val • (η - (unif v ^ m).val • ξ)‖ ≤ qv v ^ (-j : ℤ) := by
    rw [norm_smul, norm_unif_zpow]
    refine (mul_le_mul_of_nonneg_left hη (by positivity)).trans_eq ?_
    rw [← zpow_add₀ q.ne']; congr 1; ring
  generalize (unif v ^ (-m)).val • (η - (unif v ^ m).val • ξ) = l at e hl
  obtain ⟨k, b, b1, b2, b3, b4, b5⟩ := hy l hl
  have := S.conj (ξ := (unif v ^ m).val • ξ) (D := NormClosedBall v d R) b1 (meas_ball R) y y
  rw [b2, b3, mulVec_smul, b4, ← e, show (· ᵥ* b.val) ⁻¹' NormClosedBall v d R = NormClosedBall v d R from Set.ext fun u => by
    simp only [mem_preimage, b5, NormClosedBall, mem_ofPred_eq]
    by_cases z : u = 0
    · simp [z]
    have : ‖(u ⬝ᵥ l) • ξ‖ < ‖u‖ := by
      rw [norm_smul, n1, mul_one]
      exact (dot_le u l).trans_lt (mul_lt_of_lt_one_right (norm_pos_iff.2 z)
        (hl.trans_lt (zpow_lt_one_of_neg₀ (one_lt_residueCard₇ v) (by omega))))
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne', max_eq_left this.le]] at this
  rw [hR, this, ← Complex.ofReal_mul, Complex.re_ofReal_mul, _root_.zpow_neg]
  have := t0 m
  simp only [Complex.ofReal_one, one_mul]; field_simp
end LocalHarmonicAnalysis.Ms
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.BernsteinZelevinskyTheory
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {d : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {π : Representation ℂ G V} {π' : Representation ℂ G V'} {B B' : V' →ₗ[ℂ] V →ₗ[ℂ] ℂ}
  {x : (Fin d → Fv F v) → G}
structure InvariantBilinearPairData (ψ : AddChar (Fv F v) Circle) (π' : Representation ℂ G V') (π : Representation ℂ G V)
    (B : V' →ₗ[ℂ] V →ₗ[ℂ] ℂ) (x : (Fin d → Fv F v) → G) : Prop where
  hc : Continuous ψ
  h1 : ψ ≠ 1
  sm' : Smooth π'
  sm : Smooth π
  xc : Continuous x
  xa : ∀ u w, x (u + w) = x u * x w
  inv : ∀ u y y', B (π' (x u) y) (π (x u) y') = B y y'
def IsConjugationCovariant (π' : Representation ℂ G V') (π : Representation ℂ G V) (B : V' →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (x : (Fin d → Fv F v) → G) (g : G) (a : GL (Fin d) (Fv F v)) (θ : ℝ) : Prop :=
  (∀ u, g * x u = x (u ᵥ* a.val) * g) ∧ ∀ y y', B (π' g y) (π g y') = θ * B y y'
def MixedFormFourierCoefficient (ψ : AddChar (Fv F v) Circle) (π : Representation ℂ G V) (B : V' →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (x : (Fin d → Fv F v) → G) (ξ : Fin d → Fv F v) (D : Set (Fin d → Fv F v)) (y : V') (y' : V) : ℂ :=
  ∫ u in D, (ψ (u ⬝ᵥ ξ) : ℂ)⁻¹ * B y (π (x u) y') ∂integralVectorHaar d v
def IsLocallyTransitiveAt (π' : Representation ℂ G V') (π : Representation ℂ G V) (B : V' →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (x : (Fin d → Fv F v) → G) (ξ : Fin d → Fv F v) : Prop :=
  ∀ s ∈ 𝓝 (1 : G), ∀ᶠ l in 𝓝 (0 : Fin d → Fv F v), ∃ k ∈ s, ∃ a, IsConjugationCovariant π' π B x k a 1 ∧ ‖a.val.det‖ = 1 ∧
    a.val *ᵥ ξ = ξ + l ∧ ∀ u, u ᵥ* a.val = u + (u ⬝ᵥ l) • ξ
def Der (ψ : AddChar (Fv F v) Circle) (π : Representation ℂ G V) (B : V' →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (x : (Fin d → Fv F v) → G) (ξ : Fin d → Fv F v) (B' : V' →ₗ[ℂ] V →ₗ[ℂ] ℂ) : Prop :=
  ∀ b y y', ∀ᶠ R in atTop, B' y y' = MixedFormFourierCoefficient ψ π B x ξ (Lat b R) y y'
variable (S : InvariantBilinearPairData ψ π' π B x) {ξ : Fin d → Fv F v} {D : Set (Fin d → Fv F v)}
include S
theorem InvariantBilinearPairData.z : SemidefiniteFourierData ψ (1 : Representation ℂ G ℂ) 0 x :=
  ⟨S.hc, S.h1, Jac.smooth_iff.2 (by simp), S.xc, S.xa, ⟨by simp, by simp⟩, by simp⟩
theorem InvariantBilinearPairData.adj (u y y') : B (π' (x u) y) y' = B y (π (x (-u)) y') := by
  rw [← S.inv u y, ← Module.End.mul_apply, ← map_mul, ← S.xa]; simp [S.z.x0]
theorem InvariantBilinearPairData.lc (y : V) : IsLocallyConstant fun u => π (x u) y := (orb_lc S.sm y).comp_continuous S.xc
theorem InvariantBilinearPairData.cont (ξ y y') : Continuous fun u => (ψ (u ⬝ᵥ ξ) : ℂ)⁻¹ * B y (π (x u) y') :=
  (S.z.lψ (by fun_prop)).continuous.mul ((S.lc y').comp (B y)).continuous
theorem InvariantBilinearPairData.conj {g a θ} (h : IsConjugationCovariant π' π B x g a θ) (hD : MeasurableSet D) (y y') : MixedFormFourierCoefficient ψ π B x ξ D (π' g y) (π g y') =
    θ * ‖a.val.det‖ * MixedFormFourierCoefficient ψ π B x (a.val *ᵥ ξ) ((· ᵥ* a.val) ⁻¹' D) y y' := by
  have m : MeasurableSet ((· ᵥ* a.val) ⁻¹' D) := (vecMulH a).continuous.measurable hD
  have := vec_integral_vecMul (integralVectorHaar d v) a (D.indicator fun u => (ψ (u ⬝ᵥ ξ) : ℂ)⁻¹ * B (π' g y) (π (x u) (π g y')))
  have n : (‖a.val.det‖ : ℂ) ≠ 0 := by simpa using a.det_ne_zero
  rw [integral_indicator hD] at this
  rw [MixedFormFourierCoefficient, MixedFormFourierCoefficient, ← integral_indicator m, mul_comm (θ : ℂ), mul_assoc, ← integral_const_mul, ← inv_mul_eq_iff_eq_mul₀ n,
    ← Complex.ofReal_inv, ← this]
  congr 1; funext u
  by_cases e : u ᵥ* a.val ∈ D
  · rw [indicator_of_mem e, indicator_of_mem (show u ∈ (· ᵥ* a.val) ⁻¹' D from e), ← Module.End.mul_apply, ← map_mul,
      ← h.1, map_mul, Module.End.mul_apply, h.2, dotProduct_mulVec]; ring
  · rw [indicator_of_notMem e, indicator_of_notMem (show u ∉ (· ᵥ* a.val) ⁻¹' D from e), mul_zero]
theorem InvariantBilinearPairData.four (hD : IsCompact D) (ρ : ℝ) (y y') : ∫ l in NormClosedBall v d ρ, MixedFormFourierCoefficient ψ π B x (ξ + l) D y y' ∂integralVectorHaar d v =
    (integralVectorHaar d v).real (NormClosedBall v d ρ) * MixedFormFourierCoefficient ψ π B x ξ (D ∩ perp ψ d ρ) y y' := by
  have c : Continuous fun p : (Fin d → Fv F v) × (Fin d → Fv F v) =>
      (ψ (p.2 ⬝ᵥ (ξ + p.1)) : ℂ)⁻¹ * B y (π (x p.2) y') :=
    (S.z.lψ (by fun_prop)).continuous.mul (((S.lc y').comp (B y)).continuous.comp continuous_snd)
  simp only [MixedFormFourierCoefficient]
  rw [integral_integral_swap (by
    rw [Measure.prod_restrict]; exact c.continuousOn.integrableOn_compact ((vec_ball_compact ρ).prod hD)),
    ← setIntegral_indicator (S.z.perp_closed ρ).measurableSet, ← integral_const_mul]
  congr 1; funext u
  simp only [dotProduct_add, AddChar.map_add_eq_mul, Circle.coe_mul, mul_inv, mul_right_comm _ (_⁻¹ : ℂ),
    integral_const_mul]
  by_cases e : u ∈ perp ψ d ρ
  · rw [indicator_of_mem e, setIntegral_congr_fun (s := NormClosedBall v d ρ) (meas_ball ρ) (g := fun _ => (1 : ℂ)) fun l hl => by simp [e l hl]]
    simp [mul_comm, NormClosedBall]
  · obtain ⟨l, a, b⟩ : ∃ l, ‖l‖ ≤ ρ ∧ ψ (u ⬝ᵥ l) ≠ 1 := by simpa [perp] using e
    have := integral_char_ball_vec (integralVectorHaar d v) (ψ⁻¹.compAddMonoidHom
      (AddMonoidHom.mk' (u ⬝ᵥ ·) (dotProduct_add u))) a (by simpa [AddChar.map_neg_eq_inv] using b)
    rw [indicator_of_notMem e, mul_zero, show ∫ l in NormClosedBall v d ρ, (ψ (u ⬝ᵥ l) : ℂ)⁻¹ ∂integralVectorHaar d v = 0 by
      simpa [AddChar.map_neg_eq_inv, NormClosedBall] using this, mul_zero]
theorem InvariantBilinearPairData.tr {R : ℝ} {u0} (h : ‖u0‖ ≤ R) (w y) :
    MixedFormFourierCoefficient ψ π B x ξ (NormClosedBall v d R) w (π (x u0) y) = ψ (u0 ⬝ᵥ ξ) * MixedFormFourierCoefficient ψ π B x ξ (NormClosedBall v d R) w y := by
  have := (measurePreserving_add_right (integralVectorHaar d v) u0).setIntegral_preimage_emb (measurableEmbedding_addRight u0)
    (fun u => (ψ (u ⬝ᵥ ξ) : ℂ)⁻¹ * B w (π (x u) y)) (NormClosedBall v d R)
  rw [show (· + u0) ⁻¹' NormClosedBall v d R = NormClosedBall v d R from Set.ext (add_mem_Bl_iff h)] at this
  rw [MixedFormFourierCoefficient, MixedFormFourierCoefficient, ← this, ← integral_const_mul]
  congr 1; funext u
  simp [S.xa, AddChar.map_add_eq_mul, mul_left_comm, ← mul_assoc]
def InvariantBilinearPairData.L (hD : IsCompact D) (ξ : Fin d → Fv F v) : V' →ₗ[ℂ] V →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ (MixedFormFourierCoefficient ψ π B x ξ D)
  (fun a b y => by
    simp only [MixedFormFourierCoefficient, map_add, LinearMap.add_apply, mul_add]
    exact integral_add ((S.cont ξ a y).continuousOn.integrableOn_compact hD)
      ((S.cont ξ b y).continuousOn.integrableOn_compact hD))
  (fun c a y => by simp [MixedFormFourierCoefficient, mul_left_comm _ c, integral_const_mul])
  (fun w y y' => by
    simp only [MixedFormFourierCoefficient, map_add, mul_add]
    exact integral_add ((S.cont ξ w y).continuousOn.integrableOn_compact hD)
      ((S.cont ξ w y').continuousOn.integrableOn_compact hD))
  fun c a y => by simp [MixedFormFourierCoefficient, mul_left_comm _ c, integral_const_mul]
theorem InvariantBilinearPairData.mono (hD : IsCompact D) (h0 : D ∈ 𝓝 0) {y} (h : ∀ w, MixedFormFourierCoefficient ψ π B x ξ D w y = 0) {R ξ'} (l : D ⊆ NormClosedBall v d R)
    (e : ∀ u ∈ D, ψ (u ⬝ᵥ ξ') = ψ (u ⬝ᵥ ξ)) (w) : MixedFormFourierCoefficient ψ π B x ξ' (NormClosedBall v d R) w y = 0 := by
  obtain ⟨z, hz⟩ := ex_int (φ := fun u => (ψ (u ⬝ᵥ ξ) : ℂ)⁻¹ • π (x u) y)
    (((S.z.lψ (f := (· ⬝ᵥ ξ)) (by fun_prop)).prodMk (S.lc y)).comp fun p => p.1 • p.2) (integralVectorHaar d v) hD
  have a : ∀ w, B w z = MixedFormFourierCoefficient ψ π B x ξ D w y := fun w => by simp [hz, MixedFormFourierCoefficient]
  have : MixedFormFourierCoefficient ψ π B x ξ' (NormClosedBall v d R) w z = (integralVectorHaar d v).real D * MixedFormFourierCoefficient ψ π B x ξ' (NormClosedBall v d R) w y := by
    refine (hz (S.L (vec_ball_compact R) ξ' w)).trans ?_
    rw [setIntegral_congr_fun hD.measurableSet (g := fun _ => MixedFormFourierCoefficient ψ π B x ξ' (NormClosedBall v d R) w y) fun u hu => by
      simp only [map_smul, smul_eq_mul]
      rw [show S.L (vec_ball_compact R) ξ' w _ = _ from S.tr (l hu) w y, e u hu, inv_mul_cancel_left₀ (Circle.coe_ne_zero _)]]
    simp
  rw [MixedFormFourierCoefficient, show (fun u => _) = fun _ => (0 : ℂ) from funext fun u => by
    rw [← neg_neg u, ← S.adj, a, h, mul_zero], integral_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (vol_pos h0 hD)
theorem InvariantBilinearPairData.loc (T : IsLocallyTransitiveAt π' π B x ξ) (b : GL (Fin d) (Fv F v)) (y : V') (y' : V) : ∀ᶠ l in 𝓝 (0 : Fin d → Fv F v), ∀ R,
    MixedFormFourierCoefficient ψ π B x (ξ + l) (Lat b R) y y' = MixedFormFourierCoefficient ψ π B x ξ (Lat b R) y y' := by
  obtain ⟨C1, p1, h1⟩ := exists_norm_vecMul_le (b⁻¹).val
  have c : Continuous fun l : Fin d → Fv F v => C1 * ‖l‖ * ‖ξ ᵥ* b.val‖ := by fun_prop
  filter_upwards [T _ (inter_mem ((S.sm' y).mem_nhds (by simp)) ((S.sm y').mem_nhds (by simp))),
    c.continuousAt.eventually_lt_const (u := 1) (by simp)] with l ⟨k, hk, a, a1, a2, a3, a4⟩ lt R
  have := S.conj (ξ := ξ) a1 (Lat_cpt b R).measurableSet y y'
  rw [show π' k y = y from hk.1, show π k y' = y' from hk.2, a2, a3] at this
  simp only [this, Complex.ofReal_one, one_mul]
  congr 1
  ext u
  simp only [GelfandKazhdan.Lat, mem_preimage, a4, add_vecMul, smul_vecMul, NormClosedBall, mem_setOf_eq]
  by_cases z : u = 0
  · simp [z]
  have u0 : 0 < ‖u ᵥ* b.val‖ := norm_pos_iff.2 fun e => z ((vecMulH b).injective (e.trans (zero_vecMul b.val).symm))
  have : ‖(u ⬝ᵥ l) • ξ ᵥ* b.val‖ < ‖u ᵥ* b.val‖ := by
    have := h1 (u ᵥ* b.val)
    rw [vecMul_vecMul, Units.mul_inv, vecMul_one] at this
    rw [norm_smul]
    calc _ ≤ ‖u ᵥ* b.val‖ * C1 * ‖l‖ * ‖ξ ᵥ* b.val‖ := by gcongr; exact (dot_le u l).trans (by gcongr)
      _ = ‖u ᵥ* b.val‖ * (C1 * ‖l‖ * ‖ξ ᵥ* b.val‖) := by ring
      _ < _ := mul_lt_of_lt_one_right u0 lt
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne', max_eq_left this.le]
theorem InvariantBilinearPairData.stab (T : IsLocallyTransitiveAt π' π B x ξ) (b : GL (Fin d) (Fv F v)) (y : V') (y' : V) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ R in atTop,
    MixedFormFourierCoefficient ψ π B x ξ (Lat b R) y y' = MixedFormFourierCoefficient ψ π B x ξ (perp ψ d ρ) y y' := by
  obtain ⟨C2, p2, h2⟩ := exists_norm_vecMul_le b.val
  obtain ⟨C, hC⟩ := S.z.perp_bd
  obtain ⟨ε, e0, hε⟩ := Metric.eventually_nhds_iff.1 (S.loc T b y y')
  filter_upwards [Ioo_mem_nhdsGT e0] with ρ hρ
  filter_upwards [eventually_ge_atTop (C / ρ * C2)] with R hR
  have sub : perp ψ d ρ ⊆ Lat b R := fun u hu =>
    (h2 u).trans ((mul_le_mul_of_nonneg_right (hC ρ hρ.1 u hu) p2).trans hR)
  have := S.four (ξ := ξ) (Lat_cpt b R) ρ y y'
  rw [setIntegral_congr_fun (s := NormClosedBall v d ρ) (meas_ball ρ) (g := fun _ => MixedFormFourierCoefficient ψ π B x ξ (Lat b R) y y') fun l hl =>
    hε (y := l) (by simpa using lt_of_le_of_lt hl hρ.2) R, inter_eq_right.2 sub] at this
  exact mul_left_cancel₀ (vol_pos (normClosedBall_mem_nhds hρ.1) (vec_ball_compact ρ)) (by simpa using this)
theorem InvariantBilinearPairData.der (T : IsLocallyTransitiveAt π' π B x ξ) : ∃ B', Der ψ π B x ξ B' := by
  have : ∀ y y', ∃ c, ∀ b, ∀ᶠ R in atTop, c = MixedFormFourierCoefficient ψ π B x ξ (Lat b R) y y' := fun y y' => by
    obtain ⟨ρ, h⟩ := (S.stab T 1 y y').exists
    refine ⟨MixedFormFourierCoefficient ψ π B x ξ (perp ψ d ρ) y y', fun b => ?_⟩
    obtain ⟨ρ', a, a'⟩ := ((S.stab T 1 y y').and (S.stab T b y y')).exists
    filter_upwards [h, a, a'] with R x y z
    rw [← x, y, z]
  choose f hf using this
  have h1 : ∀ y y', ∀ᶠ R in atTop, f y y' = S.L (vec_ball_compact R) ξ y y' := fun y y' => by
    have := hf y y' 1
    simp only [Lat_one] at this; exact this
  refine ⟨LinearMap.mk₂ ℂ f (fun w w' y => ?_) (fun c w y => ?_) (fun w y y' => ?_) fun c w y => ?_,
    fun b y y' => hf y y' b⟩
  · obtain ⟨R, a, b, c⟩ := ((h1 w y).and ((h1 w' y).and (h1 (w + w') y))).exists
    simp [a, b, c]
  · obtain ⟨R, a, b⟩ := ((h1 w y).and (h1 (c • w) y)).exists
    simp [a, b]
  · obtain ⟨R, a, b, c⟩ := ((h1 w y).and ((h1 w y').and (h1 w (y + y')))).exists
    simp [a, b, c]
  · obtain ⟨R, a, b⟩ := ((h1 w y).and (h1 w (c • y))).exists
    simp [a, b]
variable (H : Der ψ π B x ξ B')
include H
theorem InvariantBilinearPairData.der_conj {g a θ} (h : IsConjugationCovariant π' π B x g a θ) (e : a.val *ᵥ ξ = ξ) (y y') :
    B' (π' g y) (π g y') = (θ * ‖a.val.det‖ : ℝ) * B' y y' := by
  obtain ⟨R, p, q⟩ := ((H 1 (π' g y) (π g y')).and (H a y y')).exists
  rw [p, q, Lat_one, S.conj (D := NormClosedBall v d R) h (meas_ball R), e]; simp [GelfandKazhdan.Lat]
theorem InvariantBilinearPairData.der_tr (u w y) : B' w (π (x u) y) = ψ (u ⬝ᵥ ξ) * B' w y := by
  obtain ⟨R, p, q, r⟩ := ((H 1 w (π (x u) y)).and ((H 1 w y).and (eventually_ge_atTop ‖u‖))).exists
  rw [p, q, Lat_one, S.tr r]
theorem InvariantBilinearPairData.der_eq {h : G} {κ : ℂ} (e : ∀ w y, B w (π h y) = κ * B w y) (w y) : B' w (π h y) = κ * B' w y := by
  obtain ⟨R, p, q⟩ := ((H 1 w (π h y)).and (H 1 w y)).exists
  rw [p, q, MixedFormFourierCoefficient, MixedFormFourierCoefficient, ← integral_const_mul]
  congr 1; funext u
  rw [← neg_neg u, ← S.adj, ← S.adj, e]; ring
theorem InvariantBilinearPairData.der_eq' {h : G} {κ : ℂ} (e : ∀ w y, B (π' h w) y = κ * B w y) (w y) : B' (π' h w) y = κ * B' w y := by
  obtain ⟨R, p, q⟩ := ((H 1 (π' h w) y).and (H 1 w y)).exists
  rw [p, q, MixedFormFourierCoefficient, MixedFormFourierCoefficient, ← integral_const_mul]
  congr 1; funext u
  rw [e]; ring
theorem InvariantBilinearPairData.der_zero (T : IsLocallyTransitiveAt π' π B x ξ) (h0 : B' = 0)
    (tr : ∀ η ≠ 0, ∃ g a θ, θ ≠ 0 ∧ IsConjugationCovariant π' π B x g a θ ∧ a.val *ᵥ ξ = η) (u0 w y) :
    B w (π (x u0) y) = B w y := by
  rw [← sub_eq_zero, ← map_sub]
  generalize hz : π (x u0) y - y = z
  have pt : ∀ η, ∃ A ∈ 𝓝 η, ∃ R0, ∀ R ≥ R0, ∀ η' ∈ A, MixedFormFourierCoefficient ψ π B x η' (NormClosedBall v d R) w z = 0 := fun η => by
    by_cases e : η = 0
    · have p : 0 < ‖u0‖ + 1 := by positivity
      refine ⟨perp ψ d (‖u0‖ + 1), e ▸ S.z.perp_nhds p, ‖u0‖ + 1, fun R hR η' h' => ?_⟩
      refine S.mono (ξ := 0) (D := NormClosedBall v d (‖u0‖ + 1)) (vec_ball_compact _) (normClosedBall_mem_nhds p) (fun w => ?_)
        (fun u hu => le_trans hu hR) (fun u hu => by rw [dotProduct_comm, h' u hu]; simp) w
      have := (S.L (vec_ball_compact (‖u0‖ + 1)) 0 w).map_sub (π (x u0) y) y
      rw [hz, show S.L (vec_ball_compact _) 0 w (π (x u0) y) = _ from S.tr (by simp) w y] at this
      exact this.trans (by simp; exact sub_self _)
    obtain ⟨g, a, θ, t0, cj, rfl⟩ := tr η e
    obtain ⟨R0, hR⟩ := eventually_atTop.1 (H a⁻¹ (π' g w) (π g z))
    have c : Tendsto (fun η' => (a⁻¹).val *ᵥ η' - ξ) (𝓝 (a.val *ᵥ ξ)) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp [mulVec_mulVec])
    refine ⟨_, c.eventually (S.loc T a⁻¹ (π' g w) (π g z)), R0, fun R hR' η' h' => ?_⟩
    have := S.conj (ξ := ξ + ((a⁻¹).val *ᵥ η' - ξ)) cj (Lat_cpt a⁻¹ R).measurableSet w z
    rw [h' R, ← hR R hR', h0, show (· ᵥ* a.val) ⁻¹' Lat a⁻¹ R = NormClosedBall v d R from Set.ext fun u => by
      simp [GelfandKazhdan.Lat, vecMul_vecMul]] at this
    simpa [t0, a.det_ne_zero, mulVec_mulVec] using this
  obtain ⟨C, hC⟩ := S.z.perp_bd
  obtain ⟨ε, e0, hε⟩ := Metric.eventually_nhds_iff.1 (((S.lc z).isOpen_fiber (π (x 0) z)).mem_nhds rfl)
  obtain ⟨ρ, r0, r1⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_const_nhds (x := C).div_atTop tendsto_id).eventually_lt_const e0)).exists
  obtain ⟨R0, hR⟩ : ∃ R0, ∀ R ≥ R0, ∀ η ∈ NormClosedBall v d ρ, MixedFormFourierCoefficient ψ π B x η (NormClosedBall v d R) w z = 0 := by
    refine (vec_ball_compact ρ).induction_on (p := fun A => ∃ R0, ∀ R ≥ R0, ∀ η ∈ A, MixedFormFourierCoefficient ψ π B x η (NormClosedBall v d R) w z = 0)
      ⟨0, by simp⟩ (fun _ _ t ⟨R, h⟩ => ⟨R, fun R' a η b => h R' a η (t b)⟩)
      (fun _ _ ⟨R, h⟩ ⟨R', h'⟩ => ⟨max R R', fun Q a η b =>
        b.elim (h Q (le_of_max_le_left a) η) (h' Q (le_of_max_le_right a) η)⟩) fun η _ => ?_
    obtain ⟨A, a, b⟩ := pt η
    exact ⟨A, mem_nhdsWithin_of_mem_nhds a, b⟩
  have sub : perp ψ d ρ ⊆ NormClosedBall v d (max R0 (C / ρ)) := fun u hu => (hC ρ r0 u hu).trans (le_max_right _ _)
  have := S.four (ξ := 0) (D := NormClosedBall v d (max R0 (C / ρ))) (vec_ball_compact (max R0 (C / ρ))) ρ w z
  rw [setIntegral_congr_fun (s := NormClosedBall v d ρ) (meas_ball ρ) (g := fun _ => 0) fun l hl => by
      rw [zero_add]; exact hR _ (le_max_left _ _) l hl, integral_zero,
    show _ ∩ perp ψ d ρ = _ from inter_eq_right.2 sub, MixedFormFourierCoefficient,
    setIntegral_congr_fun (S.z.perp_closed ρ).measurableSet (g := fun _ => B w z) fun u hu => by
      have : π (x u) z = π (x 0) z := hε (by simpa using (hC ρ r0 u hu).trans_lt r1)
      simp [this, S.z.x0]] at this
  have p1 := vol_pos (normClosedBall_mem_nhds (v := v) (d := d) r0) (vec_ball_compact ρ)
  have p2 := vol_pos (S.z.perp_nhds r0) ((vec_ball_compact _).of_isClosed_subset (S.z.perp_closed ρ) sub)
  simpa [p1, p2] using this
end LocalHarmonicAnalysis.BernsteinZelevinskyTheory
end
end
