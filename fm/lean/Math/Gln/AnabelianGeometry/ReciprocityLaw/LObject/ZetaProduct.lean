import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
open Matrix Function MvPowerSeries

namespace Series
variable {P A B k ι κ S : Type} [Ring A] [Ring B]

section restrict
variable [DecidableEq P]

def restrict (s : Finset P) : MvPowerSeries P A →+* MvPowerSeries P A :=
  let r (f : MvPowerSeries P A) : MvPowerSeries P A := fun m =>
    if m.support ⊆ s then coeff m f else 0
  have hr (f m) : coeff m (r f) = if m.support ⊆ s then coeff m f else 0 := rfl
  { toFun := r
    map_zero' := by ext m; simp [hr]
    map_one' := by ext m; by_cases h : m = 0 <;> simp only [hr, coeff_one] <;> simp [h]
    map_add' f g := by ext m; simp only [hr, map_add]; split_ifs <;> simp
    map_mul' f g := by
      ext m
      simp only [hr, coeff_mul, Finset.ite_sum_zero, ite_zero_mul_ite_zero]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, Finsupp.support_add_eq_union,
        Finset.union_subset_iff] }

theorem coeff_restrict (s : Finset P) (f : MvPowerSeries P A) (m : P →₀ ℕ) :
    coeff m (restrict s f) = if m.support ⊆ s then coeff m f else 0 := rfl

theorem ext_restrict {f g : MvPowerSeries P A} (h : ∀ s, restrict s f = restrict s g) : f = g :=
  MvPowerSeries.ext fun m => by simpa [coeff_restrict] using congr(coeff m $(h m.support))

theorem restrict_empty {f : MvPowerSeries P A} (h : coeff 0 f = 1) : restrict ∅ f = 1 := by
  ext m
  simp +contextual only [coeff_restrict, coeff_one, Finset.subset_empty, Finsupp.support_eq_empty, h]

def inVariable (v : P) (z : PowerSeries A) : MvPowerSeries P A :=
  restrict {v} fun m => PowerSeries.coeff (m v) z

theorem coeff_inVariable (v : P) (z : PowerSeries A) (m : P →₀ ℕ) :
    coeff m (inVariable v z) = if m.support ⊆ {v} then PowerSeries.coeff (m v) z else 0 := rfl

theorem inVariable_mul (v : P) (z w : PowerSeries A) :
    inVariable v (z * w) = inVariable v z * inVariable v w := by
  have h (z : PowerSeries A) : restrict {v} (inVariable v z) = inVariable v z := by
    ext m
    simp +contextual only [coeff_restrict, coeff_inVariable, ite_true]
  rw [← h z, ← h w, ← map_mul]
  ext m
  rw [coeff_inVariable, coeff_restrict]
  refine ite_congr rfl (fun hm => ?_) fun _ => rfl
  obtain ⟨n, rfl⟩ := Finsupp.support_subset_singleton'.1 hm
  simp [-Finset.subset_singleton_iff, coeff_mul, PowerSeries.coeff_mul, coeff_inVariable,
    Finsupp.support_single_subset]

def inVariableHom (v : P) : PowerSeries A →+* MvPowerSeries P A where
  toFun := inVariable v
  map_zero' := by ext m; simp [coeff_inVariable]
  map_one' := by
    ext m
    simp only [coeff_inVariable, PowerSeries.coeff_one, coeff_one, ← ite_and,
      Finsupp.support_subset_singleton]
    exact if_congr ⟨fun h => by rw [h.1, h.2, Finsupp.single_zero], by simp +contextual⟩ rfl rfl
  map_add' z w := by ext m; simp only [coeff_inVariable, map_add]; split_ifs <;> simp
  map_mul' := inVariable_mul v

theorem restrict_insert {s : Finset P} {v : P} (hv : v ∉ s) {f : MvPowerSeries P A}
    (z : PowerSeries A) (h : ∀ m : P →₀ ℕ, m.support.erase v ⊆ s →
      coeff m f = PowerSeries.coeff (m v) z * coeff (m.erase v) f) :
    restrict (insert v s) f = inVariable v z * restrict s f := by
  ext m
  rw [coeff_mul, Finset.sum_eq_single_of_mem (.single v (m v), m.erase v)
    (Finset.HasAntidiagonal.mem_antidiagonal.2 (Finsupp.single_add_erase v m))]
  · simp only [coeff_restrict, coeff_inVariable, Finsupp.support_single_subset, ite_true,
      Finsupp.single_eq_same, Finsupp.support_erase, Finset.subset_insert_iff, mul_ite, mul_zero]
    exact ite_congr rfl (h m) fun _ => rfl
  · rintro ⟨p, q⟩ hpq hne
    obtain rfl : p + q = m := Finset.HasAntidiagonal.mem_antidiagonal.1 hpq
    rw [coeff_restrict, coeff_inVariable, ite_zero_mul_ite_zero, ite_eq_right_iff]
    rintro ⟨hp, hq⟩
    obtain ⟨n, rfl⟩ : ∃ n, p = .single v n := Finsupp.support_subset_singleton'.1 hp
    have : q v = 0 := Finsupp.notMem_support_iff.1 fun h => hv (hq h)
    simp [this] at hne

end restrict

section eulerProduct
variable [CommRing k] {z w : P → PowerSeries k}

theorem restrict_eulerProduct [DecidableEq P] (hz : ∀ v, (z v).constantCoeff = 1) (s : Finset P) :
    restrict s (eulerProduct z) = ∏ v ∈ s, inVariable v (z v) := by
  induction s using Finset.induction with
  | empty => exact restrict_empty rfl
  | insert v s hv ih =>
    rw [Finset.prod_insert hv, ← ih]
    exact restrict_insert hv _ fun m _ =>
      (m.mul_prod_erase' v (fun v i => PowerSeries.coeff i (z v)) (by simpa using hz)).symm

theorem eulerProduct_mul (hz : ∀ v, (z v).constantCoeff = 1) (hw : ∀ v, (w v).constantCoeff = 1) :
    eulerProduct z * eulerProduct w = eulerProduct fun v => z v * w v := by
  classical
  refine ext_restrict fun s => ?_
  rw [map_mul, restrict_eulerProduct hz, restrict_eulerProduct hw,
    restrict_eulerProduct (by simp [hz, hw])]
  simp only [inVariable_mul, Finset.prod_mul_distrib]

end eulerProduct

section zetaProduct
variable [LinearOrder P]

theorem coeff_zetaProduct (a : P → A) (m : P →₀ ℕ) :
    coeff m (zetaProduct a) = (m.support.sort.map fun v => a v ^ m v).prod := rfl

theorem coeff_zero_zetaProduct (a : P → A) : coeff 0 (zetaProduct a) = 1 := by
  rw [coeff_zetaProduct]
  simp

theorem isUnit_zetaProduct (a : P → A) : IsUnit (zetaProduct a) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_zero_zetaProduct]
  exact isUnit_one

theorem rel_coeff_zetaProduct (R : A → B → Prop) (one : R 1 1)
    (mul : ∀ a b a' b', R a b → R a' b' → R (a * a') (b * b')) {a : P → A} {b : P → B}
    (h : ∀ v, R (a v) (b v)) (m : P →₀ ℕ) :
    R (coeff m (zetaProduct a)) (coeff m (zetaProduct b)) := by
  refine List.prod_hom_rel _ one fun v _ _ h' => mul _ _ _ _ ?_ h'
  induction m v with
  | zero => simpa using one
  | succ n ih => simpa only [pow_succ] using mul _ _ _ _ ih (h v)

theorem map_zetaProduct (f : A →+* B) (a : P → A) :
    MvPowerSeries.map f (zetaProduct a) = zetaProduct fun v => f (a v) :=
  MvPowerSeries.ext <|
    rel_coeff_zetaProduct (f · = ·) f.map_one (by simp +contextual) fun _ => rfl

theorem restrict_insert_zetaProduct (a : P → A) {s : Finset P} {v : P} (hv : ∀ w ∈ s, v < w) :
    restrict (insert v s) (zetaProduct a) =
      inVariable v (.mk (a v ^ ·)) * restrict s (zetaProduct a) := by
  refine restrict_insert (fun h => (hv v h).false) _ fun m hm => ?_
  by_cases h : m v = 0
  · simp [h]
  rw [coeff_zetaProduct, ← Finset.insert_erase (Finsupp.mem_support_iff.2 h),
    Finset.sort_insert _ (fun w hw => (hv w (hm hw)).le) (Finset.notMem_erase _ _), List.map_cons,
    List.prod_cons, PowerSeries.coeff_mk, coeff_zetaProduct, Finsupp.support_erase]
  congr 2
  exact List.map_congr_left (by simp +contextual)

end zetaProduct

section matrices
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def toMatrix : MvPowerSeries P (Matrix ι ι A) →+* Matrix ι ι (MvPowerSeries P A) :=
  let t (f : MvPowerSeries P (Matrix ι ι A)) : Matrix ι ι (MvPowerSeries P A) :=
    fun i j m => coeff m f i j
  have ht (f i j m) : coeff m (t f i j) = coeff m f i j := rfl
  { toFun := t
    map_zero' := rfl
    map_add' _ _ := rfl
    map_one' := by
      classical
      ext i j m
      rw [ht, Matrix.one_apply, apply_ite (coeff m), coeff_one, coeff_one]
      by_cases h : m = 0 <;> simp [h, Matrix.one_apply]
    map_mul' f g := by
      classical
      ext i j m
      simp only [ht, mul_apply, map_sum, coeff_mul, Matrix.sum_apply]
      exact Finset.sum_comm }

@[simp] theorem coeff_toMatrix (f : MvPowerSeries P (Matrix ι ι A)) (i j : ι) (m : P →₀ ℕ) :
    coeff m (toMatrix f i j) = coeff m f i j := rfl

theorem restrict_det [DecidableEq P] [CommRing k] (s : Finset P)
    (f : MvPowerSeries P (Matrix ι ι k)) :
    restrict s (toMatrix f).det = (toMatrix (restrict s f)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j m
  simp only [RingHom.mapMatrix_apply, map_apply, coeff_toMatrix, coeff_restrict]
  split_ifs <;> rfl

theorem inVariable_det [DecidableEq P] [CommRing k] (v : P) (f : PowerSeries (Matrix ι ι k)) :
    inVariable v (toMatrix f).det = (toMatrix (inVariable v f)).det := by
  refine ((inVariableHom (A := k) v).map_det _).trans (congrArg det ?_)
  ext i j m
  refine (coeff_inVariable _ _ _).trans ?_
  rw [coeff_toMatrix, coeff_inVariable]
  split_ifs <;> rfl

theorem coeff_zero_charpolyRev [CommRing k] (M : Matrix ι ι k) : M.charpolyRev.coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_charpolyRev]

theorem det_geometricSeries [Field k] (M : Matrix ι ι k) :
    (toMatrix (PowerSeries.mk (M ^ ·))).det = (M.charpolyRev : PowerSeries k)⁻¹ := by
  have h : PowerSeries.mk (M ^ ·) * (1 - PowerSeries.C M * PowerSeries.X) = 1 := by
    refine PowerSeries.ext fun n => ?_
    cases n <;> simp [mul_sub, ← mul_assoc, pow_succ]
  have h' : (M.charpolyRev : PowerSeries k) =
      (toMatrix (1 - PowerSeries.C M * PowerSeries.X)).det := by
    refine ((Polynomial.coeToPowerSeries.ringHom (R := k)).map_det _).trans (congrArg det ?_)
    rw [map_sub, map_sub, map_one, map_one, sub_right_inj]
    refine Matrix.ext fun i j => PowerSeries.ext fun n => ?_
    change _ = PowerSeries.coeff (R := Matrix ι ι k) n (PowerSeries.C M * PowerSeries.X) i j
    by_cases hn : n = 1 <;> simp [PowerSeries.coeff_X, hn]
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp [coeff_zero_charpolyRev]), h', ← det_mul,
    ← map_mul, h, map_one, det_one]

variable [LinearOrder P]

theorem det_zetaProduct [Field k] (M : P → Matrix ι ι k) :
    (toMatrix (zetaProduct M)).det =
      eulerProduct fun v => ((M v).charpolyRev : PowerSeries k)⁻¹ := by
  refine ext_restrict fun s => ?_
  rw [restrict_det, restrict_eulerProduct (by simp [coeff_zero_charpolyRev])]
  induction s using Finset.induction_on_min with
  | empty => simp [restrict_empty (coeff_zero_zetaProduct M)]
  | insert v s hv ih =>
    rw [restrict_insert_zetaProduct M hv, map_mul, det_mul, ih, ← inVariable_det,
      det_geometricSeries, Finset.prod_insert fun h => (hv v h).false]

def zetaMatrix (M : P → Matrix ι ι A) : GL ι (MvPowerSeries P A) :=
  ((isUnit_zetaProduct M).map toMatrix).unit

@[simp] theorem val_zetaMatrix (M : P → Matrix ι ι A) :
    (zetaMatrix M).val = toMatrix (zetaProduct M) := rfl

def zetaClass {n : ℕ} (M : P → Matrix (Fin n) (Fin n) A) : K₁ (MvPowerSeries P A) :=
  K₁.mk (A := MvPowerSeries P A) (n := n) (zetaMatrix (P := P) (A := A) M)

theorem zetaMatrix_comm {M : P → Matrix ι ι A} {N : P → Matrix κ κ A} {d : Matrix ι κ A}
    (h : ∀ v, M v * d = d * N v) :
    (zetaMatrix M).val * d.map (C (σ := P)) = d.map (C (σ := P)) * (zetaMatrix N).val := by
  ext i j m
  have := rel_coeff_zetaProduct (fun (M : Matrix ι ι A) (N : Matrix κ κ A) => M * d = d * N)
    (by simp) (fun _ _ _ _ h h' => by
      rw [Matrix.mul_assoc, h', ← Matrix.mul_assoc, h, Matrix.mul_assoc]) h m
  simpa [mul_apply] using congr($this i j)

end matrices

theorem coeff_mulVec [Fintype κ] (d : Matrix ι κ A) (u : κ → MvPowerSeries P A) (i : ι)
    (m : P →₀ ℕ) : coeff m ((d.map C *ᵥ u) i) = (d *ᵥ fun j => coeff m (u j)) i := by
  simp [mulVec, dotProduct]

theorem mulVec_eq_iff [Fintype κ] (d : Matrix ι κ A) (u : κ → MvPowerSeries P A)
    (w : ι → MvPowerSeries P A) :
    d.map C *ᵥ u = w ↔ ∀ m, (d *ᵥ fun j => coeff m (u j)) = fun i => coeff m (w i) := by
  simp only [funext_iff, MvPowerSeries.ext_iff, coeff_mulVec]
  exact forall_comm

theorem mem_range_mulVec [Fintype κ] (d : Matrix ι κ A) (w : ι → MvPowerSeries P A) :
    w ∈ Set.range (d.map C).mulVec ↔ ∀ m, (fun i => coeff m (w i)) ∈ Set.range d.mulVec := by
  refine ⟨fun ⟨u, h⟩ m => ⟨_, (mulVec_eq_iff d u w).1 h m⟩, fun h => ?_⟩
  choose u hu using h
  exact ⟨fun j m => u m j, (mulVec_eq_iff _ _ _).2 hu⟩

theorem dotProduct_eq_iff [Fintype ι] (π : A →+* B) (d : ι → B) (u : ι → MvPowerSeries P A)
    (f : MvPowerSeries P B) : (fun i => C (d i)) ⬝ᵥ MvPowerSeries.map π ∘ u = f ↔
      ∀ m, (d ⬝ᵥ π ∘ fun i => coeff m (u i)) = coeff m f := by
  simp [MvPowerSeries.ext_iff, dotProduct]

variable {π : A →+* B}

variable (P) in
def seriesResolution (Q : Resolution π) : Resolution (MvPowerSeries.map (σ := P) π) where
  n₀ := Q.n₀
  n₁ := Q.n₁
  n₂ := Q.n₂
  d₀ i := C (Q.d₀ i)
  d₁ := Q.d₁.map C
  d₂ := Q.d₂.map C
  surjective f := by
    choose u hu using fun m => Q.surjective (coeff m f)
    exact ⟨fun i m => u m i, (dotProduct_eq_iff _ _ _ _).2 hu⟩
  exact₀ u := by
    rw [mem_range_mulVec, dotProduct_eq_iff]
    exact forall_congr' fun m => Q.exact₀ _
  exact₁ u := by
    rw [mem_range_mulVec, mulVec_eq_iff]
    exact forall_congr' fun m => Q.exact₁ _
  injective u w h := by
    simp only [mulVec_eq_iff, coeff_mulVec] at h
    ext i m
    exact congrFun (Q.injective (h m)) i

theorem isTransfer_zetaProduct [LinearOrder P] (Q : Resolution π) {b : P → B}
    (F₀ : P → Matrix (Fin Q.n₀) (Fin Q.n₀) A) (F₁ : P → Matrix (Fin Q.n₁) (Fin Q.n₁) A)
    (F₂ : P → Matrix (Fin Q.n₂) (Fin Q.n₂) A) (h₀ : ∀ v, Q.d₀ ᵥ* (F₀ v).map π = b v • Q.d₀)
    (h₁ : ∀ v, F₀ v * Q.d₁ = Q.d₁ * F₁ v) (h₂ : ∀ v, F₁ v * Q.d₂ = Q.d₂ * F₂ v) :
    IsTransfer (MvPowerSeries.map π) (zetaProduct b)
      (zetaClass F₀ / zetaClass F₁ * zetaClass F₂) := by
  have h : (fun i => C (Q.d₀ i)) ᵥ* (zetaMatrix F₀).val.map (MvPowerSeries.map π) =
      zetaProduct b • fun i => C (σ := P) (Q.d₀ i) := by
    ext i m
    have := rel_coeff_zetaProduct
      (fun (M : Matrix (Fin Q.n₀) (Fin Q.n₀) A) (b : B) => Q.d₀ ᵥ* M.map π = b • Q.d₀) (by simp)
      (fun _ _ _ _ h h' => by
        rw [Matrix.map_mul, ← vecMul_vecMul, h, smul_vecMul, h', smul_smul]) h₀ m
    simpa [vecMul, dotProduct] using congrFun this i
  exact ⟨seriesResolution P Q, _, _, _, h, zetaMatrix_comm h₁, zetaMatrix_comm h₂, rfl⟩

abbrev resolution [Fintype ι] {x D : ι → A} (h : IsExact π x D) {n : ℕ} (e : Fin n ≃ ι) :
    Resolution π :=
  have hx (u : ι → A) : (of fun (_ : Fin 1) j => x (e j)) *ᵥ (u ∘ e) = fun _ => x ⬝ᵥ u :=
    funext fun _ => e.sum_comp fun i => x i * u i
  have hD (t : Fin 1 → A) : (of fun i _ => D (e i)) *ᵥ t = fun i => D (e i) * t 0 :=
    funext fun i => Fin.sum_univ_one fun j => D (e i) * t j
  have he : Surjective fun u : ι → A => u ∘ e := e.bijective.comp_right.2
  { n₀ := 1
    n₁ := n
    n₂ := 1
    d₀ := 1
    d₁ := of fun _ j => x (e j)
    d₂ := of fun i _ => D (e i)
    surjective := h.surjective.forall.2 fun a => ⟨fun _ => a, by simp [one_dotProduct]⟩
    exact₀ a := by
      rw [Set.mem_range, he.exists]
      simpa [hx, funext_iff, one_dotProduct] using h.exact₀ (a 0)
    exact₁ := he.forall.2 fun u => by
      simpa [hx, hD, funext_iff, e.surjective.forall, Fin.exists_fin_succ_pi] using h.exact₁ u
    injective t t' ht := by
      simp only [hD, funext_iff] at ht
      simpa [funext_iff, sub_eq_zero] using h.injective (t 0 - t' 0)
        (e.surjective.forall.2 fun i => by rw [mul_sub, ht, sub_self]) }

section values
variable [Fintype S] [DecidableEq S]

def blocks [Fintype ι] [DecidableEq ι] (r : A →+* Matrix S S B) :
    Matrix ι ι A →+* Matrix (ι × S) (ι × S) B := (compRingEquiv ι S B).toRingHom.comp r.mapMatrix

@[simp] theorem blocks_apply [Fintype ι] [DecidableEq ι] (r : A →+* Matrix S S B) (M : Matrix ι ι A)
    (i j : ι × S) : blocks r M i j = r (M i.1 j.1) i.2 j.2 := rfl

theorem exists_determinant [CommRing k] (r : A →+* Matrix S S k) :
    ∃ D : K₁ A →* k, ∀ n (g : GL (Fin n) A), D (K₁.mk g) = (blocks r g.val).det := by
  let f (g : Σ n, GL (Fin n) A) : kˣ := Units.map (detMonoidHom.comp (blocks r).toMonoidHom) g.2
  suffices h : ∀ w ∈ K₁.relations A, FreeGroup.lift f w = 1 from
    ⟨(Units.coeHom k).comp (Abelianization.lift (PresentedGroup.toGroup h)),
      fun n g => congrArg Units.val (PresentedGroup.toGroup.of h (x := ⟨n, g⟩))⟩
  rintro _ (⟨n, g, h, rfl⟩ | ⟨n, m, g, h, hg, rfl⟩)
  · simp only [map_div, map_mul, FreeGroup.lift_apply_of, f, div_self']
  simp only [map_div, FreeGroup.lift_apply_of, div_eq_one, Units.ext_iff]
  change (blocks r h.val).det = (blocks r g.val).det
  let e := (Equiv.sumProdDistrib (Fin n) (Fin m) S).symm.trans (finSumFinEquiv.prodCongr (.refl S))
  have : (blocks r h.val).submatrix e e = fromBlocks (blocks r g.val) 0 0 (blocks r 1) := by
    ext (i | i) (j | j) <;> simp [-map_one, e, hg]
  rw [← det_submatrix_equiv_self e, this]
  simp

theorem hasValue_zetaMatrix [LinearOrder P] [Field k] (r : A →+* Matrix S S k) {n₀ n₁ n₂ : ℕ}
    (F₀ : P → Matrix (Fin n₀) (Fin n₀) A) (F₁ : P → Matrix (Fin n₁) (Fin n₁) A)
    (F₂ : P → Matrix (Fin n₂) (Fin n₂) A) :
    HasValue (zetaClass F₀ / zetaClass F₁ * zetaClass F₂) r
      (eulerProduct fun v => ((blocks r (F₁ v)).charpolyRev : PowerSeries k) *
        (((blocks r (F₀ v)).charpolyRev : PowerSeries k) * (blocks r (F₂ v)).charpolyRev)⁻¹) := by
  obtain ⟨D, hD⟩ := exists_determinant (toMatrix.comp (MvPowerSeries.map (σ := P) r))
  have h {n : ℕ} (F : P → Matrix (Fin n) (Fin n) A) : D (zetaClass F) =
      eulerProduct fun v => ((blocks r (F v)).charpolyRev : PowerSeries k)⁻¹ := by
    rw [zetaClass, hD, ← det_zetaProduct, ← map_zetaProduct]
    exact congrArg det (Matrix.ext fun _ _ => rfl)
  refine ⟨D, ((Group.isUnit (zetaClass F₁)).map D).mul_left_cancel ?_, fun n g => ?_⟩
  · rw [← map_mul, ← mul_assoc, mul_div_cancel, map_mul, h, h, h, eulerProduct_mul,
      eulerProduct_mul]
    · refine congrArg eulerProduct (funext fun v => ?_)
      rw [← mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [coeff_zero_charpolyRev]), one_mul,
        PowerSeries.mul_inv_rev, mul_comm]
    all_goals simp [coeff_zero_charpolyRev]
  · rw [hD]
    congr!

theorem charpolyRev_congr [CommRing k] {_ : Fintype ι} {_ : DecidableEq ι} {_ : Fintype κ}
    {_ : DecidableEq κ} {M : Matrix ι ι k} {N : Matrix κ κ k} (e : κ ≃ ι)
    (h : M.submatrix e e = N) : M.charpolyRev = N.charpolyRev := by
  rw [← reverse_charpoly, ← reverse_charpoly, ← h, ← charpoly_reindex e.symm M, reindex_apply,
    Equiv.symm_symm]

end values
end Series

open Series in
theorem transferOfProduct : TransferOfProduct := by
  intro A B ι P _ _ _ _ π x D h a F
  have e := (Fintype.equivFin ι).symm
  let F₀ (v : P) : Matrix (Fin 1) (Fin 1) A := of fun _ _ => a v
  let F₁ (v : P) := (F v).F₁.submatrix e e
  let F₂ (v : P) : Matrix (Fin 1) (Fin 1) A := of fun _ _ => (F v).F₂
  refine ⟨zetaClass F₀ / zetaClass F₁ * zetaClass F₂,
    isTransfer_zetaProduct (resolution h e) F₀ F₁ F₂ (fun v => ?_) (fun v => ?_) fun v => ?_,
    fun S k _ _ _ r => ?_⟩
  · ext i
    simp [vecMul, dotProduct, F₀]
  · ext i j
    simpa [mul_apply, vecMul, dotProduct, F₀, F₁, ← e.sum_comp] using
      congrFun (F v).comm₁.symm (e j)
  · ext i j
    simpa [mul_apply, mulVec, dotProduct, F₁, F₂, ← e.sum_comp] using congrFun (F v).comm₂ (e i)
  · convert hasValue_zetaMatrix r F₀ F₁ F₂ using 3 with v
    refine congrArg₂ (· * ·⁻¹) (congrArg _ ?_) (congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_))
    · exact charpolyRev_congr (e.prodCongr (.refl S)) rfl
    all_goals exact charpolyRev_congr (.uniqueProd S (Fin 1)) rfl

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
