import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Series

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Polynomial

namespace Series
variable {G G' : Type} {n : ℕ} {A B : Type} [CommRing A] [CommRing B]

open Classical in
def monomialAt (i : G × Fin n) (j : ℤ) : Series G n A :=
  mk fun i' => if i' = i then HahnSeries.single j 1 else 0

open Classical in
theorem coeff_monomialAt (i i' : G × Fin n) (j j' : ℤ) :
    coeff i' j' (monomialAt i j : Series G n A) = if i' = i ∧ j' = j then 1 else 0 := by
  by_cases h : i' = i <;> simp [coeff_apply, monomialAt, h, HahnSeries.coeff_single]

open Classical in
theorem coeff_mul_monomialAt (f : Series G n A) (i i' : G × Fin n) (j j' : ℤ) :
    coeff i' j' (f * monomialAt i j) = if i' = i then coeff i (j' - j) f else 0 := by
  by_cases h : i' = i <;> simp [coeff_apply, monomialAt, h, HahnSeries.coeff_mul_single]

@[simp] theorem map_monomialAt (φ : A →+* B) (i : G × Fin n) (j : ℤ) :
    map φ (monomialAt i j) = monomialAt i j := by
  ext; simp [coeff_monomialAt]

theorem coeff_coord_mul (i j) (f : Series G n A) : coeff i j (coord * f) = coeff i (j + 1) f := by
  simp [coeff_apply, HahnSeries.coeff_single_mul]

theorem coeff_coord_pow_mul (i j) (m : ℕ) (f : Series G n A) :
    coeff i j (coord ^ m * f) = coeff i (j + m) f := by
  simp [coeff_apply, HahnSeries.coeff_single_mul]

theorem coeff_one_eq (i j) : coeff i j (1 : Series G n A) = if j = 0 then 1 else 0 := by
  simp [coeff_apply]

theorem coeff_coord_pow (i j) (m : ℕ) : coeff i j (coord ^ m : Series G n A) = if j = -m then 1 else 0 := by
  simp [coeff_apply, HahnSeries.coeff_single]

theorem poly_monomial (m : ℕ) (a : A) : (poly (monomial m a) : Series G n A) = a • coord ^ m := by
  simp [Algebra.smul_def]

theorem coeff_poly_neg (i) (j : ℕ) (p : A[X]) : coeff i (-j) (poly p : Series G n A) = p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m a => rw [poly_monomial]; simp [coeff_coord_pow, coeff_monomial, eq_comm]

theorem coeff_poly_pos (i) {j : ℤ} (hj : 0 < j) (p : A[X]) : coeff i j (poly p : Series G n A) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m a => rw [poly_monomial, map_smul, coeff_coord_pow, ite_eq_right (by omega), smul_zero]

theorem eq_poly {f : Series G n A} {p : A[X]} (h : ∀ i (j : ℕ), coeff i (-j) f = p.coeff j)
    (h' : ∀ i j, 0 < j → coeff i j f = 0) : f = poly p := by
  ext i j
  rcases lt_or_ge 0 j with hj | hj
  · rw [h' i j hj, coeff_poly_pos i hj]
  · obtain ⟨j, rfl⟩ := Int.exists_eq_neg_ofNat hj
    rw [h, coeff_poly_neg]

theorem sheet_poly (i : G × Fin n) (p : A[X]) :
    sheet i (poly p) = eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : A)) p := by
  rw [aeval_def, hom_eval₂]; rfl

theorem map_poly (φ : A →+* B) (p : A[X]) : map φ (poly p : Series G n A) = poly (p.map φ) :=
  eq_poly (by simp [coeff_poly_neg]) fun i j hj => by simp [coeff_poly_pos i hj]

theorem comap_poly (π : G' → G) (p : A[X]) : comap π (poly p : Series G n A) = poly p :=
  eq_poly (by simp [coeff_poly_neg]) fun i j hj => by simp [coeff_poly_pos _ hj]

theorem smul_poly [Group G] (γ : G) (p : A[X]) : γ • (poly p : Series G n A) = poly p := comap_poly _ p

theorem injective_map {φ : A →+* B} (hφ : Function.Injective φ) :
    Function.Injective (map φ : Series G n A → _) :=
  fun _ _ h => ext fun i j => hφ (congrArg (coeff i j) h)

def mapₛₗ (φ : A →+* B) : Series G n A →ₛₗ[φ] Series G n B where
  toFun := map φ
  map_add' := map_add _
  map_smul' := map_const_smul φ

@[simp] theorem mapₛₗ_apply (φ : A →+* B) (f : Series G n A) : mapₛₗ φ f = map φ f := rfl

theorem exists_coeff_eq (c : G × Fin n → ℤ → A) (m : ℤ) (h : ∀ i, ∀ j < m, c i j = 0) :
    ∃ f : Series G n A, ∀ i j, coeff i j f = c i j :=
  ⟨mk fun i => HahnSeries.ofSuppBddBelow (c i) ⟨m, fun j hj => not_lt.1 fun h' => hj (h i j h')⟩,
    fun _ _ => rfl⟩

theorem exists_map_eq (φ : A →+* B) (f : Series G n B) (h : ∀ i j, coeff i j f ∈ Set.range φ) :
    ∃ f', map φ f' = f := by
  classical
  refine ⟨mk fun i => (sheet i f).map (⟨fun b => if b = 0 then 0 else Function.invFun φ b, by simp⟩ :
    ZeroHom B A), ext fun i j => ?_⟩
  change φ (if coeff i j f = 0 then 0 else Function.invFun φ (coeff i j f)) = _
  split_ifs with h0
  · simp [h0]
  · exact Function.invFun_eq (h i j)

theorem degreeLE_mono : Monotone (degreeLE G n A) := fun _ _ h _ hf i j hj => hf i j (by omega)

theorem monomialAt_mem_degreeLE (i : G × Fin n) {j m : ℤ} (h : -m ≤ j) :
    monomialAt i j ∈ degreeLE G n A m := fun _ _ hj => by rw [coeff_monomialAt, ite_eq_right (by omega)]

theorem mapCoeff_mem_degreeLE (δ : A →+ B) {f : Series G n A} {m : ℤ} (hf : f ∈ degreeLE G n A m) :
    mapCoeff δ f ∈ degreeLE G n B m := fun i j hj => by simp [hf i j hj]

theorem map_mem_degreeLE (φ : A →+* B) {f : Series G n A} {m : ℤ} (hf : f ∈ degreeLE G n A m) :
    map φ f ∈ degreeLE G n B m := mapCoeff_mem_degreeLE _ hf

theorem poly_mem_degreeLE (p : A[X]) : poly p ∈ degreeLE G n A p.natDegree := fun i j hj => by
  obtain ⟨j, rfl⟩ := Int.exists_eq_neg_ofNat (show j ≤ 0 by omega)
  rw [coeff_poly_neg, coeff_eq_zero_of_natDegree_lt (by omega)]

theorem coord_pow_mul_mem_degreeLE {f : Series G n A} {m : ℤ} {l : ℕ} :
    coord ^ l * f ∈ degreeLE G n A m ↔ f ∈ degreeLE G n A (m - l) := by
  simp only [mem_degreeLE, coeff_coord_pow_mul]
  exact ⟨fun h i j hj => by simpa using h i (j - l) (by omega), fun h i j hj => h i _ (by omega)⟩

theorem exists_coeff_eq_zero (f : Series G n A) (i) : ∃ l, ∀ j < l, coeff i j f = 0 :=
  ⟨_, fun _ => HahnSeries.coeff_eq_zero_of_lt_order⟩

theorem coeff_mul_eq_sum {f h : Series G n A} {i} {l m : ℤ} (hf : ∀ j < l, coeff i j f = 0)
    (hh : ∀ j < m, coeff i j h = 0) (j : ℤ) :
    coeff i j (f * h) = ∑ a ∈ Finset.Icc l (j - m), coeff i a f * coeff i (j - a) h := by
  simp only [coeff_apply, map_mul, HahnSeries.coeff_mul] at *
  refine Finset.sum_bij_ne_zero (fun p _ _ => p.1) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp -
    simp at hp
    have := mt (hf a) hp.1
    have := mt (hh b) hp.2.1
    simp; omega
  · rintro ⟨a, b⟩ hp - ⟨c, d⟩ hq - h
    simp at hp hq h ⊢; omega
  · intro a _ ha
    exact ⟨(a, j - a), by simp [left_ne_zero_of_mul ha, right_ne_zero_of_mul ha], ha, rfl⟩
  · rintro ⟨a, b⟩ hp -
    simp at hp
    simp [← hp.2.2]

theorem mul_mem_degreeLE {f h : Series G n A} {l m : ℤ} (hf : f ∈ degreeLE G n A l)
    (hh : h ∈ degreeLE G n A m) : f * h ∈ degreeLE G n A (l + m) := fun i j hj => by
  rw [coeff_mul_eq_sum (hf i) (hh i), Finset.Icc_eq_empty (by omega), Finset.sum_empty]

theorem coeff_mul_of_mem_degreeLE {f h : Series G n A} {l m : ℤ} (hf : f ∈ degreeLE G n A l)
    (hh : h ∈ degreeLE G n A m) (i) : coeff i (-(l + m)) (f * h) = coeff i (-l) f * coeff i (-m) h := by
  simp [coeff_mul_eq_sum (hf i) (hh i)]

theorem isUnit_of_isUnit_coeff {f : Series G n A} {m : ℤ} (hf : f ∈ degreeLE G n A m)
    (h : ∀ i, IsUnit (coeff i (-m) f)) : IsUnit f := by
  refine (Pi.isUnit_iff (x := fun i => sheet i f)).2 fun i => ?_
  nontriviality A
  have h0 : (sheet i f).coeff (-m) ≠ 0 := (h i).ne_zero
  have : (sheet i f).order = -m := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0)
    ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero h0)).2 (hf i))
  exact HahnSeries.isUnit_of_isUnit_leadingCoeff_AddUnitOrder
    (by rw [HahnSeries.leadingCoeff_eq, this]; exact h i) (AddGroup.isAddUnit _)

theorem isUnit_poly {p : A[X]} (hp : p.Monic) : IsUnit (poly p : Series G n A) :=
  isUnit_of_isUnit_coeff (poly_mem_degreeLE p) fun i => by simp [coeff_poly_neg, hp]

theorem isUnit_coord : IsUnit (coord : Series G n A) := by
  simpa using isUnit_poly (G := G) (n := n) (monic_X (R := A))

theorem mapCoeff_mul (t : A →+* B) (δ : A →+ B) (hδ : ∀ a b, δ (a * b) = δ a * t b + t a * δ b)
    (f h : Series G n A) : mapCoeff δ (f * h) = mapCoeff δ f * map t h + map t f * mapCoeff δ h := by
  ext i j
  obtain ⟨l, hl⟩ := exists_coeff_eq_zero f i
  obtain ⟨m, hm⟩ := exists_coeff_eq_zero h i
  rw [coeff_mapCoeff, map_add, coeff_mul_eq_sum hl hm, coeff_mul_eq_sum (l := l) (m := m),
    coeff_mul_eq_sum (l := l) (m := m)] <;> simp +contextual [hl, hm, hδ, Finset.sum_add_distrib]

theorem deriv_mul (f h : Series G n A) : deriv (f * h) = deriv f * h + f * deriv h := by
  refine isUnit_coord.mul_left_cancel ?_
  rw [mul_add, ← mul_assoc, mul_left_comm]
  ext i j
  obtain ⟨l, hl⟩ := exists_coeff_eq_zero f i
  obtain ⟨m, hm⟩ := exists_coeff_eq_zero h i
  have e (f : Series G n A) (j : ℤ) : coeff i j (coord * deriv f) = -j * coeff i j f := by
    simp [coeff_coord_mul]
  rw [e, map_add, coeff_mul_eq_sum hl hm, coeff_mul_eq_sum (l := l) _ hm, coeff_mul_eq_sum (m := m) hl,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  · exact Finset.sum_congr rfl fun a _ => by rw [e, e]; push_cast; ring
  all_goals simp +contextual [e, hl, hm]

theorem deriv_poly (p : A[X]) : deriv (poly p : Series G n A) = poly p.derivative := by
  refine eq_poly (fun i j => ?_) fun i j hj => ?_
  · rw [coeff_deriv, show (-j - 1 : ℤ) = -(j + 1 : ℕ) by omega, coeff_poly_neg, coeff_derivative]
    push_cast; ring
  · by_cases h : j = 1
    · simp [h]
    · rw [coeff_deriv, coeff_poly_pos i (by omega), mul_zero]

theorem deriv_coord : deriv (coord : Series G n A) = 1 := by
  simpa using deriv_poly (G := G) (n := n) (X : A[X])

theorem deriv_one_eq : deriv (1 : Series G n A) = 0 := by simpa using deriv_poly (G := G) (n := n) (1 : A[X])

theorem mapCoeff_deriv (δ : A →+ B) (f : Series G n A) : mapCoeff δ (deriv f) = deriv (mapCoeff δ f) := by
  ext i j
  simpa using δ.map_zsmul (1 - j) (coeff i (j - 1) f)

theorem map_deriv (φ : A →+* B) (f : Series G n A) : map φ (deriv f) = deriv (map φ f) := mapCoeff_deriv _ f

theorem deriv_group_smul [Group G] (γ : G) (f : Series G n A) : deriv (γ • f) = γ • deriv f := rfl

theorem mapCoeff_poly (δ : A →+ B) (p : A[X]) :
    mapCoeff δ (poly p : Series G n A) = poly (p.sum fun j a => monomial j (δ a)) := by
  refine eq_poly (fun i j => ?_) fun i j hj => by simp [coeff_poly_pos i hj]
  simp +contextual [coeff_poly_neg, Polynomial.sum, coeff_monomial]

variable [Fintype G]

theorem exists_mem_degreeLE (f : Series G n A) : ∃ m : ℕ, f ∈ degreeLE G n A m := by
  choose l hl using exists_coeff_eq_zero f
  obtain ⟨m, hm⟩ := Finite.exists_le fun i => (l i).natAbs
  exact ⟨m, fun i j hj => hl i j (by have := hm i; omega)⟩

theorem exists_forall_mem_degreeLE {ι : Type} [Finite ι] (f : ι → Series G n A) :
    ∃ m : ℕ, ∀ l, f l ∈ degreeLE G n A m := by
  choose l hl using fun l => exists_mem_degreeLE (f l)
  obtain ⟨m, hm⟩ := Finite.exists_le l
  exact ⟨m, fun i => degreeLE_mono (by simpa using hm i) (hl i)⟩

theorem sub_sum_mem_degreeLE {f : Series G n A} {l : ℤ} (hf : f ∈ degreeLE G n A l) (m : ℤ) :
    f - ∑ i, ∑ j ∈ Finset.Ico (-l) (-m), coeff i j f • monomialAt i j ∈ degreeLE G n A m := fun i j hj => by
  classical
  by_cases h : -l ≤ j
  · simp [coeff_monomialAt, ite_and, h, hj]
  · simp [coeff_monomialAt, ite_and, h, hf i j (by omega)]

theorem mem_of_monomialAt_mem {M : Submodule A (Series G n A)} {m : ℤ} (hM : degreeLE G n A m ≤ M)
    (h : ∀ i j, monomialAt i j ∈ M) (f : Series G n A) : f ∈ M := by
  obtain ⟨l, hl⟩ := exists_mem_degreeLE f
  exact (M.sub_mem_iff_left (sum_mem fun i _ => sum_mem fun j _ => M.smul_mem _ (h i j))).1
    (hM (sub_sum_mem_degreeLE hl m))

section
variable {M : Type} [AddCommGroup M] [Module B M] {φ : A →+* B} (F : Series G n A →ₛₗ[φ] M) {m : ℤ}

theorem apply_eq_sum (hF : ∀ f ∈ degreeLE G n A m, F f = 0) {f : Series G n A} {l : ℤ}
    (hf : f ∈ degreeLE G n A l) :
    F f = ∑ i, ∑ j ∈ Finset.Ico (-l) (-m), φ (coeff i j f) • F (monomialAt i j) := by
  simpa [sub_eq_zero] using hF _ (sub_sum_mem_degreeLE hf m)

theorem eq_of_monomialAt (F' : Series G n A →ₛₗ[φ] M) (hF : ∀ f ∈ degreeLE G n A m, F f = F' f)
    (h : ∀ i j, F (monomialAt i j) = F' (monomialAt i j)) (f) : F f = F' f :=
  mem_of_monomialAt_mem (M := LinearMap.eqLocus F F') hF h f

theorem exists_linearMap (v : G × Fin n → ℤ → M) (hv : ∀ i j, -m ≤ j → v i j = 0) :
    ∃ F : Series G n B →ₗ[B] M, (∀ f ∈ degreeLE G n B m, F f = 0) ∧ ∀ i j, F (monomialAt i j) = v i j := by
  have fin (f : Series G n B) :
      (Function.support fun p : (G × Fin n) × ℤ => coeff p.1 p.2 f • v p.1 p.2).Finite := by
    obtain ⟨l, hl⟩ := exists_mem_degreeLE f
    refine (Set.finite_univ.prod (Set.finite_Ico (-l : ℤ) (-m))).subset fun p hp =>
      ⟨trivial, not_lt.1 fun h => hp ?_, not_le.1 fun h => hp ?_⟩
    · simp [hl _ _ h]
    · simp [hv _ _ h]
  refine ⟨⟨⟨fun f => ∑ᶠ p : (G × Fin n) × ℤ, coeff p.1 p.2 f • v p.1 p.2, fun f h => ?_⟩, fun a f => ?_⟩,
    fun f hf => finsum_eq_zero_of_forall_eq_zero fun p => ?_,
    fun i j => (finsum_eq_single _ (i, j) fun p hp => ?_).trans ?_⟩
  · simpa [add_smul] using finsum_add_distrib (fin f) (fin h)
  · simpa [mul_smul] using (smul_finsum' a (fin f)).symm
  · rcases lt_or_ge p.2 (-m) with h | h
    · simp [hf _ _ h]
    · simp [hv _ _ h]
  · rw [coeff_monomialAt, ite_eq_right fun h => hp (Prod.ext h.1 h.2), zero_smul]
  · simp [coeff_monomialAt]

theorem exists_linearMap_map (hF : ∀ f ∈ degreeLE G n A m, F f = 0) :
    ∃ F' : Series G n B →ₗ[B] M, (∀ f ∈ degreeLE G n B m, F' f = 0) ∧ ∀ f, F' (map φ f) = F f := by
  obtain ⟨F', h1, h2⟩ := exists_linearMap (B := B) (fun i j => F (monomialAt i j))
    fun i j h => hF _ (monomialAt_mem_degreeLE i h)
  exact ⟨F', h1, eq_of_monomialAt (F'.comp (mapₛₗ φ)) F
    (fun f hf => (h1 _ (map_mem_degreeLE φ hf)).trans (hF f hf).symm) (by simp [h2])⟩

end

theorem exists_isProj_map {M : Submodule A (Series G n A)} {ρ : Series G n A →ₗ[A] Series G n A}
    (hρ : LinearMap.IsProj M ρ) {l : ℤ} (hl : ∀ f ∈ degreeLE G n A l, ρ f = 0) (φ : A →+* B) :
    ∃ ρ' : Series G n B →ₗ[B] Series G n B, LinearMap.IsProj (.span B (map φ '' M)) ρ' ∧
      (∀ f ∈ degreeLE G n B l, ρ' f = 0) ∧ (∀ f, ρ' (map φ f) = map φ (ρ f)) ∧
      ∀ m, (∀ f, f - ρ f ∈ degreeLE G n A m) → ∀ f, f - ρ' f ∈ degreeLE G n B m := by
  obtain ⟨ρ', h1, h2⟩ := exists_linearMap_map (m := l) ((mapₛₗ φ).comp ρ) fun f hf => by simp [hl f hf]
  simp only [LinearMap.comp_apply, mapₛₗ_apply] at h2
  refine ⟨ρ', ⟨fun f => Submodule.mem_comap.1 ?_, fun f hf => ?_⟩, h1, h2, fun m hm => ?_⟩
  · refine mem_of_monomialAt_mem (m := l) (fun f hf => by simp [h1 f hf]) (fun i j => ?_) f
    rw [Submodule.mem_comap, ← map_monomialAt φ, h2]
    exact Submodule.subset_span ⟨_, hρ.map_mem _, rfl⟩
  · refine LinearMap.eqOn_span (g := .id) ?_ hf
    rintro _ ⟨w, hw, rfl⟩
    simp [h2, hρ.map_id w hw]
  · refine mem_of_monomialAt_mem (m := min l m) (M := (degreeLE G n B m).comap (.id - ρ'))
      (fun f hf => ?_) fun i j => ?_
    · simpa [h1 f (degreeLE_mono inf_le_left hf)] using degreeLE_mono inf_le_right hf
    · simpa [← h2] using map_mem_degreeLE φ (hm (monomialAt i j))

theorem residue_apply (f : Series G n A) : residue f = ∑ i, coeff i 1 f := by simp [residue]

theorem residue_mapCoeff (δ : A →+ B) (f : Series G n A) : residue (mapCoeff δ f) = δ (residue f) := by
  simp [residue_apply]

theorem residue_map (φ : A →+* B) (f : Series G n A) : residue (map φ f) = φ (residue f) :=
  residue_mapCoeff _ f

theorem residue_deriv (f : Series G n A) : residue (deriv f) = 0 := by simp [residue_apply]

theorem residue_group_smul [Group G] (γ : G) (f : Series G n A) : residue (γ • f) = residue f := by
  simp only [residue_apply]
  exact ((Equiv.mulLeft γ⁻¹).prodCongr (.refl _)).sum_comp (coeff · 1 f)

theorem residue_mul_monomialAt (f : Series G n A) (i j) :
    residue (f * monomialAt i j) = coeff i (1 - j) f := by
  classical simp [residue_apply, coeff_mul_monomialAt]

theorem residue_mul_eq_zero {f h : Series G n A} {l m : ℤ} (hf : f ∈ degreeLE G n A l)
    (hh : h ∈ degreeLE G n A m) (e : l + m ≤ -2) : residue (f * h) = 0 := by
  rw [residue_apply]
  exact Finset.sum_eq_zero fun i _ => mul_mem_degreeLE hf hh i 1 (by omega)

theorem exists_residue_mul_eq {φ : A →+* B} (F : Series G n A →ₛₗ[φ] B) {m : ℤ}
    (hF : ∀ f ∈ degreeLE G n A m, F f = 0) : ∃ h : Series G n B, ∀ f, residue (h * map φ f) = F f := by
  have h0 (i j) (hj : j < m + 2) : F (monomialAt i (1 - j)) = 0 := hF _ (monomialAt_mem_degreeLE i (by omega))
  obtain ⟨h, hh⟩ := exists_coeff_eq _ _ h0
  refine ⟨h, eq_of_monomialAt (m := m) ((residue ∘ₗ LinearMap.mulLeft B h).comp (mapₛₗ φ)) F (fun f hf => ?_)
    (by simp [residue_mul_monomialAt, hh])⟩
  rw [hF f hf]
  exact residue_mul_eq_zero (l := -2 - m) (fun i j hj => (hh i j).trans (h0 i j (by omega)))
    (map_mem_degreeLE φ hf) (by omega)

def sheetTrace : Series G n A →ₗ[A] Series G n A where
  toFun f := mk fun _ => ∑ i, sheet i f
  map_add' _ _ := ext_sheet fun _ => by simp [Finset.sum_add_distrib]
  map_smul' _ _ := ext_sheet fun _ => by
    simp only [Algebra.smul_def (A := Series G n A), map_mul, sheet_mk, sheet_algebraMap, Finset.mul_sum,
      RingHom.id_apply]

theorem sheet_sheetTrace (i) (f : Series G n A) : sheet i (sheetTrace f) = ∑ i, sheet i f := rfl

theorem coeff_sheetTrace (i j) (f : Series G n A) : coeff i j (sheetTrace f) = ∑ i, coeff i j f := by
  simp [coeff_apply, sheet_sheetTrace]

theorem sheetTrace_poly_mul (p : A[X]) (f : Series G n A) :
    sheetTrace (poly p * f) = poly p * sheetTrace f :=
  ext_sheet fun _ => by simp only [sheet_sheetTrace, map_mul, sheet_poly, Finset.mul_sum]

theorem map_sheetTrace (φ : A →+* B) (f : Series G n A) : map φ (sheetTrace f) = sheetTrace (map φ f) := by
  ext; simp [coeff_sheetTrace]

theorem deriv_sheetTrace (f : Series G n A) : deriv (sheetTrace f) = sheetTrace (deriv f) := by
  ext; simp [coeff_sheetTrace, Finset.mul_sum]

theorem exists_coeff_eq_sum (f : Series G n A) : ∃ p : A[X], ∀ j : ℕ, p.coeff j = ∑ i, coeff i (-j) f := by
  obtain ⟨m, hm⟩ := exists_mem_degreeLE f
  refine ⟨∑ j ∈ Finset.range (m + 1), monomial j (∑ i, coeff i (-j) f), fun j => ?_⟩
  simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, ite_eq_left_iff]
  exact fun h => (Finset.sum_eq_zero fun i _ => hm i _ (by omega)).symm

def tracePoly : Series G n A →ₗ[A] A[X] where
  toFun f := (exists_coeff_eq_sum f).choose
  map_add' _ _ := by
    ext j
    rw [coeff_add, (exists_coeff_eq_sum _).choose_spec, (exists_coeff_eq_sum _).choose_spec,
      (exists_coeff_eq_sum _).choose_spec]
    simp [Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext j
    rw [Polynomial.coeff_smul, (exists_coeff_eq_sum _).choose_spec, (exists_coeff_eq_sum _).choose_spec]
    simp [Finset.mul_sum]

theorem coeff_tracePoly (f : Series G n A) (j : ℕ) : (tracePoly f).coeff j = ∑ i, coeff i (-j) f :=
  (exists_coeff_eq_sum f).choose_spec j

theorem tracePoly_eq_zero {f : Series G n A} (hf : f ∈ degreeLE G n A (-1)) : tracePoly f = 0 := by
  ext j
  rw [coeff_tracePoly]
  exact Finset.sum_eq_zero fun i _ => hf i _ (by omega)

theorem tracePoly_coord_mul (f : Series G n A) : tracePoly (coord * f) = X * tracePoly f + C (residue f) := by
  ext (_ | j) <;> simp [coeff_tracePoly, coeff_coord_mul, residue_apply]

theorem tracePoly_map (φ : A →+* B) (f : Series G n A) : tracePoly (map φ f) = (tracePoly f).map φ := by
  ext; simp [coeff_tracePoly]

theorem sheetTrace_sub_mem (f : Series G n A) :
    sheetTrace f - poly (tracePoly f) ∈ degreeLE G n A (-1) := fun i j hj => by
  obtain ⟨j, rfl⟩ := Int.exists_eq_neg_ofNat (show j ≤ 0 by omega)
  simp [coeff_sheetTrace, coeff_poly_neg, coeff_tracePoly]

theorem sheetTrace_eq_poly {f : Series G n A} (h : ∀ j : ℕ, residue (coord ^ j * f) = 0) :
    sheetTrace f = poly (tracePoly f) := by
  refine eq_poly (by simp [coeff_sheetTrace, coeff_tracePoly]) fun i j hj => ?_
  obtain ⟨j, rfl⟩ := Int.le.dest (show 1 ≤ j from hj)
  simpa [coeff_sheetTrace, residue_apply, coeff_coord_pow_mul] using h j

end Series

end MainClauses.AnabelianReciprocity.Forms.Moduli
