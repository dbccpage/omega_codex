import Mathlib
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ChartAlgHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ChartPointsAgree
section
open Polynomial
noncomputable section
namespace EtaleCohomologyTheory.CoefficientVectorLinearForm
variable {B C' : Type} [CommRing B] [CommRing C'] {n : ℕ}

def pl (a : Fin n → B) : B[X] := ∑ i : Fin n, monomial (i : ℕ) (a i)

theorem coeff_polyOfVector_eq_dite (a : Fin n → B) (k : ℕ) : (pl a).coeff k = if h : k < n then a ⟨k, h⟩ else 0 := by
  rw [pl, finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro i _ hi
      rw [coeff_monomial, if_neg fun e => hi (Fin.ext e)]
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_monomial, if_neg (by have := i.2; omega)]

theorem coeff_polyOfCoeffs (a : Fin n → B) (i : Fin n) : (pl a).coeff i = a i := by simp [coeff_polyOfVector_eq_dite]
theorem coeff_polyOfVector_eq_zero_of_le (a : Fin n → B) {k : ℕ} (h : n ≤ k) : (pl a).coeff k = 0 := by simp [coeff_polyOfVector_eq_dite, h.not_gt]
theorem polyOfCoeffs_coeff_eq_self (p : B[X]) (h : ∀ k, n ≤ k → p.coeff k = 0) : pl (fun i : Fin n => p.coeff i) = p := by
  ext k
  rw [coeff_polyOfVector_eq_dite]
  split_ifs with hk
  · rfl
  · exact (h k (by omega)).symm
theorem coeff_polynomial_injective {a a' : Fin n → B} (h : pl a = pl a') : a = a' :=
  funext fun i => by rw [← coeff_polyOfCoeffs a, h, coeff_polyOfCoeffs]
theorem polyOfCoeffs_map₂ (φ : B →+* C') (a : Fin n → B) : pl (fun i => φ (a i)) = (pl a).map φ := by
  simp [pl, Polynomial.map_sum]
theorem polyOfCoeffs_mul_left (u : B) (a : Fin n → B) : pl (fun i => u * a i) = C u * pl a := by
  simp [pl, Finset.mul_sum, C_mul_monomial]
theorem polyOfCoeffs_ne_zero {a : Fin n → B} (h : ∃ i, a i ≠ 0) : pl a ≠ 0 := by
  obtain ⟨i, hi⟩ := h
  intro e
  exact hi (by rw [← coeff_polyOfCoeffs a, e, coeff_zero])

def cv (a : Fin n → B) (s t : B) : Fin (n + 1) → B := fun l => (pl a * (C s * X + C t)).coeff l

theorem polyOfVector_cv_eq_mul_linear (a : Fin n → B) (s t : B) : pl (cv a s t) = pl a * (C s * X + C t) := by
  refine polyOfCoeffs_coeff_eq_self _ fun k hk => ?_
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [mul_add, ← mul_assoc, coeff_add, coeff_mul_X, coeff_mul_C, coeff_mul_C, coeff_polyOfVector_eq_zero_of_le a (by omega), coeff_polyOfVector_eq_zero_of_le a (by omega)]
  simp

theorem mulLinearForm_map (φ : B →+* C') (a : Fin n → B) (s t : B) :
    cv (fun i => φ (a i)) (φ s) (φ t) = fun l => φ (cv a s t l) := by
  apply coeff_polynomial_injective
  rw [polyOfVector_cv_eq_mul_linear, polyOfCoeffs_map₂, polyOfCoeffs_map₂, polyOfVector_cv_eq_mul_linear]; simp

theorem mulLinearForm_smul (u v : B) (a : Fin n → B) (s t : B) :
    cv (fun i => u * a i) (v * s) (v * t) = fun l => (u * v) * cv a s t l := by
  apply coeff_polynomial_injective
  rw [polyOfVector_cv_eq_mul_linear, polyOfCoeffs_mul_left, polyOfCoeffs_mul_left, polyOfVector_cv_eq_mul_linear]; simp only [C_mul]; ring

theorem lin_ne {s t : B} (h : s ≠ 0 ∨ t ≠ 0) : (C s * X + C t : B[X]) ≠ 0 := by
  intro e
  have e0 := congrArg (fun p => coeff p 0) e
  have e1 := congrArg (fun p => coeff p 1) e
  simp [coeff_C] at e0 e1
  tauto

theorem mulLinearForm_ne_zero [IsDomain B] {a : Fin n → B} {s t : B} (ha : ∃ i, a i ≠ 0) (h : s ≠ 0 ∨ t ≠ 0) : ∃ l, cv a s t l ≠ 0 := by
  by_contra! e
  refine mul_ne_zero (polyOfCoeffs_ne_zero ha) (lin_ne h) ?_
  rw [← polyOfVector_cv_eq_mul_linear, show cv a s t = fun _ => 0 from funext e]; simp [pl]

theorem exists_cv_notMem_prime {a : Fin n → B} {s t : B} (ha : ∃ i, IsUnit (a i)) (h : IsUnit s ∨ IsUnit t) (p : Ideal B)
    [p.IsPrime] : ∃ l, cv a s t l ∉ p := by
  obtain ⟨l, hl⟩ := mulLinearForm_ne_zero (a := fun i => Ideal.Quotient.mk p (a i)) (s := Ideal.Quotient.mk p s)
    (t := Ideal.Quotient.mk p t) (ha.imp fun i h => (h.map _).ne_zero)
    (h.imp (fun h => (h.map _).ne_zero) fun h => (h.map _).ne_zero)
  rw [mulLinearForm_map] at hl
  exact ⟨l, fun h => hl (Ideal.Quotient.eq_zero_iff_mem.mpr h)⟩

theorem cv_left_cancel_of_ne_zero [IsDomain B] {a a' : Fin n → B} {s t : B} (h : s ≠ 0 ∨ t ≠ 0) (e : cv a s t = cv a' s t) : a = a' := by
  apply coeff_polynomial_injective
  apply mul_right_cancel₀ (lin_ne h)
  rw [← polyOfVector_cv_eq_mul_linear, e, polyOfVector_cv_eq_mul_linear]

theorem ne_zero_of_mulLinearForm_ne_zero {a : Fin n → B} {s t : B} (h : ∃ l, cv a s t l ≠ 0) : ∃ i, a i ≠ 0 := by
  by_contra! e
  obtain ⟨l, hl⟩ := h
  apply hl
  rw [show a = fun _ => 0 from funext e]; simp [cv, pl]

theorem ex0 (b : Fin (n + 1) → B) (h : b (Fin.last n) = 0) : ∃ a, cv a 0 1 = b := by
  refine ⟨fun i => (pl b).coeff i, coeff_polynomial_injective ?_⟩
  rw [polyOfVector_cv_eq_mul_linear, polyOfCoeffs_coeff_eq_self]
  · simp
  · intro k hk
    rcases hk.eq_or_lt with rfl | hk
    · exact (coeff_polyOfCoeffs b (Fin.last _)).trans h
    · exact coeff_polyOfVector_eq_zero_of_le b hk

theorem exists_linear_factor_of_isRoot (b : Fin (n + 1 + 1) → B) {r : B} (h : (pl b).IsRoot r) : ∃ a, cv a 1 (-r) = b := by
  refine ⟨fun i => (pl b /ₘ (X - C r)).coeff i, coeff_polynomial_injective ?_⟩
  rw [polyOfVector_cv_eq_mul_linear, polyOfCoeffs_coeff_eq_self]
  · rw [mul_comm, C_1, one_mul, C_neg, ← sub_eq_add_neg, mul_divByMonic_eq_iff_isRoot.mpr h]
  · intro k hk
    nontriviality B
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C]
    have : (pl b).natDegree ≤ n + 1 := natDegree_le_iff_coeff_eq_zero.mpr fun k hk => coeff_polyOfVector_eq_zero_of_le b (by omega)
    omega

variable {K L : Type} [Field K] [Field L]
theorem exists_mulLinearForm_eq [IsAlgClosed K] (b : Fin (n + 1 + 1) → K) : ∃ a s t, (s ≠ 0 ∨ t ≠ 0) ∧ cv a s t = b := by
  by_cases h : b (Fin.last _) = 0
  · obtain ⟨a, ha⟩ := ex0 b h
    exact ⟨a, 0, 1, .inr one_ne_zero, ha⟩
  · have : (pl b).degree ≠ 0 := by
      have h2 := le_degree_of_ne_zero (p := pl b) (n := Fin.last (n + 1)) (by rwa [coeff_polyOfCoeffs])
      intro e
      rw [e] at h2
      simp at h2
      exact absurd h2 (by norm_cast)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ this
    obtain ⟨a, ha⟩ := exists_linear_factor_of_isRoot b hr
    exact ⟨a, 1, -r, .inl one_ne_zero, ha⟩

def ZZ (b : Fin n → K) : Set (K × K) := {(0, 1)} ∪ (fun r => (1, -r)) '' {r | (pl b).IsRoot r}

theorem normalisedLinearFactors_finite {b : Fin n → K} (h : ∃ i, b i ≠ 0) : (ZZ b).Finite :=
  (Set.finite_singleton _).union ((finite_setOfPred_isRoot (polyOfCoeffs_ne_zero h)).image _)

theorem fst_ne_zero_or_snd_ne_zero_of_mem_ZZ {b : Fin n → K} {z} (h : z ∈ ZZ b) : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
  rcases h with rfl | ⟨r, -, rfl⟩ <;> simp

theorem exists_cv_eq_map_proportional [IsAlgClosed K] (φ : K →+* L) (b : Fin (n + 1 + 1) → K) (hb : ∃ i, b i ≠ 0) (a' : Fin (n + 1) → L)
    (s' t' u : L) (hu : u ≠ 0) (h : s' ≠ 0 ∨ t' ≠ 0) (e : ∀ l, φ (b l) = u * cv a' s' t' l) :
    ∃ a s t, (s, t) ∈ ZZ b ∧ cv a s t = b ∧ ∃ v w, v ≠ 0 ∧ w ≠ 0 ∧ (fun i => φ (a i)) = (fun i => v * a' i) ∧
      φ s = w * s' ∧ φ t = w * t' := by
  have e1 : (pl b).map φ = C u * (pl a' * (C s' * X + C t')) := by
    rw [← polyOfCoeffs_map₂, funext e, polyOfCoeffs_mul_left, polyOfVector_cv_eq_mul_linear]
  suffices H : ∃ a s t, (s, t) ∈ ZZ b ∧ cv a s t = b ∧ ∃ w, w ≠ 0 ∧ φ s = w * s' ∧ φ t = w * t' by
    obtain ⟨a, s, t, hz, hc, w, hw, hs, ht⟩ := H
    refine ⟨a, s, t, hz, hc, u * w⁻¹, w, by simp [hu, hw], hw, ?_, hs, ht⟩
    refine cv_left_cancel_of_ne_zero (s := φ s) (t := φ t) (by simpa using fst_ne_zero_or_snd_ne_zero_of_mem_ZZ hz) ?_
    rw [mulLinearForm_map, hc, hs, ht, mulLinearForm_smul, funext e, mul_assoc, inv_mul_cancel₀ hw, mul_one]
  by_cases hs : s' = 0
  · subst hs
    have ht : t' ≠ 0 := by simpa using h
    obtain ⟨a, ha⟩ := ex0 b (φ.injective (by
      rw [e, cv, map_zero, zero_mul, zero_add, coeff_mul_C, coeff_polyOfVector_eq_zero_of_le a' (by simp)]; simp))
    exact ⟨a, 0, 1, .inl rfl, ha, t'⁻¹, inv_ne_zero ht, by simp, by simp [ht]⟩
  · have hr : -t' / s' ∈ ((pl b).map φ).roots := by
      rw [mem_roots (map_ne_zero (polyOfCoeffs_ne_zero hb)), e1, IsRoot]
      have : s' * (-t' / s') + t' = 0 := by field_simp; ring
      simp [this]
    rw [(IsAlgClosed.splits (pl b)).roots_map, Multiset.mem_map] at hr
    obtain ⟨r, hr, er⟩ := hr
    have hr' := isRoot_of_mem_roots hr
    obtain ⟨a, ha⟩ := exists_linear_factor_of_isRoot b hr'
    refine ⟨a, 1, -r, .inr ⟨r, hr', rfl⟩, ha, s'⁻¹, inv_ne_zero hs, by simp [hs], ?_⟩
    rw [map_neg, er]; field_simp
end EtaleCohomologyTheory.CoefficientVectorLinearForm
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite MvPolynomial HomogeneousLocalization
noncomputable section
namespace EtaleCohomologyTheory.CoefficientVectorLinearForm
attribute [local instance] MvPolynomial.gradedAlgebra

theorem ext_loc {X Y : SmallScheme₂} (u v : X ⟶ Y)
    (h : ∀ x : X, ∃ (T : SmallScheme₂) (g : T ⟶ X), IsOpenImmersion g ∧ x ∈ Set.range g ∧ g ≫ u = g ≫ v) : u = v := by
  choose T g hg hx he using h
  exact (Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) X T g (fun x => by
    obtain ⟨y, hy⟩ := hx x; exact ⟨x, y, hy⟩) hg).hom_ext _ _ he

theorem ext_aff {X Y : SmallScheme₂} (u v : X ⟶ Y) (h : ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ X), g ≫ u = g ≫ v) : u = v :=
  X.affineOpenCover.openCover.hom_ext _ _ fun _ => h _ _

theorem glue_rel {X Y : SmallScheme₂} (Rel : ∀ B : CommRingCat.{0}, (Spec B ⟶ X) → (Spec B ⟶ Y) → Prop)
    (nat : ∀ B C (φ : B ⟶ C) g h, Rel B g h → Rel C (Spec.map φ ≫ g) (Spec.map φ ≫ h))
    (fnc : ∀ B g h h', Rel B g h → Rel B g h' → h = h')
    (tot : ∀ x : X, ∃ B g h, IsOpenImmersion g ∧ x ∈ Set.range g ∧ Rel B g h) :
    ∃ μ : X ⟶ Y, ∀ B g h, Rel B g h → g ≫ μ = h := by
  have key : ∀ B B' g g' h h', Rel B g h → Rel B' g' h' → pullback.fst g g' ≫ h = pullback.snd g g' ≫ h' := by
    intro B B' g g' h h' r r'
    refine ext_aff _ _ fun C k => ?_
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (k ≫ pullback.fst g g')
    obtain ⟨φ', hφ'⟩ := Spec.map_surjective (k ≫ pullback.snd g g')
    have a := nat _ _ φ _ _ r
    have a' := nat _ _ φ' _ _ r'
    rw [hφ] at a
    rw [hφ', Category.assoc, ← pullback.condition, ← Category.assoc] at a'
    simpa using fnc _ _ _ _ a a'
  choose B g h hg hx hr using tot
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) X (fun x => Spec (B x)) g (fun x => by
    obtain ⟨y, hy⟩ := hx x; exact ⟨x, y, hy⟩) hg
  refine ⟨𝒰.glueMorphisms h fun x y => key _ _ _ _ _ _ (hr x) (hr y), fun C k l r => ?_⟩
  refine ext_loc _ _ fun z => ⟨_, pullback.snd (g (k z)) k, inferInstance, ?_, ?_⟩
  · rw [Scheme.Pullback.range_snd]; exact hx _
  · rw [← Category.assoc, ← pullback.condition, Category.assoc, ← key _ _ _ _ _ _ (hr (k z)) r]
    congr 1
    exact 𝒰.ι_glueMorphisms _ _ (k z)

variable {R : Type} [CommRing R] {N : ℕ} {B C : CommRingCat.{0}}

abbrev HomogeneousGrading₂ (R : Type) [CommRing R] (N : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R
abbrev ch (R : Type) [CommRing R] (N : ℕ) (i : Fin (N + 1)) : Spec (.of (Away (HomogeneousGrading₂ R N) (X i))) ⟶ Proj (HomogeneousGrading₂ R N) :=
  Proj.awayι (HomogeneousGrading₂ R N) (X i) (ProjSpace.X_mem_one R N i) one_pos

def IsHomogeneousCoordsInChart (f : Spec B ⟶ Proj (HomogeneousGrading₂ R N)) (a : Fin (N + 1) → B) (i : Fin (N + 1)) : Prop :=
  ∃ ψ : Away (HomogeneousGrading₂ R N) (X i) →+* B, f = Spec.map (CommRingCat.ofHom ψ) ≫ ch R N i ∧ IsUnit (a i) ∧
    ∀ l, ψ (ProjSpace.ratio R N i l) * a i = a l
def IsHomogeneousCoords (f : Spec B ⟶ Proj (HomogeneousGrading₂ R N)) (a : Fin (N + 1) → B) : Prop := ∃ i, IsHomogeneousCoordsInChart f a i

theorem IsHomogeneousCoords.unit {f : Spec B ⟶ Proj (HomogeneousGrading₂ R N)} {a} (h : IsHomogeneousCoords f a) : ∃ i, IsUnit (a i) := by
  obtain ⟨i, ψ, -, h, -⟩ := h; exact ⟨i, h⟩

theorem IsHomogeneousCoords.nat {f : Spec B ⟶ Proj (HomogeneousGrading₂ R N)} {a} (h : IsHomogeneousCoords f a) (φ : B ⟶ C) :
    IsHomogeneousCoords (Spec.map φ ≫ f) fun l => φ.hom (a l) := by
  obtain ⟨i, ψ, rfl, h, e⟩ := h
  refine ⟨i, φ.hom.comp ψ, ?_, h.map _, fun l => ?_⟩
  · rw [← Category.assoc, ← Spec.map_comp]; rfl
  · beta_reduce; rw [← e l, map_mul]; rfl

theorem IsHomogeneousCoords.scale {f : Spec B ⟶ Proj (HomogeneousGrading₂ R N)} {a} (h : IsHomogeneousCoords f a) {u : B} (hu : IsUnit u) :
    IsHomogeneousCoords f fun l => u * a l := by
  obtain ⟨i, ψ, rfl, h, e⟩ := h
  exact ⟨i, ψ, rfl, hu.mul h, fun l => by beta_reduce; rw [← e l]; ring⟩

theorem IsHomogeneousCoords.uniq {f f' : Spec B ⟶ Proj (HomogeneousGrading₂ R N)} {a} (h : IsHomogeneousCoords f a) (h' : IsHomogeneousCoords f' a)
    (e : f ≫ ProjSpace.π R N = f' ≫ ProjSpace.π R N) : f = f' := by
  obtain ⟨i, ψ, rfl, hi, ei⟩ := h
  obtain ⟨j, ψ', rfl, hj, ej⟩ := h'
  rw [Category.assoc, Category.assoc, ProjSpace.awayι_comp_π, ProjSpace.awayι_comp_π, ← Spec.map_comp,
    ← Spec.map_comp] at e
  have e2 := congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  let _ : Algebra R B := (ψ.comp (algebraMap R _)).toAlgebra
  exact ProjSpace.specMap_comp_awayInclusion_eq_of_forall_apply_ratio_mul_eq R N B a i j hi hj
    { toRingHom := ψ, commutes' := fun _ => rfl }
    { toRingHom := ψ', commutes' := fun r => (DFunLike.congr_fun e2 r).symm } ei ej

theorem exists_isHomogeneousCoordsInChart (h : Spec B ⟶ Sp R) (a : Fin (N + 1) → B) (i) (hi : IsUnit (a i)) :
    ∃ f, IsHomogeneousCoordsInChart f a i ∧ f ≫ ProjSpace.π R N = h := by
  obtain ⟨ρ, rfl⟩ := Spec.map_surjective h
  let _ : Algebra R B := ρ.hom.toAlgebra
  obtain ⟨u, hu⟩ := hi.exists_left_inv
  obtain ⟨ψ, hψ⟩ := ProjSpace.exists_algHom_away_apply_ratio_eq R N i (fun l => u * a l) hu
  refine ⟨_, ⟨ψ.toRingHom, rfl, hi, fun l => ?_⟩, ?_⟩
  · change ψ _ * _ = _
    rw [hψ]; linear_combination a l * hu
  · rw [Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp]
    congr 1
    ext r
    exact ψ.commutes r

theorem co_of_range (f : Spec B ⟶ Proj (HomogeneousGrading₂ R N)) (i) (h : Set.range f ⊆ Set.range (ch R N i)) : ∃ a, IsHomogeneousCoords f a := by
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (IsOpenImmersion.lift (ch R N i) f h)
  refine ⟨fun l => ψ.hom (ProjSpace.ratio R N i l), i, ψ.hom, ?_, ?_, fun l => ?_⟩
  · rw [CommRingCat.ofHom_hom, hψ, IsOpenImmersion.lift_fac]
  · simp [ProjSpace.ratio_self]
  · simp [ProjSpace.ratio_self]

theorem exists_mem_range_ch (x : Proj (HomogeneousGrading₂ R N)) : ∃ i, x ∈ Set.range (ch R N i) :=
  (ProjSpace.affineOpenCover R N).openCover.exists_eq x

theorem IsHomogeneousCoords.conv {f : Spec B ⟶ Proj (HomogeneousGrading₂ R N)} {a a'} (h : IsHomogeneousCoords f a) (h' : IsHomogeneousCoords f a') :
    ∃ u : B, IsUnit u ∧ ∀ l, a' l = u * a l := by
  obtain ⟨j, ψ', e', hj, ej⟩ := h'
  have hu : IsUnit (a j) := by
    obtain ⟨i, ψ, e, hi, ei⟩ := h
    rw [← ei j]
    refine IsUnit.mul ?_ hi
    by_contra hn
    obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hn
    let z : Spec B := ⟨m, hm.isPrime⟩
    have h1 : f z ∈ Proj.basicOpen (HomogeneousGrading₂ R N) (X j) := by
      rw [← Proj.opensRange_awayι (HomogeneousGrading₂ R N) (X j) (ProjSpace.X_mem_one R N j) one_pos, e']
      exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
    rw [e, Scheme.Hom.comp_apply] at h1
    have h2 : (Spec.map (CommRingCat.ofHom ψ)) z ∈ ch R N i ⁻¹ᵁ Proj.basicOpen (HomogeneousGrading₂ R N) (X j) := h1
    rw [Proj.awayι_preimage_basicOpen (HomogeneousGrading₂ R N) (ProjSpace.X_mem_one R N i) one_pos (ProjSpace.X_mem_one R N j)
      one_pos] at h2
    have h3 : Away.isLocalizationElem (ProjSpace.X_mem_one R N i) (ProjSpace.X_mem_one R N j) =
        ProjSpace.ratio R N i j := by
      apply HomogeneousLocalization.val_injective
      simp [ProjSpace.ratio, Away.val_mk]
    rw [h3] at h2
    exact h2 hmem
  obtain ⟨f', hf', e⟩ := exists_isHomogeneousCoordsInChart (f ≫ ProjSpace.π R N) a j hu
  have := IsHomogeneousCoords.uniq ⟨j, hf'⟩ h e
  subst this
  obtain ⟨ψ, e2, -, ei⟩ := hf'
  rw [e2, cancel_mono] at e'
  have e3 : ψ = ψ' := congrArg CommRingCat.Hom.hom (Spec.map_injective e')
  subst e3
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  refine ⟨a' j * v, hj.mul (IsUnit.of_mul_eq_one _ hv), fun l => ?_⟩
  rw [← ei l, ← ej l]
  linear_combination (- ψ (ProjSpace.ratio R N j l) * a' j) * hv

theorem co_field {K : Type} [Field K] (f : Spec (.of K) ⟶ Proj (HomogeneousGrading₂ R N)) : ∃ a, IsHomogeneousCoords f a := by
  obtain ⟨i, hi⟩ := exists_mem_range_ch (f (IsLocalRing.closedPoint K))
  refine co_of_range f i ?_
  rintro _ ⟨z, rfl⟩
  rwa [Subsingleton.elim z (IsLocalRing.closedPoint K)]
end EtaleCohomologyTheory.CoefficientVectorLinearForm
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory.CoefficientVectorLinearForm
variable {S A : SmallScheme₂} {B C : CommRingCat.{0}}

def vl (a : Spec B ⟶ A) (t : Γ(A, ⊤)) : B := (Scheme.ΓSpecIso B).hom.hom (fn a t)

theorem vl_specMap_comp (φ : B ⟶ C) (a : Spec B ⟶ A) (t : Γ(A, ⊤)) : vl (Spec.map φ ≫ a) t = φ.hom (vl a t) := by
  have := Scheme.ΓSpecIso_naturality φ
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom this) (fn a t)

theorem section_pullback_eq_of_value_eq {a a' : Spec B ⟶ A} {t : Γ(A, ⊤)} (h : vl a t = vl a' t) : fn a t = fn a' t :=
  (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv.injective h

theorem a1_uniq {f : A ⟶ S} {t} (h : IsAffineLineOver f t) {a a' : Spec B ⟶ A} (e : a ≫ f = a' ≫ f) (e' : vl a t = vl a' t) :
    a = a' :=
  (h _ (a' ≫ f) fun _ => fn a' t).unique ⟨e, fun _ => section_pullback_eq_of_value_eq e'⟩ ⟨rfl, fun _ => rfl⟩

theorem a1_ex {f : A ⟶ S} {t} (h : IsAffineLineOver f t) (g : Spec B ⟶ S) (b : B) : ∃ a : Spec B ⟶ A, a ≫ f = g ∧ vl a t = b := by
  obtain ⟨a, ⟨e, e'⟩, -⟩ := h _ g fun _ => (Scheme.ΓSpecIso B).inv.hom b
  refine ⟨a, e, ?_⟩
  rw [vl, e' ()]
  exact (Scheme.ΓSpecIso B).inv_hom_id_apply b

theorem chart_values_mul_eq_one (Q : P1 S) {a : Spec B ⟶ Q.A} {a' : Spec B ⟶ Q.A'} (e : a ≫ Q.j = a' ≫ Q.j') :
    vl a Q.t * vl a' Q.t' = 1 := by
  rw [vl, vl, ← map_mul, Q.inv _ a a' e, map_one]

theorem switch (Q : P1 S) (a : Spec B ⟶ Q.A) (h : IsUnit (vl a Q.t)) : ∃ a' : Spec B ⟶ Q.A', a ≫ Q.j = a' ≫ Q.j' := by
  refine ⟨IsOpenImmersion.lift Q.j' (a ≫ Q.j) ?_, (IsOpenImmersion.lift_fac _ _ _).symm⟩
  rintro _ ⟨z, rfl⟩
  rw [Scheme.Hom.comp_apply, Q.ov]
  have hu : IsUnit (fn a Q.t) := by
    have := h.map (Scheme.ΓSpecIso B).inv.hom
    rwa [vl, (Scheme.ΓSpecIso B).hom_inv_id_apply] at this
  have h2 : z ∈ a ⁻¹ᵁ Q.A.basicOpen Q.t := by
    rw [Scheme.preimage_basicOpen_top, Scheme.basicOpen_of_isUnit _ hu]; trivial
  exact h2

def IsProjectiveLineCoords (Q : P1 S) (g : Spec B ⟶ Q.P) (s t : B) : Prop :=
  (∃ a, g = a ≫ Q.j ∧ IsUnit s ∧ vl a Q.t * s = t) ∨ (∃ a', g = a' ≫ Q.j' ∧ IsUnit t ∧ vl a' Q.t' * t = s)

variable {Q : P1 S}
theorem IsProjectiveLineCoords.unit {g : Spec B ⟶ Q.P} {s t} (h : IsProjectiveLineCoords Q g s t) : IsUnit s ∨ IsUnit t := by
  rcases h with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
  exacts [.inl h, .inr h]

theorem IsProjectiveLineCoords.nat {g : Spec B ⟶ Q.P} {s t} (h : IsProjectiveLineCoords Q g s t) (φ : B ⟶ C) :
    IsProjectiveLineCoords Q (Spec.map φ ≫ g) (φ.hom s) (φ.hom t) := by
  rcases h with ⟨a, rfl, h, e⟩ | ⟨a, rfl, h, e⟩
  · exact .inl ⟨Spec.map φ ≫ a, by simp, h.map _, by rw [vl_specMap_comp, ← map_mul, e]⟩
  · exact .inr ⟨Spec.map φ ≫ a, by simp, h.map _, by rw [vl_specMap_comp, ← map_mul, e]⟩

theorem IsProjectiveLineCoords.scale {g : Spec B ⟶ Q.P} {s t} (h : IsProjectiveLineCoords Q g s t) {u : B} (hu : IsUnit u) : IsProjectiveLineCoords Q g (u * s) (u * t) := by
  rcases h with ⟨a, rfl, h, e⟩ | ⟨a, rfl, h, e⟩
  · exact .inl ⟨a, rfl, hu.mul h, by rw [← e]; ring⟩
  · exact .inr ⟨a, rfl, hu.mul h, by rw [← e]; ring⟩

theorem IsProjectiveLineCoords.conv {g : Spec B ⟶ Q.P} {s t s' t'} (h : IsProjectiveLineCoords Q g s t) (h' : IsProjectiveLineCoords Q g s' t') :
    ∃ u : B, IsUnit u ∧ s' = u * s ∧ t' = u * t := by
  rcases h with ⟨a, rfl, h, e⟩ | ⟨a, rfl, h, e⟩ <;> rcases h' with ⟨a', ea, h', e'⟩ | ⟨a', ea, h', e'⟩ <;>
    obtain ⟨v, hv⟩ := h.exists_left_inv <;> have hvu : IsUnit v := IsUnit.of_mul_eq_one _ hv
  · rw [cancel_mono] at ea; subst ea
    exact ⟨s' * v, h'.mul hvu, by linear_combination (-s') * hv,
      by rw [← e, ← e']; linear_combination (-s' * vl a Q.t) * hv⟩
  · have := chart_values_mul_eq_one Q ea
    exact ⟨t' * vl a' Q.t' * v, (h'.mul (IsUnit.of_mul_eq_one_right _ this)).mul hvu,
      by rw [← e']; linear_combination (- t' * vl a' Q.t') * hv,
      by rw [← e]; linear_combination (- t') * this - t' * vl a' Q.t' * vl a Q.t * hv⟩
  · have := chart_values_mul_eq_one Q ea.symm
    exact ⟨s' * vl a' Q.t * v, (h'.mul (IsUnit.of_mul_eq_one _ this)).mul hvu,
      by rw [← e]; linear_combination (- s') * this - s' * vl a' Q.t * vl a Q.t' * hv,
      by rw [← e']; linear_combination (- s' * vl a' Q.t) * hv⟩
  · rw [cancel_mono] at ea; subst ea
    exact ⟨t' * v, h'.mul hvu, by rw [← e, ← e']; linear_combination (-t' * vl a Q.t') * hv,
      by linear_combination (-t') * hv⟩

theorem projectiveLine_point_eq_of_mixed_charts {a : Spec B ⟶ Q.A} {a' : Spec B ⟶ Q.A'} {s t : B} (ht : IsUnit t) (e : vl a Q.t * s = t)
    (e' : vl a' Q.t' * t = s) (ep : (a ≫ Q.j) ≫ Q.p = (a' ≫ Q.j') ≫ Q.p) : a ≫ Q.j = a' ≫ Q.j' := by
  obtain ⟨b, hb⟩ := switch Q a (isUnit_of_mul_isUnit_left (e ▸ ht))
  have := chart_values_mul_eq_one Q hb
  rw [hb] at ep ⊢
  congr 1
  refine a1_uniq Q.a1' (by simpa using ep) (ht.mul_left_injective ?_)
  beta_reduce
  rw [e']
  linear_combination s * this - vl b Q.t' * e

theorem IsProjectiveLineCoords.uniq {g g' : Spec B ⟶ Q.P} {s t} (h : IsProjectiveLineCoords Q g s t) (h' : IsProjectiveLineCoords Q g' s t) (ep : g ≫ Q.p = g' ≫ Q.p) :
    g = g' := by
  rcases h with ⟨a, rfl, h, e⟩ | ⟨a, rfl, h, e⟩ <;> rcases h' with ⟨a', rfl, h', e'⟩ | ⟨a', rfl, h', e'⟩
  · rw [a1_uniq Q.a1 (a := a) (a' := a') (by simpa using ep) (h.mul_left_injective (e.trans e'.symm))]
  · exact projectiveLine_point_eq_of_mixed_charts h' e e' ep
  · exact (projectiveLine_point_eq_of_mixed_charts h e' e ep.symm).symm
  · rw [a1_uniq Q.a1' (a := a) (a' := a') (by simpa using ep) (h.mul_left_injective (e.trans e'.symm))]

theorem exists_isProjectiveLineCoords_of_isUnit (Q : P1 S) (f : Spec B ⟶ S) {s t : B} (h : IsUnit s ∨ IsUnit t) : ∃ g, IsProjectiveLineCoords Q g s t ∧ g ≫ Q.p = f := by
  rcases h with h | h <;> obtain ⟨v, hv⟩ := h.exists_left_inv
  · obtain ⟨a, e, e'⟩ := a1_ex Q.a1 f (t * v)
    exact ⟨_, .inl ⟨a, rfl, h, by rw [e', mul_assoc, hv, mul_one]⟩, by simpa using e⟩
  · obtain ⟨a, e, e'⟩ := a1_ex Q.a1' f (s * v)
    exact ⟨_, .inr ⟨a, rfl, h, by rw [e', mul_assoc, hv, mul_one]⟩, by simpa using e⟩

theorem exists_isProjectiveLineCoords_of_range (g : Spec B ⟶ Q.P) (h : Set.range g ⊆ Set.range Q.j ∨ Set.range g ⊆ Set.range Q.j') :
    ∃ s t, IsProjectiveLineCoords Q g s t := by
  rcases h with h | h
  · exact ⟨1, _, .inl ⟨_, (IsOpenImmersion.lift_fac Q.j g h).symm, isUnit_one, rfl⟩⟩
  · exact ⟨_, 1, .inr ⟨_, (IsOpenImmersion.lift_fac Q.j' g h).symm, isUnit_one, rfl⟩⟩

theorem exists_isProjectiveLineCoords_of_field {K : Type} [Field K] (g : Spec (.of K) ⟶ Q.P) : ∃ s t, IsProjectiveLineCoords Q g s t := by
  refine exists_isProjectiveLineCoords_of_range g ((Q.cov (g (IsLocalRing.closedPoint K))).imp ?_ ?_) <;>
  · rintro h _ ⟨z, rfl⟩
    rwa [Subsingleton.elim z (IsLocalRing.closedPoint K)]
end EtaleCohomologyTheory.CoefficientVectorLinearForm
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
attribute [local instance] MvPolynomial.gradedAlgebra
namespace CoefficientVectorLinearForm
variable {R : Type} [CommRing R] {M : ℕ} (Q : P1 (Proj (HomogeneousGrading₂ R M)))

def Rel (B : CommRingCat.{0}) (g : Spec B ⟶ Q.P) (h : Spec B ⟶ Proj (HomogeneousGrading₂ R (M + 1))) : Prop :=
  (∃ a s t, IsHomogeneousCoords (g ≫ Q.p) a ∧ IsProjectiveLineCoords Q g s t ∧ IsHomogeneousCoords h (cv a s t)) ∧
    h ≫ ProjSpace.π R (M + 1) = g ≫ Q.p ≫ ProjSpace.π R M

theorem rel_nat (B C) (φ : B ⟶ C) (g h) (r : Rel Q B g h) : Rel Q C (Spec.map φ ≫ g) (Spec.map φ ≫ h) := by
  obtain ⟨⟨a, s, t, h1, h2, h3⟩, e⟩ := r
  refine ⟨⟨_, _, _, by rw [Category.assoc]; exact h1.nat φ, h2.nat φ, ?_⟩, by simp [e]⟩
  rw [mulLinearForm_map]; exact h3.nat φ

theorem mulLinearForm_rel_unique (B g h h') (r : Rel Q B g h) (r' : Rel Q B g h') : h = h' := by
  obtain ⟨⟨a, s, t, h1, h2, h3⟩, e⟩ := r
  obtain ⟨⟨a', s', t', h1', h2', h3'⟩, e'⟩ := r'
  obtain ⟨u, hu, eu⟩ := h1.conv h1'
  obtain ⟨v, hv, rfl, rfl⟩ := h2.conv h2'
  rw [funext eu, mulLinearForm_smul] at h3'
  exact (h3.scale (hu.mul hv)).uniq h3' (e.trans e'.symm)

theorem rel_ex {B} (g : Spec B ⟶ Q.P) {a s t} (h1 : IsHomogeneousCoords (g ≫ Q.p) a) (h2 : IsProjectiveLineCoords Q g s t) {l} (hl : IsUnit (cv a s t l)) :
    ∃ h, Rel Q B g h ∧ IsHomogeneousCoords h (cv a s t) := by
  obtain ⟨h, hh, e⟩ := exists_isHomogeneousCoordsInChart (g ≫ Q.p ≫ ProjSpace.π R M) (cv a s t) l hl
  exact ⟨h, ⟨⟨a, s, t, h1, h2, l, hh⟩, e⟩, l, hh⟩

theorem rel_tot (x : Q.P) : ∃ B g h, IsOpenImmersion g ∧ x ∈ Set.range g ∧ Rel Q B g h := by
  obtain ⟨i, hi⟩ := exists_mem_range_ch (Q.p x)
  obtain ⟨V, hxV, hV⟩ : ∃ V : Q.P.Opens, x ∈ V ∧ ((V : Set Q.P) ⊆ Set.range Q.j ∨ (V : Set Q.P) ⊆ Set.range Q.j') := by
    rcases Q.cov x with h | h
    · exact ⟨Q.j.opensRange, h, .inl subset_rfl⟩
    · exact ⟨Q.j'.opensRange, h, .inr subset_rfl⟩
  obtain ⟨U, hU, hxU, hle⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Q.P.isBasis_affineOpens)
    (show x ∈ V ⊓ Q.p ⁻¹ᵁ (ch R M i).opensRange from ⟨hxV, hi⟩)
  have hU : IsAffineOpen U := hU
  have hr := hU.range_fromSpec
  obtain ⟨a, h1⟩ := co_of_range (hU.fromSpec ≫ Q.p) i (by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact (hle (show hU.fromSpec z ∈ (U : Set Q.P) from hr ▸ ⟨z, rfl⟩)).2)
  obtain ⟨s, t, h2⟩ := exists_isProjectiveLineCoords_of_range hU.fromSpec (hV.imp (fun h z hz => h (hle (hr ▸ hz : z ∈ (U : Set Q.P))).1)
    fun h z hz => h (hle (hr ▸ hz : z ∈ (U : Set Q.P))).1)
  obtain ⟨z, rfl⟩ : x ∈ Set.range hU.fromSpec := hr ▸ hxU
  have := PrimeSpectrum.isPrime z
  obtain ⟨l, hl⟩ := exists_cv_notMem_prime h1.unit h2.unit (PrimeSpectrum.asIdeal z)
  let φ : Γ(Q.P, U) ⟶ .of (Localization.Away (cv a s t l)) := CommRingCat.ofHom (algebraMap _ _)
  have : IsOpenImmersion (Spec.map φ) := Scheme.instIsOpenImmersionMapOfHomAwayAlgebraMap ..
  obtain ⟨h, hh, -⟩ := rel_ex Q (Spec.map φ ≫ hU.fromSpec) (by rw [Category.assoc]; exact h1.nat φ) (h2.nat φ) (l := l)
    (by rw [mulLinearForm_map]; exact IsLocalization.Away.algebraMap_isUnit _)
  refine ⟨_, _, h, inferInstance, ?_, hh⟩
  obtain ⟨w, hw⟩ : z ∈ Set.range (PrimeSpectrum.comap (algebraMap _ (Localization.Away (cv a s t l)))) := by
    rw [PrimeSpectrum.localization_away_comap_range _ (cv a s t l)]; exact hl
  exact ⟨w, (Scheme.Hom.comp_apply _ _ _).trans (congrArg hU.fromSpec hw)⟩

theorem geo_pt {Y : SmallScheme₂} (y : Y) : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (h : Spec (.of K) ⟶ Y)
    (o : Spec (.of K)), h o = y :=
  ⟨AlgebraicClosure (Y.residueField y), inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) _)) ≫ Y.fromSpecResidueField y, IsLocalRing.closedPoint _, by
      exact (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply _ _)⟩

variable {Q}
theorem exists_rel_of_mulLinearForm_coords {K : Type} [Field K] {h : Spec (.of K) ⟶ Proj (HomogeneousGrading₂ R (M + 1))} {a : Fin (M + 1) → K} {s t : K}
    (hb : IsHomogeneousCoords h (cv a s t)) (hst : s ≠ 0 ∨ t ≠ 0) :
    ∃ g, Rel Q (.of K) g h ∧ IsHomogeneousCoords (g ≫ Q.p) a ∧ IsProjectiveLineCoords Q g s t := by
  obtain ⟨i, hi⟩ := ne_zero_of_mulLinearForm_ne_zero (hb.unit.imp fun l h => h.ne_zero)
  obtain ⟨f, hf, e⟩ := exists_isHomogeneousCoordsInChart (B := .of K) (h ≫ ProjSpace.π R (M + 1)) a i (Ne.isUnit hi)
  obtain ⟨g, hg, rfl⟩ := exists_isProjectiveLineCoords_of_isUnit (B := .of K) Q f (hst.imp Ne.isUnit Ne.isUnit)
  exact ⟨g, ⟨⟨a, s, t, ⟨i, hf⟩, hg, hb⟩, by rw [← e, Category.assoc]⟩, ⟨i, hf⟩, hg⟩

variable {μ : Q.P ⟶ Proj (HomogeneousGrading₂ R (M + 1))} (hμ : ∀ B g h, Rel Q B g h → g ≫ μ = h)
include hμ
theorem mu_π : μ ≫ ProjSpace.π R (M + 1) = Q.p ≫ ProjSpace.π R M :=
  ext_loc _ _ fun x => by
    obtain ⟨B, g, h, hg, hx, r⟩ := rel_tot Q x
    exact ⟨_, g, hg, hx, by rw [← Category.assoc, hμ _ _ _ r, r.2]⟩

theorem mu_surj : Surjective μ := ⟨fun y => by
  obtain ⟨K, _, _, h, o, rfl⟩ := geo_pt y
  obtain ⟨b, hb⟩ := co_field h
  obtain ⟨a, s, t, hst, rfl⟩ := exists_mulLinearForm_eq (K := K) b
  obtain ⟨g, r, -⟩ := exists_rel_of_mulLinearForm_coords (Q := Q) hb hst
  exact ⟨g o, by rw [← Scheme.Hom.comp_apply, hμ _ _ _ r]⟩⟩

theorem mu_fin (y) : (μ ⁻¹' {y}).Finite := by
  obtain ⟨K, _, _, h, o, rfl⟩ := geo_pt y
  obtain ⟨b, hb⟩ := co_field h
  have hb0 : ∃ i, (b i : K) ≠ 0 := hb.unit.imp fun l h => h.ne_zero
  let G : K × K → Set (Spec (.of K) ⟶ Q.P) := fun z => {g | (∃ a : Fin (M + 1) → K, cv a z.1 z.2 = b ∧
    IsHomogeneousCoords (g ≫ Q.p) a) ∧ IsProjectiveLineCoords Q g z.1 z.2 ∧ g ≫ Q.p ≫ ProjSpace.π R M = h ≫ ProjSpace.π R (M + 1)}
  have hG : (⋃ z ∈ ZZ (K := K) b, G z).Finite := (normalisedLinearFactors_finite hb0).biUnion fun z hz => Set.Subsingleton.finite (by
    rintro g ⟨⟨a, ea, ha⟩, l, e⟩ g' ⟨⟨a', ea', ha'⟩, l', e'⟩
    obtain rfl := cv_left_cancel_of_ne_zero (fst_ne_zero_or_snd_ne_zero_of_mem_ZZ hz) (ea.trans ea'.symm)
    exact l.uniq l' (ha.uniq ha' (by simpa using e.trans e'.symm)))
  refine (hG.image fun g => g o).subset fun x hx => ?_
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := μ) (g := h) x _ hx
  obtain ⟨L, _, _, k, o', rfl⟩ := geo_pt z
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (k ≫ pullback.snd μ h)
  set x' := k ≫ pullback.fst μ h with hx'
  have ex : x' ≫ μ = Spec.map φ ≫ h := by rw [hφ, hx', Category.assoc, Category.assoc, pullback.condition]
  obtain ⟨a', h1⟩ := co_field (x' ≫ Q.p)
  obtain ⟨s', t', h2⟩ := exists_isProjectiveLineCoords_of_field x'
  have hst : (s' : L) ≠ 0 ∨ (t' : L) ≠ 0 := h2.unit.imp IsUnit.ne_zero IsUnit.ne_zero
  obtain ⟨l, hl⟩ := mulLinearForm_ne_zero (B := L) (h1.unit.imp fun l h => h.ne_zero) hst
  obtain ⟨h', r', c'⟩ := rel_ex Q x' h1 h2 (Ne.isUnit (G₀ := L) hl)
  obtain rfl : Spec.map φ ≫ h = h' := ex.symm.trans (hμ _ _ _ r')
  obtain ⟨u, hu, eu⟩ := c'.conv (hb.nat φ)
  obtain ⟨a, s, t, hz, rfl, v, w, hv, hw, ea, es, et⟩ := exists_cv_eq_map_proportional (K := K) (L := L) φ.hom b hb0 a' s' t' u hu.ne_zero hst eu
  obtain ⟨g, r, c, li⟩ := exists_rel_of_mulLinearForm_coords (Q := Q) hb (fst_ne_zero_or_snd_ne_zero_of_mem_ZZ hz)
  have eg : Spec.map φ ≫ g = x' := by
    have c2 := c.nat φ
    have l2 := li.nat φ
    erw [ea] at c2
    erw [es, et] at l2
    refine l2.uniq (h2.scale (Ne.isUnit (G₀ := L) hw)) ?_
    rw [Category.assoc]
    refine c2.uniq (h1.scale (Ne.isUnit (G₀ := L) hv)) ?_
    simp only [Category.assoc]
    rw [← r.2, ← r'.2, Category.assoc]
  refine ⟨g, Set.mem_biUnion hz ⟨⟨a, rfl, c⟩, li, r.2.symm⟩, ?_⟩
  rw [← hz1, ← Scheme.Hom.comp_apply, ← hx', ← eg, Scheme.Hom.comp_apply]
  exact congrArg g (Subsingleton.elim _ _)
end CoefficientVectorLinearForm

theorem exists_surjective_mulLinearForm_morphism (R : Type) [CommRing R] (M : ℕ)
    (Q : P1 (Proj (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R))) :
    ∃ μ : Q.P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (M + 1 + 1)) R),
    IsFinite μ ∧ Surjective μ ∧ μ ≫ ProjSpace.π R (M + 1) = Q.p ≫ ProjSpace.π R M := by
  obtain ⟨μ, hμ⟩ := CoefficientVectorLinearForm.glue_rel (CoefficientVectorLinearForm.Rel Q) (CoefficientVectorLinearForm.rel_nat Q) (CoefficientVectorLinearForm.mulLinearForm_rel_unique Q) (CoefficientVectorLinearForm.rel_tot Q)
  have e := CoefficientVectorLinearForm.mu_π hμ
  have : IsProper (μ ≫ ProjSpace.π R (M + 1)) := e ▸ inferInstance
  have : IsProper μ := .of_comp μ (ProjSpace.π R (M + 1))
  have : LocallyQuasiFinite μ := .of_finite_preimage_singleton μ (CoefficientVectorLinearForm.mu_fin hμ)
  exact ⟨μ, .of_isProper_of_locallyQuasiFinite μ, CoefficientVectorLinearForm.mu_surj hμ, e⟩
end EtaleCohomologyTheory
end
end
