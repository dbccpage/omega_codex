module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Defs
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaFamily.Defs
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Atlas.SplittingForms
public import Gln.AbcConjecture.NumberFields.Preliminaries.Projective.RationalHull

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial AbcNumberFields.Preliminaries₃ AbcNumberFields.Projective TensorProduct

section Shortcuts

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

instance (h : B) : CommRing (away K h) := Subalgebra.toCommRing _
instance (h : B) : Algebra B (away K h) := Subalgebra.algebra _
instance (h : B) : Algebra (away K h) K := Subalgebra.toAlgebra _
instance [CharZero K] : CommRing (rationalHull B K) := Subalgebra.toCommRing _
instance [CharZero K] : Algebra B (rationalHull B K) := Subalgebra.algebra _
instance [CharZero K] : Algebra (rationalHull B K) K := Subalgebra.toAlgebra _
instance (y : ι → K) (c : ι) : CommRing (chart B y c) := Subalgebra.toCommRing _
instance (y : ι → K) (c : ι) : Algebra B (chart B y c) := Subalgebra.algebra _

variable (B) in
def SmoothCharts (y : ι → K) : Prop := ∀ c, Algebra.Smooth B (chart B y c)

end Shortcuts

variable {g M : ℕ}



def baseFieldHom (g : ℕ) : BaseField g →+* TotalField g := baseFieldMap g

theorem baseFieldHom_algebraMap (F : BaseRing g) :
    baseFieldHom g (algebraMap (BaseRing g) (BaseField g) F) = baseElement g F := by
  change baseFieldMap g (algebraMap (BaseRing g) (FractionRing (BaseRing g)) F) = _
  rw [baseFieldMap, IsFractionRing.lift_algebraMap]
  rfl

theorem baseFieldHom_algebraMap_complex (z : ℂ) :
    baseFieldHom g (algebraMap ℂ (BaseField g) z) = algebraMap ℂ (TotalField g) z := by
  change baseFieldHom g (algebraMap (BaseRing g) (BaseField g) (algebraMap ℂ (BaseRing g) z)) = _
  rw [baseFieldHom_algebraMap, AlgHom.commutes]

def derivationMapEquiv {O B B' : Type} [CommRing O] [CommRing B] [CommRing B'] [Algebra O B] [Algebra O B']
    (e : B ≃ₐ[O] B') (D : Derivation O B B) : Derivation O B' B' where
  toFun b := e (D (e.symm b))
  map_add' a b := by simp
  map_smul' r b := by simp
  map_one_eq_zero' := by simp
  leibniz' a b := by
    change e (D (e.symm (a * b))) = a * e (D (e.symm b)) + b * e (D (e.symm a))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

def weakFrameMapEquiv {O B B' σ : Type} [CommRing O] [CommRing B] [CommRing B'] [Algebra O B] [Algebra O B']
    [Fintype σ] [DecidableEq σ] {f : σ → B} {W : B} (e : B ≃ₐ[O] B') (F : Section.WeakFrame O f W)
    {f' : σ → B'} {W' : B'} (hf : ∀ i, e (f i) = f' i) (hW : e W = W') : Section.WeakFrame O f' W' := by
  letI : Algebra B B' := e.toRingHom.toAlgebra
  haveI : IsScalarTower O B B' := IsScalarTower.of_algebraMap_eq fun o => (e.commutes o).symm
  refine
    { part := fun i => derivationMapEquiv e (F.part i)
      part_apply := fun i j => ?_
      expand := fun b => ?_ }
  · change e (F.part i (e.symm (f' j))) = _
    rw [← hf j, AlgEquiv.symm_apply_apply, F.part_apply]
    split_ifs <;> simp [hW]
  · have h := congrArg (KaehlerDifferential.map O O B B') (F.expand (e.symm b))
    rw [LinearMap.map_smul, KaehlerDifferential.map_D, map_sum] at h
    simp only [LinearMap.map_smul, KaehlerDifferential.map_D] at h
    have hb : algebraMap B B' (e.symm b) = b := e.apply_symm_apply b
    rw [hb] at h
    rw [← hW]
    refine (algebraMap_smul B' W _).trans (h.trans (Finset.sum_congr rfl fun i _ => ?_))
    rw [← hf i, ← algebraMap_smul B' (F.part i (e.symm b))]
    rfl

theorem eq_zero_of_sum_eigen {K : Type} [Field K] [CharZero K] (σ : K →+* K) (S : Finset ℕ) :
    ∀ v : ℕ → K, (∀ m ∈ S, σ (v m) = 2 ^ m * v m) → ∑ m ∈ S, v m = 0 → ∀ m ∈ S, v m = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    intro v hv hs
    rw [Finset.sum_insert ha] at hs
    have hS : ∑ m ∈ S, v m = -v a := by linear_combination hs
    have hu := ih (fun m => ((2 : K) ^ m - 2 ^ a) * v m) (fun m hm => by
        rw [map_mul, hv m (Finset.mem_insert_of_mem hm)]
        simp only [map_sub, map_pow, map_ofNat]
        ring) (by
        have h1 : σ (∑ m ∈ S, v m) = ∑ m ∈ S, 2 ^ m * v m := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun m hm => hv m (Finset.mem_insert_of_mem hm)
        have h2 : σ (v a) = 2 ^ a * v a := hv a (Finset.mem_insert_self a S)
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← h1, hS, map_neg, h2]
        ring)
    have hS0 : ∀ m ∈ S, v m = 0 := fun m hm => by
      have hma : m ≠ a := fun h => ha (h ▸ hm)
      have h2 : (2 : K) ^ m - 2 ^ a ≠ 0 := by
        rw [sub_ne_zero]
        intro h
        exact hma (Nat.pow_right_injective le_rfl (by exact_mod_cast h))
      exact (mul_eq_zero.1 (hu m hm)).resolve_left h2
    have hva : v a = 0 := by
      rw [Finset.sum_eq_zero hS0] at hS
      linear_combination hS
    intro m hm
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact hva
    · exact hS0 m hm

theorem span_range_eq_top_of_algEquiv {R A A' ι : Type} [CommRing R] [CommRing A] [CommRing A'] [Algebra R A]
    [Algebra R A'] (e : A ≃ₐ[R] A') (v : ι → R)
    (h : Ideal.span (Set.range fun i => algebraMap R A (v i)) = ⊤) :
    Ideal.span (Set.range fun i => algebraMap R A' (v i)) = ⊤ := by
  have h' := congrArg (Ideal.map e) h
  rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h'
  simpa [Function.comp_def, AlgEquiv.commutes] using h'

def ThetaBase.toRational {c : ℕ} {B : Type} [CommRing B] [Algebra B (TotalField g)] (b : ThetaBase g M c B) :
    ThetaBase g M c (rationalHull B (TotalField g)) where
  injective := Subtype.val_injective
  mem_range x := by
    obtain ⟨n, y, hn, hy⟩ := (mem_rationalHull_iff B (TotalField g)).1 x.2
    obtain ⟨z, hz⟩ := b.mem_range y
    refine ⟨z / (n : FractionRing (BaseRing g)), ?_⟩
    have hn' : (n : TotalField g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [map_div₀, map_natCast, hz, ← hy]
    change _ = x.1
    field_simp
  isUnit_two := by
    have h := b.isUnit_two.map (algebraMap B (rationalHull B (TotalField g)))
    rwa [map_ofNat] at h
  root := algebraMap B _ b.root
  algebraMap_root := b.algebraMap_root
  null a := algebraMap B _ (b.null a)
  algebraMap_null a := b.algebraMap_null a
  minor E := algebraMap B _ (b.minor E)
  algebraMap_minor E := b.algebraMap_minor E
  span_minor := by
    rw [show Set.range (fun E => algebraMap B (rationalHull B (TotalField g)) (b.minor E)) =
      algebraMap B _ '' Set.range b.minor from Set.range_comp _ _, ← Ideal.map_span, b.span_minor, Ideal.map_top]
  span_null s := by
    rw [show (fun a => algebraMap B (rationalHull B (TotalField g)) (b.null a)) '' {a | SameParity a s} =
      algebraMap B _ '' (b.null '' {a | SameParity a s}) from Set.image_comp _ _ _, ← Ideal.map_span,
      b.span_null s, Ideal.map_top]

namespace ThetaCone

variable (T : ThetaCone g M)

def toTotalField : T.cone.coordRing →+* TotalField g :=
  Ideal.Quotient.lift T.cone.I ((baseFieldMap g).comp T.ρ) fun G hG => by
    rw [← T.ker_ρ, RingHom.mem_ker] at hG
    exact (congrArg (baseFieldMap g) hG).trans (map_zero _)

instance : Algebra T.cone.coordRing (TotalField g) := T.toTotalField.toAlgebra

theorem algebraMap_classOf (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    algebraMap T.cone.coordRing (TotalField g) (T.cone.classOf G) = baseFieldMap g (T.ρ G) := rfl

theorem algebraMap_injective : Function.Injective (algebraMap T.cone.coordRing (TotalField g)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hx' : baseFieldMap g (T.ρ G) = 0 := hx
  have hG : T.ρ G = 0 := (map_eq_zero_iff _ (baseFieldMap g).injective).1 hx'
  exact Ideal.Quotient.eq_zero_iff_mem.2 (T.ker_ρ ▸ RingHom.mem_ker.2 hG)

theorem algebraMap_classOf' (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    algebraMap T.cone.coordRing (TotalField g) (T.cone.classOf G) = baseFieldHom g (T.ρ G) := rfl

theorem baseFieldHom_ρ (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    baseFieldHom g (T.ρ G) = algebraMap T.cone.coordRing (TotalField g) (T.cone.classOf G) := rfl

theorem algebraMap_classOf_ch_ne_zero (k : Fin T.r) :
    algebraMap T.cone.coordRing (TotalField g) (T.cone.classOf (T.ch k)) ≠ 0 :=
  (map_ne_zero_iff _ T.algebraMap_injective).2 fun h => T.familyNotMemRelations k (Ideal.Quotient.eq_zero_iff_mem.1 h)

def denominator (N : ℕ) (k : Fin T.r) : T.cone.coordRing := T.cone.classOf (C (N : ℤ) * T.ch k)

theorem algebraMap_denominator (N : ℕ) (k : Fin T.r) :
    algebraMap T.cone.coordRing (TotalField g) (T.denominator N k) =
      (N : TotalField g) * algebraMap T.cone.coordRing (TotalField g) (T.cone.classOf (T.ch k)) := by
  rw [denominator, show T.cone.classOf (C (N : ℤ) * T.ch k) = T.cone.classOf (C (N : ℤ)) * T.cone.classOf (T.ch k)
    from map_mul _ _ _, map_mul]
  congr 1
  have h := eq_intCast ((algebraMap T.cone.coordRing (TotalField g)).comp
    ((Ideal.Quotient.mk T.cone.I).comp (C : ℤ →+* MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ))) (N : ℤ)
  rw [RingHom.comp_apply, RingHom.comp_apply, Int.cast_natCast] at h
  exact h

theorem denominator_ne_zero {N : ℕ} (hN : 0 < N) (k : Fin T.r) : T.denominator N k ≠ 0 := by
  intro h
  have h' := congrArg (algebraMap T.cone.coordRing (TotalField g)) h
  rw [algebraMap_denominator, map_zero] at h'
  exact mul_ne_zero (Nat.cast_ne_zero.2 hN.ne') (T.algebraMap_classOf_ch_ne_zero k) h'

abbrev openRing (N : ℕ) (k : Fin T.r) : Type := away (TotalField g) (T.denominator N k)

abbrev rationalRing (N : ℕ) (k : Fin T.r) : Type := rationalHull (T.openRing N k) (TotalField g)

theorem isLocalization_openRing {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    IsLocalization.Away (T.denominator N k) (T.openRing N k) :=
  isLocalization_away T.algebraMap_injective (T.denominator_ne_zero hN k)

def awayEquiv {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    T.cone.Away (C (N : ℤ) * T.ch k) ≃ₐ[T.cone.coordRing] T.openRing N k :=
  haveI : IsLocalization.Away (T.cone.classOf (C (N : ℤ) * T.ch k)) (T.openRing N k) :=
    T.isLocalization_openRing hN k
  IsLocalization.algEquiv (Submonoid.powers (T.cone.classOf (C (N : ℤ) * T.ch k))) _ _

theorem algebraMap_openRing_apply (N : ℕ) (k : Fin T.r) (x : T.cone.coordRing) :
    algebraMap (T.openRing N k) (TotalField g) (algebraMap T.cone.coordRing (T.openRing N k) x) =
      algebraMap T.cone.coordRing (TotalField g) x := rfl

theorem algebraMap_openRing_injective (N : ℕ) (k : Fin T.r) :
    Function.Injective (algebraMap (T.openRing N k) (TotalField g)) := Subtype.val_injective

theorem isUnit_algebraMap_classOf_ch {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    IsUnit (algebraMap T.cone.coordRing (T.openRing N k) (T.cone.classOf (T.ch k))) := by
  have : IsLocalization.Away (T.cone.classOf (C (N : ℤ) * T.ch k)) (T.openRing N k) :=
    T.isLocalization_openRing hN k
  have h := IsLocalization.Away.algebraMap_isUnit (S := T.openRing N k) (T.cone.classOf (C (N : ℤ) * T.ch k))
  rw [show T.cone.classOf (C (N : ℤ) * T.ch k) = T.cone.classOf (C (N : ℤ)) * T.cone.classOf (T.ch k)
    from map_mul _ _ _, map_mul] at h
  exact isUnit_of_mul_isUnit_right h

theorem openRing_mem_range {N : ℕ} (k : Fin T.r) (b : T.openRing N k) :
    algebraMap (T.openRing N k) (TotalField g) b ∈ (baseFieldMap g).range := by
  obtain ⟨x, hx⟩ := b
  change x ∈ (baseFieldMap g).range
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨(T.ρ (C (N : ℤ) * T.ch k))⁻¹, map_inv₀ _ _⟩
  | algebraMap r =>
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨T.ρ G, rfl⟩
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem exists_thetaBase {N : ℕ} (hN : 0 < N) (h : 2 * T.N₀ ∣ N) (k : Fin T.r) :
    ∃ B : ThetaBase g M T.c (T.openRing N k),
      (∀ E, B.minor E = algebraMap _ _ (T.cone.classOf (T.D E))) ∧
      ∀ a, B.null a = algebraMap _ _ (T.cone.classOf (X (.inl (T.eθ.symm a)))) := by
  have hN₀ : T.N₀ ∣ N := (dvd_mul_left T.N₀ 2).trans h
  obtain ⟨m, hm⟩ := (dvd_mul_right 2 T.N₀).trans h
  have := T.isLocalization_openRing hN k
  let null : Characteristic g M → T.openRing N k :=
    fun a => algebraMap _ _ (T.cone.classOf (X (.inl (T.eθ.symm a))))
  have hnull : ∀ a, algebraMap (T.openRing N k) (TotalField g) (null a) = baseElement g (thetaNull M a) := by
    intro a
    rw [algebraMap_openRing_apply, algebraMap_classOf', T.ρ_θ, Equiv.apply_symm_apply, baseFieldHom_algebraMap]
  refine ⟨{
    injective := T.algebraMap_openRing_injective N k
    mem_range := T.openRing_mem_range k
    isUnit_two := ?_
    root := algebraMap _ _ (T.cone.classOf T.root)
    algebraMap_root := ?_
    null := null
    algebraMap_null := hnull
    minor := fun E => algebraMap _ _ (T.cone.classOf (T.D E))
    algebraMap_minor := ?_
    span_minor := span_range_eq_top_of_algEquiv (T.awayEquiv hN k) _ (T.span_D N hN₀ k)
    span_null := ?_ }, fun E => rfl, fun a => rfl⟩
  · have hu := IsLocalization.Away.algebraMap_isUnit (S := T.openRing N k) (T.denominator N k)
    have h2 : T.denominator N k = 2 * T.cone.classOf (C (m : ℤ) * T.ch k) := by
      rw [denominator, hm, ← map_ofNat (Ideal.Quotient.mk T.cone.I) 2, ← map_mul]
      congr 1
      rw [← mul_assoc, ← map_ofNat (C : ℤ →+* MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) 2, ← map_mul]
      push_cast
      rfl
    have h3 := congrArg (algebraMap T.cone.coordRing (T.openRing N k)) h2
    rw [map_mul, map_ofNat] at h3
    rw [h3] at hu
    exact isUnit_of_mul_isUnit_left hu
  · rw [algebraMap_openRing_apply, algebraMap_classOf', T.ρ_root, baseFieldHom_algebraMap_complex]
  · intro E
    rw [algebraMap_openRing_apply, algebraMap_classOf', T.ρ_D, map_mul, map_natCast, baseFieldHom_algebraMap]
  · intro s
    obtain ⟨n, hn, hρ⟩ := T.existsIntegerCombination k
    have hch : algebraMap T.cone.coordRing (T.openRing N k) (T.cone.classOf (T.ch k)) =
        ∑ σ, (n σ : T.openRing N k) * ∏ t, null (σ t) := by
      apply T.algebraMap_openRing_injective N k
      rw [algebraMap_openRing_apply, algebraMap_classOf', hρ, map_sum, map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, map_mul, map_intCast, map_intCast, map_prod, baseFieldHom_algebraMap, transversalElement]
      simp only [hnull, SubmonoidClass.coe_finsetProd, map_prod]
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (T.isUnit_algebraMap_classOf_ch hN k)
    rw [hch]
    refine Ideal.sum_mem _ fun σ _ => ?_
    by_cases hσ : n σ = 0
    · simp [hσ]
    have hpar := hn σ hσ
    let t : Characteristic g 2 :=
      (fun j => ⟨(s.1 j : ℕ) % 2, Nat.mod_lt _ two_pos⟩, fun j => ⟨(s.2 j : ℕ) % 2, Nat.mod_lt _ two_pos⟩)
    have hst : SameParity (σ t) s := fun j => ⟨(hpar t j).1, (hpar t j).2⟩
    refine Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ t)) ?_)
    exact Ideal.subset_span ⟨σ t, hst, rfl⟩

theorem exists_thetaBase_rational {N : ℕ} (hN : 0 < N) (h : 2 * T.N₀ ∣ N) (k : Fin T.r) :
    Nonempty (ThetaBase g M T.c (T.rationalRing N k)) :=
  ⟨(T.exists_thetaBase hN h k).choose.toRational⟩

theorem mem_rationalHull_iff_modularRing {N : ℕ} (hN : 0 < N) (k : Fin T.r) {x : TotalField g} :
    x ∈ rationalHull (T.openRing N k) (TotalField g) ↔ ∃ (m : ℕ) (F : BaseRing g), F ∈ modularRing g M ∧
      x * baseFieldMap g (T.ρ (T.ch k)) ^ m = baseElement g F := by
  have := T.isLocalization_openRing hN k
  have hch := T.algebraMap_classOf_ch_ne_zero k
  have hN' : (N : TotalField g) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  change _ ↔ ∃ (m : ℕ) (F : BaseRing g), F ∈ modularRing g M ∧
    x * algebraMap T.cone.coordRing (TotalField g) (T.cone.classOf (T.ch k)) ^ m = baseElement g F
  constructor
  · intro hx
    obtain ⟨n, b, hn, hb⟩ := (mem_rationalHull_iff _ _).1 hx
    obtain ⟨j, r, hr⟩ := IsLocalization.Away.surj (T.denominator N k) b
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hr' := congrArg (algebraMap (T.openRing N k) (TotalField g)) hr
    rw [map_mul, map_pow, algebraMap_openRing_apply, algebraMap_openRing_apply, algebraMap_denominator] at hr'
    obtain ⟨m', F, hF, hGF⟩ := T.exists_mul_pow_mem G k
    have hGF' := congrArg (baseFieldHom g) hGF
    rw [map_mul, map_pow, baseFieldHom_algebraMap, baseFieldHom_ρ, baseFieldHom_ρ] at hGF'
    have hn' : (n : TotalField g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    refine ⟨j + m', ((n : ℚ) * N ^ j)⁻¹ • F, Subalgebra.smul_mem _ hF _, ?_⟩
    rw [map_rat_smul, Rat.smul_def]
    push_cast
    field_simp
    linear_combination (↑N * algebraMap T.cone.coordRing (TotalField g) (T.cone.classOf (T.ch k))) ^ j *
      algebraMap T.cone.coordRing (TotalField g) (T.cone.classOf (T.ch k)) ^ m' * hb +
      algebraMap T.cone.coordRing (TotalField g) (T.cone.classOf (T.ch k)) ^ m' * hr' + hGF'
  · rintro ⟨m, F, hF, hx⟩
    obtain ⟨n, G, hn, hG⟩ := T.exists_ρ_eq F hF
    have hG' : algebraMap T.cone.coordRing (TotalField g) (T.cone.classOf G) = n * baseElement g F := by
      rw [algebraMap_classOf', hG, map_mul, map_natCast, baseFieldHom_algebraMap]
    have hn' : (n : TotalField g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    let dinv : T.openRing N k :=
      ⟨(algebraMap T.cone.coordRing (TotalField g) (T.denominator N k))⁻¹, Algebra.subset_adjoin rfl⟩
    have hmem : (n : TotalField g)⁻¹ * algebraMap (T.openRing N k) (TotalField g)
        (algebraMap _ _ (T.cone.classOf G) * ((N : T.openRing N k) * dinv) ^ m) ∈
          rationalHull (T.openRing N k) (TotalField g) :=
      mul_mem (Algebra.subset_adjoin ⟨n, rfl⟩) (Subalgebra.algebraMap_mem _ _)
    convert hmem using 1
    have hd : algebraMap (T.openRing N k) (TotalField g) dinv =
        ((N : TotalField g) * algebraMap T.cone.coordRing (TotalField g) (T.cone.classOf (T.ch k)))⁻¹ := by
      change (algebraMap T.cone.coordRing (TotalField g) (T.denominator N k))⁻¹ = _
      rw [algebraMap_denominator]
    rw [map_mul, map_pow, map_mul, map_natCast, hd, algebraMap_openRing_apply, hG']
    have hNa : (N : TotalField g) * ((N : TotalField g) *
        algebraMap T.cone.coordRing (TotalField g) (T.cone.classOf (T.ch k)))⁻¹ =
        (algebraMap T.cone.coordRing (TotalField g) (T.cone.classOf (T.ch k)))⁻¹ := by
      field_simp
    rw [hNa, ← hx, inv_pow]
    field_simp

theorem span_jacobian {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) :
    Ideal.span (Set.range fun f => algebraMap _ (T.openRing N k) (T.cone.classOf (T.cone.W f))) = ⊤ :=
  span_range_eq_top_of_algEquiv (T.awayEquiv hN k) _ (T.span_W N h k)

theorem formallySmooth_openRing {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) :
    Algebra.FormallySmooth ℤ (T.openRing N k) :=
  haveI := T.smooth N h k
  Algebra.FormallySmooth.of_equiv ((T.awayEquiv hN k).restrictScalars ℤ)

theorem nonempty_weakFrame {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) {f : T.cone.Φ}
    (hf : T.cone.W f ∉ T.cone.I) : Nonempty (Section.WeakFrame ℤ
      (fun s => algebraMap _ (T.openRing N k) (T.cone.classOf (X (.inl (T.eθ.symm (T.eΦ f s))))))
      (algebraMap _ (T.openRing N k) (T.cone.classOf (T.cone.W f)))) :=
  ⟨weakFrameMapEquiv ((T.awayEquiv hN k).restrictScalars ℤ) (T.weakFrame N h k f hf)
    (fun _ => (T.awayEquiv hN k).commutes _) ((T.awayEquiv hN k).commutes _)⟩

theorem scale_classOf {σ : TotalField g →+* TotalField g}
    (hσ : ∀ (d : ℕ) (F : BaseRing g), IsFormOfDegree d F → σ (baseElement g F) = 2 ^ d * baseElement g F)
    {d : ℕ} {G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ} (hG : G.IsWeightedHomogeneous T.cone.weight d) :
    σ (algebraMap _ (TotalField g) (T.cone.classOf G)) = 2 ^ d * algebraMap _ (TotalField g) (T.cone.classOf G) := by
  obtain ⟨e, P, Q, hQ, hP, hQf, hPQ⟩ := T.isFractionOfDegree G d hG
  have h1 := congrArg (baseFieldHom g) hPQ
  rw [map_mul, baseFieldHom_algebraMap, baseFieldHom_algebraMap] at h1
  have hQ' : baseElement g Q ≠ 0 := fun h0 => hQ (baseElement_injective (h0.trans (map_zero _).symm))
  have h2 := congrArg σ h1
  rw [map_mul, hσ _ _ hQf, hσ _ _ hP] at h2
  rw [algebraMap_classOf']
  have h3 : (σ (baseFieldHom g (T.ρ G)) - 2 ^ d * baseFieldHom g (T.ρ G)) * (2 ^ e * baseElement g Q) = 0 := by
    rw [pow_add] at h2
    linear_combination h2 - 2 ^ d * 2 ^ e * h1
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact sub_eq_zero.1 h4
  · exact absurd h4 (mul_ne_zero (pow_ne_zero _ two_ne_zero) hQ')

theorem exists_form_of_scale {σ : TotalField g →+* TotalField g}
    (hσ : ∀ (d : ℕ) (F : BaseRing g), IsFormOfDegree d F → σ (baseElement g F) = 2 ^ d * baseElement g F)
    {d : ℕ} {r : T.cone.coordRing}
    (hr : σ (algebraMap _ (TotalField g) r) = 2 ^ d * algebraMap _ (TotalField g) r) :
    ∃ G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, G.IsWeightedHomogeneous T.cone.weight d ∧ T.cone.classOf G = r := by
  obtain ⟨G₀, rfl⟩ := Ideal.Quotient.mk_surjective r
  set D := max (weightedTotalDegree T.cone.weight G₀) d
  have hsum : G₀ = ∑ m ∈ Finset.range (D + 1), weightedHomogeneousComponent T.cone.weight m G₀ := by
    conv_lhs => rw [← sum_weightedHomogeneousComponent T.cone.weight G₀]
    refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h'
    exact hm (weightedHomogeneousComponent_eq_zero _ _ (by omega))
  refine ⟨weightedHomogeneousComponent T.cone.weight d G₀,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, T.algebraMap_injective ?_⟩
  let y : ℕ → TotalField g := fun m =>
    algebraMap _ _ (T.cone.classOf (weightedHomogeneousComponent T.cone.weight m G₀))
  have hy : ∀ m, σ (y m) = 2 ^ m * y m := fun m =>
    T.scale_classOf hσ (weightedHomogeneousComponent_isWeightedHomogeneous _ _)
  have hx : algebraMap T.cone.coordRing (TotalField g) (Ideal.Quotient.mk T.cone.I G₀) =
      ∑ m ∈ Finset.range (D + 1), y m := by
    conv_lhs => rw [hsum]
    simp only [y, map_sum]
  have hdS : d ∈ Finset.range (D + 1) := Finset.mem_range.2 (by omega)
  have h0 := eq_zero_of_sum_eigen σ (Finset.range (D + 1))
    (fun m => y m - if m = d then algebraMap _ _ (Ideal.Quotient.mk T.cone.I G₀) else 0)
    (fun m _ => by
      split_ifs with hmd
      · subst hmd
        rw [map_sub, hy, hr]
        ring
      · simpa using hy m)
    (by simp [Finset.sum_sub_distrib, hdS, ← hx])
    d hdS
  simpa [sub_eq_zero] using h0

end ThetaCone

end AbcNumberFields.ThetaHeights
