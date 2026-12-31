module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaFamily.Defs
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.LevelRelations
public import Gln.AbcConjecture.NumberFields.Preliminaries.Projective.Charts

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃ AbcNumberFields.Projective

private theorem baseElement_eq (F : BaseRing g) :
    baseElement g F = algebraMap (TotalRing g) (TotalField g) (baseToTotal g F) := rfl

theorem familyDerivation_baseFieldMap (j : Fin g) (x : FractionRing (BaseRing g)) :
    familyDerivation j (baseFieldMap g x) = 0 := by
  have hb : ∀ F : BaseRing g,
      familyDerivation j (baseFieldMap g (algebraMap (BaseRing g) (FractionRing (BaseRing g)) F)) = 0 := by
    intro F
    rw [baseFieldMap, IsFractionRing.lift_algebraMap]
    change familyDerivation j (baseElement g F) = 0
    rw [baseElement_eq, familyDerivation_algebraMap, fibreDerivation_baseToTotal, map_zero]
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := BaseRing g) x
  rw [map_div₀, Derivation.leibniz_div, hb, hb]
  simp

private theorem levelRoot_pow {M : ℕ} (hM : 0 < M) : levelRoot M ^ (8 * M) = exp (2 * Real.pi * I / M) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [levelRoot, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem ThetaBase.exists_algebraMap_eq {M c : ℕ} {B : Type} [CommRing B] [Algebra B (TotalField g)] (hM : 0 < M)
    (T : ThetaBase g M c B) {x : ℂ} (hx : x ∈ cyclotomicIntegers M) :
    ∃ b : B, algebraMap B (TotalField g) b = algebraMap ℂ (TotalField g) x := by
  rw [cyclotomicIntegers] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨T.root ^ (8 * M), by rw [map_pow, T.algebraMap_root, ← map_pow, levelRoot_pow hM]⟩
  | algebraMap n => exact ⟨n, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨b, hb⟩, b', hb'⟩ := And.intro hx hy
    exact ⟨b + b', by rw [(algebraMap B (TotalField g)).map_add, (algebraMap ℂ (TotalField g)).map_add, hb, hb']⟩
  | mul x y _ _ hx hy =>
    obtain ⟨⟨b, hb⟩, b', hb'⟩ := And.intro hx hy
    exact ⟨b * b', by rw [(algebraMap B (TotalField g)).map_mul, (algebraMap ℂ (TotalField g)).map_mul, hb, hb']⟩

private abbrev Quad (g M : ℕ) :=
  Characteristic g M × Characteristic g M × Characteristic g M × Characteristic g M

private theorem mem_of_smul_mem {B V : Type} [CommRing B] [AddCommGroup V] [Module B V] {S : Submodule B V}
    {v : V} {s : Set B} (hs : Ideal.span s = ⊤) (h : ∀ β ∈ s, β • v ∈ S) : v ∈ S := by
  have hle : Ideal.span s ≤ S.comap (LinearMap.toSpanSingleton B V v) :=
    Ideal.span_le.2 fun β hβ => by simpa using h β hβ
  rw [hs] at hle
  simpa using hle (Submodule.mem_top : (1 : B) ∈ ⊤)

private theorem exists_sameParity_evenSum {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (a b c : Characteristic g M) :
    ∃ s : Characteristic g M, ∀ d, SameParity d s → EvenSum a b c d := by
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  refine ⟨(fun j => ⟨((a.1 j : ℕ) + b.1 j + c.1 j) % 2, by omega⟩,
    fun j => ⟨((a.2 j : ℕ) + b.2 j + c.2 j) % 2, by omega⟩), fun d hd j => ?_⟩
  have h1 : (d.1 j : ℕ) % 2 = ((a.1 j : ℕ) + b.1 j + c.1 j) % 2 % 2 := (hd j).1
  have h1' : (d.2 j : ℕ) % 2 = ((a.2 j : ℕ) + b.2 j + c.2 j) % 2 % 2 := (hd j).2
  constructor <;> rw [Nat.even_iff] <;> omega

private theorem ThetaBase.mem_of_evenSum {M c₀ : ℕ} {B V : Type} [CommRing B] [Algebra B (TotalField g)]
    [AddCommGroup V] [Module B V] (hM : 0 < M) (h2 : 2 ∣ M) (T : ThetaBase g M c₀ B) {S : Submodule B V}
    {v : V} (a b : Characteristic g M) (n : ℕ)
    (h : ∀ c d, EvenSum a b c d → ((2 : B) ^ n * T.null c * T.null d) • v ∈ S) : v ∈ S := by
  refine mem_of_smul_mem (T.span_null a) ?_
  rintro _ ⟨c, -, rfl⟩
  obtain ⟨s, hs⟩ := exists_sameParity_evenSum hM h2 a b c
  refine mem_of_smul_mem (T.span_null s) ?_
  rintro _ ⟨d, hd, rfl⟩
  rw [smul_smul, ← Submodule.smul_mem_iff_of_isUnit S (T.isUnit_two.pow n), smul_smul]
  convert h c d (hs d hd) using 2
  ring

private theorem ThetaBase.familyDerivation_algebraMap {M c : ℕ} {B : Type} [CommRing B]
    [Algebra B (TotalField g)] (T : ThetaBase g M c B) (j : Fin g) (b : B) :
    familyDerivation j (algebraMap B (TotalField g) b) = 0 := by
  obtain ⟨x, hx⟩ := RingHom.mem_range.1 (T.mem_range b)
  rw [← hx, familyDerivation_baseFieldMap]

private def ThetaBase.derivation {M c : ℕ} {B : Type} [CommRing B] [Algebra B (TotalField g)]
    (T : ThetaBase g M c B) (j : Fin g) : Derivation B (TotalField g) (TotalField g) :=
  Derivation.mk'
    { toFun := familyDerivation j
      map_add' := (familyDerivation j).map_add
      map_smul' := fun b f => by
        simp only [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz, T.familyDerivation_algebraMap,
          mul_zero, add_zero, Algebra.algebraMap_self_apply] }
    fun f f' => (familyDerivation j).leibniz f f'

private theorem ThetaBase.derivation_apply {M c : ℕ} {B : Type} [CommRing B] [Algebra B (TotalField g)]
    (T : ThetaBase g M c B) (j : Fin g) (f : TotalField g) : T.derivation j f = familyDerivation j f := rfl

private theorem familyDerivation_thetaCoordinate (M : ℕ) (j : Fin g) (a : Characteristic g M) :
    familyDerivation j (algebraMap (TotalRing g) (TotalField g) (thetaCoordinate M a)) =
      algebraMap (TotalRing g) (TotalField g) (fibreScale g * totalMoment {j} M 1 a) := by
  rw [familyDerivation_algebraMap, thetaCoordinate, Derivation.leibniz,
    fibreDerivation_fibreScale, fibreDerivation_totalMoment, smul_zero, add_zero, smul_eq_mul, Multiset.cons_zero]

private def twiceTheta (M : ℕ) (b : Characteristic g M) : TotalField g :=
  algebraMap (TotalRing g) (TotalField g) (fibreScale g ^ 4 * totalMoment 0 M 2 b)

private theorem totalRing_ext {f f' : TotalRing g} (h : ∀ x, smoothRing.value x f = smoothRing.value x f') :
    f = f' := Subtype.ext (funext h)

private theorem value_totalMoment (x : totalOpen g) (s : Multiset (Fin g)) (M : ℕ) (r : ℂ)
    (c : Characteristic g M) : smoothRing.value x (totalMoment s M r c) =
      levelMoment s M (baseMatrix fun t => x.1 (.inl t)) (r • fun j => x.1 (.inr (some j))) c := rfl

private theorem value_fibreScale (x : totalOpen g) : smoothRing.value x (fibreScale g) = x.1 (.inr none) := rfl

private theorem value_baseToTotal_baseScale (x : totalOpen g) :
    smoothRing.value x (baseToTotal g (baseScale g)) = x.1 (.inl none) := rfl

private theorem value_baseToTotal_nullMoment (x : totalOpen g) (s : Multiset (Fin g)) (M : ℕ)
    (c : Characteristic g M) : smoothRing.value x (baseToTotal g (nullMoment s M c)) =
      levelMoment s M (baseMatrix fun t => x.1 (.inl t)) 0 c := rfl

private theorem wronskian_field {M : ℕ} {a b c d : Characteristic g M} (l : Quad g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ (z : Fin g → ℂ) (j : Fin g),
      (2 : ℂ) ^ g * levelMoment 0 M τ 0 c * levelMoment 0 M τ 0 d *
          (levelMoment 0 M τ z b * levelMoment {j} M τ z a - levelMoment 0 M τ z a * levelMoment {j} M τ z b) =
        ∑ x : Quad g M, l x * levelMoment 0 M τ z x.1 * levelMoment 0 M τ z x.2.1 *
          levelMoment 0 M τ 0 x.2.2.1 * levelMoment {j} M τ 0 x.2.2.2) (j : Fin g) :
    (2 : TotalField g) ^ g * baseElement g (thetaNull M c) * baseElement g (thetaNull M d) *
        (familyCoordinate M b * familyDerivation j (familyCoordinate M a) -
          familyCoordinate M a * familyDerivation j (familyCoordinate M b)) =
      ∑ x : Quad g M, algebraMap ℂ (TotalField g) (l x) * familyCoordinate M x.1 * familyCoordinate M x.2.1 *
        baseElement g (thetaNull M x.2.2.1) * familyCovector M x.2.2.2 j := by
  have hA :
      (2 : TotalRing g) ^ g * baseToTotal g (thetaNull M c) * baseToTotal g (thetaNull M d) *
          (thetaCoordinate M b * (fibreScale g * totalMoment {j} M 1 a) -
            thetaCoordinate M a * (fibreScale g * totalMoment {j} M 1 b)) =
        ∑ x : Quad g M, algebraMap ℂ (TotalRing g) (l x) * thetaCoordinate M x.1 * thetaCoordinate M x.2.1 *
          baseToTotal g (thetaNull M x.2.2.1) * baseToTotal g (baseScale g * nullMoment {j} M x.2.2.2) := by
    refine totalRing_ext fun x => ?_
    have h := congrArg (fun t => x.1 (.inr none) ^ 2 * x.1 (.inl none) ^ 2 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))) j)
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      thetaCoordinate, thetaNull, value_totalMoment, value_fibreScale, value_baseToTotal_baseScale,
      value_baseToTotal_nullMoment, one_smul]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (TotalRing g) (TotalField g)) hA
  simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (TotalRing g) (TotalField g)] at h
  simp only [familyCoordinate, familyDerivation_thetaCoordinate, familyCovector, baseElement_eq, map_mul]
  linear_combination h

private theorem gradient_field {M : ℕ} {e b c d : Characteristic g M} (l : Quad g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ (z : Fin g → ℂ) (j : Fin g),
      (2 : ℂ) ^ (g + 1) * levelMoment {j} M τ 0 e * levelMoment 0 M τ ((2 : ℂ) • z) b *
          levelMoment 0 M τ 0 c * levelMoment 0 M τ 0 d =
        ∑ x : Quad g M, l x * levelMoment 0 M τ z x.1 * levelMoment 0 M τ z x.2.1 *
          (levelMoment 0 M τ z x.2.2.2 * levelMoment {j} M τ z x.2.2.1 -
            levelMoment 0 M τ z x.2.2.1 * levelMoment {j} M τ z x.2.2.2)) (j : Fin g) :
    (2 : TotalField g) ^ (g + 1) * familyCovector M e j * twiceTheta M b * baseElement g (thetaNull M c) *
        baseElement g (thetaNull M d) =
      baseElement g (baseScale g) ^ 3 * ∑ x : Quad g M, algebraMap ℂ (TotalField g) (l x) *
        familyCoordinate M x.1 * familyCoordinate M x.2.1 *
        (familyCoordinate M x.2.2.2 * familyDerivation j (familyCoordinate M x.2.2.1) -
          familyCoordinate M x.2.2.1 * familyDerivation j (familyCoordinate M x.2.2.2)) := by
  have hA :
      (2 : TotalRing g) ^ (g + 1) * baseToTotal g (baseScale g * nullMoment {j} M e) *
          (fibreScale g ^ 4 * totalMoment 0 M 2 b) * baseToTotal g (thetaNull M c) *
          baseToTotal g (thetaNull M d) =
        baseToTotal g (baseScale g) ^ 3 * ∑ x : Quad g M, algebraMap ℂ (TotalRing g) (l x) *
          thetaCoordinate M x.1 * thetaCoordinate M x.2.1 *
          (thetaCoordinate M x.2.2.2 * (fibreScale g * totalMoment {j} M 1 x.2.2.1) -
            thetaCoordinate M x.2.2.1 * (fibreScale g * totalMoment {j} M 1 x.2.2.2)) := by
    refine totalRing_ext fun x => ?_
    have h := congrArg (fun t => x.1 (.inl none) ^ 3 * x.1 (.inr none) ^ 4 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))) j)
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      thetaCoordinate, thetaNull, value_totalMoment, value_fibreScale, value_baseToTotal_baseScale,
      value_baseToTotal_nullMoment, one_smul, Finset.mul_sum]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (TotalRing g) (TotalField g)) hA
  simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (TotalRing g) (TotalField g)] at h
  simp only [familyCoordinate, familyDerivation_thetaCoordinate, familyCovector, twiceTheta, baseElement_eq,
    map_mul, map_pow]
  linear_combination h

private theorem pow_four_field {M : ℕ} {c : Characteristic g M} (l : Quad g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ z : Fin g → ℂ,
      (2 : ℂ) ^ g * levelMoment 0 M τ z c ^ 4 =
        ∑ x : Quad g M, l x * levelMoment 0 M τ ((2 : ℂ) • z) x.1 * levelMoment 0 M τ 0 x.2.1 *
          levelMoment 0 M τ 0 x.2.2.1 * levelMoment 0 M τ 0 x.2.2.2) :
    baseElement g (baseScale g) ^ 3 * ((2 : TotalField g) ^ g * familyCoordinate M c ^ 4) =
      ∑ x : Quad g M, algebraMap ℂ (TotalField g) (l x) * twiceTheta M x.1 * baseElement g (thetaNull M x.2.1) *
        baseElement g (thetaNull M x.2.2.1) * baseElement g (thetaNull M x.2.2.2) := by
  have hA :
      baseToTotal g (baseScale g) ^ 3 * ((2 : TotalRing g) ^ g * thetaCoordinate M c ^ 4) =
        ∑ x : Quad g M, algebraMap ℂ (TotalRing g) (l x) * (fibreScale g ^ 4 * totalMoment 0 M 2 x.1) *
          baseToTotal g (thetaNull M x.2.1) * baseToTotal g (thetaNull M x.2.2.1) *
          baseToTotal g (thetaNull M x.2.2.2) := by
    refine totalRing_ext fun x => ?_
    have h := congrArg (fun t => x.1 (.inl none) ^ 3 * x.1 (.inr none) ^ 4 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))))
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      thetaCoordinate, thetaNull, value_totalMoment, value_fibreScale, value_baseToTotal_baseScale,
      value_baseToTotal_nullMoment, one_smul]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (TotalRing g) (TotalField g)) hA
  simp only [map_mul, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (TotalRing g) (TotalField g)] at h
  simp only [familyCoordinate, twiceTheta, baseElement_eq, map_mul, map_pow]
  linear_combination h

private theorem baseElement_baseScale_ne_zero : baseElement g (baseScale g) ≠ 0 := fun h => by
  obtain ⟨t, ht⟩ := nonempty_setOf_siegel (g := g)
  exact one_ne_zero (congrArg (fun f : BaseRing g => f.1 ⟨fun o => o.elim 1 t, ht⟩)
    (baseElement_injective (h.trans (baseElement g).map_zero.symm)) : (1 : ℂ) = 0)

private theorem ThetaBase.wronskian_mem {M c : ℕ} {B : Type} [CommRing B] [Algebra B (TotalField g)] (hM : 0 < M)
    (h2 : 2 ∣ M) (T : ThetaBase g M c B) (a b : Characteristic g M) :
    (fun j : Fin g => familyCoordinate M b * T.derivation j (familyCoordinate M a) -
      familyCoordinate M a * T.derivation j (familyCoordinate M b)) ∈
        Submodule.span B {v : Fin g → TotalField g | ∃ w ∈ piece B (familyCoordinate (g := g) M) 2, ∃ e,
          v = w • familyCovector M e} := by
  refine T.mem_of_evenSum hM h2 a b g fun c₁ d hcd => ?_
  obtain ⟨l, hl, hrel⟩ := exists_wronskian_eq_sum_gradient hM h2 hcd
  choose β hβ using fun x => T.exists_algebraMap_eq hM (hl x)
  have key : ((2 : B) ^ g * T.null c₁ * T.null d) • (fun j => familyCoordinate M b *
      T.derivation j (familyCoordinate M a) - familyCoordinate M a * T.derivation j (familyCoordinate M b)) =
      ∑ x : Quad g M, (β x * T.null x.2.2.1) •
        ((familyCoordinate M x.1 * familyCoordinate M x.2.1) • familyCovector M x.2.2.2) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.algebraMap_null, hβ, ThetaBase.derivation_apply]
    exact (wronskian_field l hrel j).trans (Finset.sum_congr rfl fun x _ => by ring)
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, mul_mem_piece (mem_piece_one _ x.1) (mem_piece_one _ x.2.1), x.2.2.2, rfl⟩)

private theorem ThetaBase.twiceTheta_mem {M c : ℕ} {B : Type} [CommRing B] [Algebra B (TotalField g)]
    (hM : 0 < M) (h2 : 2 ∣ M) (T : ThetaBase g M c B) (b e : Characteristic g M) :
    (twiceTheta M b / baseElement g (baseScale g) ^ 3) • familyCovector M e ∈
      Submodule.span B {v : Fin g → TotalField g | ∃ w ∈ piece B (familyCoordinate (g := g) M) 2, ∃ a b,
        v = w • fun j : Fin g =>
        familyCoordinate M b * T.derivation j (familyCoordinate M a) -
          familyCoordinate M a * T.derivation j (familyCoordinate M b)} := by
  refine T.mem_of_evenSum hM h2 e b (g + 1) fun c₁ d hcd => ?_
  obtain ⟨l, hl, hrel⟩ := exists_gradient_eq_sum_wronskian hM h2 hcd
  choose β hβ using fun x => T.exists_algebraMap_eq hM (hl x)
  have hκ := pow_ne_zero 3 (baseElement_baseScale_ne_zero (g := g))
  have key : ((2 : B) ^ (g + 1) * T.null c₁ * T.null d) •
      ((twiceTheta M b / baseElement g (baseScale g) ^ 3) • familyCovector M e) =
      ∑ x : Quad g M, β x • ((familyCoordinate M x.1 * familyCoordinate M x.2.1) • fun j =>
        familyCoordinate M x.2.2.2 * T.derivation j (familyCoordinate M x.2.2.1) -
          familyCoordinate M x.2.2.1 * T.derivation j (familyCoordinate M x.2.2.2)) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.algebraMap_null, hβ, ThetaBase.derivation_apply]
    calc _ = (2 : TotalField g) ^ (g + 1) * familyCovector M e j * twiceTheta M b *
          baseElement g (thetaNull M c₁) * baseElement g (thetaNull M d) / baseElement g (baseScale g) ^ 3 := by
          ring
      _ = baseElement g (baseScale g) ^ 3 * (∑ x : Quad g M, algebraMap ℂ (TotalField g) (l x) *
          familyCoordinate M x.1 * familyCoordinate M x.2.1 *
          (familyCoordinate M x.2.2.2 * familyDerivation j (familyCoordinate M x.2.2.1) -
            familyCoordinate M x.2.2.1 * familyDerivation j (familyCoordinate M x.2.2.2))) /
            baseElement g (baseScale g) ^ 3 := by rw [gradient_field l hrel j]
      _ = _ := by
          rw [mul_div_cancel_left₀ _ hκ]
          exact Finset.sum_congr rfl fun x _ => by ring
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, mul_mem_piece (mem_piece_one _ x.1) (mem_piece_one _ x.2.1), x.2.2.1, x.2.2.2, rfl⟩)

private theorem ThetaBase.gradient_mem {M c : ℕ} {B : Type} [CommRing B] [Algebra B (TotalField g)]
    (hM : 0 < M) (h2 : 2 ∣ M) (T : ThetaBase g M c B) (c₁ e : Characteristic g M) :
    familyCoordinate M c₁ ^ 4 • familyCovector M e ∈
      Submodule.span B {v : Fin g → TotalField g | ∃ w ∈ piece B (familyCoordinate (g := g) M) 2, ∃ a b,
        v = w • fun j : Fin g =>
        familyCoordinate M b * T.derivation j (familyCoordinate M a) -
          familyCoordinate M a * T.derivation j (familyCoordinate M b)} := by
  obtain ⟨l, hl, hrel⟩ := exists_pow_four_eq_sum hM h2 c₁
  choose β hβ using fun x => T.exists_algebraMap_eq hM (hl x)
  have hκ := pow_ne_zero 3 (baseElement_baseScale_ne_zero (g := g))
  rw [← Submodule.smul_mem_iff_of_isUnit _ (T.isUnit_two.pow g)]
  have key : (2 : B) ^ g • (familyCoordinate M c₁ ^ 4 • familyCovector M e) =
      ∑ x : Quad g M, (β x * T.null x.2.1 * T.null x.2.2.1 * T.null x.2.2.2) •
        ((twiceTheta M x.1 / baseElement g (baseScale g) ^ 3) • familyCovector M e) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.algebraMap_null, hβ]
    calc _ = baseElement g (baseScale g) ^ 3 * ((2 : TotalField g) ^ g * familyCoordinate M c₁ ^ 4) /
          baseElement g (baseScale g) ^ 3 * familyCovector M e j := by
          rw [mul_div_cancel_left₀ _ hκ]
          ring
      _ = _ := by
          rw [pow_four_field l hrel, Finset.sum_div, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (T.twiceTheta_mem hM h2 x.1 e)

private theorem ThetaBase.algebraMap_minor_eq {M c : ℕ} {B : Type} [CommRing B] [Algebra B (TotalField g)]
    (T : ThetaBase g M c B) (E : Fin g → Characteristic g M) :
    algebraMap B (TotalField g) (T.minor E) =
      familyVolume g c * (Matrix.of fun i j => familyCovector M (E i) j).det := by
  have hm : (Matrix.of fun i j => familyCovector M (E i) j) =
      (baseElement g).mapMatrix (baseScale g • Matrix.of fun i j => nullMoment {j} M (E i)) := by
    ext i j
    rfl
  rw [T.algebraMap_minor, familyVolume, gradientForm, hm, ← AlgHom.map_det, det_smul, Fintype.card_fin, mul_assoc,
    ← map_mul]
  congr 2
  ring

theorem ThetaBase.exists_parallelism {M c : ℕ} {B : Type} [CommRing B] [Algebra B (TotalField g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : ThetaBase g M c B) : ∃ P : Parallelism B (Characteristic g M) g (familyCoordinate M),
      (∀ j f, P.deriv j f = familyDerivation j f) ∧ P.covector = familyCovector M ∧
        P.volume = familyVolume g c ∧ P.minor = T.minor :=
  ⟨{ deriv := T.derivation
     covector := familyCovector M
     volume := familyVolume g c
     minor := T.minor
     algebraMap_minor := T.algebraMap_minor_eq
     span_minor := T.span_minor
     wronskian := T.wronskian_mem hM h2
     gradient := T.gradient_mem hM h2 }, fun _ _ => rfl, rfl, rfl, rfl⟩

end AbcNumberFields.ThetaHeights
