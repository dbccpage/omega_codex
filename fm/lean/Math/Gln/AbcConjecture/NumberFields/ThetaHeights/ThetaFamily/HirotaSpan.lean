module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaFamily.Parallelism
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.LevelRelationsOrderTwo

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃ AbcNumberFields.Projective

section Lift

variable {M : ℕ}

def totalHorizontal (t : BaseIndex g) : Derivation ℂ (TotalField g) (TotalField g) :=
  (exists_derivation_extend (nonZeroDivisors (TotalRing g)) (horizontalDerivation t)).choose

@[simp]
theorem totalHorizontal_algebraMap (t : BaseIndex g) (F : TotalRing g) :
    totalHorizontal t (algebraMap (TotalRing g) (TotalField g) F) =
      algebraMap (TotalRing g) (TotalField g) (horizontalDerivation t F) :=
  (exists_derivation_extend (nonZeroDivisors (TotalRing g)) (horizontalDerivation t)).choose_spec F

theorem baseElement_eq_algebraMap (F : BaseRing g) :
    baseElement g F = algebraMap (TotalRing g) (TotalField g) (baseToTotal g F) := rfl

theorem familyDerivation_baseElement (j : Fin g) (F : BaseRing g) : familyDerivation j (baseElement g F) = 0 := by
  rw [baseElement_eq_algebraMap, familyDerivation_algebraMap, fibreDerivation_baseToTotal, map_zero]

theorem totalHorizontal_baseElement (t : BaseIndex g) (F : BaseRing g) :
    totalHorizontal t (baseElement g F) =
      baseElement g (smoothRing.derivation (baseOpen g) (Pi.single t 1) F) := by
  rw [baseElement_eq_algebraMap, totalHorizontal_algebraMap, horizontalDerivation_baseToTotal]
  rfl

def fieldScale (g : ℕ) : TotalField g := baseElement g (baseScale g)

def fieldTwoPiI (g : ℕ) : TotalField g := algebraMap ℂ (TotalField g) (2 * Real.pi * I)

def fieldNull (s : Multiset (Fin g)) (M : ℕ) (e : Characteristic g M) : TotalField g :=
  baseElement g (nullMoment s M e)

theorem baseElement_thetaNull (e : Characteristic g M) :
    baseElement g (thetaNull M e) = fieldScale g * fieldNull 0 M e := by
  rw [thetaNull, map_mul]
  rfl

theorem fieldScale_ne_zero : fieldScale g ≠ 0 := by
  refine (map_ne_zero_iff (baseElement g) baseElement_injective).2 fun h => ?_
  obtain ⟨t, ht⟩ := nonempty_setOf_siegel (g := g)
  obtain ⟨x, -, hx⟩ := exists_baseOpen (τ := siegelMatrix t) ht 1
  have h1 : smoothRing.value x (baseScale g) = 1 := hx
  rw [h, map_zero] at h1
  exact zero_ne_one h1

def fibreMoment (s : Multiset (Fin g)) (M : ℕ) (e : Characteristic g M) : TotalRing g :=
  fibreScale g * totalMoment s M 1 e

def familyMoment (s : Multiset (Fin g)) (M : ℕ) (e : Characteristic g M) : TotalField g :=
  algebraMap (TotalRing g) (TotalField g) (fibreMoment s M e)

theorem familyCoordinate_eq (e : Characteristic g M) : familyCoordinate M e = familyMoment 0 M e := rfl

theorem familyMoment_ne_zero (e : Characteristic g M) : familyMoment 0 M e ≠ 0 :=
  familyCoordinate_ne_zero M e

theorem familyDerivation_familyMoment (j : Fin g) (s : Multiset (Fin g)) (e : Characteristic g M) :
    familyDerivation j (familyMoment s M e) = familyMoment (j ::ₘ s) M e := by
  rw [familyMoment, familyDerivation_algebraMap, fibreMoment, Derivation.leibniz, fibreDerivation_fibreScale,
    fibreDerivation_totalMoment, smul_zero, add_zero, smul_eq_mul]
  rfl

theorem totalHorizontal_none_familyMoment (s : Multiset (Fin g)) (e : Characteristic g M) :
    totalHorizontal none (familyMoment s M e) = 0 := by
  rw [familyMoment, totalHorizontal_algebraMap, fibreMoment, Derivation.leibniz, horizontalDerivation_fibreScale,
    horizontalDerivation_none_totalMoment, smul_zero, smul_zero, add_zero, map_zero]

theorem totalHorizontal_some_familyMoment (p : SiegelIndex g) (s : Multiset (Fin g)) (e : Characteristic g M) :
    totalHorizontal (some p) (familyMoment s M e) = fieldTwoPiI g * familyMoment (p.1.1 ::ₘ p.1.2 ::ₘ s) M e := by
  have h : horizontalDerivation (some p) (fibreMoment s M e) =
      algebraMap ℂ (TotalRing g) (2 * Real.pi * I) * fibreMoment (p.1.1 ::ₘ p.1.2 ::ₘ s) M e := by
    rw [fibreMoment, fibreMoment, Derivation.leibniz, horizontalDerivation_fibreScale,
      horizontalDerivation_some_totalMoment, smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]
    ring
  rw [familyMoment, totalHorizontal_algebraMap, h, map_mul, ← IsScalarTower.algebraMap_apply]
  rfl

private theorem smoothRing_ext {ι : Type} [Fintype ι] {U : TopologicalSpace.Opens (ι → ℂ)} {F G : smoothRing U}
    (h : ∀ x, smoothRing.value x F = smoothRing.value x G) : F = G :=
  Subtype.ext (funext h)

private theorem value_fibreMoment (s : Multiset (Fin g)) (e : Characteristic g M) (x : totalOpen g) :
    smoothRing.value x (fibreMoment s M e) = x.1 (.inr none) *
      levelMoment s M (baseMatrix fun t => x.1 (.inl t)) ((1 : ℂ) • fun j => x.1 (.inr (some j))) e := rfl

private theorem value_baseToTotal_nullMoment (s : Multiset (Fin g)) (e : Characteristic g M) (x : totalOpen g) :
    smoothRing.value x (baseToTotal g (nullMoment s M e)) =
      levelMoment s M (baseMatrix fun t => x.1 (.inl t)) 0 e := by
  rw [← totalMoment_zero]
  show levelMoment s M _ ((0 : ℂ) • fun j => x.1 (.inr (some j))) e = _
  rw [zero_smul]

private theorem value_nullMoment (s : Multiset (Fin g)) (e : Characteristic g M) (x : baseOpen g) :
    smoothRing.value x (nullMoment s M e) = levelMoment s M (baseMatrix x.1) 0 e := rfl

abbrev RiemannQuad (g M : ℕ) := Characteristic g M × Characteristic g M × Characteristic g M × Characteristic g M

def hirotaForm (j k : Fin g) (a b : Characteristic g M) : TotalField g :=
  familyMoment {j, k} M a * familyMoment 0 M b + familyMoment 0 M a * familyMoment {j, k} M b -
    familyMoment {j} M a * familyMoment {k} M b - familyMoment {k} M a * familyMoment {j} M b

theorem exists_hirota_familyMoment (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : Characteristic g M}
    (h : EvenSum a b c d) :
    ∃ l : RiemannQuad g M → ℂ, (∀ x, l x ∈ cyclotomicIntegers M) ∧
      (2 : TotalField g) ^ g * fieldNull 0 M c * fieldNull 0 M d * (familyMoment 0 M a * familyMoment 0 M b) =
        ∑ x, algebraMap ℂ (TotalField g) (l x) * familyMoment 0 M x.1 * familyMoment 0 M x.2.1 *
          (fieldNull 0 M x.2.2.1 * fieldNull 0 M x.2.2.2) ∧
      ∀ j k : Fin g, (2 : TotalField g) ^ g * fieldNull 0 M c * fieldNull 0 M d * hirotaForm j k a b =
        ∑ x, algebraMap ℂ (TotalField g) (l x) * familyMoment 0 M x.1 * familyMoment 0 M x.2.1 *
          (fieldNull {j, k} M x.2.2.1 * fieldNull 0 M x.2.2.2 + fieldNull 0 M x.2.2.1 * fieldNull {j, k} M x.2.2.2 +
            fieldNull {j} M x.2.2.1 * fieldNull {k} M x.2.2.2 + fieldNull {k} M x.2.2.1 * fieldNull {j} M x.2.2.2) := by
  obtain ⟨l, hl, H⟩ := exists_hirota_eq_sum hM h2 h
  refine ⟨l, hl, ?_, fun j k => ?_⟩
  · have key : (2 : TotalRing g) ^ g * baseToTotal g (nullMoment 0 M c) * baseToTotal g (nullMoment 0 M d) *
        (fibreMoment 0 M a * fibreMoment 0 M b) =
        ∑ x, algebraMap ℂ (TotalRing g) (l x) * fibreMoment 0 M x.1 * fibreMoment 0 M x.2.1 *
          (baseToTotal g (nullMoment 0 M x.2.2.1) * baseToTotal g (nullMoment 0 M x.2.2.2)) := by
      refine smoothRing_ext fun x => ?_
      have hx : Siegel (baseMatrix fun t => x.1 (.inl t)) := x.2
      have H0 := congrArg (x.1 (.inr none) ^ 2 * ·)
        (H _ hx ((1 : ℂ) • fun j => x.1 (.inr (some j)))).1
      simp only [Finset.mul_sum] at H0
      simp only [map_mul, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply, value_fibreMoment,
        value_baseToTotal_nullMoment]
      convert H0 using 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    have := congrArg (algebraMap (TotalRing g) (TotalField g)) key
    simp only [map_mul, map_sum, map_pow, map_ofNat, ← IsScalarTower.algebraMap_apply] at this
    exact this
  · have key : (2 : TotalRing g) ^ g * baseToTotal g (nullMoment 0 M c) * baseToTotal g (nullMoment 0 M d) *
        (fibreMoment {j, k} M a * fibreMoment 0 M b + fibreMoment 0 M a * fibreMoment {j, k} M b -
          fibreMoment {j} M a * fibreMoment {k} M b - fibreMoment {k} M a * fibreMoment {j} M b) =
        ∑ x, algebraMap ℂ (TotalRing g) (l x) * fibreMoment 0 M x.1 * fibreMoment 0 M x.2.1 *
          (baseToTotal g (nullMoment {j, k} M x.2.2.1) * baseToTotal g (nullMoment 0 M x.2.2.2) +
            baseToTotal g (nullMoment 0 M x.2.2.1) * baseToTotal g (nullMoment {j, k} M x.2.2.2) +
            baseToTotal g (nullMoment {j} M x.2.2.1) * baseToTotal g (nullMoment {k} M x.2.2.2) +
            baseToTotal g (nullMoment {k} M x.2.2.1) * baseToTotal g (nullMoment {j} M x.2.2.2)) := by
      refine smoothRing_ext fun x => ?_
      have hx : Siegel (baseMatrix fun t => x.1 (.inl t)) := x.2
      have H2 := congrArg (x.1 (.inr none) ^ 2 * ·)
        ((H _ hx ((1 : ℂ) • fun j => x.1 (.inr (some j)))).2 j k)
      simp only [Finset.mul_sum] at H2
      simp only [map_mul, map_sum, map_pow, map_ofNat, map_add, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply,
        value_fibreMoment, value_baseToTotal_nullMoment]
      convert H2 using 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    have := congrArg (algebraMap (TotalRing g) (TotalField g)) key
    simp only [map_mul, map_sum, map_pow, map_ofNat, map_add, map_sub, ← IsScalarTower.algebraMap_apply] at this
    exact this

theorem exists_gradient_fieldNull (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : Characteristic g M}
    (h : EvenSum a b c d) :
    ∃ l : RiemannQuad g M → ℂ, (∀ x, l x ∈ cyclotomicIntegers M) ∧
      ∑ x, algebraMap ℂ (TotalField g) (l x) * fieldNull 0 M x.1 * fieldNull 0 M x.2.1 * fieldNull 0 M x.2.2.1 *
        fieldNull 0 M x.2.2.2 = 0 ∧
      ∀ j k : Fin g, (2 : TotalField g) ^ g * fieldNull 0 M c * fieldNull 0 M d *
          (fieldNull {j} M a * fieldNull {k} M b + fieldNull {k} M a * fieldNull {j} M b) =
        ∑ x, algebraMap ℂ (TotalField g) (l x) * fieldNull 0 M x.1 * fieldNull 0 M x.2.1 * fieldNull 0 M x.2.2.1 *
          fieldNull {j, k} M x.2.2.2 := by
  obtain ⟨l, hl, H⟩ := exists_gradient_mul_gradient_eq_sum hM h2 h
  refine ⟨l, hl, ?_, fun j k => ?_⟩
  · have key : ∑ x, algebraMap ℂ (BaseRing g) (l x) * nullMoment 0 M x.1 * nullMoment 0 M x.2.1 *
        nullMoment 0 M x.2.2.1 * nullMoment 0 M x.2.2.2 = 0 := by
      refine smoothRing_ext fun x => ?_
      simp only [map_mul, map_sum, map_zero, AlgHom.commutes, Algebra.algebraMap_self_apply, value_nullMoment]
      exact (H _ x.2).1
    have := congrArg (baseElement g) key
    simp only [map_mul, map_sum, map_zero, AlgHom.commutes] at this
    exact this
  · have key : (2 : BaseRing g) ^ g * nullMoment 0 M c * nullMoment 0 M d *
        (nullMoment {j} M a * nullMoment {k} M b + nullMoment {k} M a * nullMoment {j} M b) =
        ∑ x, algebraMap ℂ (BaseRing g) (l x) * nullMoment 0 M x.1 * nullMoment 0 M x.2.1 *
          nullMoment 0 M x.2.2.1 * nullMoment {j, k} M x.2.2.2 := by
      refine smoothRing_ext fun x => ?_
      simp only [map_mul, map_sum, map_add, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
        value_nullMoment]
      exact (H _ x.2).2 j k
    have := congrArg (baseElement g) key
    simp only [map_mul, map_sum, map_add, map_pow, map_ofNat, AlgHom.commutes] at this
    exact this

def nullGradient (M : ℕ) (e : Characteristic g M) (t : BaseIndex g) : TotalField g :=
  baseElement g (smoothRing.derivation (baseOpen g) (Pi.single t 1) (thetaNull M e))

@[simp]
theorem nullGradient_none (e : Characteristic g M) : nullGradient M e none = fieldNull 0 M e := by
  rw [nullGradient, thetaNull, Derivation.leibniz, derivation_baseScale, derivation_none_nullMoment, ite_eq_left rfl,
    smul_zero, zero_add, smul_eq_mul, mul_one]
  rfl

@[simp]
theorem nullGradient_some (e : Characteristic g M) (p : SiegelIndex g) :
    nullGradient M e (some p) = fieldTwoPiI g * fieldScale g * fieldNull {p.1.1, p.1.2} M e := by
  rw [nullGradient, thetaNull, Derivation.leibniz, derivation_baseScale, derivation_some_nullMoment,
    ite_eq_right (Option.some_ne_none p), smul_zero, add_zero, smul_eq_mul, map_mul, map_smul, Algebra.smul_def]
  simp only [fieldTwoPiI, fieldScale, fieldNull]
  rw [show (p.1.1 ::ₘ p.1.2 ::ₘ 0 : Multiset (Fin g)) = {p.1.1, p.1.2} from rfl]
  ring

def hirotaVector (M : ℕ) (a b : Characteristic g M) (t : BaseIndex g) : TotalField g :=
  t.elim (2 * familyMoment 0 M a * familyMoment 0 M b) fun p =>
    fieldTwoPiI g * fieldScale g * hirotaForm p.1.1 p.1.2 a b

def gradientVector (M : ℕ) (a b : Characteristic g M) (t : BaseIndex g) : TotalField g :=
  t.elim 0 fun p => fieldTwoPiI g * fieldScale g *
    (fieldNull {p.1.1} M a * fieldNull {p.1.2} M b + fieldNull {p.1.2} M a * fieldNull {p.1.1} M b)

variable {B : Type} [CommRing B] [Algebra B (TotalField g)]

variable (B M) in
def gradientSpan : Submodule B (BaseIndex g → TotalField g) := Submodule.span B (Set.range (nullGradient M))

variable (B M) in
def coordinateSpan : Submodule B (BaseIndex g → TotalField g) :=
  Submodule.span B {v | ∃ a b : Characteristic g M, ∃ w ∈ gradientSpan M B,
    v = (familyMoment 0 M a * familyMoment 0 M b) • w}

theorem evenSum_of_sameParity {r e a b : Characteristic g M} (ha : SameParity a r) (hb : SameParity b e) :
    EvenSum r e a b := by
  intro j
  obtain ⟨h1, h2⟩ := ha j
  obtain ⟨h3, h4⟩ := hb j
  constructor <;> rw [Nat.even_iff] <;> omega

theorem ThetaBase.mem_of_forall_smul_mem {c : ℕ} {V : Type} [AddCommGroup V] [Module B V]
    (T : ThetaBase g M c B) {N : Submodule B V} {v : V} (r e : Characteristic g M)
    (h : ∀ a b, SameParity a r → SameParity b e → (2 ^ g * T.null a * T.null b) • v ∈ N) : v ∈ N := by
  have key : ∀ (s : Characteristic g M) (w : V), (∀ a, SameParity a s → T.null a • w ∈ N) → w ∈ N := by
    intro s w hw
    have hle : Ideal.span (T.null '' {a | SameParity a s}) ≤ N.comap (LinearMap.toSpanSingleton B V w) := by
      rw [Ideal.span_le]
      rintro _ ⟨a, ha, rfl⟩
      simpa using hw a ha
    rw [T.span_null s, top_le_iff] at hle
    have h1 : (1 : B) ∈ N.comap (LinearMap.toSpanSingleton B V w) := hle ▸ Submodule.mem_top
    simpa using h1
  have h2 : (2 ^ g : B) • v ∈ N := key r _ fun a ha => key e _ fun b hb => by
    rw [smul_smul, smul_smul]
    convert h a b ha hb using 2
    ring
  obtain ⟨u, hu⟩ := T.isUnit_two.pow g
  have h3 := N.smul_mem (↑u⁻¹ : B) h2
  rwa [← hu, smul_smul, Units.inv_mul, one_smul] at h3

theorem ThetaBase.algebraMap_null' {c : ℕ} (T : ThetaBase g M c B) (a : Characteristic g M) :
    algebraMap B (TotalField g) (T.null a) = fieldScale g * fieldNull 0 M a := by
  rw [T.algebraMap_null, baseElement_thetaNull]

theorem ThetaBase.smul_gradientVector_mem {c : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (T : ThetaBase g M c B)
    (r e : Characteristic g M) : fieldScale g • gradientVector M r e ∈ gradientSpan M B := by
  refine T.mem_of_forall_smul_mem r e fun a b ha hb => ?_
  obtain ⟨l, hl, H0, H2⟩ := exists_gradient_fieldNull hM h2 (evenSum_of_sameParity ha hb)
  choose β hβ using fun x => T.exists_algebraMap_eq hM (hl x)
  have heq : (2 ^ g * T.null a * T.null b) • (fieldScale g • gradientVector M r e) =
      ∑ x, (β x * T.null x.1 * T.null x.2.1 * T.null x.2.2.1) • nullGradient M x.2.2.2 := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp only [Algebra.smul_def, Algebra.algebraMap_self_apply, map_mul, map_pow, map_ofNat, T.algebraMap_null', hβ]
    cases t with
    | none =>
      have := congrArg (fieldScale g ^ 3 * ·) H0
      simp only [Finset.mul_sum, mul_zero] at this
      simp only [gradientVector, Option.elim_none, mul_zero, nullGradient_none]
      refine (Eq.trans (Finset.sum_congr rfl fun x _ => ?_) this).symm
      ring
    | some p =>
      have := congrArg (fieldScale g ^ 4 * fieldTwoPiI g * ·) (H2 p.1.1 p.1.2)
      simp only [Finset.mul_sum] at this
      simp only [gradientVector, Option.elim_some, nullGradient_some]
      convert this using 1
      · ring
      · exact Finset.sum_congr rfl fun x _ => by ring
  rw [heq]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem ThetaBase.hirotaVector_mem {c : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (T : ThetaBase g M c B)
    (a b : Characteristic g M) : (fieldScale g)⁻¹ • hirotaVector M a b ∈ coordinateSpan M B := by
  refine T.mem_of_forall_smul_mem a b fun c₁ c₂ hc₁ hc₂ => ?_
  obtain ⟨l, hl, H0, H2⟩ := exists_hirota_familyMoment hM h2 (evenSum_of_sameParity hc₁ hc₂)
  choose β hβ using fun x => T.exists_algebraMap_eq hM (hl x)
  have hκ := fieldScale_ne_zero (g := g)
  have heq : (2 ^ g * T.null c₁ * T.null c₂) • ((fieldScale g)⁻¹ • hirotaVector M a b) =
      ∑ x, β x • ((familyMoment 0 M x.1 * familyMoment 0 M x.2.1) • (T.null x.2.2.1 • nullGradient M x.2.2.2 +
        T.null x.2.2.2 • nullGradient M x.2.2.1 + fieldScale g • gradientVector M x.2.2.1 x.2.2.2)) := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply]
    simp only [Algebra.smul_def, Algebra.algebraMap_self_apply, map_mul, map_pow, map_ofNat, T.algebraMap_null', hβ]
    cases t with
    | none =>
      have := congrArg (2 * fieldScale g * ·) H0
      simp only [Finset.mul_sum] at this
      simp only [hirotaVector, gradientVector, Option.elim_none, mul_zero, add_zero, nullGradient_none]
      convert this using 1
      · field_simp
      · exact Finset.sum_congr rfl fun x _ => by ring
    | some p =>
      have := congrArg (fieldScale g ^ 2 * fieldTwoPiI g * ·) (H2 p.1.1 p.1.2)
      simp only [Finset.mul_sum] at this
      simp only [hirotaVector, gradientVector, Option.elim_some, nullGradient_some]
      convert this using 1
      · field_simp
      · exact Finset.sum_congr rfl fun x _ => by ring
  rw [heq]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.1, x.2.1, _, ?_, rfl⟩)
  exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))) (T.smul_gradientVector_mem hM h2 _ _)

end Lift

end AbcNumberFields.ThetaHeights
