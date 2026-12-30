module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaFamily.Parallelism
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaFamily.Taylor
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaFamily.MonomialDependence
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaFamily.Sections
public import Gln.AbcConjecture.NumberFields.Preliminaries.Projective.VectorFields
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaFamily.ZeroSectionValues

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃ AbcNumberFields.Projective

abbrev ConeField (g : ℕ) := FractionRing (BaseRing g)

abbrev baseFieldAlgebra (g : ℕ) : Algebra (ConeField g) (TotalField g) := (baseFieldMap g).toAlgebra

abbrev baseFieldModule (g : ℕ) : Module (ConeField g) (TotalField g) := (baseFieldAlgebra g).toModule

abbrev baseFieldSMul (g : ℕ) : SMul (ConeField g) (TotalField g) := (baseFieldAlgebra g).toSMul

attribute [local instance 2000] baseFieldAlgebra baseFieldModule baseFieldSMul

theorem smul_baseField (z : ConeField g) (x : TotalField g) : z • x = baseFieldMap g z * x := rfl

theorem ThetaBase.algebraMap_mem_baseSubfield {M c : ℕ} {B : Type} [CommRing B] [Algebra B (TotalField g)]
    (T : ThetaBase g M c B) (b : B) : algebraMap B (TotalField g) b ∈ baseSubfield g := by
  obtain ⟨z, hz⟩ := T.mem_range b
  exact ⟨z, hz⟩

def monomials (M m : ℕ) : Set (TotalField g) :=
  Set.range fun β : Fin m → Characteristic g M => ∏ j, familyCoordinate M (β j)

abbrev monomialSpan (M m : ℕ) : Submodule (ConeField g) (TotalField g) :=
  Submodule.span (ConeField g) (monomials (g := g) M m)

theorem mul_mem_monomialSpan {M n : ℕ} {r z : TotalField g} (hr : r ∈ baseSubfield g)
    (hz : z ∈ monomialSpan (g := g) M n) : r * z ∈ monomialSpan (g := g) M n := by
  obtain ⟨w, rfl⟩ := hr
  exact Submodule.smul_mem _ w hz

theorem ThetaBase.mem_monomialSpan {M c : ℕ} {B : Type} [CommRing B] [Algebra B (TotalField g)]
    (T : ThetaBase g M c B) {m : ℕ} {x : TotalField g} (hx : x ∈ piece B (familyCoordinate (g := g) M) m) :
    x ∈ monomialSpan (g := g) M m := by
  have hmul : ∀ (a : Characteristic g M) (n : ℕ) (z : TotalField g), z ∈ monomialSpan (g := g) M n →
      familyCoordinate M a * z ∈ monomialSpan (g := g) M (n + 1) := by
    intro a n z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨β, rfl⟩ := hw
      exact Submodule.subset_span ⟨Fin.cons a β, by simp [Fin.prod_univ_succ]⟩
    | zero => simp
    | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
    | smul r u _ hu => rw [smul_baseField, mul_left_comm]; exact mul_mem_monomialSpan ⟨r, rfl⟩ hu
  unfold piece at hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    have h1 := mul_mem_monomialSpan (T.algebraMap_mem_baseSubfield r)
      (Submodule.subset_span (⟨Fin.elim0, by simp⟩ : (1 : TotalField g) ∈ monomials (g := g) M 0))
    rwa [mul_one] at h1
  | add u v i _ _ hu hv => exact add_mem hu hv
  | mem_mul w hw i z _ hz =>
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨a, rfl⟩ := hw; exact hmul a i z hz
    | zero => simp
    | add u v _ _ hu hv => rw [add_mul]; exact add_mem hu hv
    | smul r u _ hu =>
      rw [smul_mul_assoc, Algebra.smul_def]
      exact mul_mem_monomialSpan (T.algebraMap_mem_baseSubfield r) hu

theorem card_le_of_linearIndependent {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {ι : Type} [Fintype ι]
    {v : ι → TotalField g} (hv : LinearIndependent (ConeField g) v)
    (hmem : ∀ i, v i ∈ monomialSpan (g := g) M m) : Fintype.card ι ≤ (m * M ^ 2) ^ g := by
  classical
  obtain ⟨b, hbS, hspan, hb⟩ := exists_linearIndependent (ConeField g) (monomials (g := g) M m)
  have key : ∀ t : Finset (TotalField g), (t : Set (TotalField g)) ⊆ b → t.card ≤ (m * M ^ 2) ^ g := by
    intro t ht
    by_contra hlt
    choose β hβ using fun z : t => hbS (ht z.2)
    obtain ⟨q, hq, hrel⟩ := exists_relation_thetaCoordinate hM hm (by rw [Fintype.card_coe]; omega) β
    have hrelK : ∑ z : t, algebraMap (BaseRing g) (ConeField g) (q z) • (z : TotalField g) = 0 := by
      have h := congrArg (algebraMap (TotalRing g) (TotalField g)) hrel
      simp only [map_sum, map_mul, map_prod, map_zero, algebraMap_baseToTotal] at h
      rw [← h]
      exact Finset.sum_congr rfl fun z _ => by rw [smul_baseField, baseFieldMap_apply_algebraMap, ← hβ z]; rfl
    have h0 := Fintype.linearIndependent_iff.1 (hb.comp (fun z : t => (⟨(z : TotalField g), ht z.2⟩ : b))
      fun z z' h => Subtype.ext (congrArg Subtype.val h :)) _ hrelK
    exact hq (funext fun z => IsFractionRing.injective (BaseRing g) (ConeField g) ((h0 z).trans (map_zero _).symm))
  have hfin : b.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf ((m * M ^ 2) ^ g + 1)
    have := key t ht
    omega
  have := hfin.fintype
  have h := linearIndependent_le_span' v hv b (by rintro _ ⟨i, rfl⟩; rw [hspan]; exact hmem i)
  rw [Cardinal.mk_fintype, Nat.cast_le] at h
  exact h.trans (by simpa [Set.toFinset_card] using key b.toFinset (by simp))

theorem exists_isScaleHomogeneous {M m : ℕ} {x : TotalField g} (hx : x ∈ monomialSpan (g := g) M m) :
    ∃ q : BaseRing g, q ≠ 0 ∧ ∃ F : TotalRing g, IsScaleHomogeneous m F ∧
      algebraMap (TotalRing g) (TotalField g) F = baseElement g q * x := by
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨β, rfl⟩ := hw
    refine ⟨1, one_ne_zero, ∏ j, thetaCoordinate M (β j), ?_, by rw [map_one, one_mul, map_prod]; rfl⟩
    simpa using isScaleHomogeneous_prod Finset.univ _ fun j => isScaleHomogeneous_thetaCoordinate M (β j)
  | zero => exact ⟨1, one_ne_zero, 0, isScaleHomogeneous_zero m, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨q, hq, F, hF, hFu⟩ := hu
    obtain ⟨q', hq', F', hF', hFv⟩ := hv
    refine ⟨q * q', mul_ne_zero hq hq', baseToTotal g q' * F + baseToTotal g q * F', ?_, ?_⟩
    · simpa using ((isScaleHomogeneous_baseToTotal q').mul hF).add ((isScaleHomogeneous_baseToTotal q).mul hF')
    · rw [map_add, map_mul, map_mul, hFu, hFv, algebraMap_baseToTotal, algebraMap_baseToTotal, map_mul]
      ring
  | smul r u _ hu =>
    obtain ⟨q, hq, F, hF, hFu⟩ := hu
    obtain ⟨a, b, hb, hab⟩ := exists_mul_baseElement_eq (g := g) ⟨r, rfl⟩
    refine ⟨b * q, mul_ne_zero hb hq, baseToTotal g a * F, by simpa using (isScaleHomogeneous_baseToTotal a).mul hF, ?_⟩
    rw [map_mul, hFu, algebraMap_baseToTotal, smul_baseField, ← hab, map_mul]
    ring

section Fields

variable {M c : ℕ} {B : Type} [CommRing B] [Algebra B (TotalField g)]
  (P : Parallelism B (Characteristic g M) g (familyCoordinate (g := g) M))
  (hd : ∀ j f, P.deriv j f = familyDerivation j f) (hcov : P.covector = familyCovector M)
  (hvol : P.volume = familyVolume g c)

include hcov hvol in
theorem cofactor_mem_baseSubfield (E : Fin g → Characteristic g M) (i j : Fin g) :
    P.cofactor E i j ∈ baseSubfield g := by
  rw [Parallelism.cofactor, hvol, hcov]
  refine mul_mem (mul_mem (natCast_mem _ c) (baseElement_mem_baseSubfield _)) (det_mem_subfield _ _ fun k l => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  · exact baseElement_mem_baseSubfield _

include hd in
theorem field_apply_eq_sum (E : Fin g → Characteristic g M) (i : Fin g) (x : TotalField g) :
    P.field E i x = ∑ j, P.cofactor E i j * familyDerivation j x := by
  simp [Parallelism.field, hd]

include hd hcov hvol in
theorem field_mem_zeroRegular (E : Fin g → Characteristic g M) (i : Fin g) {x : TotalField g}
    (hx : x ∈ zeroRegular g) : P.field E i x ∈ zeroRegular g := by
  rw [field_apply_eq_sum P hd]
  exact sum_mem fun j _ => mul_mem (mem_zeroRegular_and_zeroValue_eq (cofactor_mem_baseSubfield P hcov hvol E i j)).1
    (familyDerivation_mem_zeroRegular j hx)

include hd in
theorem field_mul_of_mem (E : Fin g → Characteristic g M) (i : Fin g) {r : TotalField g} (hr : r ∈ baseSubfield g)
    (x : TotalField g) : P.field E i (r * x) = r * P.field E i x := by
  obtain ⟨z, rfl⟩ := hr
  have h0 : P.field E i (baseFieldMap g z) = 0 := by simp [field_apply_eq_sum P hd, familyDerivation_baseFieldMap]
  rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]

include hd in
theorem minor_mul_deriv (E : Fin g → Characteristic g M) (j : Fin g) (x : TotalField g) :
    algebraMap B (TotalField g) (P.minor E) * familyDerivation j x = ∑ i, P.covector (E i) j * P.field E i x := by
  set A := Matrix.of fun i j => P.covector (E i) j with hA
  have key : ∀ k, ∑ i, P.covector (E i) j * P.cofactor E i k =
      P.volume * A.det * (1 : Matrix (Fin g) (Fin g) (TotalField g)) k j := by
    intro k
    have h := congrFun (congrFun (Matrix.adjugate_mul A) k) j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
    rw [mul_assoc, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Parallelism.cofactor, Matrix.adjugate_apply, hA, Matrix.of_apply]
    ring
  simp_rw [field_apply_eq_sum P hd, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, key, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, P.algebraMap_minor]
  rfl

def fieldIter (E : Fin g → Characteristic g M) (l : List (Fin g)) (x : TotalField g) : TotalField g :=
  l.foldr (fun i h => P.field E i h) x

theorem fieldIter_append_singleton (E : Fin g → Characteristic g M) (l : List (Fin g)) (i : Fin g)
    (x : TotalField g) : fieldIter P E (l ++ [i]) x = fieldIter P E l (P.field E i x) := by
  simp [fieldIter, List.foldr_append]

theorem fieldIter_sum (E : Fin g → Characteristic g M) (l : List (Fin g)) {ι : Type} (s : Finset ι)
    (f : ι → TotalField g) : fieldIter P E l (∑ k ∈ s, f k) = ∑ k ∈ s, fieldIter P E l (f k) := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (congrArg (P.field E i) ih).trans (map_sum _ _ _)

include hd in
theorem fieldIter_mul_of_mem (E : Fin g → Characteristic g M) (l : List (Fin g)) {r : TotalField g}
    (hr : r ∈ baseSubfield g) (x : TotalField g) : fieldIter P E l (r * x) = r * fieldIter P E l x := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (congrArg (P.field E i) ih).trans (field_mul_of_mem P hd E i hr _)

include hd hcov hvol in
theorem fieldIter_mem_zeroRegular (E : Fin g → Characteristic g M) (l : List (Fin g)) {x : TotalField g}
    (hx : x ∈ zeroRegular g) : fieldIter P E l x ∈ zeroRegular g := by
  induction l with
  | nil => exact hx
  | cons i l ih => exact field_mem_zeroRegular P hd hcov hvol E i ih

include hd hcov hvol in
theorem zeroValue_fieldIter_derivIter {E : Fin g → Characteristic g M} (hμ : algebraMap B (TotalField g) (P.minor E) ≠ 0)
    (hμS : algebraMap B (TotalField g) (P.minor E) ∈ baseSubfield g) {h : TotalField g} (hh : h ∈ zeroRegular g)
    (hV : ∀ l, zeroValue (fieldIter P E l h) = 0) (l : List (Fin g)) :
    derivIter l h ∈ zeroRegular g ∧ ∀ l', zeroValue (fieldIter P E l' (derivIter l h)) = 0 := by
  induction l with
  | nil => exact ⟨hh, hV⟩
  | cons j l ih =>
    obtain ⟨hz, hW⟩ := ih
    refine ⟨familyDerivation_mem_zeroRegular j hz, fun l' => ?_⟩
    set μ := algebraMap B (TotalField g) (P.minor E)
    have hcoef : ∀ i, μ⁻¹ * P.covector (E i) j ∈ baseSubfield g := fun i =>
      mul_mem (inv_mem hμS) (by rw [hcov]; exact baseElement_mem_baseSubfield _)
    have hmem : ∀ i, fieldIter P E l' (P.field E i (derivIter l h)) ∈ zeroRegular g := fun i =>
      fieldIter_mem_zeroRegular P hd hcov hvol E l' (field_mem_zeroRegular P hd hcov hvol E i hz)
    have hexp : familyDerivation j (derivIter l h) = ∑ i, (μ⁻¹ * P.covector (E i) j) * P.field E i (derivIter l h) := by
      rw [← inv_mul_cancel_left₀ hμ (familyDerivation j _), minor_mul_deriv P hd, Finset.mul_sum]
      simp_rw [mul_assoc]
    show zeroValue (fieldIter P E l' (familyDerivation j (derivIter l h))) = 0
    rw [hexp, fieldIter_sum, Finset.sum_congr rfl fun i _ => fieldIter_mul_of_mem P hd E l' (hcoef i) _,
      zeroValue_sum _ _ fun i _ => mul_mem (mem_zeroRegular_and_zeroValue_eq (hcoef i)).1 (hmem i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [zeroValue_mul (mem_zeroRegular_and_zeroValue_eq (hcoef i)).1 (hmem i), ← fieldIter_append_singleton, hW,
      mul_zero]

theorem pow_mul_fieldIter_mem_piece (E : Fin g → Characteristic g M) (c₀ : Characteristic g M) {m : ℕ}
    {s : TotalField g} (hs : s ∈ piece B (familyCoordinate (g := g) M) m) (l : List (Fin g)) :
    familyCoordinate M c₀ ^ (m + 2 * l.length) * fieldIter P E l (s / familyCoordinate M c₀ ^ m) ∈
      piece B (familyCoordinate (g := g) M) (m + 2 * l.length) := by
  have hy := familyCoordinate_ne_zero (g := g) M
  induction l with
  | nil =>
    show familyCoordinate M c₀ ^ (m + 2 * 0) * (s / familyCoordinate M c₀ ^ m) ∈ _
    rwa [mul_zero, add_zero, mul_div_cancel₀ s (pow_ne_zero _ (hy c₀))]
  | cons i l ih =>
    have h1 := P.pow_mul_field_mem_piece hy E i c₀ ih
    rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (hy c₀))] at h1
    rwa [List.length_cons, show m + 2 * (l.length + 1) = m + 2 * l.length + 2 by ring]

include hd hcov hvol in
theorem eq_zero_of_zeroValue_fieldIter {E : Fin g → Characteristic g M}
    (hμ : algebraMap B (TotalField g) (P.minor E) ≠ 0) (hμS : algebraMap B (TotalField g) (P.minor E) ∈ baseSubfield g)
    {c₀ : Characteristic g M} (hc₀ : thetaNull M c₀ ≠ 0) {m : ℕ} {s : TotalField g} (hs : s ∈ monomialSpan (g := g) M m)
    (h : ∀ l, zeroValue (familyCoordinate M c₀ ^ (m + 2 * l.length) *
      fieldIter P E l (s / familyCoordinate M c₀ ^ m)) = 0) : s = 0 := by
  obtain ⟨q, hq, F, hF, hFs⟩ := exists_isScaleHomogeneous hs
  set y₀ := familyCoordinate (g := g) M c₀ with hy₀
  have hy₀z : y₀ ∈ zeroRegular g := algebraMap_mem_zeroRegular _
  have hy₀i : y₀⁻¹ ∈ zeroRegular g := ⟨1, thetaCoordinate M c₀, by rwa [zeroSection_thetaCoordinate],
    by rw [map_one]; exact inv_mul_cancel₀ (familyCoordinate_ne_zero M c₀)⟩
  have hfz : s / y₀ ^ m ∈ zeroRegular g := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_mem ⟨F, baseToTotal g q, by rwa [zeroSection_baseToTotal], by rw [algebraMap_baseToTotal, hFs, mul_comm]⟩
      (pow_mem hy₀i m)
  have hV : ∀ l, zeroValue (fieldIter P E l (s / y₀ ^ m)) = 0 := fun l => by
    have h1 := h l
    rw [zeroValue_mul (pow_mem hy₀z _) (fieldIter_mem_zeroRegular P hd hcov hvol E l hfz), hy₀, familyCoordinate,
      ← map_pow, zeroValue_algebraMap, map_pow, zeroSection_thetaCoordinate] at h1
    exact (mul_eq_zero.1 h1).resolve_left (baseElement_ne_zero (pow_ne_zero _ hc₀))
  have e : algebraMap (TotalRing g) (TotalField g) F = (baseElement g q * y₀ ^ m) * (s / y₀ ^ m) := by
    rw [hFs, mul_assoc, mul_div_cancel₀ s (pow_ne_zero _ (familyCoordinate_ne_zero M c₀))]
  have hqz : baseElement g q ∈ zeroRegular g := algebraMap_mem_zeroRegular (baseToTotal g q)
  have hF0 : F = 0 := eq_zero_of_forall_zeroSection hF fun l => by
    have h2 := zeroValue_derivIter_mul (mul_mem hqz (pow_mem hy₀z m)) hfz
      (fun l => (zeroValue_fieldIter_derivIter P hd hcov hvol hμ hμS hfz hV l).2 []) l
    rw [← e, derivIter_algebraMap, zeroValue_algebraMap] at h2
    exact baseElement_injective (h2.trans (map_zero _).symm)
  rw [hF0, map_zero] at hFs
  exact (mul_eq_zero.1 hFs.symm).resolve_left (baseElement_ne_zero hq)

end Fields

section Bound

variable {M c : ℕ} {B : Type} [CommRing B] [Algebra B (TotalField g)]

def ThetaBase.valueSubalgebra (T : ThetaBase g M c B) : Subalgebra B (TotalField g) where
  carrier := {x | x ∈ zeroRegular g ∧ zeroValue x ∈ Set.range (algebraMap B (TotalField g))}
  mul_mem' := by
    rintro x x' ⟨hx, b, hb⟩ ⟨hx', b', hb'⟩
    exact ⟨mul_mem hx hx', b * b', by rw [zeroValue_mul hx hx', map_mul, hb, hb']⟩
  add_mem' := by
    rintro x x' ⟨hx, b, hb⟩ ⟨hx', b', hb'⟩
    exact ⟨add_mem hx hx', b + b', by rw [zeroValue_add hx hx', map_add, hb, hb']⟩
  algebraMap_mem' b := by
    obtain ⟨h1, h2⟩ := mem_zeroRegular_and_zeroValue_eq (T.algebraMap_mem_baseSubfield b)
    exact ⟨h1, b, h2.symm⟩

theorem ThetaBase.piece_le_valueSubalgebra (T : ThetaBase g M c B) (n : ℕ) :
    piece B (familyCoordinate (g := g) M) n ≤ Subalgebra.toSubmodule T.valueSubalgebra := by
  have hy : ∀ a, familyCoordinate (g := g) M a ∈ T.valueSubalgebra := fun a =>
    ⟨algebraMap_mem_zeroRegular _, T.null a, by
      rw [familyCoordinate, zeroValue_algebraMap, zeroSection_thetaCoordinate, T.algebraMap_null]⟩
  induction n with
  | zero => rw [piece, pow_zero, Submodule.one_le]; exact T.valueSubalgebra.one_mem
  | succ n ih =>
    rw [piece, pow_succ', Submodule.mul_le]
    exact fun u hu v hv => T.valueSubalgebra.mul_mem
      ((Submodule.span_le (p := Subalgebra.toSubmodule T.valueSubalgebra)).2 (Set.range_subset_iff.2 hy) hu) (ih hv)

theorem ThetaBase.linearIndependent_baseField (hM : 0 < M) (h2 : 2 ∣ M) (T : ThetaBase g M c B) {m : ℕ}
    {ι : Type} [Fintype ι] {v : ι → TotalField g} (hv : LinearIndependent B v)
    (hmem : ∀ i, v i ∈ piece B (familyCoordinate (g := g) M) m) : LinearIndependent (ConeField g) v := by
  classical
  have : IsDomain B := T.injective.isDomain
  obtain ⟨P, hd, hcov, hvol, hmin⟩ := T.exists_parallelism hM h2
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, T.null c₀ ≠ 0 := by
    by_contra hn
    push Not at hn
    have h1 := T.span_null (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
    exact bot_ne_top ((Ideal.span_eq_bot.2 (by rintro _ ⟨a, -, rfl⟩; exact hn a)).symm.trans h1)
  obtain ⟨E, hE⟩ : ∃ E, T.minor E ≠ 0 := by
    by_contra hn
    push Not at hn
    exact bot_ne_top ((Ideal.span_eq_bot.2 (by rintro _ ⟨E, rfl⟩; exact hn E)).symm.trans T.span_minor)
  have hθ : thetaNull M c₀ ≠ 0 := fun h0 => hc₀ (T.injective (by rw [T.algebraMap_null, h0, map_zero, map_zero]))
  have hμ : algebraMap B (TotalField g) (P.minor E) ≠ 0 := by
    rw [hmin]
    exact fun h0 => hE (T.injective (h0.trans (map_zero _).symm))
  set y₀ := familyCoordinate (g := g) M c₀
  have hval : ∀ l i, y₀ ^ (m + 2 * l.length) * fieldIter P E l (v i / y₀ ^ m) ∈ T.valueSubalgebra :=
    fun l i => T.piece_le_valueSubalgebra _ (pow_mul_fieldIter_mem_piece P E c₀ (hmem i) l)
  have hlin : ∀ z : ι → TotalField g, (∀ i, z i ∈ baseSubfield g) → ∀ l,
      zeroValue (y₀ ^ (m + 2 * l.length) * fieldIter P E l ((∑ i, z i * v i) / y₀ ^ m)) =
        ∑ i, z i * zeroValue (y₀ ^ (m + 2 * l.length) * fieldIter P E l (v i / y₀ ^ m)) := by
    intro z hz l
    have hz' := fun i => mem_zeroRegular_and_zeroValue_eq (hz i)
    rw [Finset.sum_div, fieldIter_sum, Finset.mul_sum, Finset.sum_congr rfl fun i _ => by
      rw [mul_div_assoc, fieldIter_mul_of_mem P hd E l (hz i), mul_left_comm],
      zeroValue_sum _ _ fun i _ => mul_mem (hz' i).1 (hval l i).1]
    exact Finset.sum_congr rfl fun i _ => by rw [zeroValue_mul (hz' i).1 (hval l i).1, (hz' i).2]
  choose w hw using fun (l : List (Fin g)) (i : ι) => (hval l i).2
  rw [Fintype.linearIndependent_iff]
  intro a ha i₀
  by_contra hi₀
  obtain ⟨b, ⟨i₁, -, hb⟩, hbrel⟩ := exists_relation_of_relation T.injective Finset.univ (fun i l => w l i)
    (fun i => baseFieldMap g (a i)) ⟨i₀, Finset.mem_univ _, (map_ne_zero _).2 hi₀⟩ fun l => by
      simp_rw [hw]
      rw [← hlin _ (fun i => ⟨a i, rfl⟩) l, show ∑ i, baseFieldMap g (a i) * v i = 0 from ha, zero_div,
        show fieldIter P E l 0 = 0 by simpa using fieldIter_sum P E l (∅ : Finset (Fin 1)) fun _ => 0, mul_zero]
      simpa using zeroValue_algebraMap (g := g) 0
  refine hb (Fintype.linearIndependent_iff.1 hv b ?_ i₁)
  simp only [Algebra.smul_def]
  refine eq_zero_of_zeroValue_fieldIter P hd hcov hvol hμ (T.algebraMap_mem_baseSubfield _) hθ
    (sum_mem fun i _ => mul_mem_monomialSpan (T.algebraMap_mem_baseSubfield _) (T.mem_monomialSpan (hmem i)))
    fun l => ?_
  rw [hlin _ (fun i => T.algebraMap_mem_baseSubfield _) l]
  simp_rw [← hw, ← map_mul, ← map_sum]
  rw [hbrel l, map_zero]

end Bound

theorem ThetaBase.rank_piece_le {M c : ℕ} {B : Type} [CommRing B] [Algebra B (TotalField g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : ThetaBase g M c B) {m : ℕ} (hm : 0 < m) :
    Module.rank B (piece B (familyCoordinate (g := g) M) m) ≤ ((m * M ^ 2) ^ g : ℕ) := by
  have : Nontrivial B := ⟨⟨0, 1, fun h => zero_ne_one
    ((map_zero (algebraMap B (TotalField g))).symm.trans ((congrArg _ h).trans (map_one _)))⟩⟩
  refine rank_le fun s hs => ?_
  have h := card_le_of_linearIndependent hM hm (T.linearIndependent_baseField hM h2
    (hs.map' (piece B (familyCoordinate (g := g) M) m).subtype (Submodule.ker_subtype _)) fun i => i.1.2)
    fun i => T.mem_monomialSpan i.1.2
  rwa [Fintype.card_coe] at h

end AbcNumberFields.ThetaHeights
