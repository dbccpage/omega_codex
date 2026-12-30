module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaFamily.Defs
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaFamily.Taylor

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

def IsScaleHomogeneous (m : ℕ) (F : TotalRing g) : Prop :=
  ∀ x x' : totalOpen g, (∀ t, t ≠ .inr none → x.1 t = x'.1 t) →
    x'.1 (.inr none) ^ m * F.1 x = x.1 (.inr none) ^ m * F.1 x'

theorem IsScaleHomogeneous.add {m : ℕ} {F G : TotalRing g} (hF : IsScaleHomogeneous m F)
    (hG : IsScaleHomogeneous m G) : IsScaleHomogeneous m (F + G) := fun x x' h => by
  show _ * (F.1 x + G.1 x) = _ * (F.1 x' + G.1 x')
  rw [mul_add, mul_add, hF x x' h, hG x x' h]

theorem IsScaleHomogeneous.mul {m n : ℕ} {F G : TotalRing g} (hF : IsScaleHomogeneous m F)
    (hG : IsScaleHomogeneous n G) : IsScaleHomogeneous (m + n) (F * G) := fun x x' h => by
  show _ * (F.1 x * G.1 x) = _ * (F.1 x' * G.1 x')
  linear_combination (x'.1 (.inr none) ^ n * G.1 x) * hF x x' h + (x.1 (.inr none) ^ m * F.1 x') * hG x x' h

theorem isScaleHomogeneous_zero (m : ℕ) : IsScaleHomogeneous m (0 : TotalRing g) := fun x x' _ => by
  show _ * 0 = _ * 0
  simp

theorem isScaleHomogeneous_baseToTotal (F : BaseRing g) : IsScaleHomogeneous 0 (baseToTotal g F) := by
  intro x x' h
  have e : (⟨fun s => x.1 (.inl s), x.2⟩ : baseOpen g) = ⟨fun s => x'.1 (.inl s), x'.2⟩ :=
    Subtype.ext (funext fun s => h (.inl s) (by simp))
  show _ * F.1 ⟨fun s => x.1 (.inl s), x.2⟩ = _ * F.1 ⟨fun s => x'.1 (.inl s), x'.2⟩
  rw [e, pow_zero, pow_zero]

theorem isScaleHomogeneous_thetaCoordinate (M : ℕ) (c : Characteristic g M) :
    IsScaleHomogeneous 1 (thetaCoordinate (g := g) M c) := by
  intro x x' h
  have e1 : (fun t => x.1 (.inl t)) = fun t => x'.1 (.inl t) := funext fun t => h _ (by simp)
  have e2 : (fun j => x.1 (.inr (some j))) = fun j => x'.1 (.inr (some j)) := funext fun j => h _ (by simp)
  show x'.1 (.inr none) ^ 1 * (x.1 (.inr none) * levelMoment 0 M (baseMatrix fun t => x.1 (.inl t))
      ((1 : ℂ) • fun j => x.1 (.inr (some j))) c) = x.1 (.inr none) ^ 1 * (x'.1 (.inr none) *
      levelMoment 0 M (baseMatrix fun t => x'.1 (.inl t)) ((1 : ℂ) • fun j => x'.1 (.inr (some j))) c)
  rw [e1, e2]
  ring

theorem isScaleHomogeneous_prod {ι : Type} (s : Finset ι) (f : ι → TotalRing g)
    (hf : ∀ i, IsScaleHomogeneous 1 (f i)) : IsScaleHomogeneous s.card (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isScaleHomogeneous_baseToTotal (g := g) 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (hf a).mul ih

abbrev baseSubfield (g : ℕ) : Subfield (TotalField g) := (baseFieldMap g).fieldRange

theorem baseFieldMap_apply_algebraMap (F : BaseRing g) :
    baseFieldMap g (algebraMap (BaseRing g) (FractionRing (BaseRing g)) F) = baseElement g F :=
  IsFractionRing.lift_algebraMap (g := (baseElement g).toRingHom) baseElement_injective F

theorem algebraMap_baseToTotal (F : BaseRing g) :
    algebraMap (TotalRing g) (TotalField g) (baseToTotal g F) = baseElement g F := rfl

theorem baseElement_mem_baseSubfield (F : BaseRing g) : baseElement g F ∈ baseSubfield g :=
  ⟨_, baseFieldMap_apply_algebraMap F⟩

theorem baseElement_ne_zero {F : BaseRing g} (hF : F ≠ 0) : baseElement g F ≠ 0 := fun h =>
  hF (baseElement_injective (h.trans (map_zero (baseElement g)).symm))

theorem exists_mul_baseElement_eq {r : TotalField g} (hr : r ∈ baseSubfield g) :
    ∃ a b : BaseRing g, b ≠ 0 ∧ r * baseElement g b = baseElement g a := by
  obtain ⟨z, rfl⟩ := hr
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := BaseRing g) z
  refine ⟨a, b, nonZeroDivisors.ne_zero hb, ?_⟩
  rw [map_div₀, baseFieldMap_apply_algebraMap, baseFieldMap_apply_algebraMap,
    div_mul_cancel₀ (baseElement g a) (baseElement_ne_zero (nonZeroDivisors.ne_zero hb))]

def IsZeroRegular (x : TotalField g) : Prop :=
  ∃ F t : TotalRing g, zeroSection g t ≠ 0 ∧
    x * algebraMap (TotalRing g) (TotalField g) t = algebraMap (TotalRing g) (TotalField g) F

def zeroRegular (g : ℕ) : Subring (TotalField g) where
  carrier := {x | IsZeroRegular x}
  mul_mem' := by
    rintro x x' ⟨F, t, ht, h⟩ ⟨F', t', ht', h'⟩
    refine ⟨F * F', t * t', by rw [map_mul]; exact mul_ne_zero ht ht', ?_⟩
    rw [map_mul, map_mul, ← h, ← h']
    ring
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  add_mem' := by
    rintro x x' ⟨F, t, ht, h⟩ ⟨F', t', ht', h'⟩
    refine ⟨F * t' + F' * t, t * t', by rw [map_mul]; exact mul_ne_zero ht ht', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']
    ring
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  neg_mem' := by
    rintro x ⟨F, t, ht, h⟩
    exact ⟨-F, t, ht, by rw [map_neg, ← h]; ring⟩

open Classical in
def zeroValue (x : TotalField g) : TotalField g :=
  if h : IsZeroRegular x then
    baseElement g (zeroSection g h.choose) / baseElement g (zeroSection g h.choose_spec.choose)
  else 0

theorem div_zeroSection_eq {x : TotalField g} {F t F' t' : TotalRing g} (ht : zeroSection g t ≠ 0)
    (ht' : zeroSection g t' ≠ 0)
    (h : x * algebraMap (TotalRing g) (TotalField g) t = algebraMap (TotalRing g) (TotalField g) F)
    (h' : x * algebraMap (TotalRing g) (TotalField g) t' = algebraMap (TotalRing g) (TotalField g) F') :
    baseElement g (zeroSection g F) / baseElement g (zeroSection g t) =
      baseElement g (zeroSection g F') / baseElement g (zeroSection g t') := by
  rw [div_eq_div_iff (baseElement_ne_zero (g := g) ht) (baseElement_ne_zero (g := g) ht')]
  have key : F * t' = F' * t := by
    apply IsFractionRing.injective (TotalRing g) (TotalField g)
    rw [map_mul, map_mul, ← h, ← h']
    ring
  simpa only [map_mul] using congrArg (fun u => baseElement g (zeroSection g u)) key

theorem zeroValue_eq {x : TotalField g} {F t : TotalRing g} (ht : zeroSection g t ≠ 0)
    (h : x * algebraMap (TotalRing g) (TotalField g) t = algebraMap (TotalRing g) (TotalField g) F) :
    zeroValue x = baseElement g (zeroSection g F) / baseElement g (zeroSection g t) := by
  have hx : IsZeroRegular x := ⟨F, t, ht, h⟩
  rw [zeroValue, dite_eq_left hx]
  exact div_zeroSection_eq hx.choose_spec.choose_spec.1 ht hx.choose_spec.choose_spec.2 h

theorem algebraMap_mem_zeroRegular (F : TotalRing g) : algebraMap (TotalRing g) (TotalField g) F ∈ zeroRegular g :=
  ⟨F, 1, by rw [map_one]; exact one_ne_zero, by simp⟩

theorem zeroValue_algebraMap (F : TotalRing g) :
    zeroValue (algebraMap (TotalRing g) (TotalField g) F) = baseElement g (zeroSection g F) := by
  rw [zeroValue_eq (F := F) (t := 1) (by rw [map_one]; exact one_ne_zero) (by rw [map_one, mul_one]), map_one,
    map_one, div_one]

theorem zeroValue_add {x x' : TotalField g} (hx : x ∈ zeroRegular g) (hx' : x' ∈ zeroRegular g) :
    zeroValue (x + x') = zeroValue x + zeroValue x' := by
  obtain ⟨F, t, ht, h⟩ := hx
  obtain ⟨F', t', ht', h'⟩ := hx'
  rw [zeroValue_eq ht h, zeroValue_eq ht' h', zeroValue_eq (F := F * t' + F' * t)
    (by rw [map_mul]; exact mul_ne_zero ht ht') (by rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']; ring)]
  have h1 := baseElement_ne_zero ht
  have h2 := baseElement_ne_zero ht'
  simp only [map_add, map_mul]
  field_simp

theorem zeroValue_mul {x x' : TotalField g} (hx : x ∈ zeroRegular g) (hx' : x' ∈ zeroRegular g) :
    zeroValue (x * x') = zeroValue x * zeroValue x' := by
  obtain ⟨F, t, ht, h⟩ := hx
  obtain ⟨F', t', ht', h'⟩ := hx'
  rw [zeroValue_eq ht h, zeroValue_eq ht' h', zeroValue_eq (F := F * F') (by rw [map_mul]; exact mul_ne_zero ht ht')
    (by rw [map_mul, map_mul, ← h, ← h']; ring), map_mul, map_mul, map_mul, map_mul, mul_div_mul_comm]

theorem zeroValue_sum {ι : Type} (s : Finset ι) (f : ι → TotalField g) (hf : ∀ i ∈ s, f i ∈ zeroRegular g) :
    zeroValue (∑ i ∈ s, f i) = ∑ i ∈ s, zeroValue (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zeroValue_algebraMap (g := g) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, zeroValue_add (hf a (Finset.mem_insert_self a s))
      (sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)), ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem mem_zeroRegular_and_zeroValue_eq {r : TotalField g} (hr : r ∈ baseSubfield g) :
    r ∈ zeroRegular g ∧ zeroValue r = r := by
  obtain ⟨a, b, hb, hab⟩ := exists_mul_baseElement_eq hr
  have hb' : zeroSection g (baseToTotal g b) ≠ 0 := by rwa [zeroSection_baseToTotal]
  refine ⟨⟨baseToTotal g a, baseToTotal g b, hb', hab⟩, ?_⟩
  rw [zeroValue_eq (F := baseToTotal g a) hb' hab, zeroSection_baseToTotal, zeroSection_baseToTotal, ← hab,
    mul_div_cancel_right₀ r (baseElement_ne_zero hb)]

theorem familyDerivation_mem_zeroRegular (j : Fin g) {x : TotalField g} (hx : x ∈ zeroRegular g) :
    familyDerivation j x ∈ zeroRegular g := by
  obtain ⟨F, t, ht, h⟩ := hx
  refine ⟨t * fibreDerivation j F - F * fibreDerivation j t, t * t, by rw [map_mul]; exact mul_ne_zero ht ht, ?_⟩
  have hd := congrArg (familyDerivation j) h
  simp only [Derivation.leibniz, familyDerivation_algebraMap, smul_eq_mul] at hd
  rw [map_sub, map_mul, map_mul, map_mul, ← h]
  linear_combination (algebraMap (TotalRing g) (TotalField g) t) * hd

theorem det_mem_subfield {K : Type} [Field K] (S : Subfield K) {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (hA : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => by rw [Units.smul_def]; exact zsmul_mem (prod_mem fun i _ => hA _ _) _

def derivIter (l : List (Fin g)) (x : TotalField g) : TotalField g :=
  l.foldr (fun j h => familyDerivation j h) x

theorem derivIter_append_singleton (l : List (Fin g)) (j : Fin g) (x : TotalField g) :
    derivIter (l ++ [j]) x = derivIter l (familyDerivation j x) := by
  simp [derivIter, List.foldr_append]

theorem derivIter_add (l : List (Fin g)) (x x' : TotalField g) :
    derivIter l (x + x') = derivIter l x + derivIter l x' := by
  induction l with
  | nil => rfl
  | cons j l ih => exact (congrArg (familyDerivation j) ih).trans (map_add _ _ _)

theorem derivIter_algebraMap (l : List (Fin g)) (F : TotalRing g) :
    derivIter l (algebraMap (TotalRing g) (TotalField g) F) =
      algebraMap (TotalRing g) (TotalField g) (l.foldr (fun j G => fibreDerivation j G) F) := by
  induction l with
  | nil => rfl
  | cons j l ih => exact (congrArg (familyDerivation j) ih).trans (familyDerivation_algebraMap _ _)

theorem derivIter_mem_zeroRegular (l : List (Fin g)) {x : TotalField g} (hx : x ∈ zeroRegular g) :
    derivIter l x ∈ zeroRegular g := by
  induction l with
  | nil => exact hx
  | cons j l ih => exact familyDerivation_mem_zeroRegular j ih

theorem zeroValue_derivIter_mul {a h : TotalField g} (ha : a ∈ zeroRegular g) (hh : h ∈ zeroRegular g)
    (hJ : ∀ l, zeroValue (derivIter l h) = 0) (l : List (Fin g)) : zeroValue (derivIter l (a * h)) = 0 := by
  induction l using List.reverseRecOn generalizing a h with
  | nil => exact (zeroValue_mul ha hh).trans (by rw [show zeroValue h = 0 from hJ [], mul_zero])
  | append_singleton l j ih =>
    have hdh := familyDerivation_mem_zeroRegular j hh
    have hda := familyDerivation_mem_zeroRegular j ha
    rw [derivIter_append_singleton, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivIter_add,
      zeroValue_add (derivIter_mem_zeroRegular l (mul_mem ha hdh)) (derivIter_mem_zeroRegular l (mul_mem hh hda)),
      ih ha hdh (fun l' => by rw [← derivIter_append_singleton]; exact hJ _), mul_comm h, ih hda hh hJ, add_zero]

theorem exists_relation_of_relation {A L ι Λ : Type} [CommRing A] [IsDomain A] [Field L] [Algebra A L]
    (hA : Function.Injective (algebraMap A L)) [DecidableEq ι] (s : Finset ι) (w : ι → Λ → A) (c : ι → L)
    (hc : ∃ i ∈ s, c i ≠ 0) (h : ∀ p, ∑ i ∈ s, c i * algebraMap A L (w i p) = 0) :
    ∃ b : ι → A, (∃ i ∈ s, b i ≠ 0) ∧ ∀ p, ∑ i ∈ s, b i * w i p = 0 := by
  induction s using Finset.induction_on generalizing w c with
  | empty => simp at hc
  | insert j s hj ih =>
    have hne : ∀ i ∈ s, i ≠ j := fun i hi => ne_of_mem_of_not_mem hi hj
    by_cases hw : ∀ p, w j p = 0
    · refine ⟨Pi.single j 1, ⟨j, Finset.mem_insert_self j s, by simp⟩, fun p => ?_⟩
      rw [Finset.sum_insert hj, hw p, mul_zero, zero_add]
      exact Finset.sum_eq_zero fun i hi => by rw [Pi.single_eq_of_ne (hne i hi), zero_mul]
    push Not at hw
    obtain ⟨p₀, ha⟩ := hw
    by_cases hcs : ∃ i ∈ s, c i ≠ 0
    · obtain ⟨b', ⟨i₀, hi₀, hb'⟩, hrel⟩ := ih (fun i p => w j p₀ * w i p - w j p * w i p₀) c hcs fun p => by
        have e1 := h p
        have e0 := h p₀
        rw [Finset.sum_insert hj] at e1 e0
        simp only [map_sub, map_mul, mul_sub, Finset.sum_sub_distrib, mul_left_comm (c _), ← Finset.mul_sum]
        linear_combination (algebraMap A L (w j p₀)) * e1 - (algebraMap A L (w j p)) * e0
      refine ⟨fun i => if i = j then -∑ k ∈ s, b' k * w k p₀ else w j p₀ * b' i,
        ⟨i₀, Finset.mem_insert_of_mem hi₀, by simp only [ite_eq_right (hne i₀ hi₀)]; exact mul_ne_zero ha hb'⟩, fun p => ?_⟩
      have e := hrel p
      simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (b' _), ← Finset.mul_sum] at e
      have s3 : ∑ i ∈ s, (if i = j then -∑ k ∈ s, b' k * w k p₀ else w j p₀ * b' i) * w i p =
          w j p₀ * ∑ i ∈ s, b' i * w i p := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (hne i hi), mul_assoc]
      dsimp only
      rw [Finset.sum_insert hj, ite_eq_left rfl, s3]
      linear_combination e
    · push Not at hcs
      obtain ⟨i, hi, hci⟩ := hc
      obtain rfl : i = j := (Finset.mem_insert.1 hi).resolve_right fun h' => hci (hcs i h')
      have e0 := h p₀
      rw [Finset.sum_insert hj, Finset.sum_eq_zero fun k hk => by rw [hcs k hk, zero_mul], add_zero] at e0
      exact absurd e0 (mul_ne_zero hci fun h0 => ha (hA (h0.trans (map_zero _).symm)))


end AbcNumberFields.ThetaHeights
