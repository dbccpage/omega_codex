import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
noncomputable section
variable (l : ℕ) [Fact l.Prime] {Y : Type} (wt : Y → ℕ)

def cutWeightPrefix : List Y → ℕ → Option (List Y × List Y)
  | w, 0 => some ([], w)
  | [], _ + 1 => none
  | y :: w, d + 1 => if wt y ≤ d + 1 then
      (cutWeightPrefix w (d + 1 - wt y)).map fun ps => (y :: ps.1, ps.2) else none

theorem cutWeightPrefix_zero (w : List Y) : cutWeightPrefix wt w 0 = some ([], w) := by
  cases w <;> rfl

theorem prefixCut_cons_succ (y : Y) (w : List Y) (d : ℕ) : cutWeightPrefix wt (y :: w) (d + 1) =
    if wt y ≤ d + 1 then (cutWeightPrefix wt w (d + 1 - wt y)).map fun ps => (y :: ps.1, ps.2)
    else none := rfl

theorem append_eq_and_sum_eq_of_prefixCut_eq_some : ∀ (w : List Y) (d : ℕ) (p s : List Y), cutWeightPrefix wt w d = some (p, s) →
    p ++ s = w ∧ (p.map wt).sum = d := by
  intro w
  induction w with
  | nil =>
    intro d p s h
    cases d with
    | zero =>
      rw [cutWeightPrefix_zero] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp
    | succ d => exact absurd h (by simp [cutWeightPrefix])
  | cons y w ih =>
    intro d p s h
    cases d with
    | zero =>
      rw [cutWeightPrefix_zero] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp
    | succ d =>
      rw [prefixCut_cons_succ] at h
      by_cases hy : wt y ≤ d + 1
      · rw [if_pos hy] at h
        rcases hc : cutWeightPrefix wt w (d + 1 - wt y) with _ | ⟨p', s'⟩
        · rw [hc] at h; exact absurd h (by simp)
        · rw [hc] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          obtain ⟨e1, e2⟩ := ih _ _ _ hc
          refine ⟨by simp [e1], ?_⟩
          simp only [List.map_cons, List.sum_cons, e2]
          omega
      · rw [if_neg hy] at h; exact absurd h (by simp)

theorem prefixCut_append_of_le_sum (s : List Y) : ∀ (w : List Y) (d : ℕ), d ≤ (w.map wt).sum →
    cutWeightPrefix wt (w ++ s) d = (cutWeightPrefix wt w d).map fun ps => (ps.1, ps.2 ++ s) := by
  intro w
  induction w with
  | nil =>
    intro d hd
    have : d = 0 := by simpa using hd
    subst this
    simp [cutWeightPrefix_zero]
  | cons y w ih =>
    intro d hd
    cases d with
    | zero => simp [cutWeightPrefix_zero]
    | succ d =>
      rw [List.cons_append, prefixCut_cons_succ, prefixCut_cons_succ]
      simp only [List.map_cons, List.sum_cons] at hd
      by_cases hy : wt y ≤ d + 1
      · rw [if_pos hy, if_pos hy, ih _ (by omega)]
        cases cutWeightPrefix wt w (d + 1 - wt y) <;> rfl
      · rw [if_neg hy, if_neg hy]; rfl

theorem prefixCut_eq_some_nil_of_sum_eq (hw : ∀ y : Y, 1 ≤ wt y) :
    ∀ (w : List Y) (d : ℕ), (w.map wt).sum = d → cutWeightPrefix wt w d = some (w, []) := by
  intro w
  induction w with
  | nil => intro d hd; subst hd; rfl
  | cons y w ih =>
    intro d hd
    simp only [List.map_cons, List.sum_cons] at hd
    have := hw y
    cases d with
    | zero => omega
    | succ d =>
      rw [prefixCut_cons_succ, if_pos (by omega), ih _ (by omega)]
      rfl

theorem basisFreeMonoid_eq_word (w : FreeMonoid Y) :
    FreeAlgebra.basisFreeMonoid (ZMod l) Y w = word l w := by
  simp [FreeAlgebra.basisFreeMonoid, FreeAlgebra.equivMonoidAlgebraFreeMonoid, word]

theorem freeAlgebra_word_mul (a b : FreeMonoid Y) : word l (a * b) = word l a * word l b := by
  simp [word]

theorem freeAlgebra_word_one : word l (1 : FreeMonoid Y) = 1 := by simp [word]

def prefixCutOnWord (d : ℕ) (φ : T l Y →ₗ[ZMod l] ZMod l) (w : FreeMonoid Y) : T l Y :=
  (cutWeightPrefix wt w.toList d).elim 0 fun ps =>
    φ (word l (FreeMonoid.ofList ps.1)) • word l (FreeMonoid.ofList ps.2)

def prefixCutLinearMap (d : ℕ) (φ : T l Y →ₗ[ZMod l] ZMod l) : T l Y →ₗ[ZMod l] T l Y :=
  (FreeAlgebra.basisFreeMonoid (ZMod l) Y).constr (ZMod l) (prefixCutOnWord l wt d φ)

theorem prefixCutLinearMap_word (d : ℕ) (φ : T l Y →ₗ[ZMod l] ZMod l) (w : FreeMonoid Y) :
    prefixCutLinearMap l wt d φ (word l w) = prefixCutOnWord l wt d φ w := by
  rw [← basisFreeMonoid_eq_word, prefixCutLinearMap, Module.Basis.constr_basis]

theorem prefixCutLinearMap_eq_algebraMap_of_homogeneous (hw : ∀ y : Y, 1 ≤ wt y) (d : ℕ) (φ : T l Y →ₗ[ZMod l] ZMod l) :
    ∀ e ∈ HomogeneousSubmodule₂ l wt d, prefixCutLinearMap l wt d φ e = algebraMap (ZMod l) (T l Y) (φ e) := by
  have : HomogeneousSubmodule₂ l wt d ≤ LinearMap.eqLocus (prefixCutLinearMap l wt d φ)
      ((Algebra.linearMap (ZMod l) (T l Y)).comp φ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw', rfl⟩
    change prefixCutLinearMap l wt d φ (word l w) = algebraMap (ZMod l) (T l Y) (φ (word l w))
    rw [prefixCutLinearMap_word, prefixCutOnWord, prefixCut_eq_some_nil_of_sum_eq wt hw w.toList d hw']
    simp [freeAlgebra_word_one, Algebra.algebraMap_eq_smul_one]
  intro e he
  exact this he

theorem prefixCutLinearMap_mem_homogeneous (d : ℕ) (φ : T l Y →ₗ[ZMod l] ZMod l) (k : ℕ) :
    ∀ v ∈ HomogeneousSubmodule₂ l wt (d + k), prefixCutLinearMap l wt d φ v ∈ HomogeneousSubmodule₂ l wt k := by
  have : HomogeneousSubmodule₂ l wt (d + k) ≤ (HomogeneousSubmodule₂ l wt k).comap (prefixCutLinearMap l wt d φ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw', rfl⟩
    change prefixCutLinearMap l wt d φ (word l w) ∈ HomogeneousSubmodule₂ l wt k
    rw [prefixCutLinearMap_word, prefixCutOnWord]
    rcases hc : cutWeightPrefix wt w.toList d with _ | ⟨p, s⟩
    · exact Submodule.zero_mem _
    · obtain ⟨e1, e2⟩ := append_eq_and_sum_eq_of_prefixCut_eq_some wt _ _ _ _ hc
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨FreeMonoid.ofList s, ?_, rfl⟩)
      have h3 : ((p ++ s).map wt).sum = d + k := by rw [e1]; exact hw'
      rw [List.map_append, List.sum_append, e2] at h3
      change (s.map wt).sum = k
      omega
  intro v hv
  exact this hv

theorem prefixCutLinearMap_mul_of_homogeneous (d : ℕ) (φ : T l Y →ₗ[ZMod l] ZMod l) (k : ℕ) :
    ∀ v ∈ HomogeneousSubmodule₂ l wt (d + k), ∀ t : T l Y, prefixCutLinearMap l wt d φ (v * t) = prefixCutLinearMap l wt d φ v * t := by
  intro v hv t
  have : HomogeneousSubmodule₂ l wt (d + k) ≤ LinearMap.eqLocus
      ((prefixCutLinearMap l wt d φ).comp (LinearMap.mulRight (ZMod l) t))
      ((LinearMap.mulRight (ZMod l) t).comp (prefixCutLinearMap l wt d φ)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw', rfl⟩
    have hd : d ≤ (w.toList.map wt).sum := by
      have : (w.toList.map wt).sum = d + k := hw'
      omega
    have key : (prefixCutLinearMap l wt d φ).comp (LinearMap.mulLeft (ZMod l) (word l w)) =
        LinearMap.mulLeft (ZMod l) (prefixCutLinearMap l wt d φ (word l w)) := by
      refine (FreeAlgebra.basisFreeMonoid (ZMod l) Y).ext fun s => ?_
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, basisFreeMonoid_eq_word,
        ← freeAlgebra_word_mul, prefixCutLinearMap_word, prefixCutLinearMap_word, prefixCutOnWord, prefixCutOnWord, FreeMonoid.toList_mul,
        prefixCut_append_of_le_sum wt _ _ _ hd]
      rcases cutWeightPrefix wt w.toList d with _ | ⟨p, q⟩
      · simp
      · simp [FreeMonoid.ofList_append, freeAlgebra_word_mul]
    exact LinearMap.congr_fun key t
  exact this hv

end

theorem prefixCutAlongLinearForm_holds (l : ℕ) [Fact l.Prime] : SecondAuxiliaryStatement l := by
  intro Y wt hw d φ
  exact ⟨prefixCutLinearMap l wt d φ, prefixCutLinearMap_eq_algebraMap_of_homogeneous l wt hw d φ,
    fun k v hv => ⟨prefixCutLinearMap_mem_homogeneous l wt d φ k v hv, prefixCutLinearMap_mul_of_homogeneous l wt d φ k v hv⟩⟩

end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
