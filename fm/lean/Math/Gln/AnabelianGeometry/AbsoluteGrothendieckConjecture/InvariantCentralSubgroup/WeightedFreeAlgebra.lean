import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
open AbsoluteGrothendieck.SecondMomentDistributions TensorProduct
noncomputable section
variable (l : ℕ) [Fact l.Prime] {Y : Type} (wt : Y → ℕ)

theorem freeWord_mul (w w' : FreeMonoid Y) : word l (w * w') = word l w * word l w' :=
  map_mul (FreeMonoid.lift (FreeAlgebra.ι (ZMod l))) w w'

theorem freeWord_one : word l (1 : FreeMonoid Y) = 1 :=
  map_one (FreeMonoid.lift (FreeAlgebra.ι (ZMod l)))

theorem freeWord_of (y : Y) : word l (FreeMonoid.of y) = FreeAlgebra.ι (ZMod l) y :=
  FreeMonoid.lift_eval_of _ _

theorem weightedDeg_mul (w w' : FreeMonoid Y) : deg wt (w * w') = deg wt w + deg wt w' := by
  simp [deg, FreeMonoid.toList_mul]

theorem weightedDeg_one : deg wt (1 : FreeMonoid Y) = 0 := rfl

theorem weightedDeg_of (y : Y) : deg wt (FreeMonoid.of y) = wt y := by
  simp [deg, FreeMonoid.toList_of]

theorem word_eq_basisFreeMonoid (w : FreeMonoid Y) : word l w = FreeAlgebra.basisFreeMonoid (ZMod l) Y w := by
  simp [FreeAlgebra.basisFreeMonoid, word, FreeAlgebra.equivMonoidAlgebraFreeMonoid]

theorem homogeneous_le_of_word_mem {n : ℕ} {P : Submodule (ZMod l) (T l Y)}
    (h : ∀ w : FreeMonoid Y, deg wt w = n → word l w ∈ P) : HomogeneousSubmodule₂ l wt n ≤ P := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  exact h w hw

theorem orderFiltration_le_of_word_mem {n : ℕ} {P : Submodule (ZMod l) (T l Y)}
    (h : ∀ w : FreeMonoid Y, n ≤ deg wt w → word l w ∈ P) : J l wt n ≤ P := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  exact h w hw

theorem tensorFiltration_le_of_word_mem {n : ℕ} {P : Submodule (ZMod l) (T l Y ⊗[ZMod l] T l Y)}
    (h : ∀ w w' : FreeMonoid Y, n ≤ deg wt w + deg wt w' → word l w ⊗ₜ[ZMod l] word l w' ∈ P) :
    J2 l wt n ≤ P := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, w', hw, rfl⟩
  exact h w w' hw

theorem word_mem_homogeneous {n : ℕ} {w : FreeMonoid Y} (h : deg wt w = n) : word l w ∈ HomogeneousSubmodule₂ l wt n :=
  Submodule.subset_span ⟨w, h, rfl⟩

theorem word_mem_orderFiltration {n : ℕ} {w : FreeMonoid Y} (h : n ≤ deg wt w) : word l w ∈ J l wt n :=
  Submodule.subset_span ⟨w, h, rfl⟩

theorem word_tmul_mem_tensorFiltration {n : ℕ} {w w' : FreeMonoid Y} (h : n ≤ deg wt w + deg wt w') :
    word l w ⊗ₜ[ZMod l] word l w' ∈ J2 l wt n :=
  Submodule.subset_span ⟨w, w', h, rfl⟩

theorem mul_mem_of_mem_span_of_mem_span {A : Type} [Ring A] [Algebra (ZMod l) A] {S1 S2 : Set A}
    {P : Submodule (ZMod l) A} (h : ∀ a ∈ S1, ∀ b ∈ S2, a * b ∈ P) {s t : A}
    (hs : s ∈ Submodule.span (ZMod l) S1) (ht : t ∈ Submodule.span (ZMod l) S2) : s * t ∈ P := by
  have h1 := Submodule.mul_mem_mul hs ht
  rw [Submodule.span_mul_span] at h1
  refine (Submodule.span_le.2 ?_) h1
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

theorem mul_mem_weightedHomogeneous {m n : ℕ} {s t : T l Y} (hs : s ∈ HomogeneousSubmodule₂ l wt m) (ht : t ∈ HomogeneousSubmodule₂ l wt n) :
    s * t ∈ HomogeneousSubmodule₂ l wt (m + n) := by
  refine mul_mem_of_mem_span_of_mem_span l ?_ hs ht
  rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
  rw [← freeWord_mul]
  exact word_mem_homogeneous l wt (by rw [weightedDeg_mul, hw, hw'])

theorem weightedHomogeneous_mul_le (m n : ℕ) : HomogeneousSubmodule₂ l wt m * HomogeneousSubmodule₂ l wt n ≤ HomogeneousSubmodule₂ l wt (m + n) :=
  Submodule.mul_le.2 fun _ hs _ ht => mul_mem_weightedHomogeneous l wt hs ht

theorem mul_mem_orderFiltration₂ {m n : ℕ} {s t : T l Y} (hs : s ∈ J l wt m) (ht : t ∈ J l wt n) :
    s * t ∈ J l wt (m + n) := by
  refine mul_mem_of_mem_span_of_mem_span l ?_ hs ht
  rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
  rw [← freeWord_mul]
  exact word_mem_orderFiltration l wt (by rw [weightedDeg_mul]; omega)

theorem mul_mem_tensorFiltration {m n : ℕ} {s t : T l Y ⊗[ZMod l] T l Y} (hs : s ∈ J2 l wt m)
    (ht : t ∈ J2 l wt n) : s * t ∈ J2 l wt (m + n) := by
  refine mul_mem_of_mem_span_of_mem_span l ?_ hs ht
  rintro _ ⟨w, v, hw, rfl⟩ _ ⟨w', v', hw', rfl⟩
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← freeWord_mul, ← freeWord_mul]
  exact word_tmul_mem_tensorFiltration l wt (by rw [weightedDeg_mul, weightedDeg_mul]; omega)

theorem homogeneous_le_orderFiltration (n : ℕ) : HomogeneousSubmodule₂ l wt n ≤ J l wt n :=
  homogeneous_le_of_word_mem l wt fun _ hw => word_mem_orderFiltration l wt hw.ge

theorem orderFiltration_antitone₂ {m n : ℕ} (h : m ≤ n) : J l wt n ≤ J l wt m :=
  orderFiltration_le_of_word_mem l wt fun _ hw => word_mem_orderFiltration l wt (h.trans hw)

theorem tensorFiltration_antitone {m n : ℕ} (h : m ≤ n) : J2 l wt n ≤ J2 l wt m :=
  tensorFiltration_le_of_word_mem l wt fun _ _ hw => word_tmul_mem_tensorFiltration l wt (h.trans hw)

theorem orderFiltration_zero : J l wt 0 = ⊤ := by
  rw [eq_top_iff, ← (FreeAlgebra.basisFreeMonoid (ZMod l) Y).span_eq]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, rfl⟩
  rw [← word_eq_basisFreeMonoid]
  exact word_mem_orderFiltration l wt (Nat.zero_le _)

theorem mem_orderFiltration_zero (t : T l Y) : t ∈ J l wt 0 := by
  rw [orderFiltration_zero]; exact Submodule.mem_top

theorem orderFiltration_mul_mem_left {n : ℕ} (s : T l Y) {t : T l Y} (ht : t ∈ J l wt n) : s * t ∈ J l wt n := by
  simpa using mul_mem_orderFiltration₂ l wt (mem_orderFiltration_zero l wt s) ht

theorem orderFiltration_mul_mem_right {n : ℕ} {s : T l Y} (hs : s ∈ J l wt n) (t : T l Y) : s * t ∈ J l wt n :=
  (mul_mem_orderFiltration₂ l wt hs (mem_orderFiltration_zero l wt t) :)

theorem tmul_mem_tensorFiltration {m n : ℕ} {s t : T l Y} (hs : s ∈ J l wt m) (ht : t ∈ J l wt n) :
    s ⊗ₜ[ZMod l] t ∈ J2 l wt (m + n) := by
  have h1 : J l wt m ≤ (J2 l wt (m + n)).comap ((TensorProduct.mk (ZMod l) _ _).flip t) := by
    refine orderFiltration_le_of_word_mem l wt fun w hw => ?_
    have h2 : J l wt n ≤ (J2 l wt (m + n)).comap (TensorProduct.mk (ZMod l) _ _ (word l w)) :=
      orderFiltration_le_of_word_mem l wt fun w' hw' => word_tmul_mem_tensorFiltration l wt (Nat.add_le_add hw hw')
    exact h2 ht
  exact h1 hs

theorem mem_tensorFiltration_zero (t : T l Y ⊗[ZMod l] T l Y) : t ∈ J2 l wt 0 := by
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul a b => exact (tmul_mem_tensorFiltration l wt (mem_orderFiltration_zero l wt a) (mem_orderFiltration_zero l wt b) :)
  | add a b ha hb => exact add_mem ha hb

theorem tensorFiltration_zero : J2 l wt 0 = ⊤ := eq_top_iff.2 fun t _ => mem_tensorFiltration_zero l wt t

theorem generator_mem_homogeneous (y : Y) : FreeAlgebra.ι (ZMod l) y ∈ HomogeneousSubmodule₂ l wt (wt y) := by
  rw [← freeWord_of]; exact word_mem_homogeneous l wt (weightedDeg_of wt y)

theorem generator_mem_orderFiltration (y : Y) : FreeAlgebra.ι (ZMod l) y ∈ J l wt (wt y) :=
  homogeneous_le_orderFiltration l wt _ (generator_mem_homogeneous l wt y)

theorem one_mem_homogeneous_zero : (1 : T l Y) ∈ HomogeneousSubmodule₂ l wt 0 := by
  rw [← freeWord_one]; exact word_mem_homogeneous l wt rfl

theorem pow_mem_weightedHomogeneous {n : ℕ} {t : T l Y} (ht : t ∈ HomogeneousSubmodule₂ l wt n) (k : ℕ) : t ^ k ∈ HomogeneousSubmodule₂ l wt (n * k) := by
  induction k with
  | zero => simpa using one_mem_homogeneous_zero l wt
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact mul_mem_weightedHomogeneous l wt ih ht

theorem pow_mem_orderFiltration {n : ℕ} {t : T l Y} (ht : t ∈ J l wt n) (k : ℕ) : t ^ k ∈ J l wt (n * k) := by
  induction k with
  | zero => exact mem_orderFiltration_zero l wt _
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact mul_mem_orderFiltration₂ l wt ih ht

def weightedDegreeProj (n : ℕ) : T l Y →ₗ[ZMod l] T l Y :=
  (FreeAlgebra.basisFreeMonoid (ZMod l) Y).constr (ZMod l)
    fun w : FreeMonoid Y => if deg wt w = n then word l w else 0

theorem weightedDegreeProj_word (n : ℕ) (w : FreeMonoid Y) :
    weightedDegreeProj l wt n (word l w) = if deg wt w = n then word l w else 0 := by
  have h := (FreeAlgebra.basisFreeMonoid (ZMod l) Y).constr_basis (ZMod l)
    (fun w : FreeMonoid Y => if deg wt w = n then word l w else 0) w
  rw [← word_eq_basisFreeMonoid] at h
  exact h

theorem weightedDegreeProj_mem_homogeneous (n : ℕ) (t : T l Y) : weightedDegreeProj l wt n t ∈ HomogeneousSubmodule₂ l wt n := by
  have h : J l wt 0 ≤ (HomogeneousSubmodule₂ l wt n).comap (weightedDegreeProj l wt n) := by
    refine orderFiltration_le_of_word_mem l wt fun w _ => ?_
    rw [Submodule.mem_comap, weightedDegreeProj_word]
    split_ifs with hw
    · exact word_mem_homogeneous l wt hw
    · exact zero_mem _
  exact h (mem_orderFiltration_zero l wt t)

theorem weightedDegreeProj_of_mem_homogeneous {n : ℕ} {t : T l Y} (ht : t ∈ HomogeneousSubmodule₂ l wt n) : weightedDegreeProj l wt n t = t := by
  have h : HomogeneousSubmodule₂ l wt n ≤ LinearMap.eqLocus (weightedDegreeProj l wt n) LinearMap.id := by
    refine homogeneous_le_of_word_mem l wt fun w hw => ?_
    rw [LinearMap.mem_eqLocus, weightedDegreeProj_word, if_pos hw]; rfl
  exact h ht

theorem weightedDegreeProj_eq_zero_of_ne {m n : ℕ} (hmn : m ≠ n) {t : T l Y} (ht : t ∈ HomogeneousSubmodule₂ l wt m) :
    weightedDegreeProj l wt n t = 0 := by
  have h : HomogeneousSubmodule₂ l wt m ≤ LinearMap.ker (weightedDegreeProj l wt n) := by
    refine homogeneous_le_of_word_mem l wt fun w hw => ?_
    rw [LinearMap.mem_ker, weightedDegreeProj_word, if_neg (by omega)]
  exact h ht

theorem weightedDegreeProj_eq_zero_of_lt {m n : ℕ} (hmn : n < m) {t : T l Y} (ht : t ∈ J l wt m) :
    weightedDegreeProj l wt n t = 0 := by
  have h : J l wt m ≤ LinearMap.ker (weightedDegreeProj l wt n) := by
    refine orderFiltration_le_of_word_mem l wt fun w hw => ?_
    rw [LinearMap.mem_ker, weightedDegreeProj_word, if_neg (by omega)]
  exact h ht

theorem weightedDegreeProj_eq_zero_of_mem_succ {n : ℕ} {t : T l Y} (ht : t ∈ J l wt (n + 1)) : weightedDegreeProj l wt n t = 0 :=
  weightedDegreeProj_eq_zero_of_lt l wt (Nat.lt_succ_self n) ht

theorem sub_weightedDegreeProj_mem_succ {n : ℕ} {t : T l Y} (ht : t ∈ J l wt n) :
    t - weightedDegreeProj l wt n t ∈ J l wt (n + 1) := by
  have h : J l wt n ≤ (J l wt (n + 1)).comap (LinearMap.id - weightedDegreeProj l wt n) := by
    refine orderFiltration_le_of_word_mem l wt fun w hw => ?_
    rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply, weightedDegreeProj_word]
    split_ifs with h1
    · rw [sub_self]; exact zero_mem _
    · rw [sub_zero]; exact word_mem_orderFiltration l wt (by omega)
  exact h ht

theorem weightedDegreeProj_eq_zero_iff {n : ℕ} {t : T l Y} (ht : t ∈ J l wt n) :
    weightedDegreeProj l wt n t = 0 ↔ t ∈ J l wt (n + 1) :=
  ⟨fun h => by simpa [h] using sub_weightedDegreeProj_mem_succ l wt ht, weightedDegreeProj_eq_zero_of_mem_succ l wt⟩

theorem eq_zero_of_homogeneous_of_orderFiltration_succ {n : ℕ} {t : T l Y} (h1 : t ∈ HomogeneousSubmodule₂ l wt n) (h2 : t ∈ J l wt (n + 1)) :
    t = 0 := by
  rw [← weightedDegreeProj_of_mem_homogeneous l wt h1, weightedDegreeProj_eq_zero_of_mem_succ l wt h2]

theorem homogeneous_inf_orderFiltration_succ (n : ℕ) : HomogeneousSubmodule₂ l wt n ⊓ J l wt (n + 1) = ⊥ :=
  eq_bot_iff.2 fun _ ht => eq_zero_of_homogeneous_of_orderFiltration_succ l wt ht.1 ht.2

theorem sub_sum_weightedDegreeProj_mem (t : T l Y) (n : ℕ) :
    t - ∑ k ∈ Finset.range n, weightedDegreeProj l wt k t ∈ J l wt n := by
  induction n with
  | zero => exact mem_orderFiltration_zero l wt _
  | succ n ih =>
    have h := sub_weightedDegreeProj_mem_succ l wt ih
    have hp : weightedDegreeProj l wt n (t - ∑ k ∈ Finset.range n, weightedDegreeProj l wt k t) = weightedDegreeProj l wt n t := by
      rw [map_sub, map_sum, Finset.sum_eq_zero, sub_zero]
      intro k hk
      exact weightedDegreeProj_eq_zero_of_ne l wt (Finset.mem_range.1 hk).ne (weightedDegreeProj_mem_homogeneous l wt k t)
    rw [hp] at h
    rw [Finset.sum_range_succ, ← sub_sub]; exact h

theorem finite_words_deg_le (hW : IsLocallyFinitePositiveWeight wt) (n : ℕ) : {w : FreeMonoid Y | deg wt w ≤ n}.Finite := by
  have : Finite {y : Y // wt y ≤ n} := (hW.2 n).to_subtype
  refine ((List.finite_length_le {y : Y // wt y ≤ n} n).image
    (fun L => FreeMonoid.ofList (L.map Subtype.val))).subset ?_
  intro w hw
  have hw' : (w.toList.map wt).sum ≤ n := hw
  have hle : ∀ y ∈ w.toList, wt y ≤ n := fun y hy =>
    (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hy)).trans hw'
  refine ⟨w.toList.attachWith _ hle, ?_, ?_⟩
  · have h1 := List.length_le_sum_of_one_le (w.toList.map wt) (by
      intro i hi
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hi
      exact hW.1 y)
    simp only [Set.mem_ofPred_eq, List.length_attachWith]
    rw [List.length_map] at h1
    exact h1.trans hw'
  · simp

theorem weightedHomogeneous_module_finite (hW : IsLocallyFinitePositiveWeight wt) (n : ℕ) : Module.Finite (ZMod l) (HomogeneousSubmodule₂ l wt n) := by
  refine Module.Finite.span_of_finite (ZMod l) ?_
  refine ((finite_words_deg_le wt hW n).image (word l)).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, hw.le, rfl⟩

theorem weightedHomogeneous_finite (hW : IsLocallyFinitePositiveWeight wt) (n : ℕ) : Finite (HomogeneousSubmodule₂ l wt n) :=
  haveI := weightedHomogeneous_module_finite l wt hW n
  Module.finite_of_finite (ZMod l)

theorem finite_quotient_orderFiltration (hW : IsLocallyFinitePositiveWeight wt) (n : ℕ) : Finite (T l Y ⧸ J l wt n) := by
  have : ∀ k : Fin n, Finite (HomogeneousSubmodule₂ l wt k) := fun k => weightedHomogeneous_finite l wt hW k
  refine Finite.of_surjective (fun v : (k : Fin n) → HomogeneousSubmodule₂ l wt k =>
    (Submodule.Quotient.mk (∑ k : Fin n, (v k : T l Y)) : T l Y ⧸ J l wt n)) fun q => ?_
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  refine ⟨fun k => ⟨weightedDegreeProj l wt k t, weightedDegreeProj_mem_homogeneous l wt k t⟩, ?_⟩
  refine ((Submodule.Quotient.eq _).2 ?_).symm
  have h := sub_sum_weightedDegreeProj_mem l wt t n
  rwa [← Fin.sum_univ_eq_sum_range (fun k : ℕ => weightedDegreeProj l wt k t)] at h

section Maps
variable {S : Type} [Ring S] [Algebra (ZMod l) S] (I : ℕ → Submodule (ZMod l) S)

theorem algHom_orderFiltration_mem (h0 : (1 : S) ∈ I 0) (hanti : ∀ k : ℕ, I (k + 1) ≤ I k)
    (hmul : ∀ j k : ℕ, ∀ s ∈ I j, ∀ t ∈ I k, s * t ∈ I (j + k))
    (ψ : T l Y →ₐ[ZMod l] S) (hψ : ∀ y : Y, ψ (FreeAlgebra.ι (ZMod l) y) ∈ I (wt y))
    (k : ℕ) : ∀ t ∈ J l wt k, ψ t ∈ I k := by
  have hw : ∀ w : FreeMonoid Y, ψ (word l w) ∈ I (deg wt w) := by
    intro w
    refine FreeMonoid.inductionOn' w ?_ ?_
    · rw [freeWord_one, map_one]; exact h0
    · intro y v ih
      rw [freeWord_mul, freeWord_of, weightedDeg_mul, weightedDeg_of, map_mul]
      exact hmul _ _ _ (hψ y) _ ih
  have hle : J l wt k ≤ (I k).comap ψ.toLinearMap :=
    orderFiltration_le_of_word_mem l wt fun w h => antitone_nat_of_succ_le hanti h (hw w)
  exact fun t ht => hle ht

theorem algHom_sub_orderFiltration_mem_succ (h0 : (1 : S) ∈ I 0) (hanti : ∀ k : ℕ, I (k + 1) ≤ I k)
    (hmul : ∀ j k : ℕ, ∀ s ∈ I j, ∀ t ∈ I k, s * t ∈ I (j + k))
    (ψ ψ' : T l Y →ₐ[ZMod l] S) (hψ : ∀ y : Y, ψ (FreeAlgebra.ι (ZMod l) y) ∈ I (wt y))
    (hd : ∀ y : Y, ψ' (FreeAlgebra.ι (ZMod l) y) - ψ (FreeAlgebra.ι (ZMod l) y) ∈ I (wt y + 1))
    (k : ℕ) : ∀ t ∈ J l wt k, ψ' t - ψ t ∈ I (k + 1) := by
  have hψ' : ∀ y : Y, ψ' (FreeAlgebra.ι (ZMod l) y) ∈ I (wt y) := fun y => by
    simpa using add_mem (hanti _ (hd y)) (hψ y)
  have hw : ∀ w : FreeMonoid Y, ψ' (word l w) - ψ (word l w) ∈ I (deg wt w + 1) := by
    intro w
    refine FreeMonoid.inductionOn' w ?_ ?_
    · rw [freeWord_one, map_one, map_one, sub_self]; exact zero_mem _
    · intro y v ih
      rw [freeWord_mul, freeWord_of, weightedDeg_mul, weightedDeg_of, map_mul, map_mul]
      have h1 := hmul _ _ _ (hd y) _
        (algHom_orderFiltration_mem l wt I h0 hanti hmul ψ' hψ' _ _ (word_mem_orderFiltration l wt (le_refl (deg wt v))))
      have h2 := hmul _ _ _ (hψ y) _ ih
      rw [Nat.add_right_comm] at h1
      rw [← Nat.add_assoc] at h2
      have h3 := add_mem h1 h2
      rwa [sub_mul, mul_sub, sub_add_sub_cancel] at h3
  have hle : J l wt k ≤ (I (k + 1)).comap (ψ'.toLinearMap - ψ.toLinearMap) :=
    orderFiltration_le_of_word_mem l wt fun w h => antitone_nat_of_succ_le hanti (Nat.succ_le_succ h) (hw w)
  exact fun t ht => hle ht
end Maps

theorem coproduct_generator (y : Y) : cop l Y (FreeAlgebra.ι (ZMod l) y) =
    FreeAlgebra.ι (ZMod l) y ⊗ₜ[ZMod l] (1 : T l Y) +
      (1 : T l Y) ⊗ₜ[ZMod l] FreeAlgebra.ι (ZMod l) y :=
  FreeAlgebra.lift_ι_apply _ _

theorem coproduct_generator_mem_tensorFiltration (y : Y) : cop l Y (FreeAlgebra.ι (ZMod l) y) ∈ J2 l wt (wt y) := by
  rw [coproduct_generator]
  refine add_mem (tmul_mem_tensorFiltration l wt (generator_mem_orderFiltration l wt y) (mem_orderFiltration_zero l wt 1) :) ?_
  simpa using tmul_mem_tensorFiltration l wt (mem_orderFiltration_zero l wt 1) (generator_mem_orderFiltration l wt y)

theorem coproduct_mem_tensorFiltration (k : ℕ) : ∀ t ∈ J l wt k, cop l Y t ∈ J2 l wt k :=
  algHom_orderFiltration_mem l wt (J2 l wt) (mem_tensorFiltration_zero l wt 1) (fun k => tensorFiltration_antitone l wt (Nat.le_succ k))
    (fun _ _ _ hs _ ht => mul_mem_tensorFiltration l wt hs ht) (cop l Y) (coproduct_generator_mem_tensorFiltration l wt) k

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
