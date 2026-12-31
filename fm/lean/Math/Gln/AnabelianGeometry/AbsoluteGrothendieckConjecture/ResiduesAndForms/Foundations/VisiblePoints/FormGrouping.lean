import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.MomentData

open MvPolynomial
open scoped Classical

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

section group

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {d : ℕ} {HH : Type}
  [Field HH] [Algebra (GaussCompletion K d) HH] {I : Type} [Fintype I]

def group_n (E : I → Fin (d + 1) → Fin (d + 1) → HH) (i : I) : Fin (d + 1) → HH :=
  fun j => E i 0 j / E i 0 0

def group_M (m : I → K) (E : I → Fin (d + 1) → Fin (d + 1) → HH) (w : Fin (d + 1) → HH) : HH :=
  ∑ i, if (∃ j k, E i j k ≠ 0) ∧ group_n E i = w then extensionConstHom K d HH (m i) * E i 0 0 else 0

def group_T (m : I → K) (E : I → Fin (d + 1) → Fin (d + 1) → HH) : Finset (Fin (d + 1) → HH) :=
  ((Finset.univ.filter fun i => ∃ j k, E i j k ≠ 0).image (group_n E)).filter
    fun w => group_M m E w ≠ 0

theorem group_mem_T {m : I → K} {E : I → Fin (d + 1) → Fin (d + 1) → HH}
    {w : Fin (d + 1) → HH} :
    w ∈ group_T m E ↔ (∃ i, (∃ j k, E i j k ≠ 0) ∧ group_n E i = w) ∧ group_M m E w ≠ 0 := by
  simp only [group_T, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]

variable {D' : Fin (d + 1) → Derivation ℤ HH HH} {m : I → K}
  {E : I → Fin (d + 1) → Fin (d + 1) → HH} {yv : I → Fin (d + 1) → HH} {ρ : I → HH}
  {Γ : Type} [Fintype Γ] {x : Γ → Fin (d + 1) → K}

theorem group_tuple (hdat : formCoeffData K d HH D' m E yv ρ x) {i : I} (hi : ∃ j k, E i j k ≠ 0) :
    ρ i ≠ 0 ∧ (∀ j k, E i j k = ρ i * yv i j * yv i k) ∧ (∀ j, yv i j ≠ 0) ∧
        ∑ j, extensionVar K d HH j * yv i j = 0 ∧
        (∀ j k l, D' l (E i j k) = D' k (E i j l)) ∧
        (∀ j k l, D' l (yv i j / yv i 0) * yv i k = D' k (yv i j / yv i 0) * yv i l) := by
  rcases hdat.2.1 i with h0 | h1
  · obtain ⟨j, k, hjk⟩ := hi
    exact absurd (h0 j k) hjk
  · exact h1

theorem formCoeff_zero_zero_ne_zero (hdat : formCoeffData K d HH D' m E yv ρ x) {i : I} (hi : ∃ j k, E i j k ≠ 0) :
    E i 0 0 ≠ 0 := by
  obtain ⟨hρ, hE, hy, -⟩ := group_tuple hdat hi
  rw [hE]
  exact mul_ne_zero (mul_ne_zero hρ (hy 0)) (hy 0)

theorem group_n_eq (hdat : formCoeffData K d HH D' m E yv ρ x) {i : I} (hi : ∃ j k, E i j k ≠ 0)
    (j : Fin (d + 1)) : group_n E i j = yv i j / yv i 0 := by
  obtain ⟨hρ, hE, hy, -⟩ := group_tuple hdat hi
  unfold group_n
  rw [div_eq_div_iff (formCoeff_zero_zero_ne_zero hdat hi) (hy 0), hE, hE]
  ring

theorem group_n_zero (hdat : formCoeffData K d HH D' m E yv ρ x) {i : I}
    (hi : ∃ j k, E i j k ≠ 0) : group_n E i 0 = 1 :=
  div_self (formCoeff_zero_zero_ne_zero hdat hi)

theorem group_n_ne (hdat : formCoeffData K d HH D' m E yv ρ x) {i : I} (hi : ∃ j k, E i j k ≠ 0)
    (j : Fin (d + 1)) : group_n E i j ≠ 0 := by
  obtain ⟨hρ, hE, hy, -⟩ := group_tuple hdat hi
  rw [group_n_eq hdat hi]
  exact div_ne_zero (hy j) (hy 0)

theorem group_E_eq (hdat : formCoeffData K d HH D' m E yv ρ x) {i : I} (hi : ∃ j k, E i j k ≠ 0)
    (j k : Fin (d + 1)) : E i j k = E i 0 0 * group_n E i j * group_n E i k := by
  obtain ⟨hρ, hE, hy, -⟩ := group_tuple hdat hi
  rw [group_n_eq hdat hi, group_n_eq hdat hi, hE, hE]
  have h0 := hy 0
  field_simp

theorem group_prop_iff (hdat : formCoeffData K d HH D' m E yv ρ x) {i : I}
    (hi : ∃ j k, E i j k ≠ 0) (v : Fin (d + 1) → HH) :
    areProportional (yv i) v ↔ v 0 ≠ 0 ∧ group_n E i = fun l => v l / v 0 := by
  obtain ⟨hρ, hE, hy, -⟩ := group_tuple hdat hi
  constructor
  · rintro ⟨c, hc, hv⟩
    have h0 : v 0 ≠ 0 := by
      intro h
      apply hy 0
      rw [hv 0, h, mul_zero]
    refine ⟨h0, funext fun l => ?_⟩
    rw [group_n_eq hdat hi, hv l, hv 0, mul_div_mul_left _ _ hc]
  · rintro ⟨h0, hn⟩
    refine ⟨yv i 0 / v 0, div_ne_zero (hy 0) h0, fun l => ?_⟩
    have h := congrFun hn l
    rw [group_n_eq hdat hi, div_eq_div_iff (hy 0) h0] at h
    rw [div_mul_eq_mul_div, eq_div_iff h0]
    linear_combination h

theorem group_Mww (hdat : formCoeffData K d HH D' m E yv ρ x) (w : Fin (d + 1) → HH)
    (j k : Fin (d + 1)) :
    group_M m E w * w j * w k = ∑ i, if (∃ j k, E i j k ≠ 0) ∧ group_n E i = w
      then extensionConstHom K d HH (m i) * E i j k else 0 := by
  unfold group_M
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [group_E_eq hdat h.1 j k, ← h.2]
    ring
  · simp

theorem groupedCoeff_mul_coord_eq_sum (hdat : formCoeffData K d HH D' m E yv ρ x) (w : Fin (d + 1) → HH)
    (k : Fin (d + 1)) :
    group_M m E w * w k = ∑ i, if (∃ j k, E i j k ≠ 0) ∧ group_n E i = w
      then extensionConstHom K d HH (m i) * E i 0 k else 0 := by
  unfold group_M
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [← h.2, mul_assoc]
    congr 1
    have h0 := formCoeff_zero_zero_ne_zero hdat h.1
    unfold group_n
    field_simp
  · simp

theorem group_sum_v (hdat : formCoeffData K d HH D' m E yv ρ x) (v : Fin (d + 1) → HH)
    (j k : Fin (d + 1)) :
    ∑ i, (if (∃ j k, E i j k ≠ 0) ∧ areProportional (yv i) v
          then extensionConstHom K d HH (m i) * E i j k else 0) =
      if v 0 = 0 then 0 else group_M m E (fun l => v l / v 0) * (v j / v 0) * (v k / v 0) := by
  split_ifs with hv0
  · refine Finset.sum_eq_zero fun i _ => if_neg ?_
    rintro ⟨hi, hp⟩
    exact ((group_prop_iff hdat hi v).1 hp).1 hv0
  · rw [show group_M m E (fun l => v l / v 0) * (v j / v 0) * (v k / v 0) = _ from
      group_Mww hdat (fun l => v l / v 0) j k]
    refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    constructor
    · rintro ⟨hi, hp⟩
      exact ⟨hi, ((group_prop_iff hdat hi v).1 hp).2⟩
    · rintro ⟨hi, hn⟩
      exact ⟨hi, (group_prop_iff hdat hi v).2 ⟨hv0, hn⟩⟩

theorem group_σκ (σ : HH ≃ₐ[GaussCompletion K d] HH) (c : K) :
    σ (extensionConstHom K d HH c) = extensionConstHom K d HH c :=
  σ.commutes _

theorem group_nz_perm (σ : HH ≃ₐ[GaussCompletion K d] HH) (π : Equiv.Perm I)
    (hπ : ∀ i, m (π i) = m i ∧ ∀ j k, σ (E i j k) = E (π i) j k) (i : I) :
    (∃ j k, E (π i) j k ≠ 0) ↔ ∃ j k, E i j k ≠ 0 := by
  constructor
  · rintro ⟨j, k, h⟩
    refine ⟨j, k, fun h0 => h ?_⟩
    rw [← (hπ i).2 j k, h0, map_zero]
  · rintro ⟨j, k, h⟩
    refine ⟨j, k, fun h0 => h ?_⟩
    apply σ.injective
    rw [(hπ i).2 j k, h0, map_zero]

theorem group_n_σ (σ : HH ≃ₐ[GaussCompletion K d] HH) (π : Equiv.Perm I)
    (hπ : ∀ i, m (π i) = m i ∧ ∀ j k, σ (E i j k) = E (π i) j k) (i : I) :
    group_n E (π i) = fun j => σ (group_n E i j) := by
  funext j
  simp only [group_n, map_div₀, (hπ i).2]

theorem group_M_σ (σ : HH ≃ₐ[GaussCompletion K d] HH) (π : Equiv.Perm I)
    (hπ : ∀ i, m (π i) = m i ∧ ∀ j k, σ (E i j k) = E (π i) j k) (w : Fin (d + 1) → HH) :
    σ (group_M m E w) = group_M m E (fun j => σ (w j)) := by
  unfold group_M
  rw [map_sum]
  conv_rhs => rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : (group_n E (π i) = fun j => σ (w j)) ↔ group_n E i = w := by
    rw [group_n_σ σ π hπ i]
    constructor
    · intro h
      funext j
      exact σ.injective (congrFun h j)
    · intro h
      rw [h]
  rw [apply_ite σ, map_zero, map_mul, group_σκ, (hπ i).2, (hπ i).1]
  exact if_congr (and_congr (group_nz_perm σ π hπ i).symm heq.symm) rfl rfl

theorem group_Dκ [CompleteSpace K] [CharZero K]
    (hD : ∀ j f, D' j (algebraMap _ HH f) = algebraMap _ HH (gaussCompletionPderiv K d j f))
    (l : Fin (d + 1)) (c : K) (e : HH) :
    D' l (extensionConstHom K d HH c * e) = extensionConstHom K d HH c * D' l e := by
  have h0 : D' l (extensionConstHom K d HH c) = 0 := extended_derivation_const_eq_zero D' hD l c
  rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]

end group

theorem coordinateDataOfForms_thm (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH]
    [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
    (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (I : Type) [Fintype I] (m : I → K) (E : I → Fin (d + 1) → Fin (d + 1) → HH)
    (yv : I → Fin (d + 1) → HH) (ρ : I → HH) (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K)
    (hdat : formCoeffData K d HH D' m E yv ρ x) :
    ∃ (Y : Type) (_ : Fintype Y) (u : Y → Fin (d + 1) → HH) (M : Y → HH),
      isHyperplaneMomentData K d HH D' u M x ∧
      (∀ y j k, ∑ i, (if (∃ j k, E i j k ≠ 0) ∧ areProportional (yv i) (u y)
          then extensionConstHom K d HH (m i) * E i j k else 0) = M y * u y j * u y k) ∧
      (∀ v : Fin (d + 1) → HH, v ≠ 0 → (∀ y, ¬ areProportional v (u y)) → ∀ j k,
        ∑ i, (if (∃ j k, E i j k ≠ 0) ∧ areProportional (yv i) v
          then extensionConstHom K d HH (m i) * E i j k else 0) = 0) := by
  have hmemT : ∀ y : {w // w ∈ group_T m E},
      ∃ i, (∃ j k, E i j k ≠ 0) ∧ group_n E i = y.1 := fun y => (group_mem_T.1 y.2).1
  refine ⟨{w // w ∈ group_T m E}, inferInstance, fun y => y.1, fun y => group_M m E y.1,
    ⟨hdat.1, Subtype.val_injective, ?_, ?_, ?_, ?_, ?_, ?_, hdat.2.2.2.1, ?_, ?_⟩, ?_, ?_⟩
  · intro y
    obtain ⟨i, hi, hn⟩ := hmemT y
    show y.1 0 = 1
    rw [← hn]
    exact group_n_zero hdat hi
  · intro y j
    obtain ⟨i, hi, hn⟩ := hmemT y
    show y.1 j ≠ 0
    rw [← hn]
    exact group_n_ne hdat hi j
  · intro y
    exact (group_mem_T.1 y.2).2
  · intro σ
    obtain ⟨π, hπ⟩ := hdat.2.2.1 σ
    have hmap : ∀ w ∈ group_T m E, (fun j => σ (w j)) ∈ group_T m E := by
      intro w hw
      obtain ⟨⟨i, hi, hn⟩, hM⟩ := group_mem_T.1 hw
      refine group_mem_T.2 ⟨⟨π i, (group_nz_perm σ π hπ i).2 hi, ?_⟩, ?_⟩
      · rw [group_n_σ σ π hπ i, hn]
      · rw [← group_M_σ σ π hπ]
        exact (map_ne_zero σ).2 hM
    let f : {w // w ∈ group_T m E} → {w // w ∈ group_T m E} :=
      fun y => ⟨fun j => σ (y.1 j), hmap y.1 y.2⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      funext j
      exact σ.injective (congrFun (congrArg Subtype.val hab) j)
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
      fun y => ⟨fun j => rfl, ?_⟩⟩
    exact group_M_σ σ π hπ y.1
  · intro y i k
    show D' i (group_M m E y.1 * y.1 k) = D' k (group_M m E y.1 * y.1 i)
    rw [groupedCoeff_mul_coord_eq_sum hdat, groupedCoeff_mul_coord_eq_sum hdat, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    split_ifs with h
    · rw [group_Dκ hdat.1, group_Dκ hdat.1, (group_tuple hdat h.1).2.2.2.2.1 0 k i]
    · simp
  · intro y i j k
    obtain ⟨i0, hi, hn⟩ := hmemT y
    show D' i (y.1 j) * y.1 k = D' k (y.1 j) * y.1 i
    rw [← hn]
    simp only [group_n_eq hdat hi]
    rw [← mul_div_assoc, ← mul_div_assoc, (group_tuple hdat hi).2.2.2.2.2 j k i]
  · intro j k
    refine Eq.trans ?_ (hdat.2.2.2.2 j k)
    calc ∑ y : {w // w ∈ group_T m E}, group_M m E y.1 * y.1 j * y.1 k
        = ∑ w ∈ group_T m E, group_M m E w * w j * w k :=
          Finset.sum_coe_sort _ (fun w => group_M m E w * w j * w k)
      _ = ∑ w ∈ (Finset.univ.filter fun i => ∃ j k, E i j k ≠ 0).image (group_n E),
            group_M m E w * w j * w k := by
          refine Finset.sum_filter_of_ne fun w _ hw => ?_
          exact left_ne_zero_of_mul (left_ne_zero_of_mul hw)
      _ = ∑ w ∈ (Finset.univ.filter fun i => ∃ j k, E i j k ≠ 0).image (group_n E),
            ∑ i, if (∃ j k, E i j k ≠ 0) ∧ group_n E i = w
              then extensionConstHom K d HH (m i) * E i j k else 0 :=
          Finset.sum_congr rfl fun w _ => group_Mww hdat w j k
      _ = ∑ i, ∑ w ∈ (Finset.univ.filter fun i => ∃ j k, E i j k ≠ 0).image (group_n E),
            (if (∃ j k, E i j k ≠ 0) ∧ group_n E i = w
              then extensionConstHom K d HH (m i) * E i j k else 0) := Finset.sum_comm
      _ = ∑ i, extensionConstHom K d HH (m i) * E i j k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : ∃ j k, E i j k ≠ 0
          · rw [Finset.sum_eq_single (group_n E i), if_pos ⟨hi, rfl⟩]
            · intro w _ hw
              rw [if_neg]
              rintro ⟨-, h⟩
              exact hw h.symm
            · intro hn
              exfalso
              exact hn (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))
          · have hi' : ∀ j k, E i j k = 0 := fun j k => by
              by_contra h
              exact hi ⟨j, k, h⟩
            rw [hi' j k, mul_zero]
            exact Finset.sum_eq_zero fun w _ => if_neg fun h => hi h.1
  · intro y
    obtain ⟨i, hi, hn⟩ := hmemT y
    show ∑ j, extensionVar K d HH j * y.1 j = 0
    rw [← hn]
    simp only [group_n_eq hdat hi]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, (group_tuple hdat hi).2.2.2.1, zero_div]
  · intro y j k
    have h1 : y.1 0 = 1 := by
      obtain ⟨i, hi, hn⟩ := hmemT y
      rw [← hn]
      exact group_n_zero hdat hi
    show ∑ i, (if (∃ j k, E i j k ≠ 0) ∧ areProportional (yv i) y.1
          then extensionConstHom K d HH (m i) * E i j k else 0) = group_M m E y.1 * y.1 j * y.1 k
    have hw : (fun l => y.1 l / y.1 0) = y.1 := funext fun l => by rw [h1, div_one]
    rw [group_sum_v hdat, if_neg (by rw [h1]; exact one_ne_zero), hw, h1, div_one, div_one]
  · intro v _ hnot j k
    rw [group_sum_v hdat]
    split_ifs with hv0
    · rfl
    · have hM : group_M m E (fun l => v l / v 0) = 0 := by
        by_contra hM
        have hM' := hM
        unfold group_M at hM'
        obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hM'
        have hc : (∃ j k, E i j k ≠ 0) ∧ group_n E i = fun l => v l / v 0 := by
          by_contra hc
          exact hi (if_neg hc)
        apply hnot ⟨_, group_mem_T.2 ⟨⟨i, hc⟩, hM⟩⟩
        refine ⟨v 0, hv0, fun l => ?_⟩
        show v l = v 0 * (v l / v 0)
        field_simp
      rw [hM, zero_mul, zero_mul]

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
