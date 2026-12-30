import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Local
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Frattini
import Gln.AnabelianGeometry.CoveringTowers.Surface.Fox

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Iwasawa (of)

variable {p g : ℕ} [Fact p.Prime] {D : Type} [Group D] [TopologicalSpace D]

theorem FreeProP.topologicallyGenerates_conj {ι : Type} [Finite ι] (u : ι → FreeProP p ι) :
    TopologicallyGenerates (Set.range fun i => u i * gen p i * (u i)⁻¹) := by
  classical
  refine IsProP.topologicallyGenerates_of_image p (abelianize p ι)
    ((ker_abelianize p ι).trans_le (derived_one_le_proPFrattini _)) ?_
  simpa [← Set.range_comp'] using topologicallyGenerates_single p ι

theorem Fox.exists_prod_eq {ι α : Type} [DecidableEq ι] [DecidableEq α] (π : FreeProP p ι →ₜ* D)
    {f : α → FreeProP p ι} {i : ι} {a : α} (hf : ∀ b ≠ a, fox π (f b) i = 0) {l : List α}
    (hl : l.Nodup) :
    ∃ u, fox π (l.map f).prod i = if a ∈ l then of p (π u) * fox π (f a) i else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨u, hu⟩ := ih hl.of_cons
    obtain rfl | hb := eq_or_ne b a
    · exact ⟨1, by simp [fox_mul, hu, hl.notMem]⟩
    · exact ⟨f b * u, by simp [fox_mul, hu, hb.symm, hf b hb, mul_assoc]⟩

theorem exists_fox_relator_eq (π : FreeProP p (Fin g ⊕ Fin g) →ₜ* D) (i : Fin g ⊕ Fin g) :
    ∃ (ε : ℤ) (u v : FreeProP p (Fin g ⊕ Fin g)),
      ε • fox π (relator p g) i.swap = of p (π (u * FreeProP.gen p i * v)) - of p (π (u * v)) := by
  let a (j) : FreeProP p (Fin g ⊕ Fin g) := FreeProP.gen p (.inl j)
  let b (j) : FreeProP p (Fin g ⊕ Fin g) := FreeProP.gen p (.inr j)
  obtain ⟨u, hu⟩ := Fox.exists_prod_eq π (f := fun j => a j * b j * (a j)⁻¹ * (b j)⁻¹) (i := i.swap)
    (a := i.elim id id) (fun j hj => by cases i <;> simp_all [a, b, fox_mul, fox_inv])
    (List.nodup_finRange g)
  rw [relator, surfaceRelator, List.ofFn_eq_map, hu]
  obtain j | j := i
  · refine ⟨1, u * a j * b j * (a j)⁻¹, (b j)⁻¹, ?_⟩
    rw [show u * a j * b j * (a j)⁻¹ * a j * (b j)⁻¹ = u * a j by group]
    simp [a, b, fox_mul, fox_inv, mul_add, mul_assoc, sub_eq_add_neg]
  · refine ⟨-1, u * a j, (a j)⁻¹, ?_⟩
    simp [a, b, fox_mul, fox_inv, mul_add, mul_assoc, sub_eq_neg_add]

theorem fox_relator_mem (π : FreeProP p (Fin g ⊕ Fin g) →ₜ* D) (i : Fin g ⊕ Fin g) :
    fox π (relator p g) i ∈ Iwasawa.augmentationIdeal p D := by
  simp [Iwasawa.mem_augmentationIdeal, augmentation_fox, exponents, map_surfaceRelator,
    surfaceRelator_eq_one]

variable [IsTopologicalGroup D] [CompactSpace D] [TotallyDisconnectedSpace D]
  {π : FreeProP p (Fin g ⊕ Fin g) →ₜ* D}

omit [TotallyDisconnectedSpace D] in
theorem Fox.range_boundary {ι : Type} [Fintype ι] {π : FreeProP p ι →ₜ* D}
    (hπ : Function.Surjective π) :
    LinearMap.range (Fox.boundary π) = Iwasawa.augmentationIdeal p D :=
  (Fintype.range_linearCombination ..).trans
    (Iwasawa.augmentationIdeal_eq_span ((FreeProP.topologicallyGenerates p ι).range_comp π hπ)).symm

omit [TotallyDisconnectedSpace D] in
theorem span_fox_relator (hπ : Function.Surjective π) :
    Ideal.span (Set.range (fox π (relator p g))) = Iwasawa.augmentationIdeal p D := by
  refine le_antisymm (Ideal.span_le.2 (Set.range_subset_iff.2 (fox_relator_mem π))) ?_
  choose ε u v h using exists_fox_relator_eq π
  rw [Iwasawa.augmentationIdeal_eq_span
    ((FreeProP.topologicallyGenerates_conj fun i => (v i)⁻¹).range_comp π hπ), Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  have := Ideal.mul_mem_left (.span (Set.range (fox π (relator p g)))) (of p (π (u i * v i)⁻¹))
    (zsmul_mem (Ideal.subset_span (Set.mem_range_self i.swap)) (ε i))
  simp only [h, mul_sub, ← map_mul] at this
  simpa [mul_assoc] using this

omit [TotallyDisconnectedSpace D] in
theorem exists_sum_fox_relator_mul (hπ : Function.Surjective π) {a : Iwasawa p D}
    (ha : a ∈ Iwasawa.augmentationIdeal p D) :
    ∃ b : Fin g ⊕ Fin g → Iwasawa p D, ∑ i, fox π (relator p g) i * b i = a := by
  choose ε u v h using exists_fox_relator_eq π
  obtain ⟨c, rfl⟩ :=
    Iwasawa.exists_sum_sub_one_mul ((FreeProP.topologicallyGenerates_conj u).range_comp π hπ) ha
  refine ⟨(fun i => ε i • (of p (π (u i * v i)⁻¹) * c i)) ∘ Sum.swap,
    (Fintype.sum_equiv (.sumComm ..) _ _ fun i => ?_).symm⟩
  simp only [Equiv.sumComm_apply, Function.comp_apply, Sum.swap_swap]
  rw [mul_smul_comm, ← smul_mul_assoc, h, ← mul_assoc]
  congr 1
  simp only [sub_mul, ← map_mul]
  simp [mul_assoc]

theorem smul_fox_relator_eq_zero_iff (hπ : Function.Surjective π) (a : Iwasawa p D) :
    a • fox π (relator p g) = 0 ↔ ∀ d, a * Iwasawa.of p d = a := by
  refine ⟨fun h d => ?_, fun h => funext fun i => ?_⟩
  · obtain ⟨b, hb⟩ := exists_sum_fox_relator_mul hπ (Iwasawa.of_sub_one_mem d)
    have h (i) : a * fox π (relator p g) i = 0 := congrFun h i
    rw [← sub_eq_zero, ← mul_sub_one, ← hb, Finset.mul_sum]
    simp [← mul_assoc, h]
  · obtain ⟨c, hc⟩ := Iwasawa.exists_sum_sub_one_mul
      ((FreeProP.topologicallyGenerates p _).range_comp π hπ) (fox_relator_mem π i)
    rw [Pi.smul_apply, ← hc, smul_eq_mul, Finset.mul_sum]
    simp [← mul_assoc, mul_sub, h]

theorem eq_zero_of_smul_fox_relator [Infinite D] (hπ : Function.Surjective π) {a : Iwasawa p D}
    (ha : a • fox π (relator p g) = 0) : a = 0 :=
  have := IsProP.of_surjective p π hπ
  Iwasawa.eq_zero_of_forall_mul_of_eq (K := ⊤) Set.infinite_univ fun d _ =>
    (smul_fox_relator_eq_zero_iff hπ a).1 ha d

end MainClauses.AnabelianReciprocity.Tower
