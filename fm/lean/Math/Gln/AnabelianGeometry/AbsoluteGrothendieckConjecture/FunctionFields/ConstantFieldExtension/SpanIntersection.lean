import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.ConstantFieldExtension.DivisorExtension

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
variable {k' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] {F' : Type} [Field F']
  [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F'] [Algebra k' F']
  [IsScalarTower k' (RatFunc k') F'] {ι : F →+* F'}
open Module

theorem linearIndependent_constExt (hι : IsConstExt k k' ι) {n : ℕ} (e : Fin n → F) (he : LinearIndependent k e) :
    LinearIndependent k' (fun i => ι (e i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let W : Submodule k k' := Submodule.span k (Set.range c)
  have : FiniteDimensional k W := FiniteDimensional.span_of_finite k (Set.finite_range c)
  let b := Module.finBasis k W
  have hcW : ∀ i, c i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin n → Fin (finrank k W) → k, ∀ i l, a i l = b.repr ⟨c i, hcW i⟩ l :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨d, hd0⟩ : ∃ d : Fin (finrank k W) → k', ∀ l, d l = (b l : k') := ⟨_, fun _ => rfl⟩
  have hd : LinearIndependent k d := by
    have h := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    have e : d = W.subtype ∘ b := funext fun l => hd0 l
    rw [e]
    exact h
  have hcd : ∀ i, c i = ∑ l, algebraMap k k' (a i l) * d l := by
    intro i
    have h := congrArg Subtype.val (b.sum_repr ⟨c i, hcW i⟩)
    rw [Submodule.coe_sum] at h
    simp only [Submodule.coe_smul, Algebra.smul_def] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ha, hd0]
  have hc' : ∑ i, algebraMap k' F' (c i) * ι (e i) = 0 := by
    rw [← hc]
    simp only [Algebra.smul_def]
  have key : ∑ l, algebraMap k' F' (d l) * ι (∑ i, algebraMap k F (a i l) * e i) = 0 := by
    rw [← hc']
    simp only [hcd, map_sum, map_mul, hι.const, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hz := pt_indep hι _ d (fun l => ∑ i, algebraMap k F (a i l) * e i) hd key
  have ha0 : ∀ i l, a i l = 0 := by
    intro i l
    have h1 := (Fintype.linearIndependent_iff.mp he) (fun i => a i l)
      (by simpa only [Algebra.smul_def] using hz l)
    exact h1 i
  intro i
  rw [hcd i]
  simp [ha0]

theorem ex_dim_ge (hι : IsConstExt k k' ι) (P : Submodule k F) [FiniteDimensional k P]
    (Q : Submodule k' F') [FiniteDimensional k' Q] (hPQ : ι '' (P : Set F) ⊆ Q) :
    finrank k P ≤ finrank k' Q := by
  let b := Module.finBasis k P
  have he : LinearIndependent k (fun i => (b i : F)) :=
    b.linearIndependent.map' P.subtype (Submodule.ker_subtype P)
  have li := linearIndependent_constExt hι _ he
  have h1 := finrank_span_eq_card li
  have hle : Submodule.span k' (Set.range fun i => ι (b i : F)) ≤ Q := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hPQ ⟨(b i : F), (b i).2, rfl⟩
  have h2 := Submodule.finrank_mono hle
  rw [h1, Fintype.card_fin] at h2
  exact h2

theorem ex_dim_le (hι : IsConstExt k k' ι) (P : Submodule k F) [FiniteDimensional k P] :
    finrank k' (Submodule.span k' (ι '' (P : Set F))) ≤ finrank k P := by
  let b := Module.finBasis k P
  have hle : Submodule.span k' (ι '' (P : Set F)) ≤
      Submodule.span k' (Set.range fun i => ι (b i : F)) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have h := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at h
    simp only [Submodule.coe_smul] at h
    rw [SetLike.mem_coe, ← h, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def, map_mul, hι.const, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : FiniteDimensional k' (Submodule.span k' (Set.range fun i => ι (b i : F))) :=
    FiniteDimensional.span_of_finite k' (Set.finite_range _)
  have h1 := Submodule.finrank_mono hle
  have h2 := finrank_range_le_card (R := k') (fun i => ι (b i : F))
  rw [Fintype.card_fin] at h2
  exact h1.trans h2

theorem ex_inter (hι : IsConstExt k k' ι) (D E : Dv k F) {z : F'}
    (hzE : z ∈ Submodule.span k' (ι '' LL E)) (hzD : z ∈ LL (ex_up hι D)) :
    z ∈ Submodule.span k' (ι '' LL D) := by
  classical
  have hE : ((Submodule.span k (LL E) : Submodule k F) : Set F) = LL E := (primitivePartOrderPPoint_holds.2.2 E).1
  rw [← hE] at hzE
  obtain ⟨m, c, f, hc, hfP, rfl⟩ := exists_linearIndependent_repr_of_mem_span_image hι _ hzE
  have hfE : ∀ j, f j ∈ LL E := fun j => hE ▸ hfP j
  have hall : ∀ j, f j ∈ LL D := by
    by_contra hno
    push Not at hno
    obtain ⟨j, hj⟩ := hno
    have hj' : ¬ (f j = 0 ∨ ∀ V : Place k F, -D V ≤ ord V (f j)) := hj
    push Not at hj'
    obtain ⟨hfj, V, hV⟩ := hj'
    obtain ⟨j0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => V.1.valuation (f j))
      ⟨j, Finset.mem_univ j⟩
    have hfj0 : f j0 ≠ 0 := by
      intro h0
      have := hmax j (Finset.mem_univ j)
      rw [h0, map_zero] at this
      exact hfj ((Valuation.zero_iff _).mp (le_antisymm this zero_le'))
    have hord : ord V (f j0) ≤ ord V (f j) := (val_le_iff V hfj hfj0).mp (hmax j (Finset.mem_univ j))
    have hv := valuation_sum_eq_of_linearIndependent hι (pt_up_over hι V) (fun g hg => exists_value_thm V hg) c hc f j0 hfj0
      (fun j' => hmax j' (Finset.mem_univ j'))
    have hι0 : ι (f j0) ≠ 0 := (map_ne_zero ι).mpr hfj0
    have hz0 : ∑ j, algebraMap k' F' (c j) * ι (f j) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hv
      exact hι0 ((Valuation.zero_iff _).mp hv.symm)
    have hoz : ord (pt_up hι V) (∑ j, algebraMap k' F' (c j) * ι (f j)) = ord V (f j0) := by
      rw [← pt_ord hι (pt_up_over hι V) (f j0)]
      apply le_antisymm
      · exact (val_le_iff _ hι0 hz0).mp hv.ge
      · exact (val_le_iff _ hz0 hι0).mp hv.le
    have hzD0 : (∑ j, algebraMap k' F' (c j) * ι (f j)) = 0 ∨ ∀ V' : Place k' F',
        -(ex_up hι D) V' ≤ ord V' (∑ j, algebraMap k' F' (c j) * ι (f j)) := hzD
    have hzD' := hzD0.resolve_left hz0 (pt_up hι V)
    rw [hoz, ex_up_apply_up] at hzD'
    omega
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f j, hall j, rfl⟩)

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
