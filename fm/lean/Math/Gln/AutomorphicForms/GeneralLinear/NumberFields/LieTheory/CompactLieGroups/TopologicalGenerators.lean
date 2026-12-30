import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas
import Mathlib.Topology.Algebra.PontryaginDual

open Function Topology Filter
open GaussianFoundations.Lie (IsLie Exp Ad)

noncomputable section
namespace GeneralLinearForms.Unique
namespace MonoP

theorem comm {C A : Type} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C] [T2Space C] [SecondCountableTopology C]
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [BaireSpace A] [ConnectedSpace A]
    (E : A → C) (c : Continuous E) (a : ∀ X Y, E (X + Y) = E X * E Y) (g : C) : ∃ X, ∀ Y, E Y ∈ closure (Set.range fun n : ℕ => (g * E X) ^ n) := by
  have : SecondCountableTopology (PontryaginDual C) := (ContinuousMonoidHom.isInducing_toContinuousMap C Circle).secondCountableTopology
  have : Countable (PontryaginDual C) := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have z : E 0 = 1 := by simpa using a 0 0
  obtain ⟨X, x⟩ := (dense_iInter_of_isOpen (f := fun χ : {χ : PontryaginDual C // ∃ Y, χ (E Y) ≠ 1} => {X | χ.1 (g * E X) = 1}ᶜ)
    (fun χ => (isClosed_eq (by fun_prop) continuous_const).isOpen_compl) fun χ => interior_eq_empty_iff_dense_compl.1 (by
      obtain ⟨χ, Y, y⟩ := χ
      by_contra! n
      obtain ⟨X, x⟩ := n
      let K : AddSubgroup A := ⟨⟨⟨{Z | χ (E Z) = 1}, fun {p q} (s : χ _ = 1) (t : χ _ = 1) => show χ _ = 1 by rw [a, map_mul, s, t, mul_one]⟩,
        show χ _ = 1 by rw [z, map_one]⟩, fun {p} (s : χ _ = 1) => by
          have := congrArg χ (a p (-p))
          rw [add_neg_cancel, z, map_one, map_mul, s, one_mul] at this
          exact this.symm⟩
      have o : IsOpen (K : Set A) := K.isOpen_of_mem_nhds (g := 0) (by
        have t : Tendsto (X + ·) (𝓝 0) (𝓝 X) := (continuous_const_add X).tendsto' 0 X (add_zero X)
        filter_upwards [t (mem_interior_iff_mem_nhds.1 x)] with Z (e : χ (g * E (X + Z)) = 1)
        have x' := interior_subset x
        replace x' : χ (g * E X) = 1 := x'
        rwa [a, ← mul_assoc, map_mul, x', one_mul] at e)
      have : Y ∈ (K : Set A) := by rw [IsClopen.eq_univ ⟨K.isClosed_of_isOpen o, o⟩ ⟨0, K.zero_mem⟩]; trivial
      exact y this)).nonempty
  refine ⟨X, fun Y => ?_⟩
  rw [← closure_range_zpow_eq_pow]
  let K := (Subgroup.zpowers (g * E X)).topologicalClosure
  have k : IsClosed (K : Set C) := Subgroup.isClosed_topologicalClosure _
  by_contra n
  obtain ⟨χ, h⟩ := GaussianFoundations.HeckeCharacters₂.exists_char (a := (QuotientGroup.mk (E Y) : C ⧸ K)) fun e => n ((QuotientGroup.eq_one_iff _).1 e)
  refine Set.mem_iInter.1 x ⟨ContinuousMonoidHom.comp χ (proj K), Y, h⟩ ?_
  show χ (QuotientGroup.mk (g * E X)) = 1
  rw [(QuotientGroup.eq_one_iff _).2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)), map_one]
end MonoP

open scoped IsMulCommutative in
theorem s_mono : St_mono := fun G _ A g h => by
  let s : Set G := insert g (Exp '' A)
  have c (X) (x : X ∈ A) : Commute g (Exp X) := by simpa using GaussianFoundations.Lie.Ad_eq_iff.1 (h X x).1 1
  have : IsMulCommutative (Subgroup.closure s) := Subgroup.isMulCommutative_closure (by
    rintro _ (rfl | ⟨X, x, rfl⟩) _ (rfl | ⟨Y, y, rfl⟩) -
    exacts [.refl _, c Y y, (c X x).symm, GaussianFoundations.Lie.commute_Exp ((h X x).2 Y y)])
  let C := (Subgroup.closure s).topologicalClosure
  have : CompactSpace C := isCompact_iff_compactSpace.1 (Subgroup.isClosed_topologicalClosure _).isCompact
  have m {x} (a : x ∈ s) : x ∈ C := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure a)
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  obtain ⟨X, x⟩ := MonoP.comm (C := C) (A := A) (fun X => ⟨Exp X.1, m (.inr ⟨_, X.2, rfl⟩)⟩) (by fun_prop)
    (fun X Y => Subtype.ext (GaussianFoundations.Lie.Exp_add ((h _ X.2).2 _ Y.2))) ⟨g, m (.inl rfl)⟩
  refine ⟨X, X.2, fun k p Y y => ?_⟩
  have := map_mem_closure (f := fun u : C => u.1 ^ k) (by fun_prop) (x ⟨(k : ℝ)⁻¹ • Y, A.smul_mem _ y⟩)
    (t := Set.range fun n : ℕ => (g * Exp X.1) ^ (k * n)) (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp [pow_mul']⟩)
  simp only at this
  rwa [← GaussianFoundations.Lie.Exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity)] at this

end GeneralLinearForms.Unique
