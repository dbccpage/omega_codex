import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Chart.Residue
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.Fields

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Chart

open Polynomial IsLocalRing MumfordTateTateForms.LG ProP.Family.Charts

variable {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) {s : Set ℂ}

theorem denseRange_aeval (hs : s.Finite) : DenseRange fun (Q : MumfordTateTateForms.Qb[X]) (x : s) => ι (aeval x.1 Q) := by
  classical
  have := hs.fintype
  let f : MumfordTateTateForms.Qb[X] →+* (s → ℂ_[p]) := RingHom.pi fun x => ι.toRingHom.comp (aeval x.1).toRingHom
  have key (L : ℂ_[p][X]) : (fun x : s => L.eval (ι x)) ∈ f.range.topologicalClosure := by
    induction L using Polynomial.induction_on with
    | C c =>
      simp only [eval_C]
      refine map_mem_closure (f := fun (c : ℂ_[p]) (_ : s) => c) (by fun_prop) ((LevelRing.fieldRow.1 p).2 ι c) ?_
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨C ⟨a, ha⟩, funext fun x => congrArg ι (aeval_C _ _)⟩
    | add L M hL hM =>
      simp only [eval_add]
      exact add_mem hL hM
    | monomial n c h =>
      have hX : (fun x : s => ι x) ∈ f.range := ⟨X, funext fun x => congrArg ι (aeval_X _)⟩
      simp only [pow_succ, ← mul_assoc, eval_mul_X]
      exact mul_mem h (Subring.le_topologicalClosure _ hX)
  intro u
  have h := key (Lagrange.interpolate Finset.univ (ι ∘ Subtype.val) u)
  rwa [show (fun x : s => eval (ι x) _) = u from funext fun x => Lagrange.eval_interpolate_at_node u
    (ι.injective.comp Subtype.val_injective).injOn (Finset.mem_univ x)] at h

theorem exists_distinct_residues (hs : s.Finite) {x₀ : ℂ} (h₀ : x₀ ∈ s) :
    ∃ Q : MumfordTateTateForms.Qb[X], ‖ι (aeval x₀ Q)‖ < 1 ∧
      ∀ x ∈ s, ‖ι (aeval x Q)‖ ≤ 1 ∧ ∀ y ∈ s, x ≠ y → ‖ι (aeval x Q - aeval y Q)‖ = 1 := by
  have := hs.fintype
  have := isAlgClosed_residueField (integers ι)
  let v : s ↪ ResidueField (integers ι) :=
    (Fintype.equivFin s).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding _))
  choose u hu using fun x => residue_surjective (v x - v ⟨x₀, h₀⟩)
  obtain ⟨Q, hQ⟩ := (denseRange_aeval ι hs).exists_dist_lt (fun x => ι (u x)) one_pos
  have near (x : s) : ‖ι (aeval x.1 Q - u x)‖ < 1 := by
    rw [map_sub, ← dist_eq_norm']
    exact (dist_pi_lt_iff one_pos).1 hQ x
  have mem (x : s) : aeval x.1 Q ∈ integers ι := by
    simpa using add_mem ((mem_integers ι).2 (near x).le) (u x).2
  have value (x : s) : residue (integers ι) ⟨_, mem x⟩ = v x - v ⟨x₀, h₀⟩ := by
    rw [← hu, ← sub_eq_zero, ← map_sub]
    exact (residue_eq_zero ι).2 (near x)
  refine ⟨Q, (residue_eq_zero ι).1 ((value ⟨x₀, h₀⟩).trans (sub_self _)), fun x hx =>
    ⟨mem ⟨x, hx⟩, fun y hy ne => (residue_ne_zero ι (x := ⟨_, mem ⟨x, hx⟩⟩ - ⟨_, mem ⟨y, hy⟩⟩)).1 ?_⟩⟩
  rw [map_sub, value ⟨x, hx⟩, value ⟨y, hy⟩, sub_sub_sub_cancel_right, sub_ne_zero]
  exact fun h => ne (congrArg Subtype.val (v.injective h))

theorem exists_ring_of_definition (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀] {b₀ : ℕ}
    (hb : b₀ ≠ 0) (Q : MumfordTateTateForms.Qb[X]) : ∃ K ≥ K₀, FiniteDimensional ℚ K ∧ ∃ b ≠ 0, b₀ ∣ b ∧ IntegersAwayFrom₂ K₀ b₀ ≤ IntegersAwayFrom₂ K b ∧
      ∃ Q' : (IntegersAwayFrom₂ K b)[X], ∀ x : ℂ, aeval x Q' = aeval x Q := by
  let K := K₀ ⊔ .adjoin ℚ (Set.range fun i : Q.support => (Q.coeff i : ℂ))
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ)
    (S := Set.range fun i : Q.support => (Q.coeff i : ℂ))
    (Set.forall_mem_range.2 fun i => mem_algebraicClosure_iff'.1 (Q.coeff i).2)
  have fin : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_sup _ _
  choose M hM mem using fun i : Q.support => LevelRing.fieldRow.2.2.2 K fin (Q.coeff i)
    ((le_sup_right : _ ≤ K) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩))
  obtain ⟨N, hN, dvd⟩ : ∃ N ≠ 0, ∀ i, M i ∣ N :=
    ⟨∏ i, M i, Finset.prod_ne_zero_iff.2 fun i _ => hM i, fun i => Finset.dvd_prod_of_mem _ (by simp)⟩
  have ne := mul_ne_zero hb hN
  refine ⟨K, le_sup_left, fin, b₀ * N, ne, dvd_mul_right _ _, Subring.closure_le.2 (Set.insert_subset ?_
    fun x hx => Subring.subset_closure (.inr ⟨(le_sup_left : _ ≤ K) hx.1, hx.2⟩)),
    ∑ i : Q.support, monomial i ⟨_, mem i _ ne ((dvd i).mul_left _)⟩, fun x => ?_⟩
  · rw [show (b₀ : ℂ)⁻¹ = N * ((b₀ * N : ℕ) : ℂ)⁻¹ by simp [hN]]
    exact mul_mem (natCast_mem _ N) (Subring.subset_closure (.inl rfl))
  · rw [map_sum, aeval_def x Q, eval₂_eq_sum, sum_def, ← Finset.sum_coe_sort Q.support]
    exact Finset.sum_congr rfl fun i _ => aeval_monomial _

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Chart
