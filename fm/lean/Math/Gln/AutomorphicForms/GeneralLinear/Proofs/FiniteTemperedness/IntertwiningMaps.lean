import Gln.AutomorphicForms.GeneralLinear.FiniteTemperedness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_alg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

open Module

def IntertwinersInto {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] (U : End ℂ E) (U' : End ℂ F) (W : Submodule ℂ F) : Submodule ℂ (E →ₗ[ℂ] F) where
  carrier := {f | (∀ x, f x ∈ W) ∧ ∀ x, f (U x) = U' (f x)}
  add_mem' := fun h h' => ⟨fun x => add_mem (h.1 x) (h'.1 x), fun x => by simp [h.2 x, h'.2 x]⟩
  zero_mem' := ⟨fun _ => zero_mem _, fun x => by simp⟩
  smul_mem' := fun c f h => ⟨fun x => W.smul_mem c (h.1 x), fun x => by simp [h.2 x]⟩

theorem finrank_intertwinersInto_le {F : Type} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F] (U' : End ℂ F) (W : Submodule ℂ F) (s : ℕ) (hs : ∀ z, finrank ℂ ↥(W ⊓ U'.eigenspace z) ≤ s) (n : ℕ) :
    ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (U : End ℂ E), finrank ℂ E = n → finrank ℂ (IntertwinersInto U U' W) ≤ s * n := by
  induction n with
  | zero =>
    intro E _ _ _ U h
    have := Module.finrank_zero_iff.1 h
    exact (Module.finrank_zero_of_subsingleton).le.trans (Nat.zero_le _)
  | succ n ih =>
    intro E _ _ _ U h
    have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ h
    obtain ⟨z, hz⟩ := End.exists_eigenvalue U
    obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
    have ux : U x = z • x := hx.apply_eq_smul
    have st : (ℂ ∙ x) ≤ (ℂ ∙ x).comap U := (Submodule.span_singleton_le_iff_mem _ _).2 (by
      rw [Submodule.mem_comap, ux]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x))
    have hq : finrank ℂ (E ⧸ (ℂ ∙ x)) = n := by
      have := Submodule.finrank_quotient_add_finrank (ℂ ∙ x)
      rw [finrank_span_singleton hx.2, h] at this; omega
    have i1 := ih _ ((ℂ ∙ x).mapQ _ U st) hq
    let ev : IntertwinersInto U U' W →ₗ[ℂ] ↥(W ⊓ U'.eigenspace z) := ((LinearMap.applyₗ x).comp (IntertwinersInto U U' W).subtype).codRestrict _ fun f =>
      ⟨f.2.1 x, End.mem_eigenspace_iff.2 (by
        show U' (f.1 x) = z • f.1 x
        rw [← f.2.2, ux, map_smul])⟩
    let pb : IntertwinersInto ((ℂ ∙ x).mapQ _ U st) U' W →ₗ[ℂ] IntertwinersInto U U' W := ((LinearMap.lcomp ℂ F (ℂ ∙ x).mkQ).comp (IntertwinersInto _ U' W).subtype).codRestrict _ fun f =>
      ⟨fun y => f.2.1 _, fun y => f.2.2 ((ℂ ∙ x).mkQ y)⟩
    have le : LinearMap.ker ev ≤ LinearMap.range pb := fun f hf => by
      have f0 : f.1 x = 0 := congrArg Subtype.val hf
      refine ⟨⟨(ℂ ∙ x).liftQ f.1 ((Submodule.span_singleton_le_iff_mem _ _).2 f0), fun y => ?_, fun y => ?_⟩, Subtype.ext (LinearMap.ext fun y => rfl)⟩
      · obtain ⟨y, rfl⟩ := (ℂ ∙ x).mkQ_surjective y; exact f.2.1 y
      · obtain ⟨y, rfl⟩ := (ℂ ∙ x).mkQ_surjective y; exact f.2.2 y
    have e1 := ev.finrank_range_add_finrank_ker
    have e2 := (Submodule.finrank_le (LinearMap.range ev)).trans (hs z)
    have e3 := ((Submodule.finrank_mono le).trans pb.finrank_range_le).trans i1
    rw [mul_add_one]; omega

theorem peel {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (U : End ℂ E) (s j : ℕ) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree ≤ j ∧ ((∀ z, finrank ℂ ↥(LinearMap.range (aeval U p) ⊓ U.eigenspace z) ≤ s) ∨
      finrank ℂ (LinearMap.range (aeval U p)) + j * (s + 1) ≤ finrank ℂ E) := by
  induction j with
  | zero => exact ⟨1, monic_one, by simp, Or.inr (by simpa using Submodule.finrank_le _)⟩
  | succ j ih =>
    obtain ⟨p, h1, h2, h3⟩ := ih
    by_cases h : ∀ z, finrank ℂ ↥(LinearMap.range (aeval U p) ⊓ U.eigenspace z) ≤ s
    · exact ⟨p, h1, by omega, Or.inl h⟩
    replace h3 := h3.resolve_left h
    obtain ⟨z, hz⟩ := not_forall.1 h
    refine ⟨(X - C z) * p, (monic_X_sub_C z).mul h1, by rw [(monic_X_sub_C z).natDegree_mul h1, natDegree_X_sub_C]; omega, Or.inr ?_⟩
    have e := ((aeval U (X - C z)).domRestrict (LinearMap.range (aeval U p))).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← LinearMap.range_comp, ← End.mul_eq_comp, ← map_mul] at e
    have e2 : finrank ℂ ↥(LinearMap.range (aeval U p) ⊓ U.eigenspace z) = finrank ℂ ((LinearMap.ker (aeval U (X - C z))).comap (LinearMap.range (aeval U p)).subtype) := by
      have : U.eigenspace z = LinearMap.ker (aeval U (X - C z)) := by ext x; simp [sub_eq_zero]
      rw [← Submodule.finrank_map_subtype_eq (LinearMap.range (aeval U p)), Submodule.map_comap_subtype, this]
    rw [add_mul]; omega

theorem gens {A : Type} [CommRing A] [Algebra ℂ A] {r j : ℕ} (hj : 0 < j) (u : Fin r → A) (hu : Algebra.adjoin ℂ (Set.range u) = ⊤) (p : Fin r → ℂ[X]) (hp : ∀ i, (p i).Monic ∧ (p i).natDegree ≤ j) :
    Submodule.span ℂ (Set.range fun e : Fin r → Fin j => ∏ i, u i ^ (e i).val) ⊔ ⨆ i, LinearMap.range (LinearMap.mul ℂ A (aeval (u i) (p i))) = ⊤ := by
  set M := Submodule.span ℂ (Set.range fun e : Fin r → Fin j => ∏ i, u i ^ (e i).val) ⊔ ⨆ i, LinearMap.range (LinearMap.mul ℂ A (aeval (u i) (p i))) with hM
  have id : ∀ i a, aeval (u i) (p i) * a ∈ M := fun i a => Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i ⟨a, rfl⟩)
  have st : ∀ i, M ≤ M.comap (LinearMap.mul ℂ A (u i)) := fun i => by
    refine sup_le (Submodule.span_le.2 ?_) (iSup_le fun i' => ?_)
    · rintro _ ⟨e, rfl⟩
      show u i * ∏ i, u i ^ (e i).val ∈ M
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, ← pow_succ', ← aeval_X_pow (R := ℂ), ← modByMonic_add_div (X ^ _) (p i), map_add, map_mul, add_mul, mul_assoc]
      refine add_mem ?_ (id _ _)
      have : (X ^ ((e i).val + 1) %ₘ p i).natDegree < j := by
        by_cases h : p i = 1
        · rw [h, modByMonic_one]; simpa using hj
        · exact (natDegree_modByMonic_lt _ (hp i).1 h).trans_le (hp i).2
      rw [aeval_eq_sum_range' this, Finset.sum_mul]
      refine Submodule.sum_mem _ fun c hc => ?_
      rw [smul_mul_assoc]
      refine Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.subset_span ⟨Function.update e i ⟨c, Finset.mem_range.1 hc⟩, ?_⟩))
      show ∏ i', _ = _
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun i' hi' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi')]
    · rintro _ ⟨a, rfl⟩
      show u i * (aeval (u i') (p i') * a) ∈ M
      rw [mul_left_comm]; exact id _ _
  have one : (1 : A) ∈ M := Submodule.mem_sup_left (Submodule.subset_span ⟨fun _ => ⟨0, hj⟩, by simp⟩)
  have key : ∀ a ∈ Algebra.adjoin ℂ (Set.range u), ∀ b ∈ M, a * b ∈ M := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact fun b hb => st i hb
    | algebraMap c => exact fun b hb => by rw [← Algebra.smul_def]; exact M.smul_mem _ hb
    | add _ _ _ _ h h' => exact fun b hb => by rw [add_mul]; exact add_mem (h b hb) (h' b hb)
    | mul _ _ _ _ h h' => exact fun b hb => by rw [mul_assoc]; exact h _ (h' b hb)
  exact eq_top_iff.2 fun a _ => by simpa using key a (hu ▸ Algebra.mem_top) 1 one

theorem fr_sup {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A] {ι : Type} (S : Finset ι) (W : ι → Submodule ℂ A) (b : ℕ) (h : ∀ i, finrank ℂ (W i) ≤ b) :
    finrank ℂ ↥(⨆ i ∈ S, W i) ≤ S.card * b := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.iSup_insert, Finset.card_insert_of_notMem ha, add_mul, one_mul]
    have := Submodule.finrank_add_le_finrank_add_finrank (W a) (⨆ i ∈ S, W i)
    have := h a
    omega

end GeneralLinearForms.Proofs₂.FiniteTemperedness_alg
