import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HeightsConstantTerms

open Polynomial

noncomputable section
namespace GeneralLinearForms.GodementJacquet.CentralPolynomialRelation

theorem p1 (hnil : St_nil) (V : Type) [AddCommGroup V] [Module ℂ V] (i l : ℕ) (a : Multiset ℂ) (A B : ℕ → Module.End ℂ V)
    (hc : ∀ S ∈ Set.range A ∪ Set.range B, ∀ T ∈ Set.range A ∪ Set.range B, S * T = T * S)
    (ha : a.card = i + l) (hA : A 0 = 1) (hB : B 0 = 1)
    (hr : ∀ j ≤ i + l, ∑ p ∈ ad i l j, A p.1 * B p.2 = algebraMap ℂ _ (a.esymm j)) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ Polynomial.aeval (A i) P = 0 := by
  let _ : CommRing (Algebra.adjoin ℂ (Set.range A ∪ Set.range B)) := Algebra.adjoinCommRingOfComm ℂ (fun S hS T hT _ => hc S hS T hT)
  let A' : ℕ → Algebra.adjoin ℂ (Set.range A ∪ Set.range B) := fun p => ⟨A p, Algebra.subset_adjoin (Or.inl ⟨p, rfl⟩)⟩
  let B' : ℕ → Algebra.adjoin ℂ (Set.range A ∪ Set.range B) := fun p => ⟨B p, Algebra.subset_adjoin (Or.inr ⟨p, rfl⟩)⟩
  obtain ⟨P, hP, h⟩ := hnil (Algebra.adjoin ℂ (Set.range A ∪ Set.range B)) i l a A' B' ha (Subtype.ext hA) (Subtype.ext hB)
    (fun j hj => Subtype.ext (by
      exact (map_sum (Subalgebra.val (Algebra.adjoin ℂ (Set.range A ∪ Set.range B))) _ _).trans (hr j hj)))
  refine ⟨P, hP, ?_⟩
  have := congrArg Subtype.val h
  rwa [Polynomial.aeval_subalgebra_coe] at this

theorem p2 (hnil : St_nil) (V : Type) [AddCommGroup V] [Module ℂ V] (Inv : Submodule ℂ V) (i l : ℕ) (a : Multiset ℂ)
    (A B : ℕ → Module.End ℂ V)
    (hinv : ∀ T ∈ Set.range A ∪ Set.range B, ∀ x ∈ Inv, T x ∈ Inv)
    (hc : ∀ S ∈ Set.range A ∪ Set.range B, ∀ T ∈ Set.range A ∪ Set.range B, ∀ x ∈ Inv, S (T x) = T (S x))
    (ha : a.card = i + l) (hA : ∀ x ∈ Inv, A 0 x = x) (hB : ∀ x ∈ Inv, B 0 x = x) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ ∀ x ∈ Inv, (∀ j ≤ i + l, ∑ p ∈ ad i l j, A p.1 (B p.2 x) = a.esymm j • x) →
      P.sum (fun n b => b • ((A i) ^ n) x) = 0 := by
  let E : Submodule ℂ V :=
    { carrier := {x | x ∈ Inv ∧ ∀ j ≤ i + l, ∑ p ∈ ad i l j, A p.1 (B p.2 x) = a.esymm j • x}
      add_mem' := fun {x y} hx hy => ⟨Inv.add_mem hx.1 hy.1, fun j hj => by
        simp only [map_add, Finset.sum_add_distrib, hx.2 j hj, hy.2 j hj, smul_add]⟩
      zero_mem' := ⟨Inv.zero_mem, fun j _ => by simp⟩
      smul_mem' := fun c x hx => ⟨Inv.smul_mem c hx.1, fun j hj => by
        simp only [map_smul, ← Finset.smul_sum, hx.2 j hj, smul_comm c]⟩ }
  have hmA : ∀ p, A p ∈ Set.range A ∪ Set.range B := fun p => Or.inl ⟨p, rfl⟩
  have hmB : ∀ p, B p ∈ Set.range A ∪ Set.range B := fun p => Or.inr ⟨p, rfl⟩
  have hE : ∀ T ∈ Set.range A ∪ Set.range B, ∀ x ∈ E, T x ∈ E := fun T hT x hx => ⟨hinv T hT x hx.1, fun j hj => by
    rw [← map_smul, ← hx.2 j hj, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hc (B p.2) (hmB _) T hT x hx.1, hc (A p.1) (hmA _) T hT _ (hinv _ (hmB _) x hx.1)]⟩
  let A' : ℕ → Module.End ℂ E := fun p => (A p).restrict (hE (A p) (hmA p))
  let B' : ℕ → Module.End ℂ E := fun p => (B p).restrict (hE (B p) (hmB p))
  have hval : ∀ S ∈ Set.range A' ∪ Set.range B', ∃ T ∈ Set.range A ∪ Set.range B, ∀ x : E, (S x : V) = T x := by
    rintro S (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact ⟨A p, hmA p, fun x => rfl⟩
    · exact ⟨B p, hmB p, fun x => rfl⟩
  obtain ⟨P, hP, h⟩ := p1 hnil E i l a A' B' (fun S hS T hT => by
      obtain ⟨S0, hS0, h1⟩ := hval S hS
      obtain ⟨T0, hT0, h2⟩ := hval T hT
      refine LinearMap.ext fun x => Subtype.ext ?_
      rw [Module.End.mul_apply, Module.End.mul_apply, h1, h2, h2, h1]
      exact hc S0 hS0 T0 hT0 x x.2.1) ha
    (LinearMap.ext fun x => Subtype.ext (hA x x.2.1)) (LinearMap.ext fun x => Subtype.ext (hB x x.2.1))
    (fun j hj => LinearMap.ext fun x => Subtype.ext (by
      have := x.2.2 j hj
      simp only [LinearMap.sum_apply, Module.End.mul_apply, Submodule.coe_sum, Module.algebraMap_end_apply, Submodule.coe_smul]
      exact this))
  refine ⟨P, hP, fun x hx hr => ?_⟩
  have h3 := congrArg Subtype.val (LinearMap.congr_fun h (⟨x, hx, hr⟩ : E))
  rw [Polynomial.aeval_endomorphism, Polynomial.sum_def] at h3
  rw [Polynomial.sum_def]
  simp only [Submodule.coe_sum, Submodule.coe_smul, LinearMap.zero_apply, Submodule.coe_zero] at h3
  rw [← h3]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  show _ = (((A' i) ^ n) (⟨x, hx, hr⟩ : E) : V)
  rw [Module.End.pow_restrict]
  rfl

end GeneralLinearForms.GodementJacquet.CentralPolynomialRelation
