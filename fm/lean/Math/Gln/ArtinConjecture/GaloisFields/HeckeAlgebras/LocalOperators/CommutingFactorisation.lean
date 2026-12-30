import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalOperators.CoprimeFactorisation
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BlockSymmetricOperators
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

lemma fittingNilpotentPart_uniform [IsNoetherian R M] (N : Module.End R M) : ∃ k, ⨆ j, LinearMap.ker (N ^ j) ≤ LinearMap.ker (N ^ k) := by
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp N.eventually_iSup_ker_pow_eq
  exact ⟨k, (hk k le_rfl).le⟩

lemma pow_apply_zero {N v : Module.End R M} (hc : Commute v N) {k : ℕ} {y : M} (h : (N ^ k) y = 0) :
    ((v * N) ^ k) y = 0 := by
  rw [hc.mul_pow, Module.End.mul_apply, h, map_zero]

theorem ops_core (b : ℕ) (h2 : IsUnit (2 : R)) {W : Type} (P : Set M) (p : W → Fin (b + 2) → Module.End R M)
    (r : W → Fin (b + 1) → Module.End R M)
    (hcomm : ∀ a a' : (W × Fin (b + 2)) ⊕ (W × Fin (b + 1)), Commute (Sum.elim (fun x => p x.1 x.2) (fun x => r x.1 x.2) a)
      (Sum.elim (fun x => p x.1 x.2) (fun x => r x.1 x.2) a'))
    (hp0 : ∀ w, p w 0 = 1)
    (hnp : ∀ w (j : Fin (b + 1)), ∃ e, ∀ y ∈ P, ((p w j.succ - algebraMap R (Module.End R M) (pc R b (j.val + 1))) ^ e) y = 0)
    (hnr : ∀ w (k : Fin (b + 1)), ∃ e, ∀ y ∈ P, ((r w k - algebraMap R (Module.End R M) (b.choose k.val : R)) ^ e) y = 0)
    (Sy : Subalgebra R (Module.End R M))
    (hS : ∀ w l, (∑ j, ∑ k, if j.val + k.val = l then p w j * r w k else 0) ∈ Sy)
    (t : Module.End R M) (ht : t ∈ Algebra.adjoin R (Set.range (Sum.elim (fun x : W × Fin (b + 2) => p x.1 x.2) (fun x : W × Fin (b + 1) => r x.1 x.2)))) :
    ∃ t' ∈ Sy, ∀ y ∈ P, t y = t' y := by
  set gens := Sum.elim (fun x : W × Fin (b + 2) => p x.1 x.2) (fun x : W × Fin (b + 1) => r x.1 x.2) with hgens
  set A := Algebra.adjoin R (Set.range gens) with hA
  haveI : IsMulCommutative A :=
    Algebra.isMulCommutative_adjoin R (by rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ _; exact hcomm a a')
  letI : CommRing A := { (inferInstance : Ring A) with mul_comm := mul_comm' }
  let J : Ideal A :=
    { carrier := {a | ∀ y ∈ P, a.1 y = 0}
      add_mem' := fun {a a'} ha ha' y hy => by show a.1 y + a'.1 y = 0; rw [ha y hy, ha' y hy, add_zero]
      zero_mem' := fun y _ => rfl
      smul_mem' := fun c a ha y hy => by show c.1 (a.1 y) = 0; rw [ha y hy, map_zero] }
  let π : A →ₐ[R] A ⧸ J := Ideal.Quotient.mkₐ R J
  set S := (Sy.comap A.val).map π with hSdef
  have hgm : ∀ a, gens a ∈ A := fun a => Algebra.subset_adjoin ⟨a, rfl⟩
  let pa : W → Fin (b + 2) → A := fun w j => ⟨p w j, hgm (Sum.inl (w, j))⟩
  let ra : W → Fin (b + 1) → A := fun w k => ⟨r w k, hgm (Sum.inr (w, k))⟩
  have nil : ∀ (a : A) (x : R), (∃ e, ∀ y ∈ P, ((a.1 - algebraMap R (Module.End R M) x) ^ e) y = 0) →
      IsNilpotent (π a - algebraMap R (A ⧸ J) x) := by
    rintro a x ⟨e, he⟩
    refine ⟨e, ?_⟩
    rw [← AlgHom.commutes π x, ← map_sub, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr he
  have hw : ∀ w, (∀ j, π (pa w j) ∈ S) ∧ ∀ k, π (ra w k) ∈ S := fun w => by
    refine core b h2 S (fun j => π (pa w j)) (fun k => π (ra w k))
      ((congrArg π (Subtype.ext (hp0 w) : pa w 0 = 1)).trans (map_one π))
      (fun j => nil (pa w j.succ) _ (hnp w j)) (fun k => nil (ra w k) _ (hnr w k)) (fun l => ?_)
    refine Subalgebra.mem_map.mpr ⟨∑ j, ∑ k, if j.val + k.val = l then pa w j * ra w k else 0, ?_, ?_⟩
    · rw [Subalgebra.mem_comap, map_sum]
      convert hS w l using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [apply_ite A.val, map_zero]
      rfl
    · rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [apply_ite π, map_zero, map_mul]
  have hall : A ≤ (S.comap π).map A.val := Algebra.adjoin_le (by
    rintro _ ⟨⟨w, j⟩ | ⟨w, k⟩, rfl⟩
    · exact ⟨pa w j, (hw w).1 j, rfl⟩
    · exact ⟨ra w k, (hw w).2 k, rfl⟩)
  obtain ⟨a, haS, rfl⟩ := hall ht
  obtain ⟨a', ha', he⟩ := Subalgebra.mem_map.mp (show π a ∈ S from haS)
  refine ⟨a'.1, ha', fun y hy => ?_⟩
  have := (Ideal.Quotient.eq.mp he) y hy
  exact (sub_eq_zero.mp this).symm

end ArtinGaloisProofs.BlockSymmetricOperators
