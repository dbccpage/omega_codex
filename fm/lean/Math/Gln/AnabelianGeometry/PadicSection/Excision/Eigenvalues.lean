import Gln.AnabelianGeometry.PadicSection.Excision.Frobenius
import Gln.AnabelianGeometry.PadicSection.Excision.Genus
import Gln.AnabelianGeometry.PadicSection.Excision.Ramification

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open SectionsAndComplements.FunctionField₂ Curve Filter Topology
open scoped Pointwise IntermediateField ENNReal NNReal
open Polynomial (aeval)

variable {l : ℕ} [Fact l.Prime]

namespace Eigenvalues
section
open Polynomial

theorem irreducible_cyclotomic (n : ℕ) : Irreducible (cyclotomic (l ^ (n + 1)) ℚ_[l]) := by
  have h := cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt l n
  set P := (cyclotomic (l ^ (n + 1)) ℤ).comp (X + 1) with hP
  have monic : P.Monic := by simpa using (cyclotomic.monic (l ^ (n + 1)) ℤ).comp_X_add_C 1
  have monic' := monic.map (Int.castRingHom ℤ_[l])
  have prime := (Ideal.span_singleton_prime (PadicInt.prime_p (p := l)).ne_zero).2 PadicInt.prime_p
  have irr := (monic'.isEisensteinAt_of_mem_of_notMem prime.ne_top (fun {i} hi => by
    rw [monic.natDegree_map] at hi
    simpa [Ideal.mem_span_singleton] using
      map_dvd (Int.castRingHom ℤ_[l]) (Ideal.mem_span_singleton.1 (h.mem hi))) (by
    simpa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] using h.notMem)).irreducible prime
    monic'.isPrimitive (by
      rw [monic.natDegree_map, hP, natDegree_comp, ← C_1, natDegree_X_add_C, mul_one,
        natDegree_cyclotomic, Nat.totient_pos]
      exact NeZero.pos _)
  rw [monic'.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[l])] at irr
  rw [← MulEquiv.irreducible_iff (algEquivAevalXAddC (1 : ℚ_[l]))]
  simpa [hP, Polynomial.map_comp, ← comp_eq_aeval] using irr

variable {M N : Type} [AddCommGroup M] [Module ℚ_[l] M] [AddCommGroup N] [Module ℚ_[l] N]

theorem map_aeval (f : M →ₗ[ℚ_[l]] N) {S : Module.End ℚ_[l] M} {T : Module.End ℚ_[l] N}
    (h : ∀ m, f (S m) = T (f m)) (Q : ℚ_[l][X]) (m : M) : f (aeval S Q m) = aeval T Q (f m) := by
  have (n : ℕ) : f ((S ^ n) m) = (T ^ n) (f m) := by
    simpa only [Module.End.pow_apply] using Function.Semiconj.iterate_right h n m
  simp [aeval_eq_sum_range, this]

theorem apply_pow_eq [FiniteDimensional ℚ_[l] M] {d n : ℕ} (hd : Module.finrank ℚ_[l] M ≤ d)
    (T : Module.End ℚ_[l] M) (f : M →ₗ[ℚ_[l]] ℚ_[l]) (h : ∀ m, f ((T ^ l ^ n) m) = f m) (m : M) :
    f ((T ^ l ^ d) m) = f m := by
  have pl : l.Prime := Fact.out
  have key (k : ℕ) : X ^ l ^ d - 1 ∈ Ideal.span {X ^ l ^ (d + k) - 1, T.charpoly} := by
    induction k with
    | zero => exact Ideal.subset_span (by simp)
    | succ k ih =>
      obtain ⟨a, b, e⟩ := (irreducible_cyclotomic (l := l) (d + k)).coprime_iff_not_dvd.2
        (T.charpoly_monic.ne_zero |> not_dvd_of_natDegree_lt <| by
          rw [T.charpoly_natDegree, natDegree_cyclotomic, Nat.totient_prime_pow_succ pl]
          exact ((hd.trans (Nat.le_add_right d k)).trans_lt (Nat.lt_pow_self pl.one_lt)).trans_le
            (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt pl.one_lt)))
      obtain ⟨u, v, ih⟩ := Ideal.mem_span_pair.1 ih
      rw [← add_assoc, ← cyclotomic_prime_pow_mul_X_pow_sub_one]
      exact Ideal.mem_span_pair.2 ⟨u * a, v + u * b * (X ^ l ^ (d + k) - 1), by
        linear_combination ih + u * (X ^ l ^ (d + k) - 1) * e⟩
  obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.1 (key n)
  obtain ⟨q, hq⟩ := pow_one_sub_dvd_pow_mul_sub_one (X : ℚ_[l][X]) (l ^ n) (l ^ d)
  rw [add_comm d, pow_add, hq, mul_left_comm] at e
  simpa [T.aeval_self_charpoly, h, sub_eq_zero] using congrArg (fun Q => f (aeval T Q m)) e.symm

end
open Ramification
variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Z : X.Cover} {v : ValuationSubring X.Ω} {γ : X.Galois}

variable (l) in
def residueCohomology (W : X.Cover) (v : ValuationSubring X.Ω) :
    Submodule ℚ_[l] (decomposition W v → ℚ_[l]) where
  carrier := {χ | ∃ c, IsCharacterOn (decomposition W v) c ∧ IsUnramifiedCharacter W v c ∧
    χ = fun σ => c σ.1}
  zero_mem' := ⟨0, ⟨continuousOn_const, by simp⟩, fun _ _ _ _ _ => rfl, rfl⟩
  add_mem' := by
    rintro _ _ ⟨c, hc, hu, rfl⟩ ⟨c', hc', hu', rfl⟩
    exact ⟨c + c', ⟨hc.1.add hc'.1, fun σ hσ τ hτ => by
      simp [hc.2 σ hσ τ hτ, hc'.2 σ hσ τ hτ, add_add_add_comm]⟩,
      fun w hw σ hσ h => by simp [hu w hw σ hσ h, hu' w hw σ hσ h], rfl⟩
  smul_mem' := by
    rintro a _ ⟨c, hc, hu, rfl⟩
    exact ⟨a • c, ⟨hc.1.const_smul a, fun σ hσ τ hτ => by simp [hc.2 σ hσ τ hτ, mul_add]⟩,
      fun w hw σ hσ h => by simp [hu w hw σ hσ h], rfl⟩

variable [FiniteDimensional X.F Z]

variable (Z) in
theorem finiteDimensional_residueCohomology (hv : X.IsTypeTwo v) (hl : l ≠ p) :
    FiniteDimensional ℚ_[l] (residueCohomology l (Z ⊔ X.geometric) v) := by
  obtain ⟨g, -, hg⟩ := card_unramifiedCharacters Z hv Fact.out hl
  obtain ⟨T, hT⟩ := exists_finset_norm_le hv le_sup_right hl
    (Set.finite_coe_iff.1 (Nat.finite_of_card_ne_zero (hg.trans_ne (NeZero.ne _))))
  refine .of_injective (LinearMap.funLeft ℚ_[l] ℚ_[l] (Subtype.val : T → _) ∘ₗ Submodule.subtype _)
    ((injective_iff_map_eq_zero _).2 ?_)
  rintro ⟨_, c, hc, hu, rfl⟩ h
  obtain ⟨τ, hτ, hle⟩ := hT c hc hu
  ext σ
  simpa [show c τ = 0 from congrFun h ⟨τ, hτ⟩] using hle σ σ.2

theorem exists_ne_zero (hv : X.IsTypeTwo v) (hl : l ≠ p) (hγ : γ ∈ decomposition Z v)
    (hpro : IsProElement l γ) (d : ℕ) :
    ∃ Q : Polynomial ℚ_[l], Q ≠ 0 ∧ Annihilates (decomposition (Z ⊔ X.geometric) v) γ d Q := by
  have := finiteDimensional_residueCohomology Z hv hl
  let D := decomposition (Z ⊔ X.geometric) v
  let U := residueCohomology l (Z ⊔ X.geometric) v
  let Γ := LinearMap.funLeft ℚ_[l] ℚ_[l] fun σ : D => (⟨_, conj_mem_decomposition hγ σ.2⟩ : D)
  have stable : ∀ χ ∈ U, Γ χ ∈ U := by
    rintro _ ⟨c, hc, hu, rfl⟩
    exact ⟨_, isCharacterOn_conj hγ hc, fun w hw σ hσ h =>
      hu _ (Inertia.smul_lt (inv_mem hγ).2 hw) _ (conj_mem_decomposition hγ hσ) (by simp [mul_smul, h]), rfl⟩
  let a : ℚ_[l] := (cyclotomic l γ).1
  refine ⟨(Γ.restrict stable).charpoly * ((a • .X) ^ l ^ d - 1),
    mul_ne_zero (LinearMap.charpoly_monic _).ne_zero fun h => ?_, fun M _ _ _ T φ hd hφ hT m σ hσ => ?_⟩
  · simpa [NeZero.ne] using congrArg (Polynomial.eval 0) h
  have pow (N : ℕ) (m) {σ} (hσ : σ ∈ D) : φ ((T ^ N) m) σ = φ m ((γ ^ N)⁻¹ * σ * γ ^ N) := by
    induction N generalizing m with
    | zero => simp
    | succ N ih => rw [pow_succ, Module.End.mul_apply, ih, hT m _ (conj_mem_decomposition (pow_mem hγ N) hσ)]; rfl
  let ψ := LinearMap.funLeft ℚ_[l] ℚ_[l] (Subtype.val : D → _) ∘ₗ φ
  have mem : ψ (aeval T ((a • .X : Polynomial ℚ_[l]) ^ l ^ d - 1) m) ∈ U := by
    refine ⟨_, hφ _, fun w hw σ hσ h => ?_, rfl⟩
    obtain ⟨n, hn⟩ := exists_pow_mul_apply_conj hv hl hγ hpro hw hσ h
    simpa [sub_eq_zero] using apply_pow_eq (n := n) hd (a • T) (LinearMap.proj σ ∘ₗ φ)
      (fun m => by simpa [smul_pow, pow _ m hσ] using hn _ (hφ m)) m
  have h₁ := map_aeval U.subtype (S := Γ.restrict stable) (T := Γ) (fun _ => rfl)
    (Γ.restrict stable).charpoly ⟨_, mem⟩
  rw [LinearMap.aeval_self_charpoly] at h₁
  rw [map_mul]
  exact congrFun ((map_aeval ψ (S := T) (T := Γ) (fun m => funext fun σ => hT m σ σ.2) _ _).trans
    h₁.symm) ⟨σ, hσ⟩

end Eigenvalues

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Z : X.Cover} [FiniteDimensional X.F Z]
  {v : ValuationSubring X.Ω} {γ : X.Galois}

theorem exists_annihilates (hv : X.IsTypeTwo v) (hl : p < l) (hγ : γ ∈ decomposition Z v)
    (hpro : IsProElement l γ) (hnon : X.IsNoninertial γ) (d : ℕ) :
    ∃ Q : Polynomial ℚ_[l], Q.eval 1 ≠ 0 ∧ Annihilates (decomposition (Z ⊔ X.geometric) v) γ d Q := by
  obtain ⟨P, h0, hP⟩ := Eigenvalues.exists_ne_zero hv hl.ne' hγ hpro d
  obtain ⟨Q, e, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h0 1
  refine ⟨Q, mt Polynomial.dvd_iff_isRoot.2 hQ, ?_⟩
  rw [e] at hP
  generalize P.rootMultiplicity 1 = n at hP
  induction n with
  | zero => simpa using hP
  | succ n ih =>
    refine ih fun M _ _ _ T φ hd hφ hT m => eq_zero_of_invariant hv hl hγ hpro hnon (hφ _) fun σ hσ => ?_
    have := hP M T φ hd hφ hT m σ hσ
    rw [pow_succ', mul_assoc] at this
    generalize (Polynomial.X - .C 1) ^ n * Q = R at this
    simpa [sub_eq_zero, hT _ σ hσ] using this

end MainClauses.AnabelianReciprocity.PadicSection.Excision
