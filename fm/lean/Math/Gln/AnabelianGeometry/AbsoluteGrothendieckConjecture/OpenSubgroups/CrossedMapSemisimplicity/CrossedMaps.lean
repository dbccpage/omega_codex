import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IntermediateStatements

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.CrossedMapSemisimplicity
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section

variable (p : ℕ) [Fact p.Prime]

section Poly
variable {R M M' : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

theorem aeval_mem_of_invariant_submodule (S : Submodule R M) (A : Module.End R M) (hA : ∀ m ∈ S, A m ∈ S)
    (P : R[X]) : ∀ m ∈ S, aeval A P m ∈ S := by
  induction P using Polynomial.induction_on with
  | C a =>
    intro m hm
    rw [aeval_C, Module.algebraMap_end_apply]
    exact S.smul_mem a hm
  | add P Q hP hQ =>
    intro m hm
    rw [map_add, LinearMap.add_apply]
    exact S.add_mem (hP m hm) (hQ m hm)
  | monomial n a h =>
    intro m hm
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Module.End.mul_apply]
    exact h (A m) (hA m hm)

theorem map_aeval_of_intertwining₂ (f : M →ₗ[R] M') (A : Module.End R M) (B : Module.End R M')
    (h : B.comp f = f.comp A) (P : R[X]) (m : M) : f (aeval A P m) = aeval B P (f m) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, LinearMap.add_apply, hP, hQ]
  | monomial n r =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul]
    have := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute h n) m
    simp only [LinearMap.comp_apply] at this
    rw [this]

end Poly

section Group
variable {F : Type} [Group F] [TopologicalSpace F] (V : Subgroup F)

def normalizedCosetRep (t : F) : F := (QuotientGroup.mk t : F ⧸ V).out * ((QuotientGroup.mk 1 : F ⧸ V).out)⁻¹

theorem inv_mul_quotient_out_mem (t : F) : t⁻¹ * (QuotientGroup.mk t : F ⧸ V).out ∈ V := by
  have h := QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk t : F ⧸ V))
  have := V.inv_mem h
  simpa [mul_inv_rev] using this

theorem inv_mul_normalizedCosetRep_mem (t : F) : t⁻¹ * normalizedCosetRep V t ∈ V := by
  have h1 := inv_mul_quotient_out_mem V t
  have h2 := V.inv_mem (inv_mul_quotient_out_mem V 1)
  have := V.mul_mem h1 h2
  simpa [normalizedCosetRep, mul_assoc] using this

theorem normalizedCosetRep_eq_of_mem {a b : F} (h : a⁻¹ * b ∈ V) : normalizedCosetRep V a = normalizedCosetRep V b := by
  have : (QuotientGroup.mk a : F ⧸ V) = QuotientGroup.mk b := QuotientGroup.eq.mpr h
  simp only [normalizedCosetRep, this]

theorem normalizedCosetRep_one : normalizedCosetRep V 1 = 1 := mul_inv_cancel _

def crossedMapOfHom (lam : F → ℤ_[p]) : F → F → ℤ_[p] :=
  fun g t => lam ((normalizedCosetRep V t)⁻¹ * g * normalizedCosetRep V (g⁻¹ * t))

theorem c_arg_mem (g t : F) : (normalizedCosetRep V t)⁻¹ * g * normalizedCosetRep V (g⁻¹ * t) ∈ V := by
  have h1 := inv_mul_normalizedCosetRep_mem V t
  have h2 := inv_mul_normalizedCosetRep_mem V (g⁻¹ * t)
  have := V.mul_mem (V.inv_mem h1) h2
  convert this using 1
  group

def cosetCrossedMaps : Submodule ℤ_[p] (F → F → ℤ_[p]) where
  carrier := {c | (∀ g h t, c (g * h) t = c g t + c h (g⁻¹ * t)) ∧
    (∀ g t t', t⁻¹ * t' ∈ V → c g t = c g t') ∧ ∀ t, Continuous fun g => c g t}
  add_mem' := by
    rintro c d ⟨hc1, hc2, hc3⟩ ⟨hd1, hd2, hd3⟩
    refine ⟨fun g h t => ?_, fun g t t' ht => ?_, fun t => ?_⟩
    · simp only [Pi.add_apply, hc1 g h t, hd1 g h t]; ring
    · simp only [Pi.add_apply, hc2 g t t' ht, hd2 g t t' ht]
    · exact (hc3 t).add (hd3 t)
  zero_mem' := ⟨fun _ _ _ => by simp, fun _ _ _ _ => rfl, fun _ => continuous_const⟩
  smul_mem' := by
    rintro r c ⟨hc1, hc2, hc3⟩
    refine ⟨fun g h t => ?_, fun g t t' ht => ?_, fun t => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hc1 g h t]; ring
    · simp only [Pi.smul_apply, hc2 g t t' ht]
    · exact (hc3 t).const_smul r

theorem crossedMapOfHom_mem [IsTopologicalGroup F] (hV : IsOpen (V : Set F)) {lam : F → ℤ_[p]}
    (hlam : IsHom p V lam) : crossedMapOfHom p V lam ∈ cosetCrossedMaps p V := by
  refine ⟨fun g h t => ?_, fun g t t' ht => ?_, fun t => ?_⟩
  · simp only [crossedMapOfHom]
    rw [← hlam.2 _ (c_arg_mem V g t) _ (c_arg_mem V h (g⁻¹ * t))]
    have e : (g * h)⁻¹ * t = h⁻¹ * (g⁻¹ * t) := by group
    rw [e]
    congr 1
    group
  · simp only [crossedMapOfHom]
    rw [normalizedCosetRep_eq_of_mem V ht, normalizedCosetRep_eq_of_mem V (show (g⁻¹ * t)⁻¹ * (g⁻¹ * t') ∈ V by simpa [mul_assoc] using ht)]
  · rw [continuous_iff_continuousAt]
    intro g0
    have hO : IsOpen {g : F | (g0⁻¹ * t)⁻¹ * (g⁻¹ * t) ∈ V} :=
      hV.preimage (by fun_prop)
    have hev : (fun g => lam ((normalizedCosetRep V t)⁻¹ * g * normalizedCosetRep V (g0⁻¹ * t))) =ᶠ[nhds g0]
        (fun g => crossedMapOfHom p V lam g t) := by
      filter_upwards [hO.mem_nhds (by simp [V.one_mem])] with g hg
      simp only [crossedMapOfHom]
      rw [normalizedCosetRep_eq_of_mem V hg]
    refine ContinuousAt.congr ?_ hev
    have hl : ContinuousAt lam ((normalizedCosetRep V t)⁻¹ * g0 * normalizedCosetRep V (g0⁻¹ * t)) :=
      hlam.1.continuousAt (hV.mem_nhds (c_arg_mem V g0 t))
    exact hl.comp (f := fun g => (normalizedCosetRep V t)⁻¹ * g * normalizedCosetRep V (g0⁻¹ * t)) (by fun_prop)

theorem c_one_eq {lam : F → ℤ_[p]} (v : F) (hv : v ∈ V) : crossedMapOfHom p V lam v 1 = lam v := by
  simp only [crossedMapOfHom, normalizedCosetRep_one, inv_one, one_mul, mul_one]
  rw [← normalizedCosetRep_eq_of_mem V (show (1 : F)⁻¹ * v⁻¹ ∈ V by simpa using hv), normalizedCosetRep_one, mul_one]

section Crossed
variable {V} {c : F → F → ℤ_[p]}

theorem crossedMap_one (hc : c ∈ cosetCrossedMaps p V) (t : F) : c 1 t = 0 := by
  have := hc.1 1 1 t
  simp only [mul_one, inv_one, one_mul] at this
  linear_combination -this

theorem crossedMap_pow_of_mem (N : Subgroup F) [N.Normal] (hNV : N ≤ V) (hc : c ∈ cosetCrossedMaps p V) {z : F}
    (hz : z ∈ N) (k : ℕ) (t : F) : c (z ^ k) t = (k : ℤ_[p]) * c z t := by
  induction k with
  | zero => simp [crossedMap_one p hc]
  | succ k ih =>
    rw [pow_succ, hc.1, ih]
    have hm : t⁻¹ * ((z ^ k)⁻¹ * t) ∈ V := by
      apply hNV
      have := (inferInstance : N.Normal).conj_mem _ (N.inv_mem (N.pow_mem hz k)) t⁻¹
      simpa [mul_assoc] using this
    rw [← hc.2.1 z t _ hm]
    push_cast; ring

theorem crossedMap_pow_inv_mul (N : Subgroup F) [N.Normal] (hNV : N ≤ V) (hc : c ∈ cosetCrossedMaps p V) {x : F} {e : ℕ}
    (hz : x ^ e ∈ N) (t : F) : c (x ^ e) (x⁻¹ * t) = c (x ^ e) t := by
  have h1 := hc.1 x (x ^ e) t
  have h2 := hc.1 (x ^ e) x t
  have hm : t⁻¹ * ((x ^ e)⁻¹ * t) ∈ V := by
    apply hNV
    have := (inferInstance : N.Normal).conj_mem _ (N.inv_mem hz) t⁻¹
    simpa [mul_assoc] using this
  rw [← hc.2.1 x t _ hm] at h2
  rw [(Commute.self_pow x e).eq] at h1
  linear_combination h2 - h1

theorem crossedMap_pow_one_add_mul (N : Subgroup F) [N.Normal] (hNV : N ≤ V) (hc : c ∈ cosetCrossedMaps p V) {x : F} {e s : ℕ}
    (hz : x ^ e ∈ N) (t : F) : c (x ^ (1 + e * s)) t = c x t + (s : ℤ_[p]) * c (x ^ e) t := by
  rw [pow_add, pow_one, pow_mul, hc.1, crossedMap_pow_of_mem p N hNV hc hz s, crossedMap_pow_inv_mul p N hNV hc hz]

end Crossed
end Group
end
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.CrossedMapSemisimplicity
