import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.Statements

namespace PadicSections
namespace G

variable {k Om D : Type} [Field k] [Field Om] [Algebra k Om] [AddCommGroup D]

theorem kummer_unitHomTrivialOnConstants_ka_one (d : KummerUnitHomTrivialOnConstants k Om D) : d.ka 1 = 0 := by
  have h := d.map_mul 1 1
  rw [mul_one] at h
  simpa using h

theorem kummer_unitHomTrivialOnConstants_ka_pow (d : KummerUnitHomTrivialOnConstants k Om D) (a : Omˣ) (n : ℕ) :
    d.ka (a ^ n) = n • d.ka a := by
  induction n with
  | zero => simp [kummer_unitHomTrivialOnConstants_ka_one]
  | succ n ih => rw [pow_succ, d.map_mul, ih, succ_nsmul]

theorem kummer_unitHomTrivialOnConstants_ka_prod (d : KummerUnitHomTrivialOnConstants k Om D) {ι : Type} (s : Finset ι) (f : ι → Omˣ) :
    d.ka (∏ i ∈ s, f i) = ∑ i ∈ s, d.ka (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [kummer_unitHomTrivialOnConstants_ka_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, d.map_mul, ih]

theorem kummer_exists_unit_eq_sum_of_injOn (d : KummerUnitHomTrivialOnConstants k Om D) (hs : TwoValueSumLaw d) {ι : Type}
    (f : ι → Omˣ) (S : Finset ι) (hinj : Set.InjOn (fun i => d.ka (f i)) (S : Set ι))
    (hne : S.Nonempty) :
    ∃ u : Omˣ, (u : Om) = ∑ i ∈ S, (f i : Om) ∧ ∃ j ∈ S, d.ka u = d.ka (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hne (Finset.not_nonempty_empty)
  | insert a S ha ih =>
    rcases S.eq_empty_or_nonempty with h0 | h1
    · subst h0
      exact ⟨f a, by simp, a, by simp, rfl⟩
    · have hinj' : Set.InjOn (fun i => d.ka (f i)) (S : Set ι) :=
        hinj.mono (by intro x hx; simp [hx])
      obtain ⟨u, hu, j, hj, hkj⟩ := ih hinj' h1
      have hne' : d.ka (f a) ≠ d.ka u := by
        rw [hkj]
        intro h
        have := hinj (by simp) (by simp [hj]) h
        exact ha (this ▸ hj)
      obtain ⟨h, hk⟩ := hs (f a) u hne'
      refine ⟨Units.mk0 _ h, ?_, ?_⟩
      · rw [Units.val_mk0, Finset.sum_insert ha, hu]
      · rcases hk with hk | hk
        · exact ⟨a, by simp, hk⟩
        · exact ⟨j, by simp [hj], hk.trans hkj⟩


theorem kummer_algebraicIndependent_of_sum_law (d : KummerUnitHomTrivialOnConstants k Om D) (hs : TwoValueSumLaw d) (r : ℕ) (x : Fin r → Omˣ)
    (hli : LinearIndependent ℤ (fun i => d.ka (x i))) :
    AlgebraicIndependent k (fun i => (x i : Om)) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hp0
  let cu : k → Omˣ := fun c => if h : algebraMap k Om c = 0 then 1 else Units.mk0 _ h
  let f : (Fin r →₀ ℕ) → Omˣ := fun m => cu (p.coeff m) * ∏ i, x i ^ m i
  have hf : ∀ m ∈ p.support,
      (f m : Om) = algebraMap k Om (p.coeff m) * ∏ i, (x i : Om) ^ m i := by
    intro m hm
    have hc : algebraMap k Om (p.coeff m) ≠ 0 :=
      (map_ne_zero (algebraMap k Om)).mpr (CompatibilityTheory.MvPolynomial.mem_support_iff.mp hm)
    have hc' : MvPolynomial.coeff m p ≠ 0 := CompatibilityTheory.MvPolynomial.mem_support_iff.mp hm
    simp [f, cu, hc', Units.coe_prod]
  have hcu : ∀ c, d.ka (cu c) = 0 := by
    intro c
    simp only [cu]
    split_ifs with h
    · exact kummer_unitHomTrivialOnConstants_ka_one d
    · exact d.const c h
  have hka : ∀ m, d.ka (f m) = ∑ i, m i • d.ka (x i) := by
    intro m
    simp only [f]
    rw [d.map_mul, kummer_unitHomTrivialOnConstants_ka_prod, hcu, zero_add]
    exact Finset.sum_congr rfl (fun i _ => kummer_unitHomTrivialOnConstants_ka_pow d _ _)
  have hinj : Set.InjOn (fun m => d.ka (f m)) (p.support : Set (Fin r →₀ ℕ)) := by
    intro m _ m' _ h
    simp only [hka] at h
    have hz := (Fintype.linearIndependent_iff.mp hli) (fun i => (m i : ℤ) - m' i) (by
      simp only [sub_smul, Finset.sum_sub_distrib, natCast_zsmul]
      rw [h, sub_self])
    ext i
    have := hz i
    omega
  have hne : p.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨u, hu, -⟩ := kummer_exists_unit_eq_sum_of_injOn d hs f p.support hinj hne
  apply u.ne_zero
  rw [hu, ← hp, MvPolynomial.aeval_def, CompatibilityTheory.MvPolynomial.eval₂_eq']
  exact Finset.sum_congr rfl hf

theorem independence_of_sum_law : IndependenceOfSumLaw := by
  intro k Om D _ _ _ _ _ d hs r x hli
  exact kummer_algebraicIndependent_of_sum_law d hs r x hli

end G
end PadicSections
