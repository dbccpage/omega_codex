import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.CharacterUniqueness
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.KuranishiAtP
open IsLocalRing ArtinSoluble ArtinAllFields ArtinAllFields.EF.LocalAtP

section ev
variable {Λ R : Type} [CommRing Λ] [CommRing R] [Algebra Λ R]

theorem bAeval_trunc (n : R) (N : ℕ) (hn : n ^ N = 0) (P : Polynomial Λ) :
    Polynomial.aeval n (PowerSeries.trunc N (P : PowerSeries Λ)) = Polynomial.aeval n P := by
  have hd : Polynomial.X ^ N ∣ P - PowerSeries.trunc N (P : PowerSeries Λ) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hd, Polynomial.coeff_coe, sub_self]
  obtain ⟨Q, hQ⟩ := hd
  have := congrArg (Polynomial.aeval n) hQ
  rw [map_sub, map_mul, map_pow, Polynomial.aeval_X, hn, zero_mul, sub_eq_zero] at this
  exact this.symm

noncomputable def bEv (n : R) (M : ℕ) (hn : n ^ (M + 2) = 0) : PowerSeries Λ →+* R where
  toFun f := Polynomial.aeval n (PowerSeries.trunc (M + 2) f)
  map_one' := by
    rw [show M + 2 = (M + 1) + 1 from rfl, PowerSeries.trunc_one, map_one]
  map_mul' f g := by
    show Polynomial.aeval n (PowerSeries.trunc (M + 2) (f * g)) =
      Polynomial.aeval n (PowerSeries.trunc (M + 2) f) * Polynomial.aeval n (PowerSeries.trunc (M + 2) g)
    rw [← PowerSeries.trunc_trunc_mul_trunc, ← Polynomial.coe_mul, bAeval_trunc n _ hn, map_mul]
  map_zero' := by simp
  map_add' f g := by simp only [map_add]

variable (n : R) (M : ℕ) (hn : n ^ (M + 2) = 0)

theorem bEv_C (c : Λ) : bEv n M hn (PowerSeries.C (R := Λ) c) = algebraMap Λ R c := by
  show Polynomial.aeval n (PowerSeries.trunc ((M + 1) + 1) (PowerSeries.C (R := Λ) c)) = _
  rw [PowerSeries.trunc_C, Polynomial.aeval_C]

theorem bEv_X : bEv n M hn (PowerSeries.X (R := Λ)) = n := by
  show Polynomial.aeval n (PowerSeries.trunc (M + 2) (PowerSeries.X (R := Λ))) = _
  rw [PowerSeries.trunc_X, Polynomial.aeval_X]

theorem bEv_eq_sum (f : PowerSeries Λ) :
    bEv n M hn f = ∑ k ∈ Finset.range (M + 2), PowerSeries.coeff k f • n ^ k := by
  show Polynomial.aeval n (PowerSeries.trunc ((M + 1) + 1) f) = _
  rw [Polynomial.aeval_eq_sum_range' (PowerSeries.natDegree_trunc_lt f (M + 1))]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [PowerSeries.coeff_trunc, if_pos (Finset.mem_range.mp hk)]

theorem bCoeff_pow [IsLocalRing Λ] {j : ℕ} {f : PowerSeries Λ} (hf : f ∈ maximalIdeal (PowerSeries Λ) ^ j) (k : ℕ) :
    PowerSeries.coeff k f ∈ maximalIdeal Λ ^ (j - k) := by
  let S : ℕ → Ideal (PowerSeries Λ) := fun j =>
    { carrier := {f | ∀ k, PowerSeries.coeff k f ∈ maximalIdeal Λ ^ (j - k)}
      add_mem' := fun {a b} ha hb k => by
        simp only [Set.mem_ofPred_eq] at ha hb
        rw [map_add]; exact Ideal.add_mem _ (ha k) (hb k)
      zero_mem' := fun k => by simp
      smul_mem' := fun c {f} hf k => by
        simp only [Set.mem_ofPred_eq] at hf
        rw [smul_eq_mul, PowerSeries.coeff_mul]
        refine Ideal.sum_mem _ fun ab hab => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) (hf ab.2)) }
  suffices h : ∀ j, maximalIdeal (PowerSeries Λ) ^ j ≤ S j from h j hf k
  intro j
  induction j with
  | zero => intro f _ k; show PowerSeries.coeff k f ∈ _; simp
  | succ j ih =>
    rw [pow_succ]
    apply Ideal.mul_le.mpr
    intro f hf g hg k
    have hf' := ih hf
    have hg0 : PowerSeries.coeff 0 g ∈ maximalIdeal Λ := by
      have h1 : ¬ IsUnit g := (IsLocalRing.mem_maximalIdeal _).mp hg
      rw [PowerSeries.isUnit_iff_constantCoeff] at h1
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact (IsLocalRing.mem_maximalIdeal _).mpr h1
    show PowerSeries.coeff k (f * g) ∈ _
    rw [PowerSeries.coeff_mul]
    refine Ideal.sum_mem _ fun ab hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases hb : ab.2 = 0
    · have h2 := Ideal.mul_mem_mul (hf' ab.1) (hb ▸ hg0)
      rw [← pow_succ] at h2
      exact Ideal.pow_le_pow_right (by omega) h2
    · exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by omega) (hf' ab.1))

theorem bEv_mem_span (f : PowerSeries Λ) :
    bEv n M hn f ∈ Submodule.span Λ (Set.range fun k : Fin (M + 2) => n ^ (k : ℕ)) := by
  rw [bEv_eq_sum]
  exact Submodule.sum_mem _ fun k hk =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, Finset.mem_range.mp hk⟩, rfl⟩)

theorem bEv_mem [IsLocalRing Λ] {j : ℕ} {f : PowerSeries Λ}
    (hf : f ∈ maximalIdeal (PowerSeries Λ) ^ (j + (M + 2))) :
    bEv n M hn f ∈ maximalIdeal Λ ^ j • Submodule.span Λ (Set.range fun k : Fin (M + 2) => n ^ (k : ℕ)) := by
  rw [bEv_eq_sum]
  refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem_smul ?_
    (Submodule.subset_span ⟨⟨k, Finset.mem_range.mp hk⟩, rfl⟩)
  have := Finset.mem_range.mp hk
  exact Ideal.pow_le_pow_right (by omega) (bCoeff_pow hf k)

theorem bIsCont_ev [IsLocalRing Λ] {T G : Type} [TopologicalSpace T] [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (χ' : G →* (PowerSeries Λ)ˣ)
    (hχ : Iwasawa.AdicCont (maximalIdeal (PowerSeries Λ)) χ') (φ : T → G) (hφ : Continuous φ) :
    IsCont Λ (fun c => bEv n M hn (χ' (φ c) : PowerSeries Λ)) := by
  unfold IsCont
  refine ⟨_, Submodule.fg_span (Set.finite_range _), fun c => bEv_mem_span n M hn _, fun m c => ?_⟩
  obtain ⟨U, hU⟩ := hχ (m + (M + 2))
  have hopen : IsOpen {c' | φ c' * (φ c)⁻¹ ∈ (U : Set G)} :=
    U.isOpen.preimage (hφ.mul continuous_const)
  filter_upwards [hopen.mem_nhds (by simp)] with c' hc'
  have hmem : (χ' (φ c) : PowerSeries Λ) * ((χ' (φ c' * (φ c)⁻¹) : PowerSeries Λ) - 1) ∈
      maximalIdeal (PowerSeries Λ) ^ (m + (M + 2)) := Ideal.mul_mem_left _ _ (hU _ hc')
  have e : (χ' (φ c') : PowerSeries Λ) - χ' (φ c) =
      (χ' (φ c) : PowerSeries Λ) * ((χ' (φ c' * (φ c)⁻¹) : PowerSeries Λ) - 1) := by
    rw [map_mul, map_inv, Units.val_mul]
    linear_combination (-(χ' (φ c') : PowerSeries Λ)) * Units.mul_inv (χ' (φ c))
  rw [← map_sub, e, ringJacobson_eq_maximalIdeal]
  exact bEv_mem n M hn hmem

end ev

end ArtinAllFieldsProofs.KuranishiAtP
