import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.Basic

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem u0_wt_prim : primitiveInOpenSubgroups p := by
  intro F _ _ _ _ _ _ hP hSurf d hd
  obtain ⟨g, a, b, hS⟩ := hSurf
  obtain ⟨N, hNo, hNn, hdN⟩ := exists_open_normal_not_mem_of_ne_one hd
  have := hNn
  have hp : p.Prime := Fact.out
  have hV0o := isOpen_closure_singleton_union N hNo d
  have hdV0 : d ∈ Subgroup.closure ({d} ∪ (N : Set F)) := Subgroup.subset_closure (Or.inl rfl)
  have : Finite (F ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  obtain ⟨n, hn⟩ := hP N hNo hNn
  have hdvd : orderOf (QuotientGroup.mk d : F ⧸ N) ∣ p ^ n := by
    rw [← hn]
    exact orderOf_dvd_natCard _
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exfalso
      rw [h0, pow_zero, orderOf_eq_one_iff, QuotientGroup.eq_one_iff] at hm
      exact hdN hm
    · exact h0
  have hp1 : p ^ 1 ∣ orderOf (QuotientGroup.mk d : F ⧸ N) := hm ▸ pow_dvd_pow p hm1
  refine ⟨Subgroup.closure ({d} ∪ (N : Set F)), hV0o, hdV0, fun V hV hdV hVV0 => ?_⟩
  have hAb := (ab_and_fr_of_isOpen p hP hS V hV).1
  by_contra hall
  push Not at hall
  set t : V →* Multiplicative (ZMod (p ^ 1)) :=
    (quotientDiscreteLogHom N d (p ^ 1) hp1).comp (Subgroup.inclusion hVV0) with ht
  have htlc : IsLocallyConstant t := by
    rw [ht, MonoidHom.coe_comp]
    exact (c_hom_lc N hNo d _ hp1).comp_continuous (continuous_subtype_val.subtype_mk _)
  have hNN : ((⟨d, hdV⟩ : V) : F) ∈ NN p 1 V := by
    refine ⟨hdV, fun lam hlam => ?_⟩
    rw [hall lam hlam, norm_zero]
    positivity
  have h1 := hAb.2 1 t htlc ⟨d, hdV⟩ hNN
  rw [ht, MonoidHom.comp_apply, c_hom_apply] at h1
  have hk : (QuotientGroup.mk d : F ⧸ N) ^ (1 : ℤ) =
      QuotientGroup.mk ((Subgroup.inclusion hVV0 ⟨d, hdV⟩ : Subgroup.closure ({d} ∪ (N : Set F))) : F) := by
    rw [zpow_one]; rfl
  rw [c_log_spec N d hp1 hk] at h1
  have h0 : ((1 : ℤ) : ZMod (p ^ 1)) = 0 := by simpa using h1
  have : Fact (1 < p ^ 1) := ⟨by rw [pow_one]; exact hp.one_lt⟩
  simp at h0

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
