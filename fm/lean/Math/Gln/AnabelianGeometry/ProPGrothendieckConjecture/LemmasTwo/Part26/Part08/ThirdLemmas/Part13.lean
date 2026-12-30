import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck.L0 (Qb)

section
variable {k P K : Type} [Field k] [Field K] [Algebra k K] [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  {af : P →* RingAut K}

theorem isLocallyConstant_orbit_map₃ (h : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Lin k af) (a : K) : IsLocallyConstant fun d => af d a := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro d₀
  have ho : IsOpen {d : P | af (d₀⁻¹ * d) a = a} := (h.2 a).preimage (continuous_const_mul d₀⁻¹)
  filter_upwards [ho.mem_nhds (by simp)] with d hd
  have := congrArg (af d₀) hd
  simpa [map_mul, map_inv, RingAut.mul_apply] using this

theorem exists_finset_stabilizer_subset_of_isOpen₂ [CompactSpace P] (h : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Lin k af) (inj : Function.Injective af) (O : Set P) (hO : IsOpen O)
    (h1 : (1 : P) ∈ O) : ∃ A : Finset K, ∀ d, (∀ a ∈ A, af d a = a) → d ∈ O := by
  have hc : IsCompact Oᶜ := hO.isClosed_compl.isCompact
  have hcov : Oᶜ ⊆ ⋃ a : K, {d | af d a ≠ a} := by
    intro d hd
    have hne : af d ≠ 1 := fun e => hd (by rw [inj (e.trans (map_one af).symm)]; exact h1)
    obtain ⟨a, ha⟩ : ∃ a, af d a ≠ a := by
      by_contra hn
      exact hne (RingEquiv.ext fun a => by
        by_contra h'
        exact hn ⟨a, h'⟩)
    exact Set.mem_iUnion.2 ⟨a, ha⟩
  obtain ⟨A, hA⟩ := hc.elim_finite_subcover (fun a : K => {d | af d a ≠ a}) (fun a => isLocallyConstant_orbit_map₃ h a {a}ᶜ) hcov
  refine ⟨A, fun d hd => ?_⟩
  by_contra hn
  obtain ⟨a, ha, hne⟩ : ∃ a ∈ A, af d a ≠ a := by simpa using hA hn
  exact hne (hd a ha)

omit [TopologicalSpace P] [IsTopologicalGroup P] in
theorem action_pow_fixed_of_fixed {g : P} {a : K} (h : af g a = a) (m : ℕ) : af (g ^ m) a = a := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, map_mul, RingAut.mul_apply, h, ih]

theorem exists_pos_action_pow_fixed [CompactSpace P] (h : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Lin k af) (σ : P) (a : K) : ∃ m, 0 < m ∧ af (σ ^ m) a = a := by
  have hf := (isLocallyConstant_orbit_map₃ h a).range_finite
  have : Finite (Set.range fun d => af d a) := hf
  obtain ⟨i, j, ij, e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => (⟨af (σ ^ i) a, σ ^ i, rfl⟩ : Set.range fun d => af d a))
  have e' : af (σ ^ i) a = af (σ ^ j) a := congrArg Subtype.val e
  have key : ∀ i j : ℕ, i < j → af (σ ^ i) a = af (σ ^ j) a → ∃ m, 0 < m ∧ af (σ ^ m) a = a := by
    intro i j ij e
    refine ⟨j - i, Nat.sub_pos_of_lt ij, ?_⟩
    have hj : σ ^ j = σ ^ i * σ ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' ij.le]
    rw [hj, map_mul, RingAut.mul_apply] at e
    exact ((af (σ ^ i)).injective e).symm
  rcases lt_or_gt_of_ne ij with h' | h'
  · exact key i j h' e'
  · exact key j i h' e'.symm
end

theorem exists_index_eq_prime_pow_of_pow_mem {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    (I : Subgroup P) (hI : IsClosed (I : Set P)) (hp : ∀ σ ∈ I, ∀ O : Set P, IsOpen O → (1 : P) ∈ O → ∃ k, σ ^ p ^ k ∈ O)
    (U : OpenSubgroup I) : ∃ e, U.toSubgroup.index = p ^ e := by
  have : CompactSpace I := isCompact_iff_compactSpace.1 hI.isCompact
  have : Finite (I ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hNc : IsClosed (U.toSubgroup.normalCore : Set I) := by
    have e : (U.toSubgroup.normalCore : Set I) = ⋂ b : I, (fun a => b * a * b⁻¹) ⁻¹' (U : Set I) := by
      ext a
      simp [Subgroup.normalCore]
    rw [e]
    exact isClosed_iInter fun b => U.isClosed.preimage (by fun_prop)
  have hNo : IsOpen (U.toSubgroup.normalCore : Set I) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ hNc
  obtain ⟨O, hO, eO⟩ := isOpen_induced_iff.1 hNo
  have h1 : (1 : P) ∈ O := by
    have : (1 : I) ∈ Subtype.val ⁻¹' O := by rw [eO]; exact one_mem _
    exact this
  have hpg : IsPGroup p (I ⧸ U.toSubgroup.normalCore) := by
    intro g
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨k, hk⟩ := hp σ σ.2 O hO h1
    refine ⟨k, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    have : σ ^ p ^ k ∈ Subtype.val ⁻¹' O := by simpa using hk
    rw [eO] at this
    exact this
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hpg
  have hd : U.toSubgroup.index ∣ p ^ n := by
    rw [← hn]
    exact Subgroup.index_dvd_of_le (Subgroup.normalCore_le _)
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Fact.out).1 hd
  exact ⟨m, hm⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
