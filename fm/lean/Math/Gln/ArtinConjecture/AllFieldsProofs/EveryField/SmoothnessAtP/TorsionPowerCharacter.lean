import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SolutionDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftingAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function

theorem torsPow {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (v : F.Prime) {C : Type} [CommRing C] [IsCNL C]
    (hp : (p : C) ∈ maximalIdeal C) (χ : Dec v →* C) (hχ : IsCont C fun g : Dec v => χ g) {g : Dec v} (hg : ↑g ∈ Tors v) : ∃ M : ℕ, 0 < M ∧ χ g ^ M = 1 := by
  have : CompactSpace (Dec v) := isCompact_iff_compactSpace.1 (v.place.isClosed_D.preimage continuous_subtype_val).isCompact
  have lc (k : ℕ) : IsLocallyConstant fun y : Dec v => Ideal.Quotient.mk (maximalIdeal C ^ k) (χ y) := by
    obtain ⟨N, -, -, hc⟩ := hχ
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun t => (hc k t).mono fun t' ht => Ideal.Quotient.eq.2 ?_
    rw [← IsLocalRing.ringJacobson_eq_maximalIdeal C]
    exact Submodule.smul_le.2 (fun r hr n _ => Ideal.mul_mem_right n _ hr) ht
  have q (I : Ideal C) (a : C) : Ideal.Quotient.mk I a = 1 ↔ a - 1 ∈ I := by rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
  let ρ : Dec v →* (C ⧸ maximalIdeal C ^ 1)ˣ :=
    (Units.map (Ideal.Quotient.mk (maximalIdeal C ^ 1)).toMonoidHom).comp χ.toHomUnits
  have : Finite ρ.range := by
    refine Set.Finite.to_subtype (Set.Finite.of_finite_image (f := Units.val) ((lc 1).range_finite.subset ?_) Units.val_injective.injOn)
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, rfl⟩
  obtain ⟨N, N0, hN⟩ : ∃ N : ℕ, 0 < N ∧ ∀ y, χ y ^ N - 1 ∈ maximalIdeal C := by
    refine ⟨Nat.card ρ.range, Nat.card_pos, fun y => ?_⟩
    have h := congrArg (fun u : ρ.range => ((u : (C ⧸ maximalIdeal C ^ 1)ˣ) : C ⧸ maximalIdeal C ^ 1))
      (pow_card_eq_one' (x := (⟨ρ y, y, rfl⟩ : ρ.range)))
    refine Ideal.pow_le_self one_ne_zero ((q _ _).1 ?_)
    rw [map_pow]
    exact h
  have ex {a : C} (ha : a - 1 ∈ maximalIdeal C) (k : ℕ) : a ^ p ^ k - 1 ∈ maximalIdeal C ^ (k + 1) := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      rw [pow_succ p k, pow_mul, ← geom_sum_mul, pow_succ' (maximalIdeal C) (k + 1)]
      refine Ideal.mul_mem_mul ?_ ih
      have h : Ideal.Quotient.mk (maximalIdeal C) (a ^ p ^ k) = 1 := by
        rw [← map_one (Ideal.Quotient.mk (maximalIdeal C)), Ideal.Quotient.eq]
        exact Ideal.pow_le_self k.succ_ne_zero ih
      rw [← Ideal.Quotient.eq_zero_iff_mem] at hp ⊢
      simp [map_sum, map_pow, h, ← map_natCast (Ideal.Quotient.mk (maximalIdeal C)), hp]
  let i : v.D →ₜ* Dec v := ⟨⟨⟨fun g => ⟨⟨g, g.2.2⟩, g.2.1⟩, rfl⟩, fun _ _ => rfl⟩, by dsimp; fun_prop⟩
  obtain ⟨x, rfl⟩ : ∃ x, i x = g := ⟨⟨g.1, g.2, g.1.2⟩, rfl⟩
  obtain ⟨m, m0, e⟩ := hg.2.exists_pow_eq_one
  have hx : toCl v.D Set.univ (x ^ m) = 1 := by rw [map_pow, ← cl_coe]; exact e
  refine ⟨m * N, Nat.mul_pos m0 N0, sub_eq_zero.1 ?_⟩
  rw [← Submodule.mem_bot C, ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal C).ne_top, Submodule.mem_iInf]
  intro k
  let π : Cˣ →* (C ⧸ maximalIdeal C ^ k)ˣ := Units.map (Ideal.Quotient.mk (maximalIdeal C ^ k)).toMonoidHom
  let A : Subgroup (C ⧸ maximalIdeal C ^ k)ˣ :=
    ((Units.map (Ideal.Quotient.mk (maximalIdeal C)).toMonoidHom).ker).map π
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  let φ : Dec v →* A := (π.comp ((powMonoidHom N).comp χ.toHomUnits)).codRestrict A fun y =>
    ⟨_, Units.ext (by simpa [← map_pow, q] using hN y), rfl⟩
  have val (y : Dec v) : ((φ y : (C ⧸ maximalIdeal C ^ k)ˣ) : C ⧸ maximalIdeal C ^ k) = Ideal.Quotient.mk _ (χ y ^ N) := by
    simp [φ, π]
  have cφ : Continuous φ := IsLocallyConstant.continuous <| IsLocallyConstant.iff_eventually_eq _ |>.2 fun t =>
    ((IsLocallyConstant.iff_eventually_eq _).1 (lc k) t).mono fun t' ht =>
      Subtype.ext <| Units.ext <| by rw [val, val, map_pow, map_pow, ht]
  have exA (b : A) : b ^ p ^ k = 1 := by
    obtain ⟨_, u, hu, rfl⟩ := b
    have h1 : (u : C) - 1 ∈ maximalIdeal C := by
      rw [← q]
      simpa using congrArg Units.val hu
    refine Subtype.ext (Units.ext ?_)
    simpa [π, ← map_pow, q] using
      Ideal.pow_le_pow_right k.le_succ (ex h1 k)
  have h := clKer_le_comap_open (S := Set.univ) ((⟨φ, cφ⟩ : Dec v →ₜ* A).comp i) ⟨⊥, isOpen_discrete _⟩
    ⟨k, exA⟩ (by simp) ((QuotientGroup.eq_one_iff _).1 hx)
  have h' : φ (i (x ^ m)) = 1 := h
  have := val (i (x ^ m))
  rw [h', map_pow i, map_pow χ, ← pow_mul] at this
  exact (q _ _).1 this.symm

end ArtinAllFieldsProofs.LiftingAtP
