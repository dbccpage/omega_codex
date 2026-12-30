import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.FundamentalGroup.LineOverCompletions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.MarkingStatement

namespace AbsoluteGrothendieck.PuncturedLineGroup.LineFundamentalGroup
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.GenusZeroProLGluing AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
set_option synthInstance.maxHeartbeats 200000

theorem canonicalGeneratorTuple_of_complex (h1 : ComplexCanonicalGeneratorTuple) (h4 : Trans_Cut) (h5 : Res_Cut) : CanonicalGeneratorTuple := by
  intro k _ _ Ω _ _ _ _ _ m y ζ hk hy hζ
  choose ε hε using fun M : ℕ+ => exists_constantsEmbedding_eq (K := k) (isAlgebraic_of_pow_eq_one₂ (K := k) M.pos (hζ.1 M).pow_eq_one)
  obtain rfl : (fun M : ℕ+ => rsι (K := k) (Ω := Ω) (ε M)) = ζ := funext hε
  have inj := (rsι (K := k) (Ω := Ω)).injective
  obtain ⟨j, hj⟩ := h4 k ε hk ⟨fun M => (hζ.1 M).of_map_of_injective inj, fun M N => inj (by
    rw [map_pow]; exact hζ.2 M N)⟩
  let _ : Algebra k ℂ := (j.comp (algebraMap k (Kb k))).toAlgebra
  let Ω' := AlgebraicClosure (RatFunc ℂ)
  obtain ⟨J, res, h, h'⟩ := h5 k Ω (rsι (K := k) (Ω := Ω)) ℂ Ω' ((algebraMap ℂ Ω').comp j) (fun c => constantsEmbedding_algebraMap c)
    (fun c => rfl)
  obtain ⟨ν, h2, h3⟩ := h1 Ω' m (fun c : Fin m => algebraMap k ℂ (y c)) ((algebraMap k ℂ).injective.comp hy)
  have e : (fun M : ℕ+ => algebraMap ℂ Ω' (eC M)) = fun M : ℕ+ => (algebraMap ℂ Ω').comp j (ε M) :=
    funext fun M => by rw [RingHom.comp_apply, hj]
  rw [e] at h3
  exact ⟨_, tup_asR_of_constant_extension h h' h2, fun c => h'.can ε _ _ (h3.1 c), h'.canI ε _ h3.2⟩

theorem markingForAllRootSystems_of_canonicalGeneratorTuple (hC : Cnt_Cut) (hT : GeneratorsAndQuotients) (hN : CanonicalGeneratorTuple) : MarkingProperty := by
  intro K _ _ Ω _ _ _ _ _ m y F _ _ _ _ _ _ π ζ hK hy hG hζ
  obtain ⟨ν, h2, h3⟩ := hN K Ω m y ζ hK hy hζ
  exact ⟨ν, h3, as_pre _ (as_prod hG.1 (fun δ h => (hG.2.2 δ).2 (as_out h)) h2)
    (freeAll_castSucc_of_tup hC hG h2 (hT K Ω m y hK hy).2)⟩

theorem lineGroupMarkedForRootSystem_of_marking (hM : MarkingProperty) (hB : BranchCycleArgument₂) : LineGroupMarkedForRootsOfUnity := by
  intro k _ _ Ω _ _ _ _ _ ι m y ε hk hy hι hε
  have := on_cpt (K := k) (Ω := Ω)
  have hC : IsClosed (N0 (Ω := Ω) y : Set (Ω ≃ₐ[RatFunc k] Ω)) := cl_closed y
  have hT : TotallyDisconnectedSpace (PuncturedLineQuotientGroup (Ω := Ω) y) := CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ _ hC
  let π : (Ω ≃ₐ[RatFunc k] Ω) →* PuncturedLineQuotientGroup (Ω := Ω) y := QuotientGroup.mk' _
  have hπc : Continuous π := QuotientGroup.continuous_mk
  have hπs : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hπk : ∀ γ : Ω ≃ₐ[RatFunc k] Ω, π γ = 1 ↔ FixesMaximalUnramifiedOutside k y γ := fun γ => (QuotientGroup.eq_one_iff γ).trans (as_N0 γ)
  have hle : N0 (Ω := Ω) y ≤ (dn_res hι).ker := fun γ hγ =>
    AlgEquiv.ext fun s => ι.injective ((dn_res_spec hι γ s).trans (cl_geo y hγ _ (ge_ιalg s hι)))
  let pr : PuncturedLineQuotientGroup (Ω := Ω) y →* AbsGaloisGroup₂ k := QuotientGroup.lift _ (dn_res hι) hle
  have hpr : ∀ γ : Ω ≃ₐ[RatFunc k] Ω, pr (π γ) = dn_res hι γ := fun _ => rfl
  have hsp : ∀ (γ : Ω ≃ₐ[RatFunc k] Ω) (s : Kb k), ι (pr (π γ) s) = γ (ι s) := fun γ s => dn_res_spec hι γ s
  have hprc : Continuous pr := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (dn_res_cont hι)
  have hprs : Function.Surjective pr := fun σ => by
    obtain ⟨γ, hγ⟩ := as_res_onto hι σ
    exact ⟨π γ, hγ⟩
  have := co_cpt hprc
  have c : Continuous (co_geo hι hsp) := continuous_induced_rng.2 (hπc.comp continuous_subtype_val)
  have s0 : ∀ f ∈ pr.ker, ∃ γ ∈ Geo k Ω, π γ = f := fun f hf => by
    obtain ⟨γ, rfl⟩ := hπs f
    exact ⟨γ, ge_res_geo hι hf, rfl⟩
  have s : Function.Surjective (co_geo hι hsp) := fun f => by
    obtain ⟨γ, h1, h2⟩ := s0 f f.2
    exact ⟨⟨γ, h1⟩, Subtype.ext h2⟩
  have hζ := as_sys ι hε
  obtain ⟨ν, hν, hP⟩ := hM k Ω (m + 2) y pr.ker (co_geo hι hsp) _ hk hy
    ⟨c, s, fun γ => Subtype.ext_iff.trans (hπk γ)⟩ hζ
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hT, pr,
    fun c => π (ν c), π, ⟨⟨hι, hπc, hsp, fun γ h => (hπk γ).2 (as_out h),
      fun c => ⟨ν c.castSucc, 1, one_mem _, hν.1 c, by simp⟩, ⟨ν (Fin.last _), 1, one_mem _, hν.2, by simp⟩, s0⟩,
      hπs, hπk⟩, hprc, hprs, ⟨fun c => (co_geo hι hsp (ν c)).2, ?_, fun P _ _ ξ hξ => ?_⟩, ?_⟩
  · have h1 := congrArg pr.ker.subtype hP.1
    simp only [rel, List.ofFn_zero, List.prod_nil, one_mul, map_one, map_list_prod, List.map_ofFn] at h1
    exact h1
  · obtain ⟨t, ⟨t1, -, -, t2⟩, t3⟩ := hP.2 P Fin.elim0 Fin.elim0 ξ
      (by simpa only [rel, List.ofFn_zero, List.prod_nil, one_mul] using hξ)
    exact ⟨t, ⟨t1, fun c _ => t2 c⟩, fun t' ht => t3 t' ⟨ht.1, fun i => i.elim0, fun i => i.elim0,
      fun c => ht.2 c (co_geo hι hsp (ν c)).2⟩⟩
  · intro e c
    obtain ⟨τ, rfl⟩ := hπs e
    obtain ⟨g, hg, h⟩ := hB k Ω _ (ν c) τ hζ (by
      induction c using Fin.lastCases with
      | cast c => exact Or.inl ⟨_, hν.1 c⟩
      | last => exact Or.inr hν.2)
    refine ⟨π g, (co_geo hι hsp ⟨g, hg⟩).2, fun N hN hO a ha => ?_⟩
    have : Finite (PuncturedLineQuotientGroup (Ω := Ω) y ⧸ N) := Subgroup.quotient_finite_of_isOpen N hO
    have h0 : 0 < N.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have h1 := h N.index a h0 fun s hs => by
      obtain ⟨w, rfl⟩ := ge_ι_surj hι (isAlgebraic_of_pow_eq_one₂ (K := k) h0 hs)
      rw [← hsp, ha w (ι.injective (by rw [map_pow, hs, map_one])), map_pow]
    have h2 : ClosedCyclicSubgroup₂ ((ν c : Ω ≃ₐ[RatFunc k] Ω) ^ N.index) ≤ N.comap π :=
      Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 (by
        rw [Subgroup.mem_comap, map_pow]; exact N.pow_index_mem _))
        ((N.isClosed_of_isOpen hO).preimage hπc)
    have h3 := h2 h1
    rw [Subgroup.mem_comap] at h3
    simpa only [map_mul, map_inv, map_pow] using h3

end
end AbsoluteGrothendieck.PuncturedLineGroup.LineFundamentalGroup
