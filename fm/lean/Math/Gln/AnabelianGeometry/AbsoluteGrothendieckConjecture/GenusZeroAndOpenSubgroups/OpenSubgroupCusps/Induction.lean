import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.OpenSubgroupCusps.CocycleConjugation
namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
variable (p : ℕ) [Fact p.Prime]

theorem exists_pow_prime_pow_smul_quotient_eq {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    (hP : ProP p F) (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    ∃ k : ℕ, ∀ (z : F) (q : F ⧸ V), z ^ (p ^ k) • q = q := by
  have hfin : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hN : IsOpen (V.normalCore : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (V.normalCore_isClosed (Subgroup.isClosed_of_isOpen V hV))
  obtain ⟨k, hk⟩ := hP V.normalCore hN inferInstance
  refine ⟨k, fun z q => ?_⟩
  have hz : z ^ (p ^ k) ∈ V.normalCore := by rw [← hk]; exact Subgroup.pow_index_mem _ z
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
  change ((z ^ (p ^ k) * w : F) : F ⧸ V) = _
  rw [QuotientGroup.eq]
  have h1 := V.inv_mem (hz w⁻¹)
  have e1 : (z ^ (p ^ k) * w)⁻¹ * w = (w⁻¹ * z ^ p ^ k * w⁻¹⁻¹)⁻¹ := by group
  rw [e1]; exact h1

theorem finite_isPGroup_proP {T : Type} [Group T] [TopologicalSpace T] [Finite T] (h : IsPGroup p T) :
    ProP p T := by
  intro N _ _
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 h
  have h1 : N.index ∣ p ^ k := hk ▸ N.index_dvd_card
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Fact.out).1 h1
  exact ⟨j, hj⟩

theorem smul_one_coset_of_mem {F : Type} [Group F] (V : Subgroup F) (v : F) (hv : v ∈ V) :
    v • ((1 : F) : F ⧸ V) = ((1 : F) : F ⧸ V) := by
  change ((v * 1 : F) : F ⧸ V) = _
  rw [QuotientGroup.eq]; simpa using hv

theorem inducedActionCocycle_V {F P : Type} [Group F] [Group P] (V : Subgroup F) (σ : F ⧸ V → F)
    (hσ : ∀ q, ((σ q : F) : F ⧸ V) = q) (hσ0 : σ ((1 : F) : F ⧸ V) = 1) (θ : V →* P) (v : V) :
    inducedActionCocycle V σ hσ θ v ((1 : F) : F ⧸ V) = θ v := by
  unfold inducedActionCocycle
  congr 1
  apply Subtype.ext
  simp only [smul_one_coset_of_mem V v v.2, hσ0]
  simp

theorem wreathExtensionOfMaps_holds : WreathExtensionOfMaps p := by
  intro F _ _ _ _ _ _ g n α β x hP hM D _ _ _ _ _ _ G A B i i' r t c0 hD hrt V hV m cu τ μ y hC P _ _
    hPp θ θ' κ hθ hθ' hκ
  classical
  have hfin : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  obtain ⟨-, -, hi, hi', hr, hri, hri', ht0, hit, huniv, -⟩ := hD
  obtain ⟨σ, hσ, hσ0⟩ : ∃ σ : F ⧸ V → F, (∀ q, ((σ q : F) : F ⧸ V) = q) ∧
      σ ((1 : F) : F ⧸ V) = 1 := by
    refine ⟨fun q => if q = ((1 : F) : F ⧸ V) then 1 else q.out, fun q => ?_, by simp⟩
    by_cases hq : q = ((1 : F) : F ⧸ V)
    · simp only [hq, if_true]
    · simp only [if_neg hq]; exact QuotientGroup.out_eq' q
  obtain ⟨b, hb⟩ := beta_exists hC θ θ' κ hκ
  have hTp : IsPGroup p (monomialPermSubgroup F (F ⧸ V) P) := monomialPermSubgroup_pgroup p hPp (exists_pow_prime_pow_smul_quotient_eq p hP V hV)
  have hTP : ProP p (monomialPermSubgroup F (F ⧸ V) P) := finite_isPGroup_proP p hTp
  obtain ⟨q0, hq0⟩ : ∃ q0 : F ⧸ V, q0 = ((1 : F) : F ⧸ V) := ⟨_, rfl⟩
  rw [← hq0] at hσ0
  obtain ⟨Bc, hBc⟩ : ∃ Bc : Fin n → monomialPermSubgroup F (F ⧸ V) P,
      ∀ c, Bc c = monomialBase F fun q => b c (σ q)⁻¹ := ⟨_, fun _ => rfl⟩
  have hstar : ∀ c, inducedMonomialHom V σ hσ θ (x c) = Bc c * inducedMonomialHom V σ hσ θ' (x c) * (Bc c)⁻¹ := by
    intro c
    rw [eq_mul_inv_iff_mul_eq, hBc]
    apply Subtype.ext; ext1 ⟨q, a⟩
    simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, monomialBase_apply, inducedMonomialHom_apply]
    rw [inducedActionCocycle_cusp_eq_conj σ hσ hC θ θ' κ b hb c q]
    simp [mul_assoc]
  obtain ⟨h0, ⟨hc0, h0i, h0i', h0t⟩, -⟩ := huniv (monomialPermSubgroup F (F ⧸ V) P) hTP (inducedMonomialHom V σ hσ θ)
    ((MulAut.conj (Bc c0)).toMonoidHom.comp (inducedMonomialHom V σ hσ θ')) (fun c => Bc c * (Bc c0)⁻¹)
    (inducedMonomialHom_cont V σ hσ hV θ hθ)
    (by rw [MonoidHom.coe_comp]
        exact continuous_of_discreteTopology.comp (inducedMonomialHom_cont V σ hσ hV θ' hθ'))
    (mul_inv_cancel _) (fun c => by
      rw [hstar c]
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h0i'
  have hact : Continuous (monomialFirstFactorAction : F →* monomialPermSubgroup F (F ⧸ V) P) := by
    rw [← inducedMonomialHom_triv V σ hσ]
    exact inducedMonomialHom_cont V σ hσ hV 1 (IsLocallyConstant.const 1)
  obtain ⟨h1, _, huq⟩ := huniv (monomialPermSubgroup F (F ⧸ V) P) hTP monomialFirstFactorAction monomialFirstFactorAction (fun _ => 1) hact hact rfl
    (fun c => by simp)
  have hproj : monomialForgetSecond.comp h0 = monomialFirstFactorAction.comp r := by
    rw [huq (monomialForgetSecond.comp h0) ⟨by
        rw [MonoidHom.coe_comp]; exact continuous_of_discreteTopology.comp hc0,
      fun z => by rw [MonoidHom.comp_apply, h0i, monomialForgetSecond_ind],
      fun z => by
        rw [MonoidHom.comp_apply, h0i', map_mul, map_mul, map_inv, hBc, monomialForgetSecond_base, monomialForgetSecond_ind]
        simp,
      fun c => by
        rw [MonoidHom.comp_apply, h0t, map_mul, map_inv, hBc, hBc, monomialForgetSecond_base, monomialForgetSecond_base]
        simp⟩,
      huq (monomialFirstFactorAction.comp r) ⟨by rw [MonoidHom.coe_comp]; exact hact.comp hr,
      fun z => by rw [MonoidHom.comp_apply, hri],
      fun z => by rw [MonoidHom.comp_apply, hri'],
      fun c => by rw [MonoidHom.comp_apply, hrt, map_one]⟩]
  have hfix : ∀ d : D, r d ∈ V →
      ((h0 d : Equiv.Perm ((F ⧸ V) × P)) (q0, 1)).1 = q0 := by
    intro d hd
    have h1 := congrArg (fun f : D →* monomialPermSubgroup F (F ⧸ V) P =>
      ((f d : Equiv.Perm ((F ⧸ V) × P)) (q0, (1 : P))).1) hproj
    simp only [MonoidHom.comp_apply] at h1
    rw [monomialForgetSecond_apply, monomialFirstFactorAction_apply] at h1
    rw [h1, hq0]
    exact smul_one_coset_of_mem V _ hd
  have hpt : ∀ d : V.comap r, (h0 (d : D) : Equiv.Perm ((F ⧸ V) × P)) (q0, 1) =
      (q0, ((h0 (d : D) : Equiv.Perm ((F ⧸ V) × P)) (q0, 1)).2) :=
    fun d => Prod.ext (hfix d d.2) rfl
  let h : V.comap r →* P :=
    { toFun := fun d => ((h0 (d : D) : Equiv.Perm ((F ⧸ V) × P)) (q0, 1)).2
      map_one' := by simp
      map_mul' := fun d d' => by
        have e1 : (h0 ((d * d' : V.comap r) : D) : Equiv.Perm ((F ⧸ V) × P)) (q0, 1) =
            (h0 (d : D) : Equiv.Perm ((F ⧸ V) × P))
              ((h0 (d' : D) : Equiv.Perm ((F ⧸ V) × P)) (q0, 1)) := by
          rw [Subgroup.coe_mul, map_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply]
        rw [e1]
        conv_lhs => rw [hpt d', monomialPermSubgroup_eqv (h0 (d : D)) q0 _] }
  have hh : ∀ (d : D) (hd : d ∈ V.comap r),
      h ⟨d, hd⟩ = ((h0 d : Equiv.Perm ((F ⧸ V) × P)) (q0, 1)).2 := fun _ _ => rfl
  refine ⟨h, b c0 (σ q0)⁻¹, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : IsLocallyConstant (fun d : V.comap r => h0 (d : D)) :=
      (IsLocallyConstant.iff_continuous _).2 (hc0.comp continuous_subtype_val)
    exact h1.comp (fun w : monomialPermSubgroup F (F ⧸ V) P => ((w : Equiv.Perm ((F ⧸ V) × P)) (q0, 1)).2)
  · obtain ⟨e, ⟨hce, v, hv, a, hs⟩, -⟩ := hC.2.2 c0 (σ q0)⁻¹
    exact ⟨e, ⟨v, hv⟩, hb c0 _ e ⟨v, hv⟩ a hce hs, hce, a, by rw [← hs, hσ0, inv_one]⟩
  · intro v hv
    rw [hh, h0i, inducedMonomialHom_apply, hq0, inducedActionCocycle_V V σ hσ (hq0 ▸ hσ0), mul_one]
  · intro v hv
    rw [hh, h0i', hBc, monomialBase_inv]
    simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, monomialBase_apply, inducedMonomialHom_apply]
    subst hq0
    rw [smul_one_coset_of_mem V v v.2, inducedActionCocycle_V V σ hσ hσ0]
    simp [mul_assoc]
  · intro e hv
    have e1 : h0 (i (τ e) * t (cu e) * (i' (τ e))⁻¹) =
        inducedMonomialHom V σ hσ θ (τ e) * Bc (cu e) * inducedMonomialHom V σ hσ θ' (τ e)⁻¹ * (Bc c0)⁻¹ := by
      rw [map_mul, map_mul, map_inv, h0i, h0t, h0i', map_inv]; group
    rw [hh, e1, hBc, hBc, monomialBase_inv]
    simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, monomialBase_apply, inducedMonomialHom_apply]
    obtain ⟨uu, huu⟩ : ∃ uu : V, uu = ⟨_, inducedActionCocycle_mem V σ hσ (τ e)⁻¹ q0⟩ := ⟨_, rfl⟩
    have c1 : inducedActionCocycle V σ hσ θ (τ e)⁻¹ q0 = θ uu := by rw [huu]; rfl
    have c2 : inducedActionCocycle V σ hσ θ' (τ e)⁻¹ q0 = θ' uu := by rw [huu]; rfl
    have c3 : inducedActionCocycle V σ hσ θ (τ e) ((τ e)⁻¹ • q0) = (θ uu)⁻¹ := by
      have := inducedActionCocycle_mul V σ hσ θ (τ e) (τ e)⁻¹ q0
      rw [mul_inv_cancel, inducedActionCocycle_one, c1] at this
      exact eq_inv_of_mul_eq_one_left this.symm
    have c4 : b (cu e) (σ ((τ e)⁻¹ • q0))⁻¹ = θ uu * κ e * (θ' uu)⁻¹ := by
      refine hb _ _ e uu 0 rfl ?_
      rw [huu]
      simp only [hσ0]
      group
    rw [c2, c3, c4]
    group

end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct
