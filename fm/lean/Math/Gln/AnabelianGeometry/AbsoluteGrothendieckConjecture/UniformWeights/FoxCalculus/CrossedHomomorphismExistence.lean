import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.FoxCalculus.CrossedHomomorphisms

namespace AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [T2Space Γ] [TotallyDisconnectedSpace Γ]

theorem exists_crossedHom_of_fox_relation {g : ℕ} {a b : Fin g → (⊤ : Subgroup Γ)} (hP : ProP p Γ)
    (hS : SurfSys p ⊤ g a b) {M : Type} [AddCommGroup M] [Module (ZMod p) M]
    (r : Representation (ZMod p) Γ M) (hr : HasOpenStabilizers p r) (m : Fin (g + g) → M)
    (h0 : ∑ i, r.asAlgebraHom (relatorFoxDeriv p (fun j => (a j : Γ)) (fun j => (b j : Γ)) i) (m i) = 0) :
    ∃ c : Γ → M, IsLocallyConstant c ∧ (∀ y z, c (y * z) = c y + r y (c z)) ∧
      ∀ i, c (surfaceGeneratorList (fun j => (a j : Γ)) (fun j => (b j : Γ)) i) = m i := by
  classical
  have hU : IsOpen (⋂ i, {y : Γ | r y (m i) = m i}) := isOpen_iInter_of_finite fun i => hr (m i)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU (by simp)
  let N' : Subgroup Γ := N.toOpenSubgroup.toSubgroup
  have hNn : N'.Normal := N.isNormal'
  have hNo : IsOpen (N' : Set Γ) := N.toOpenSubgroup.isOpen'
  have hfix : ∀ n ∈ N', ∀ i, r n (m i) = m i := fun n hn i => Set.mem_iInter.mp (hN hn) i
  obtain ⟨hGf, hGp⟩ := finite_and_isPGroup_quotient_of_proP p hP N' hNo
  let G := Γ ⧸ N'
  let F : G × Fin (g + g) → M := fun q => r (Quotient.out q.1) (m q.2)
  have hF : ∀ y i, r y (m i) = F ((QuotientGroup.mk y : G), i) := by
    intro y i
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul N' y
    show r y (m i) = r (Quotient.out (QuotientGroup.mk y : G)) (m i)
    rw [hh, map_mul, Module.End.mul_apply, hfix h h.2 i]
  have hmk : ∀ x n : Γ, n ∈ N' → (QuotientGroup.mk (n * x) : G) = QuotientGroup.mk x := by
    intro x n hn
    rw [QuotientGroup.eq]
    simpa [mul_assoc] using hNn.conj_mem _ (N'.inv_mem hn) x⁻¹
  let M₀ : Submodule (ZMod p) M := Submodule.span (ZMod p) (Set.range F)
  have hgen : ∀ y i, r y (m i) ∈ M₀ := fun y i => by
    rw [hF]
    exact Submodule.subset_span ⟨_, rfl⟩
  have hm : ∀ i, m i ∈ M₀ := fun i => by simpa using hgen 1 i
  have hinv : ∀ y, ∀ v ∈ M₀, r y v ∈ M₀ := by
    intro y v hv
    have hle : M₀.map (r y) ≤ M₀ := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
      show r y (r (Quotient.out q.1) (m q.2)) ∈ M₀
      rw [← Module.End.mul_apply, ← map_mul]
      exact hgen _ _
    exact hle ⟨v, hv, rfl⟩
  have hNfix : ∀ n ∈ N', ∀ v ∈ M₀, r n v = v := by
    intro n hn v hv
    have h := LinearMap.eqOn_span' (f := r n) (g := LinearMap.id) (s := Set.range F) (by
      rintro _ ⟨q, rfl⟩
      show r n (r (Quotient.out q.1) (m q.2)) = r (Quotient.out q.1) (m q.2)
      rw [← Module.End.mul_apply, ← map_mul, hF, hF (Quotient.out q.1), hmk _ _ hn]) hv
    simpa using h
  let r₁ : Representation (ZMod p) Γ M₀ :=
    { toFun := fun y => (r y).restrict (hinv y)
      map_one' := LinearMap.ext fun v => Subtype.ext (by simp)
      map_mul' := fun y z => LinearMap.ext fun v => Subtype.ext (by
        simp [Module.End.mul_apply]) }
  have hr₁ : ∀ y (v : M₀), ((r₁ y v : M₀) : M) = r y v := fun _ _ => rfl
  let r₀ : Representation (ZMod p) G M₀ := QuotientGroup.lift N' r₁ (by
    intro n hn
    rw [MonoidHom.mem_ker]
    exact LinearMap.ext fun v => Subtype.ext (hNfix n hn v v.2))
  have hr₀ : ∀ y (v : M₀), r₀ (QuotientGroup.mk y) v = r₁ y v := by
    intro y v
    rw [QuotientGroup.lift_mk]
  haveI : Module.Finite (ZMod p) M₀ := Module.Finite.span_of_finite (ZMod p) (Set.finite_range F)
  haveI : Finite M₀ := Module.finite_of_finite (ZMod p)
  have hpg : IsPGroup p (Multiplicative M₀) := fun x => ⟨1, by
    rw [pow_one]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p)).mp hpg
  obtain ⟨hPf, hPp⟩ := finite_and_isPGroup_semidirect p r₀ ⟨k, hk⟩ hGp
  let Φ : semidirectPair p r₁ →* semidirectPair p r₀ :=
    { toFun := fun s => ⟨s.m, QuotientGroup.mk s.y⟩
      map_one' := rfl
      map_mul' := fun s t => by
        refine semidirectPair.ext ?_ ?_
        · show s.m + r₁ s.y t.m = s.m + r₀ (QuotientGroup.mk s.y) t.m
          rw [hr₀]
        · rfl }
  let mA : Fin g → M₀ := fun j => ⟨m (finSumFinEquiv (.inl j)), hm _⟩
  let mB : Fin g → M₀ := fun j => ⟨m (finSumFinEquiv (.inr j)), hm _⟩
  have hrel₁ := semidirectPair_prod_commutators p (fun j => (a j : Γ)) (fun j => (b j : Γ)) r₁ mA mB
  have hsum : (∑ j, (r₁.asAlgebraHom (relatorFoxDerivFst p (fun j => (a j : Γ)) (fun j => (b j : Γ)) j) (mA j) +
      r₁.asAlgebraHom (relatorFoxDerivSnd p (fun j => (a j : Γ)) (fun j => (b j : Γ)) j) (mB j))) = 0 := by
    apply Subtype.ext
    rw [sum_foxRho_eq_sum_add] at h0
    simpa [relatorFoxDerivFst, relatorFoxDerivSnd, map_sub, Representation.asAlgebraHom_single_one, hr₁, mA, mB] using h0
  rw [hsum, prod_commutators_eq_one_of_surfSys p hS] at hrel₁
  have hrelP := congrArg Φ hrel₁
  rw [← prod_commutator_map Φ] at hrelP
  obtain ⟨t, ⟨htl, hta, htb⟩, -⟩ := hS.2.2 (semidirectPair p r₀) hPp
    (fun j => Φ ⟨mA j, (a j : Γ)⟩) (fun j => Φ ⟨mB j, (b j : Γ)⟩) (by
      rw [hrelP]
      rfl)
  let π : (⊤ : Subgroup Γ) →* G := (QuotientGroup.mk' N').comp (⊤ : Subgroup Γ).subtype
  have hπl : IsLocallyConstant π := (isLocallyConstant_quotient_mk_of_isOpen N' hNo).comp_continuous continuous_subtype_val
  obtain ⟨t', -, hu'⟩ := hS.2.2 G hGp (fun j => π (a j)) (fun j => π (b j))
    (by rw [prod_commutator_map π a b, hS.2.1, map_one])
  have e1 := hu' π ⟨hπl, fun _ => rfl, fun _ => rfl⟩
  have e2 := hu' ((semidirectProj r₀).comp t) ⟨htl.comp (fun s : semidirectPair p r₀ => s.y), fun j => by
    show (t (a j)).y = _
    rw [hta]
    rfl, fun j => by
    show (t (b j)).y = _
    rw [htb]
    rfl⟩
  have hy : ∀ z, (t z).y = π z := fun z => DFunLike.congr_fun (e2.trans e1.symm) z
  refine ⟨fun y => ((t ⟨y, Subgroup.mem_top y⟩).m : M), ?_, ?_, ?_⟩
  · exact (htl.comp_continuous (continuous_id.subtype_mk _)).comp (fun s : semidirectPair p r₀ => (s.m : M))
  · intro y z
    show ((t (⟨y, Subgroup.mem_top y⟩ * ⟨z, Subgroup.mem_top z⟩)).m : M) =
      ((t ⟨y, Subgroup.mem_top y⟩).m : M) + r y ((t ⟨z, Subgroup.mem_top z⟩).m : M)
    rw [map_mul, semidirect_mul_m, Submodule.coe_add, hy]
    show _ + ((r₀ (QuotientGroup.mk y) (t ⟨z, Subgroup.mem_top z⟩).m : M₀) : M) = _
    rw [hr₀]
    rfl
  · intro i
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    cases s with
    | inl j =>
      have e : (⟨surfaceGeneratorList (fun j => (a j : Γ)) (fun j => (b j : Γ)) (finSumFinEquiv (.inl j)),
          Subgroup.mem_top _⟩ : (⊤ : Subgroup Γ)) = a j := Subtype.ext (surfaceGenerator_inl _ _ j)
      show ((t ⟨_, Subgroup.mem_top _⟩).m : M) = _
      rw [e, hta]
      rfl
    | inr j =>
      have e : (⟨surfaceGeneratorList (fun j => (a j : Γ)) (fun j => (b j : Γ)) (finSumFinEquiv (.inr j)),
          Subgroup.mem_top _⟩ : (⊤ : Subgroup Γ)) = b j := Subtype.ext (surfaceGenerator_inr _ _ j)
      show ((t ⟨_, Subgroup.mem_top _⟩).m : M) = _
      rw [e, htb]
      rfl
end

end
end AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation
