import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.CharacterOnCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.LargestUnramifiedQuotient

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.ClosedSurfaceTowers AbsoluteGrothendieck.ClosedSurfaceTowers.Cv
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable {p : ℕ} [Fact p.Prime] {K M : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field M] [Algebra (RatFunc K) M] [FiniteDimensional (RatFunc K) M]
  [Algebra K M] [IsScalarTower K (RatFunc K) M]
omit [CharZero K] [IsAlgClosed K] [Algebra (RatFunc K) M] [FiniteDimensional (RatFunc K) M] [IsScalarTower K (RatFunc K) M] in
theorem heisenberg_hom_commutator_sum_add_eq_zero {E : Type} [Group E] [TopologicalSpace E] {π' : GaM M →* E} {S : Finset (Place K M)}
    {ε : ℕ → K} {g n : ℕ} {b : Fin n → Place K M} {x : Fin n → E} {α β : Fin g → GaM M} (hπ : Grp p S π')
    (hc : IsCuspGeneratorFamily p ε S π' b x) (hr : CuspedSurfaceGroupWeights.rel (fun i => π' (α i)) (fun i => π' (β i)) x = 1) (c0 : Fin n) {k : ℕ}
    (φ : GaM M →* heisenbergZModPow₂ p k) (hφ : IsLocallyConstant φ)
    (h : ∀ (V : Place K M) (O : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), V ≠ b c0 → Ine V O δ →
      φ δ = 1) (w : ZMod (p ^ k)) (hw : ∀ γ, CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε (b c0) γ → φ γ = ⟨0, 0, w⟩) :
    ∑ i, ((φ (α i)).a * (φ (β i)).b - (φ (β i)).a * (φ (α i)).b) + w = 0 := by
  classical
  choose γ hγ hx using hc.2.2
  choose u hu using fun c => isConj_iff.1 (hx c)
  choose v hv using fun c => hπ.2.1 (u c)
  have h1 : π' (CuspedSurfaceGroupWeights.rel α β fun c => v c * γ c * (v c)⁻¹) = 1 := by
    rw [as_rel_map, ← hr]
    congr 1
    funext c
    rw [map_mul, map_mul, map_inv, hv, hu]
  have h2 := eq_one_of_kills_inertia_of_mem_unramifiedKernel (S := S) (Hs_pgroup p k) φ hφ (fun V O δ hV => h V O δ fun e => hV ((hc.2.1 V).2 ⟨c0, e.symm⟩))
    ((hπ.2.2 _).1 h1)
  have h3 : ∀ c, φ (v c * γ c * (v c)⁻¹) = ⟨0, 0, if c = c0 then w else 0⟩ := fun c => by
    rw [map_mul, map_mul, map_inv]
    split_ifs with e
    · subst e
      rw [hw _ (hγ c), UniformWeights.CapQ.heisenberg_conj_central]
    · obtain ⟨O, hO⟩ := hγ c
      rw [h _ O _ (fun e' => e (hc.1 e')) hO.1, mul_one, mul_inv_cancel]
      rfl
  rw [as_rel_map] at h2
  simp only [h3, CuspedSurfaceGroupWeights.rel, heisenbergZModPow_commutator, heisenbergZModPow_prod_central] at h2
  simpa using congrArg heisenbergZModPow₂.c h2
theorem exists_heisenberg_hom_ramified_at_one_point {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] {π' : GaM M →* E} {S : Finset (Place K M)}
    {ε : ℕ → K} {g n : ℕ} {b : Fin n → Place K M} {x : Fin n → E} {α β : Fin g → E} (hπ : Grp p S π')
    (hε : Eps p ε) (hc : IsCuspGeneratorFamily p ε S π' b x) (hr : CurveSurfaceGroup.Pre p α β x) (c1 : Fin n) (k : ℕ) {L L' : E → ℤ_[p]}
    (hL : IsHom p ⊤ L) (hL' : IsHom p ⊤ L') (hx : ∀ c, L (x c) = 0) (hx' : ∀ c, L' (x c) = 0) :
    ∃ φ : GaM M →* heisenbergZModPow₂ p k, IsLocallyConstant φ ∧ (∀ δ, (φ δ).a = PadicInt.toZModPow k (L (π' δ))) ∧
      (∀ δ, (φ δ).b = PadicInt.toZModPow k (L' (π' δ))) ∧
      (∀ (V : Place K M) (O : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), V ≠ b c1 → Ine V O δ →
        φ δ = 1) ∧ ∃ ν, CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε (b c1) ν ∧
        φ ν = ⟨0, 0, -PadicInt.toZModPow k (∑ i, (L (α i) * L' (β i) - L (β i) * L' (α i)))⟩ := by
  classical
  set ω := PadicInt.toZModPow k (∑ i, (L (α i) * L' (β i) - L (β i) * L' (α i))) with hω
  let A : E → heisenbergZModPow₂ p k := fun z => ⟨PadicInt.toZModPow k (L z), PadicInt.toZModPow k (L' z), 0⟩
  obtain ⟨t, ⟨ht, ha, hb, htx⟩, -⟩ := hr.2 _ (Hs_pgroup p k) (fun i => A (α i)) (fun i => A (β i))
    (fun c => ⟨0, 0, if c = c1 then -ω else 0⟩) (by
      simp only [CuspedSurfaceGroupWeights.rel, heisenbergZModPow_commutator, heisenbergZModPow_prod_central, A]
      ext
      · simp
      · simp
      · simp [hω])
  have k1 := coord_eq_toZModPow_of_generators hr t ht (·.a) (fun _ _ => rfl) L hL (fun i => by rw [ha]) (fun i => by rw [hb])
    (fun c => by rw [htx, hx, map_zero])
  have k2 := coord_eq_toZModPow_of_generators hr t ht (·.b) (fun _ _ => rfl) L' hL' (fun i => by rw [ha]) (fun i => by rw [hb])
    (fun c => by rw [htx, hx', map_zero])
  obtain ⟨E0, _, _, _, _, _, _, π0, hπ0⟩ := (curveGroupExists_holds p K M (AlgebraicClosure M) {b c1}).2.1
  obtain ⟨q, -, hq, -, hq2⟩ := capping_quotient_holds p K M (AlgebraicClosure M) E0 E π0 π' {b c1} S ε n b x hπ0 hπ
    (Finset.singleton_subset_iff.2 ((hc.2.1 _).2 ⟨c1, rfl⟩)) hε hc
  obtain ⟨t0, -, ht0⟩ := hq2 _ t (Hs_pgroup p k) ht fun c h => by
    rw [htx, if_neg (fun e => h (by simp [e]))]
    rfl
  obtain ⟨ν, hν, hνx⟩ := hc.2.2 c1
  refine ⟨t.comp π', ht.comp_continuous hπ.1, fun δ => k1 _, fun δ => k2 _, fun V O δ hV hδ => ?_, ν, hν,
    eq_of_isConj_central ?_⟩
  · rw [MonoidHom.comp_apply, ← ht0, hq, (hπ0.2.2 δ).2 fun N _ _ _ h => h V O δ (by simpa using hV) hδ, map_one]
  · have := t.map_isConj hνx
    rwa [htx, if_pos rfl] at this
theorem isConj_pow_toZModPow_of_card_dvd {ε : ℕ → K} (hε : Eps p ε) (σ : K → K) (u : ℤ_[p]) (hu : ∀ e, σ (ε e) = ε e ^ (PadicInt.toZModPow e u).val) (a : RingAut M)
    (T : AlgebraicClosure M ≃+* AlgebraicClosure M)
    (ha : ∀ c : K, a (algebraMap K M c) = algebraMap K M (σ c))
    (hT : ∀ z : M, T (algebraMap M _ z) = algebraMap M _ (a z)) {V V' : Place K M}
    (h : ∀ z : M, z ∈ V.1 ↔ a z ∈ V'.1) {γ γ' ν : GaM M} (hγ : CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε V γ) (hν : CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε V' ν)
    (he : ∀ z, γ' (T z) = T (γ z)) {P : Type} [Group P] [Finite P] (φ : GaM M →* P) (hφ : IsLocallyConstant φ)
    (e : ℕ) (hP : Nat.card P ∣ p ^ e) :
    IsConj (φ γ') (φ ν ^ (PadicInt.toZModPow e u).val) := by
  obtain ⟨O, hγ⟩ := hγ
  obtain ⟨O2, hν⟩ := hν
  obtain ⟨-, hconj, hpow⟩ := inertia_image_finite_pGroup_holds p K M (AlgebraicClosure M) ε V' hε
  have hI' := inertia_transport_comap a T hT h hγ.1 he
  obtain ⟨g, hg⟩ := hconj _ O2 hI'.1 hν.1.1
  have hI : Ine V' O2 (g * γ' * g⁻¹) := ⟨hν.1.1, fun z => by
    obtain ⟨z, rfl⟩ := g.surjective z
    show _ ↔ g (γ' (g.symm (g z))) ∈ O2
    rw [g.symm_apply_apply, ← hg, ← hg]
    exact hI'.2 z⟩
  obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.cutex_exists_isUnif V
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M (AlgebraicClosure M) t)
    (pow_pos (Fact.out : p.Prime).pos e)
  have h1 := hpow O2 ν (g * γ' * g⁻¹) (a t) e (PadicInt.toZModPow e u).val (g (T r)) P φ hν hI
    (isUnif_map₂ V V' a h ht) hP hφ (by rw [← map_pow, ← map_pow, hr, hT, AlgEquiv.commutes]) (by
      show g (γ' (g.symm (g (T r)))) = _
      rw [g.symm_apply_apply, he, hγ.2 t e r ht hr, map_mul, hT, ha,
        hu, map_mul, AlgEquiv.commutes, map_pow, map_pow])
  rw [← h1, map_mul, map_mul, map_inv]
  exact isConj_iff.2 ⟨_, rfl⟩
theorem actsOnSecondHomologyBy_of_semilinear {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {g : ℕ} {a0 b0 : Fin g → F} (hab : CuspedSurfaceGroupWeights.rel a0 b0 (nil F) = 1) (π : GaM M →* F) (hπ : Grp p (∅ : Finset (Place K M)) π) {ε : ℕ → K} (hε : Eps p ε)
    (σ : K ≃+* K) (u : ℤ_[p]) (hu : ∀ e, σ (ε e) = ε e ^ (PadicInt.toZModPow e u).val) (a : RingAut M) (T : AlgebraicClosure M ≃+* AlgebraicClosure M)
    (ha : ∀ c, a (algebraMap K M c) = algebraMap K M (σ c)) (hT : ∀ z : M, T (algebraMap M _ z) = algebraMap M _ (a z)) (κ : MulAut F)
    (hT2 : ∀ γ γ' : GaM M, (∀ z, γ' (T z) = T (γ z)) → π γ' = κ (π γ)) : ActsOnSecondHomologyBy p (tp a0) (tp b0) κ u := by
  classical
  intro l l' hl hl'
  have hc := hπ.1
  have hsu := hπ.2.1
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  obtain ⟨cT, hcT, hcT'⟩ := exists_continuous_hom_intertwining a T hT
  have hr : ∀ γ, π (cT γ) = κ (π γ) := fun γ => hT2 γ _ (hcT' γ)
  obtain ⟨r, hrc, hr'⟩ := as_lift π (π.comp cT) hc hsu (hc.comp hcT) fun γ h => by
    rw [MonoidHom.comp_apply, hr, h, map_one]
  have hrr : ∀ y, r y = κ y := fun y => by
    obtain ⟨γ, rfl⟩ := hsu y
    rw [hr', MonoidHom.comp_apply, hr]
  choose pl hpl using exists_place_map_ringAut (k := K) a fun c => ⟨σ.symm c, by rw [ha]; simp⟩
  have hpi : Function.Injective pl := fun W W' e => Subtype.ext (ValuationSubring.ext _ _ fun z => by
    rw [hpl W, hpl W', e])
  have := FunctionFieldAdelesRiemannRoch.infinite_places (k := K) (F := M)
  obtain ⟨V⟩ : Nonempty (Place K M) := inferInstance
  let S : Finset (Place K M) := {V, pl V}
  obtain ⟨E, _, _, _, _, _, _, π', hπ'⟩ := (curveGroupExists_holds p K M (AlgebraicClosure M) S).2.1
  let b : Fin S.card → Place K M := fun j => (S.equivFin.symm j : Place K M)
  choose γ0 hγ0 using fun j : Fin S.card => as_nu (Ω := AlgebraicClosure M) (curveGroupExists_holds p) (inertia_image_finite_pGroup_holds p) hε (b j)
  have hcu : IsCuspGeneratorFamily p ε S π' b (fun c => π' (γ0 c)) := by
    refine ⟨fun c c' h => S.equivFin.symm.injective (Subtype.ext h), fun V => ⟨fun hV => ?_, ?_⟩,
      fun c => ⟨γ0 c, hγ0 c, IsConj.refl _⟩⟩
    · exact ⟨S.equivFin ⟨V, hV⟩, by simp [b]⟩
    · rintro ⟨c, rfl⟩
      exact (S.equivFin.symm c).2
  obtain ⟨c0, hc0⟩ := (hcu.2.1 V).1 (by simp [S])
  obtain ⟨c1, hc1⟩ := (hcu.2.1 (pl V)).1 (by simp [S])
  obtain ⟨g', α, β, x, -, hx, hpre⟩ := curveGroupTypeLe_holds p K M (AlgebraicClosure M) E π' S ε _ b _ hπ' hε hcu c0.pos
  have hcx := cusps_of_isConj hcu hx
  obtain ⟨q, hq, hqπ, hq1, hq2⟩ := capping_quotient_holds p K M (AlgebraicClosure M) F E π π' ∅ S ε _ b x hπ hπ'
    (Finset.empty_subset _) hε hcx
  have hqs : Function.Surjective q := fun y => by
    obtain ⟨δ, rfl⟩ := hsu y
    exact ⟨π' δ, hqπ δ⟩
  have hF := pre_of_quotient_by_punctures q hq hqs hpre (fun c => hq1 c (by simp)) fun P _ _ t hP ht h => hq2 P t hP ht fun c _ => h c
  obtain ⟨α, rfl⟩ : ∃ α' : _ → GaM M, (fun i => π' (α' i)) = α := by
    choose f hf using fun i => hπ'.2.1 (α i)
    exact ⟨f, funext hf⟩
  obtain ⟨β, rfl⟩ : ∃ β' : _ → GaM M, (fun i => π' (β' i)) = β := by
    choose f hf using fun i => hπ'.2.1 (β i)
    exact ⟨f, funext hf⟩
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  obtain ⟨φ, hφ, ka, kb, hI, ν, hν, hφν⟩ := exists_heisenberg_hom_ramified_at_one_point hπ' hε hcx hpre c1 k (isHom_comp_continuous q hq hl) (isHom_comp_continuous q hq hl')
    (fun c => by rw [hq1 c (by simp), isHom_map_one₂ p hl]) (fun c => by rw [hq1 c (by simp), isHom_map_one₂ p hl'])
  have hv := heisenberg_hom_commutator_sum_add_eq_zero hπ' hcx hpre.1 c0 (φ.comp cT) (hφ.comp_continuous hcT)
    (fun W O δ hW hδ => hI (pl W) _ _ (by rw [hc1]; exact fun e => hW ((hpi e).trans hc0.symm))
      (inertia_transport_comap a T hT (hpl W) hδ (hcT' δ))) _
    (fun γ hγ => eq_of_isConj_central (by
      have := isConj_pow_toZModPow_of_card_dvd hε σ u hu a T ha hT (V := b c0) (V' := b c1) (by rw [hc0, hc1]; exact hpl V) hγ hν (hcT' γ) φ hφ
        (3 * k) (by
          rw [Nat.card_congr (heisenbergZModPowEquiv p k), Nat.card_prod, Nat.card_prod, Nat.card_zmod]
          exact dvd_of_eq (by ring))
      rwa [hφν, ProcyclicUniformWeights.UniformWeights₂.u0_h2_hsPow, ZMod.natCast_val, PadicInt.cast_toZModPow k (3 * k) (by omega)] at this))
  simp only [MonoidHom.comp_apply, ka, kb, hqπ, hr] at hv
  have h1 := toZModPow_form_eq_zero_of_change_system hF hab (isHom_comp_continuous r hrc hl) (isHom_comp_continuous r hrc hl')
    (SecondMomentModules.weightEnd_isHom_smul p ⊤ (-u) l hl) hl' k (by
      simp only [hrr, hqπ, Pi.smul_apply, smul_eq_mul, map_sum, map_add, map_sub, map_mul, map_neg,
        Finset.sum_add_distrib] at hv ⊢
      rw [← hv, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring)
  rw [← sub_eq_zero, ← map_sub, ← h1]
  congr 1
  simp only [SecondMomentModules.om, hrr, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
end ProPGrothendieck.SurfaceActionWeightCriterion
