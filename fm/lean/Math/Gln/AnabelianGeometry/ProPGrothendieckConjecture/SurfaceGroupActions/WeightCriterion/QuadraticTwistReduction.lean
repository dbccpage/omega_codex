import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Localisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.QuotientExtensionGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.DoubleCover
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.MaximalProPQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.MaximalProPExtension

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
theorem exists_conj_action_of_normal_range {G H : Type} [Group G] [Group H] (ι : H →* G) (hi : Function.Injective ι) (hn : ι.range.Normal) :
    ∃ κ : G →* MulAut H, ∀ e q, ι (κ e q) = e * ι q * e⁻¹ := by
  refine ⟨(MulAut.congr (MonoidHom.ofInjective hi).symm).toMonoidHom.comp MulAut.conjNormal, fun e q => ?_⟩
  exact (MonoidHom.apply_ofInjective_symm hi (MulAut.conjNormal e (MonoidHom.ofInjective hi q))).trans (MulAut.conjNormal_apply _ _)
theorem exists_sign_of_index_two {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) (ho : IsOpen (H : Set G)) (hi : H.index = 2) :
    ∃ δ : G →* ℤˣ, Continuous δ ∧ (∀ s, δ s = 1 ↔ s ∈ H) ∧ ∃ s, δ s = -1 := by
  classical
  let δ : G →* ℤˣ := MonoidHom.mk' (fun s => if s ∈ H then 1 else -1) fun s t => by
    simp only [Subgroup.mul_mem_iff_of_index_two hi]
    by_cases hs : s ∈ H <;> by_cases ht : t ∈ H <;> simp [hs, ht]
  have hd : ∀ s, δ s = 1 ↔ s ∈ H := fun s => by
    show (if s ∈ H then (1 : ℤˣ) else -1) = 1 ↔ _
    by_cases hs : s ∈ H <;> simp [hs]
  refine ⟨δ, continuous_of_continuousAt_one δ fun W hW => ?_, hd, ?_⟩
  · refine Filter.mem_map.2 (Filter.mem_of_superset (ho.mem_nhds H.one_mem) fun s hs => ?_)
    rw [map_one] at hW
    show δ s ∈ W
    rw [(hd s).2 hs]; exact mem_of_mem_nhds hW
  · by_contra hc
    have : H = ⊤ := eq_top_iff.2 fun s _ => (hd s).1 ((Int.units_eq_one_or (δ s)).resolve_right fun e => hc ⟨s, e⟩)
    rw [this, Subgroup.index_top] at hi
    norm_num at hi
theorem exists_surjective_pr_eq_sign_eq {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [Group H] [TopologicalSpace H] [CompactSpace H] (ι : H →* G) (ic : Continuous ι) (ii : Function.Injective ι)
    (h : H →* Y.Q) (h1 : Continuous h) (h2 : Function.Surjective h) (hN : (h.ker.map ι).Normal) (ρ : G →* padicAbsGaloisGroup p) (δ : G →* ℤˣ)
    (ρc : Continuous ρ) (δc : Continuous δ) (hk : (ρ.prod δ).ker = ι.range) :
    ∃ (Z : Ac Y) (ε : Z.E →* ℤˣ) (π : G →* Z.E), Function.Surjective π ∧ (∀ s, Z.pr (π s) = ρ s) ∧ (∀ s, ε (π s) = δ s) ∧ Continuous ε ∧
      ∀ u, Z.j (h u) = π (ι u) := by
  let N := h.ker.map ι
  have hc : IsClosed (N : Set G) := ic.isClosedMap _ (isClosed_singleton.preimage h1)
  let π := QuotientGroup.mk' N
  have hπ : ∀ x, π x = 1 ↔ x ∈ N := fun x => QuotientGroup.eq_one_iff x
  have πc : Continuous π := QuotientGroup.continuous_mk
  let j : Y.Q →* G ⧸ N := h.liftOfSurjective h2 ⟨π.comp ι, fun x hx => (hπ _).2 ⟨x, hx, rfl⟩⟩
  have hj : ∀ x, j (h x) = π (ι x) := fun x => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
  have jc : Continuous j := (h1.isClosedMap.isQuotientMap h1 h2).continuous_iff.2 (by
    rw [show j ∘ h = π ∘ ι from funext hj]; exact πc.comp ic)
  have ji : Function.Injective j := (injective_iff_map_eq_one _).2 fun q hq => by
    obtain ⟨x, rfl⟩ := h2 q
    obtain ⟨y, hy, e⟩ := (hπ _).1 ((hj x).symm.trans hq)
    obtain rfl : y = x := ii e
    exact hy
  have jr : j.range = ι.range.map π := le_antisymm
    (by rintro _ ⟨q, rfl⟩; obtain ⟨x, rfl⟩ := h2 q; exact ⟨_, ⟨x, rfl⟩, (hj x).symm⟩) (by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨_, hj x⟩)
  obtain ⟨κ, hκ⟩ := exists_conj_action_of_normal_range j ji (by
    rw [jr, ← hk]; exact Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective N))
  have k0 : ∀ x, ρ (ι x) = 1 ∧ δ (ι x) = 1 := fun x => Prod.ext_iff.1 (MonoidHom.mem_ker.1 (hk.ge ⟨x, rfl⟩))
  refine ⟨{ E := G ⧸ N
            e6 := CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ _ hc
            j := j
            κ := κ
            pr := QuotientGroup.lift N ρ (by rintro _ ⟨x, -, rfl⟩; exact (k0 x).1)
            con := ⟨jc, ji, Continuous.quotient_lift ρc _⟩
            inn := fun e q => ⟨hκ e q, by obtain ⟨x, rfl⟩ := h2 q; rw [hj]; exact (k0 x).1⟩ },
    QuotientGroup.lift N δ (by rintro _ ⟨x, -, rfl⟩; exact (k0 x).2), π, QuotientGroup.mk'_surjective N, fun _ => rfl, fun _ => rfl,
    Continuous.quotient_lift δc _, hj⟩
theorem exists_su_grp_of_gn (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) {g : ℕ} (hg : 2 ≤ g) {k M : Type} (Ω : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Field M] [Algebra k M] [Field Ω] [Algebra M Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic M Ω] (hι : Nonempty (k →+* Qb p)) (hG : IsFunctionFieldOfGenus k M g) :
    ∃ (Y : ClosedProPSurfaceGroup p) (π : (Ω ≃ₐ[M] Ω) →* Y.Q), Y.g = g ∧ CurveSurfaceGroup.Grp p (∅ : Finset (Place k M)) π := by
  obtain ⟨_, _, _, rfl⟩ := hG
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsAlgClosure M Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨-, ⟨Q, _, _, _, _, _, _, π, hπ⟩, hP⟩ := CurveSurfaceGroup.curveGroupExists_holds p k M Ω ∅
  obtain ⟨a, b, x, hab⟩ := pk p k M Ω Q π ∅ hι hπ
  exact ⟨⟨Q, _, a, b, h2, exists_index_openSubgroup_eq_pow_of_proP Fact.out (hP Q π hπ).1, isProPSurfaceGroup_of_presentation_no_punctures (x := x) hg hab⟩, π, rfl, hπ⟩
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)
theorem nu_le_comap_conj {p : ℕ} (hp : p.Prime) (s : Ω ≃ₐ[K] Ω) (r : ProPGrothendieck.Ge L →* ProPGrothendieck.Ge L) (hc : Continuous r) (hr : ∀ t x, (r t).1 x = s (t.1 (s.symm x))) :
    MaxProPUnramifiedKernel L ∅ p ≤ (MaxProPUnramifiedKernel L ∅ p).comap r := fun n hn => by
  refine Subgroup.mem_sInf.2 fun U ⟨h1, h2, ⟨e, he⟩, h4⟩ => ?_
  refine Subgroup.mem_sInf.1 hn (U.comap r) ⟨h1.comap r, h2.preimage hc, exists_eq_pow_of_dvd_prime_pow (e := e) hp ?_, fun V hV _ t ht => ?_⟩
  · rw [Subgroup.index_comap, ← he]
    exact Subgroup.relIndex_dvd_index_of_normal U _
  · have hm : ∀ x, x ∈ V.comap (s.symm : Ω →+* Ω) ↔ s.symm x ∈ V := fun _ => Iff.rfl
    refine h4 (V.comap (s.symm : Ω →+* Ω)) ⟨fun e => hV.1 (eq_top_iff.2 fun x _ => ?_), fun x hx => hV.2 _ (hx.algHom s.symm.toAlgHom)⟩
      (Set.notMem_empty _) (r t) fun x hx => ?_
    · have : s x ∈ V.comap (s.symm : Ω →+* Ω) := e ▸ trivial
      rwa [hm, s.symm_apply_apply] at this
    · have := (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V _).1 (ht _ ((hm x).1 hx))
      have e : s.symm ((r t).1 x - x) = t.1 (s.symm x) - s.symm x := by
        rw [hr, map_sub, s.symm_apply_apply]
      rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, hm, map_inv₀, e, ← map_eq_zero_iff _ s.symm.injective, e]
      exact this
theorem exists_surjective_restrict_constants [CharZero K] [IsAlgClosed Ω] {κ : Type} [Field κ] [Algebra K κ] [Algebra.IsAlgebraic K κ] (θ : κ ≃ₐ[K] algebraicClosure K Ω) (hL : Cv L ∅) :
    ∃ ρ : (Ω ≃ₐ[L] Ω) →* (κ ≃ₐ[K] κ), Continuous ρ ∧ Function.Surjective ρ ∧ ∀ s y, (θ (ρ s y) : Ω) = s (θ y) := by
  classical
  have := hL.2.2.2.1
  let ρ := (AlgEquiv.autCongr θ.symm).toMonoidHom.comp (restrictToConstants L)
  have hρ : ∀ s y, (θ (ρ s y) : Ω) = s (θ y) := fun s y => congrArg Subtype.val (θ.apply_symm_apply (restrictToConstants L s (θ y)))
  refine ⟨ρ, continuous_of_continuousAt_one _ fun U hU => ?_, (AlgEquiv.autCongr θ.symm).surjective.comp (restrictToConstants_surjective₂ L hL.2.2.1), hρ⟩
  rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
  obtain ⟨S, hS⟩ := hU
  rw [Filter.mem_map, mem_nhds_one_galois_iff_exists_finset]
  exact ⟨S.image fun y => (θ y : Ω), fun s hs => hS _ fun x hx => θ.injective (Subtype.ext ((hρ s x).trans (hs _ (Finset.mem_image_of_mem _ hx))))⟩
theorem exists_su_surjective_ker_eq_nu (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) {g : ℕ} (hg : 2 ≤ g) [CharZero K] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)]
    [IsAlgClosed (algebraicClosure K Ω)] (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) (hM : Cv L ∅) (hG : IsFunctionFieldOfGenus (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField L) g) :
    ∃ (Y : ClosedProPSurfaceGroup p) (h : ProPGrothendieck.Ge L →* Y.Q), Y.g = g ∧ Continuous h ∧ Function.Surjective h ∧ h.ker = MaxProPUnramifiedKernel L ∅ p := by
  obtain ⟨-, hA, -, -, ψ, S, -, hψ, hψe, hS0, hN⟩ := geometricGroup_comparison p K Ω L ∅ hM
  obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun V hV => (hS0 V).1 hV
  obtain ⟨Y, π, hY, hπ⟩ := exists_su_grp_of_gn p h2 hg Ω hι hG
  refine ⟨Y, π.comp ψ.symm.toMonoidHom, hY, hπ.1.comp hψ,
    hπ.2.1.comp ψ.symm.surjective, Subgroup.ext fun s => ?_⟩
  refine (hπ.2.2 (ψ.symm s)).trans ((hN _).symm.trans ?_)
  rw [ψ.apply_symm_apply]
end
theorem quadraticTwistExists_of_curveWithInvolutionExists₂ (fix : ∀ (p : ℕ) [Fact p.Prime] (Ω Q : Type) [Field Ω] [Algebra ℚ_[p] Ω] [IsAlgClosed Ω] (M : IntermediateField ℚ_[p] Ω) [Group Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] [T2Space Q] {g : ℕ} (a b : Fin g → Q) (h : ProPGrothendieck.Ge M →* Q), p ≠ 2 → Cv M ∅ → IsProPSurfaceGroup p a b → Continuous h → Function.Surjective h → h.ker = MaxProPUnramifiedKernel M ∅ p →
    ∀ s : Ω ≃ₐ[ℚ_[p]] Ω, (∀ x, IsAlgebraic ℚ_[p] x → s x = x) → (∀ x, s x ∈ M ↔ x ∈ M) → (∀ u v : ProPGrothendieck.Ge M, (∀ x, v.1 (s x) = s (u.1 x)) → h v = h u) → ∀ x ∈ M, s x = x) :
    CurveWithInvolutionExists → QuadraticTwistExists := by
  intro H p _ g hp hg
  obtain ⟨Ω, _, _, _, M₀, M, hle, hr, c0, c1, hG⟩ := H ℚ_[p] g
  have : IsAlgClosed (algebraicClosure ℚ_[p] Ω) := IsAlgClosure.isAlgClosed ℚ_[p]
  have : CharZero (algebraicClosure ℚ_[p] Ω) := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective
  let θ : Qb p ≃ₐ[ℚ_[p]] algebraicClosure ℚ_[p] Ω := IsAlgClosure.equiv ℚ_[p] _ _
  obtain ⟨Y, h, hY, h1, h2, h3⟩ := exists_su_surjective_ker_eq_nu M p hp hg ⟨θ.symm.toAlgHom.toRingHom⟩ c1 hG
  obtain ⟨ρ, ρc, -, hρ⟩ := exists_surjective_restrict_constants M₀ θ c0
  obtain ⟨ρ', -, ρs, hρ'⟩ := exists_surjective_restrict_constants M θ c1
  have := c0.2.2.2.1
  have := c1.2.2.2.1
  have := isGalois_curveField_algClosure M₀
  have := compactSpace_Ge M
  obtain ⟨r, rc, hr0⟩ := exists_continuous_galois_hom_toRingEquiv_eq (L := M₀) (L' := M) hle
  have hr1 : ∀ s x, r s x = s x := fun s x => DFunLike.congr_fun (hr0 s) x
  rw [relfinrank_eq_finrank_of_le hle] at hr
  have : FiniteDimensional M₀ (extendScalars hle) := Module.finite_of_finrank_pos (by rw [hr]; norm_num)
  rw [finrank_eq_fixingSubgroup_index] at hr
  obtain ⟨δ, δc, hδ0, t0, ht0⟩ := exists_sign_of_index_two _ (extendScalars hle).fixingSubgroup_isOpen hr
  have hδ : ∀ s, δ s = 1 ↔ ∀ x ∈ M, s x = x := fun s => (hδ0 s).trans (IntermediateField.mem_fixingSubgroup_iff _ _)
  have hM : ∀ x, (∀ s, δ s = 1 → s x = x) → x ∈ M := fun x hx =>
    (InfiniteGalois.fixedField_fixingSubgroup (extendScalars hle)).le ((IntermediateField.mem_fixedField_iff _ _).2 fun s hs => hx s ((hδ0 s).2 hs))
  have hM1 : ∀ (s : Ω ≃ₐ[M₀] Ω), ∀ x ∈ M, s x ∈ M := fun s x hx => hM _ fun t ht => by
    have := (hδ (s⁻¹ * t * s)).1 (by simp [ht]) x hx
    exact s.symm_apply_eq.1 this
  have hρ1 : ∀ s, ρ s = 1 ↔ ∀ x, IsAlgebraic ℚ_[p] x → s x = x := fun s => by
    refine ⟨fun e x hx => ?_, fun e => AlgEquiv.ext fun y => θ.injective (Subtype.ext ((hρ s y).trans (e _ (mem_algebraicClosure_iff.1 (θ y).2))))⟩
    have := hρ s (θ.symm ⟨x, mem_algebraicClosure_iff.2 hx⟩)
    rw [e, AlgEquiv.one_apply, θ.apply_symm_apply] at this
    exact this.symm
  have hrδ : ∀ s, δ (r s) = 1 := fun s => (hδ _).2 fun x hx => (hr1 s x).trans (s.commutes ⟨x, hx⟩)
  have hrρ : ∀ s σ, (∀ y, (θ (σ y) : Ω) = s (θ y)) → ρ (r s) = σ := fun s σ e =>
    AlgEquiv.ext fun y => θ.injective (Subtype.ext ((hρ _ y).trans ((hr1 _ _).trans (e y).symm)))
  let ι : ProPGrothendieck.Ge M →* (Ω ≃ₐ[M₀] Ω) := r.comp (ProPGrothendieck.Ge M).subtype
  have hι : ∀ u x, ι u x = u.1 x := fun u x => hr1 _ x
  have ic : Continuous ι := rc.comp continuous_subtype_val
  have ii : Function.Injective ι := fun u v e => Subtype.ext (AlgEquiv.ext fun x => by rw [← hι, ← hι, e])
  have k1 : ∀ s, ρ s = 1 → δ s = 1 → ∃ u, ι u = s := fun s e1 e2 =>
    ⟨⟨{ s.toRingEquiv with commutes' := fun z => (hδ s).1 e2 z.1 z.2 }, (mem_Ge_iff_fixes_algebraic M _).2 ((hρ1 s).1 e1)⟩, AlgEquiv.ext fun x => hι _ x⟩
  have k0 : ∀ u, ρ (ι u) = 1 := fun u => (hρ1 _).2 fun x hx => (hι u x).trans ((mem_Ge_iff_fixes_algebraic M _).1 u.2 x hx)
  have hk : (ρ.prod δ).ker = ι.range := le_antisymm (fun s hs => k1 s (congrArg Prod.fst hs) (congrArg Prod.snd hs))
    (by rintro _ ⟨u, rfl⟩; exact Prod.ext (k0 u) (hrδ _))
  obtain ⟨c, hc⟩ := exists_conj_action_of_normal_range ι ii (hk ▸ inferInstance)
  have hN : (h.ker.map ι).Normal := ⟨by
    rintro _ ⟨n, hn, rfl⟩ s
    refine ⟨c s n, ?_, hc s n⟩
    rw [h3] at hn ⊢
    refine nu_le_comap_conj M Fact.out (s.restrictScalars ℚ_[p]) (c s).toMonoidHom ((ic.isClosedEmbedding ii).isInducing.continuous_iff.2 ?_) (fun t x => ?_) hn
    · rw [show ι ∘ (c s).toMonoidHom = fun q => s * ι q * s⁻¹ from funext (hc s)]
      fun_prop
    · refine (hι _ x).symm.trans ((DFunLike.congr_fun (hc s t) x).trans ?_)
      exact congrArg s (hι t _)⟩
  obtain ⟨Z, ε, π, πs, e1, e2, εc, e3⟩ := exists_surjective_pr_eq_sign_eq Y ι ic ii h h1 h2 hN ρ δ ρc δc hk
  have e4 : ∀ s u v, ι v = s * ι u * s⁻¹ → h v = Z.κ (π s) (h u) := fun s u v e => Z.con.2.1 (by
    rw [(Z.inn _ _).1, e3, e3, e, map_mul, map_mul, map_inv])
  refine ⟨Y, Z, ε, hY, εc, ?_, le_antisymm (fun e he => ?_) ?_, ⟨Ω, _, _, inferInstance, M, (algebraicClosure ℚ_[p] Ω).val.comp θ.toAlgHom, h, c1, h1, h2, h3, ?_⟩, fun e q he hq => ?_⟩
  · rintro ⟨σ, d⟩
    obtain ⟨t, ht⟩ : ∃ t, δ t = d := (Int.units_eq_one_or d).elim (fun e => ⟨1, by rw [e, map_one]⟩) fun e => ⟨t0, by rw [e, ht0]⟩
    obtain ⟨s, hs⟩ := ρs (σ * (ρ t)⁻¹)
    refine ⟨π (r s * t), Prod.ext ((e1 _).trans ?_) ((e2 _).trans ?_)⟩
    · rw [map_mul, hrρ s _ (hρ' s), hs, inv_mul_cancel_right]
    · rw [map_mul, hrδ, one_mul, ht]
  · obtain ⟨s, rfl⟩ := πs e
    obtain ⟨u, rfl⟩ := k1 s ((e1 s).symm.trans (congrArg Prod.fst he)) ((e2 s).symm.trans (congrArg Prod.snd he))
    exact ⟨_, e3 u⟩
  · rintro _ ⟨q, rfl⟩
    obtain ⟨u, rfl⟩ := h2 q
    rw [e3]
    exact Prod.ext ((e1 _).trans (k0 u)) ((e2 _).trans (hrδ _))
  · rintro s σ _ hs ⟨e, he, hσ, rfl⟩
    obtain ⟨t, rfl⟩ := πs e
    rw [e1] at hσ
    rw [e2] at he
    obtain ⟨w, hw⟩ := k1 (r s * t⁻¹) (by rw [map_mul, hrρ s σ hs, hσ, map_inv, mul_inv_cancel]) (by rw [map_mul, hrδ, map_inv, he]; rfl)
    refine ⟨h w, fun u v e => ?_⟩
    rw [e4 (r s) u v (by show r v.1 = _ * r u.1 * _; rw [e, map_mul, map_mul, map_inv]), ← eq_mul_inv_iff_mul_eq.1 hw, map_mul, map_mul, ← e3, kappa_j_eq_mulAut_conj]
    rfl
  · obtain ⟨t, rfl⟩ := πs e
    obtain ⟨w, rfl⟩ := h2 q
    rw [e1] at he
    have k2 : Z.κ (π ((ι w)⁻¹ * t)) = 1 := by rw [map_mul, map_mul, map_inv, map_inv, ← e3, kappa_j_eq_mulAut_conj, hq, inv_mul_cancel]
    have k3 : ρ ((ι w)⁻¹ * t) = 1 := by rw [map_mul, map_inv, k0, he, inv_one, one_mul]
    have k4 : δ ((ι w)⁻¹ * t) = δ t := by rw [map_mul, map_inv, show δ (ι w) = 1 from hrδ _, inv_one, one_mul]
    rw [e2, ← k4]
    generalize (ι w)⁻¹ * t = s at k2 k3
    refine (hδ s).2 (fix p Ω Y.Q M Y.a Y.b h hp c1 Y.sf h1 h2 h3 (s.restrictScalars ℚ_[p]) ((hρ1 s).1 k3)
      (fun x => ⟨fun hx => s.symm_apply_apply x ▸ hM1 s.symm _ hx, hM1 s x⟩) fun u v e => ?_)
    rw [e4 s u v (eq_mul_inv_of_mul_eq (AlgEquiv.ext fun x => (hι v _).trans ((e x).trans (congrArg s (hι u x).symm)))), k2]
    rfl
end ProPGrothendieck.SurfaceActionWeightCriterion
