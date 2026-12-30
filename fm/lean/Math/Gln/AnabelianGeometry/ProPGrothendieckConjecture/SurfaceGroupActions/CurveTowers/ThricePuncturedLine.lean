import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CurveTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CurveFibreBaseExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.EquivariantFixedFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicFibreExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.AlgebraicSubextensionFinite
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.LineExample
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Main

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_group_extension_conj_compatible {G Γ X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
    (a : G →* Equiv.Perm X) (b : Γ →* Equiv.Perm X) (la : ∀ x, IsLocallyConstant (a · x)) (lb : ∀ x, IsLocallyConstant (b · x)) (on : ∀ s, ∃ g, a g = b s) (H : Subgroup G) (hH : ∀ g, g ∈ H ↔ a g = 1)
    (N : Subgroup H) (c1 : IsClosed (N.map H.subtype : Set G)) [(N.map H.subtype).Normal] :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E) (π : E →* Γ) (h : H →* π.ker),
      Continuous π ∧ Function.Surjective π ∧ Continuous h ∧ Function.Surjective h ∧ h.ker = N ∧ (∀ s, b s = 1 → ∃ e, π e = s ∧ ∀ q : π.ker, e * q = q * e) ∧
      ∀ e, ∃ g, a g = b (π e) ∧ ∀ u v : H, v.1 = g * u * g⁻¹ → (h v : E) = e * h u * e⁻¹ := by
  let m := QuotientGroup.mk' (N.map H.subtype)
  let φ : G ⧸ N.map H.subtype →* _ := QuotientGroup.lift _ a (by rintro _ ⟨u, -, rfl⟩; exact (hH _).1 u.2)
  have lφ : ∀ x, IsLocallyConstant (φ · x) := fun x s => (QuotientGroup.isQuotientMap_mk _).isOpen_preimage.1 (la x s)
  let E : Subgroup ((G ⧸ N.map H.subtype) × Γ) := (φ.comp (MonoidHom.fst _ _)).eqLocus (b.comp (MonoidHom.snd _ _))
  have cl : IsClosed (E : Set ((G ⧸ N.map H.subtype) × Γ)) := by
    rw [show (E : Set ((G ⧸ N.map H.subtype) × Γ)) = ⋂ x, {z : (G ⧸ N.map H.subtype) × Γ | φ z.1 x = b z.2 x} from Set.ext fun z => (Set.mem_iInter.trans Equiv.ext_iff.symm).symm]
    exact isClosed_iInter fun x => ⟨((lφ x).comp_continuous continuous_fst).prodMk ((lb x).comp_continuous continuous_snd) {z | z.1 ≠ z.2}⟩
  let π : E →* Γ := (MonoidHom.snd _ _).comp E.subtype
  let h : H →* π.ker := (((m.comp H.subtype).prod 1).codRestrict E fun u => ((hH _).1 u.2).trans (map_one b).symm).codRestrict _ fun _ => rfl
  refine ⟨E, inferInstance, inferInstance, inferInstance, isCompact_iff_compactSpace.1 cl.isCompact, inferInstance, π, h, continuous_snd.comp continuous_subtype_val,
    fun s => (on s).elim fun g e => ⟨⟨(m g, s), e⟩, rfl⟩, (((QuotientGroup.continuous_mk.comp continuous_subtype_val).prodMk continuous_const).subtype_mk _).subtype_mk _, ?_, ?_,
    fun s e => ⟨⟨(1, s), (map_one φ).trans e.symm⟩, rfl, ?_⟩, ?_⟩
  · rintro ⟨⟨⟨⟨g⟩, s⟩, e⟩, rfl : s = 1⟩
    exact ⟨⟨g, (hH g).2 (e.trans (map_one b))⟩, rfl⟩
  · ext u
    refine ⟨fun e => ?_, fun e => Subtype.ext (Subtype.ext (Prod.ext ((QuotientGroup.eq_one_iff _).2 ⟨u, e, rfl⟩) rfl))⟩
    exact (Subgroup.mem_map_iff_mem H.subtype_injective).1 ((QuotientGroup.eq_one_iff _).1 (congrArg (·.1.1.1) e))
  · rintro ⟨⟨⟨g, s⟩, e⟩, rfl : s = 1⟩
    exact Subtype.ext (Prod.ext (by simp) (by simp))
  · rintro ⟨⟨⟨g⟩, s⟩, e : a g = b s⟩
    refine ⟨g, e, fun u v e => Subtype.ext (Prod.ext ?_ ?_)⟩
    · show m v.1 = m g * m u.1 * (m g)⁻¹
      rw [e, map_mul, map_mul, map_inv]
    · show 1 = s * 1 * s⁻¹
      simp
theorem exists_locallyConstant_perm_action_on_constants {K Ω X : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] (θ : X → Ω) (i : Function.Injective θ) (r : ∀ x, IsAlgebraic K x ↔ ∃ y, θ y = x) :
    ∃ a : (Ω ≃ₐ[L] Ω) →* Equiv.Perm X, (∀ g y, θ (a g y) = g (θ y)) ∧ ∀ y, IsLocallyConstant (a · y) := by
  choose f hf using fun (g : Ω ≃ₐ[L] Ω) y => (r _).1 (((r _).2 ⟨y, rfl⟩).algHom (g.restrictScalars K).toAlgHom)
  replace hf : ∀ g y, θ (f g y) = g (θ y) := hf
  refine ⟨MonoidHom.mk' (fun g => ⟨f g, f g⁻¹, fun y => i (by simp [hf]), fun y => i (by simp [hf])⟩) fun g g' => Equiv.ext fun y => i (by simp [hf]), hf, fun y => (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_⟩
  filter_upwards [((isOpen_fixing_finset (L := L) {θ y}).preimage (continuous_const_mul g⁻¹)).mem_nhds (by simp)] with s hs
  exact i ((hf s y).trans ((g.symm_apply_eq.1 (hs _ (Finset.mem_singleton_self _))).trans (hf g y).symm))
theorem exists_thrice_punctured_line {p : ℕ} [Fact p.Prime] {P : Set ℕ} (hp : p ≠ 2) (hP : p ∈ P) (K : Type) [Field K] [CharZero K] (sK : IsSubPadic p K) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω)
    (M : IntermediateField K Ω) (C : _), Cv M C ∧ (∃ x y : Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M C {p}) ∧ ¬ klJ M ∅ ⊆ NuS M C P := by
  obtain ⟨Ω, _, _, t, _, b⟩ := mvX K 1
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have d : Algebra.trdeg K Ω = 1 := by simpa using b.cardinalMk_eq_trdeg.symm
  have n := b.1.transcendental 0
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ (mem_adjoin_simple_self K _) n).2
  obtain ⟨D, Q, _, _, _, _, x, i, cv, -, f, i1, i2, k⟩ := ProSigmaFreeGroups.exists_line_free_quotient ProSigmaFreeGroups.openCurveProPFree_holds P p 2 n (emb p _ K sK).1
  obtain ⟨D₀, Q₀, _, _, _, _, x₀, i₀, cv₀, -, f₀, j1, j2, k₀⟩ := ProSigmaFreeGroups.exists_line_free_quotient ProSigmaFreeGroups.openCurveProPFree_holds P p 0 n (emb p _ K sK).1
  obtain ⟨⟨_, _, pp⟩, -⟩ := ProSigmaSurfaceGroups.res_main K Ω _ D cv P Q i i1 i2 k.ge
  obtain ⟨u, v, na⟩ := (OpenImageReduction.surfaceOrFreeGroupProperties_of_schreier OpenImageReduction.sc OpenImageReduction.sf p P Q ⟨hp, hP, pp⟩ (.inr ⟨2, x, le_rfl, f⟩)).2.2.2
  obtain ⟨u, rfl⟩ := i2 u
  obtain ⟨v, rfl⟩ := i2 v
  have q : ∀ C, klJ _ C ⊆ NuS _ D P → u * v * u⁻¹ * v⁻¹ ∉ NuS _ C {p} := fun C h m => na (by rw [← i.map_inv, ← i.map_inv, ← i.map_mul, ← i.map_mul, ← i.map_mul]; exact klA i i1 (J := {1}) (fun s hs => k.ge (h hs)) (klE _ C _ ▸ m))
  refine ⟨Ω, _, _, ‹_›, _, D, cv, ⟨u, v, q D fun s hs => ?_⟩, fun h => not_commute_of_generatesAbelianBasis hP ⟨cv₀, j1, j2, k₀, ⟨u, v, q D₀ fun s ⟨V, a, _, c⟩ => h ⟨V, a, id, c⟩⟩, rfl⟩ (x := x₀) (ProSigmaFreeGroups.generatesAbelianBasis_of_free f₀) fun i => i.elim0⟩
  rw [klE]; exact Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 hs
theorem residual_kernel_map_normal_and_isClosed (p : ℕ) [Fact p.Prime] (P : Set ℕ) {k Ω : Type} (κ : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Field κ] [Algebra k κ] [IsAlgClosed κ] [Algebra.IsAlgebraic k κ]
    {M : IntermediateField k Ω} {C} (cv : Cv M C) : ∃ (θ : κ →ₐ[k] Ω) (a : (Ω ≃ₐ[M] Ω) →* Equiv.Perm κ), (∀ g y, θ (a g y) = g (θ y)) ∧ (∀ y, IsLocallyConstant (a · y)) ∧ (∀ g, g ∈ Ge M ↔ a g = 1) ∧
      (∀ σ : κ ≃ₐ[k] κ, ∃ g, a g = σ.toEquiv) ∧ (Ge M).Normal ∧ CompactSpace (Ω ≃ₐ[M] Ω) ∧ ((NuS M C P).map (Ge M).subtype).Normal ∧ IsClosed ((NuS M C P).map (Ge M).subtype : Set (Ω ≃ₐ[M] Ω)) := by
  have := cv.2.2.2.1
  have : CharZero (algebraicClosure k Ω) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have : IsAlgClosed (algebraicClosure k Ω) := IsAlgClosure.isAlgClosed k
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  let ε := IsAlgClosure.equiv k κ (algebraicClosure k Ω)
  let θ : κ →ₐ[k] Ω := (algebraicClosure k Ω).val.comp ε.toAlgHom
  have r : ∀ x, IsAlgebraic k x ↔ ∃ y, θ y = x := fun x => ⟨fun h => ⟨ε.symm ⟨x, mem_algebraicClosure_iff.2 h⟩, congrArg Subtype.val (ε.apply_symm_apply _)⟩, fun ⟨y, h⟩ => h ▸ mem_algebraicClosure_iff.1 (ε y).2⟩
  obtain ⟨a, a1, a2⟩ := exists_locallyConstant_perm_action_on_constants M θ θ.injective r
  obtain ⟨_, -, nG, lf, -⟩ := restrictionToConstantsOpenSurjective_holds k Ω M C cv
  obtain ⟨-, nm, cl, -⟩ := kl_main p P k Ω M M le_rfl _ _ cv.1 cv.1 cv.2.1 cv.2.2.2.2 rfl
  refine ⟨θ, a, a1, a2, fun g => (hs_mem g).trans ⟨fun h => Equiv.ext fun y => θ.injective ((a1 g y).trans (h _ ((r _).2 ⟨y, rfl⟩))), fun h x hx => ?_⟩, fun σ => ?_, nG, inferInstance, nm, cl⟩
  · obtain ⟨y, rfl⟩ := (r x).1 hx
    rw [← a1, h]; rfl
  · obtain ⟨g, e⟩ := lf (ε.symm.trans (σ.trans ε))
    exact ⟨g, Equiv.ext fun y => θ.injective ((a1 g y).trans ((e (ε y)).trans (congrArg (fun z => θ (σ z)) (ε.symm_apply_apply y))))⟩
theorem my_holds₂ : SurfaceActionLimitTower.SubPadicCuspExamples := by
  intro p _ P K _ d hp hP sK H
  classical
  have : CharZero K := by
    obtain ⟨L, _, _, -, ⟨f⟩⟩ := sK
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
    exact f.charZero
  obtain ⟨Ω, _, _, t, _, tb⟩ := mvX K d
  obtain ⟨A, hA⟩ : ∃ A : Finset Ω, (A : Set Ω) = Set.range t := ⟨Finset.univ.image t, by simp⟩
  have : Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω := hA ▸ tb.isAlgebraic_field
  have := hs_gal (adjoin K (A : Set Ω))
  obtain ⟨k, hk⟩ : ∃ k : IntermediateField K (algebraicClosure K Ω), k = ⊥ := ⟨_, rfl⟩
  have fk : FiniteDimensional K k := hk ▸ inferInstance
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  obtain ⟨Ω₁, _, _, _, M, C, cv, hy, cu⟩ := exists_thrice_punctured_line hp hP k (vs_holds₂ p K k (fg_of_noetherian ⊤) sK)
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨θ, a, a1, a2, hG, lf, nG, _, nm, cl⟩ := residual_kernel_map_normal_and_isClosed p P (algebraicClosure K Ω) cv
  obtain ⟨b, b1, b2⟩ := exists_locallyConstant_perm_action_on_constants (adjoin K (A : Set Ω)) (Subtype.val : algebraicClosure K Ω → Ω) Subtype.val_injective fun x =>
    ⟨fun h => ⟨⟨x, mem_algebraicClosure_iff.2 h⟩, rfl⟩, fun ⟨y, h⟩ => h ▸ mem_algebraicClosure_iff.1 y.2⟩
  obtain ⟨E, _, _, _, _, _, π, h, p1, p2, h1, h2, h3, ce, ac⟩ := exists_group_extension_conj_compatible a b a2 b2 (fun s => by
    let σ : algebraicClosure K Ω ≃ₐ[k] algebraicClosure K Ω :=
      { b s with
        map_mul' := fun x y => Subtype.ext ((b1 s _).trans ((map_mul s x.1 y.1).trans (congrArg₂ (· * ·) (b1 s x) (b1 s y)).symm))
        map_add' := fun x y => Subtype.ext ((b1 s _).trans ((map_add s x.1 y.1).trans (congrArg₂ (· + ·) (b1 s x) (b1 s y)).symm))
        commutes' := fun c => Subtype.ext ((b1 s _).trans (by
          obtain ⟨z, e⟩ := mem_bot.1 (hk.le c.2)
          show s c.1.1 = c.1.1
          rw [← e]; exact (s.restrictScalars K).commutes z)) }
    exact lf σ) (Ge M) hG (NuS M C P) cl
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω)
  refine H Ω π.ker E _ A _ _ π.ker.subtype π m k rfl rfl continuous_subtype_val π.ker.subtype_injective p1 p2 π.ker.range_subtype.symm (fun n hn s i => ce s (Equiv.ext fun y => ?_)) ?_ hm fk
    ⟨Ω₁, _, _, ‹_›, M, C, θ, h, ⟨cv, h1, h2, h3, hy, rfl⟩, ?_⟩ (klT.trans (by simpa using tb.cardinalMk_eq_trdeg.symm)) ?_
  · let f : algebraicClosure K Ω →+* integralClosure (Algebra.adjoin K (A : Set Ω)) Ω := (algebraicClosure K Ω).val.toRingHom.codRestrict _ fun z => (mem_algebraicClosure_iff.1 z.2).isIntegral.tower_top
    by_contra e
    exact hn.ne_top (n.eq_top_of_isUnit_mem (map_sub f _ _ ▸ i (f y) (f (b s y)) (b1 s y)) ((sub_ne_zero.2 e).isUnit.map f))
  · rintro e _ ⟨_, ⟨V, v, rfl⟩, u, hu, rfl⟩
    obtain ⟨g, -, c⟩ := ac e
    obtain ⟨W, w, -, z⟩ := klS (C := ∅) (t := u) (u := ⟨_, nG.conj_mem _ u.2 g⟩) g rfl ⟨V, v, id, hu⟩
    exact ⟨_, ⟨_, ⟨W, w, rfl⟩, _, z, rfl⟩, c u _ rfl⟩
  · rintro s σ c u ⟨e, -, v, w⟩
    obtain ⟨g, x, y⟩ := ac e
    have : a s = a g := x ▸ Equiv.ext fun z => θ.injective ((a1 s z).trans ((u z).symm.trans (congrArg θ (Subtype.ext ((v z).trans (b1 _ z).symm)))))
    let q : Ge M := ⟨s * g⁻¹, (hG _).2 (by rw [map_mul, map_inv, this, mul_inv_cancel])⟩
    refine ⟨h q, fun u v e => ?_⟩
    rw [show c (h u) = h ⟨_, nG.conj_mem _ u.2 g⟩ from Subtype.ext ((w _).trans (y u _ rfl).symm), ← map_inv, ← map_mul, ← map_mul]
    exact congrArg h (Subtype.ext (by simp [e, q, mul_assoc]))
  · obtain ⟨s, ⟨V, v, -, w⟩, n⟩ := Set.not_subset.1 cu
    exact ⟨h s, ⟨_, ⟨V, v, rfl⟩, s, w, rfl⟩, fun e => n (h3.le e)⟩
end ProPGrothendieck.TowerLevels₃
