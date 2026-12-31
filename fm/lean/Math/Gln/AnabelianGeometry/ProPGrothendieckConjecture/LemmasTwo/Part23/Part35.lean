import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ArithmeticGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MarkedLine.IntegerPoints

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CurvesBelowTowersStatements Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily Ine)
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MarkedSurfaceGroups
variable {p : ℕ} [Fact p.Prime]
theorem exists_place_comap_eq {κ M N A Ω : Type} [Field κ] [Field M] [Field N] [Field A] [Field Ω] [Algebra κ N] [Algebra M N] [Algebra N A] [Algebra.IsAlgebraic N A] [Algebra M Ω] (e : A ≃+* Ω)
    (e2 : ∀ c, e (algebraMap N A (algebraMap M N c)) = algebraMap M Ω c) {S : Finset (Place κ N)} {C : Set (ValuationSubring M)} (mS : ∀ W, W ∈ S ↔ W.1.comap (algebraMap M N) ∈ C) {V : ValuationSubring Ω} (n : V ≠ ⊤)
    (c : ∀ y, e (algebraMap N A (algebraMap κ N y)) ∈ V) : ∃ W, (W ∈ S ↔ V.comap (algebraMap M Ω) ∈ C) ∧ ∃ O : ValuationSubring A, (∀ y, y ∈ O ↔ e y ∈ V) ∧ O.comap (algebraMap N A) = W.1 :=
  ⟨⟨(V.comap e.toRingHom).comap (algebraMap N A), c, fun o => n (eq_top_iff.2 (e.surjective.forall.2 fun y _ => (valuationSubring_eq_top_of_isAlgebraic (A := N) (V.comap e.toRingHom) fun a => o.ge (ValuationSubring.mem_top a)).ge (ValuationSubring.mem_top y)))⟩,
    (mS _).trans (.of_eq (congrArg (· ∈ C) (ValuationSubring.ext _ _ fun y => .of_eq (congrArg (· ∈ V) (e2 y))))), _, fun _ => .rfl, rfl⟩
theorem inertia_image_trivial_or_conj_cusp {C : CuspidalExtension.FunctionFieldGaloisData} {Q I : Type} [Group Q] [TopologicalSpace Q] [Pf Q] (pp : CuspidalExtension.IsProPGroup₃ p Q) {S} {π : C.H →* Q} (G : Grp p S π) {ε} (hε : CurveSurfaceGroup.Eps p ε) {b : I → Place C.k C.M} (bs : ∀ V, V ∈ S ↔ ∃ i, b i = V)
    {O : I → _} {ν : I → _} (hν : ∀ i, CurveSurfaceGroup.NuO p ε (b i) (O i) (ν i)) (c : I → Multiplicative ℤ_[p] →ₜ* Q) (cj : ∀ i, IsConj (π (ν i)) (c i (ofAdd 1))) {W : Place C.k C.M} {O' δ} (u : Ine W O' δ) : π δ = 1 ∨ ∃ i q t, π δ = q * c i t * q⁻¹ := by
  refine (em' (W ∈ S)).imp (fun o => (G.2.2 δ).2 fun U _ _ _ l => l W O' δ o u) fun o => ?_
  obtain ⟨i, rfl⟩ := (bs W).1 o
  obtain ⟨γ, l⟩ := (CurveSurfaceGroup.inertia_image_finite_pGroup_holds p C.k C.M C.Ω ε (b i) hε).2.1 _ O' (hν i).1.1 u.1
  obtain ⟨a, ha⟩ := isConj_iff.1 (cj i)
  obtain ⟨t, o⟩ := (AbsoluteGenusZero.image_inertia_eq_range_oneParameter pp G.1 hε (hν i) ((MulAut.conj a⁻¹).toMonoidHom.comp (c i).toMonoidHom) (show Continuous fun t => a⁻¹ * c i t * a⁻¹⁻¹ by fun_prop)
    (show a⁻¹ * c i (ofAdd 1) * a⁻¹⁻¹ = _ by rw [← ha]; group)).le ⟨γ⁻¹ * δ * γ, ⟨(hν i).1.1, fun y => show y ∈ O i ↔ γ.symm (δ (γ y)) ∈ O i by rw [l, l, γ.apply_symm_apply]; exact u.2 _⟩, rfl⟩
  replace o : a⁻¹ * c i t * a⁻¹⁻¹ = π (γ⁻¹ * δ * γ) := o
  refine ⟨i, π γ * a⁻¹, t, ?_⟩
  rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc (c i t), ← mul_assoc a⁻¹, ← mul_assoc a⁻¹, o, map_mul, map_mul, map_inv]
  group
set_option maxHeartbeats 1200000 in
theorem exists_galois_lift_compatible_with_conj {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q] [T2Space Q] (hp : p ≠ 2) {k : IntermediateField ℚ_[p] (Qb p)} [FiniteDimensional ℚ_[p] k]
    {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {M : IntermediateField k Ω} {C : Set (ValuationSubring M)} {h : Ge M →* Q} {𝓘 : Set (Set Q)} (H : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 M C h) (θ : Qb p →ₐ[k] Ω) :
    ∃ (Γ : Subgroup (padicAbsGaloisGroup p)) (X : Type) (_ : Group X) (_ : TopologicalSpace X) (_ : Pf X) (π : X →* Γ) (φ : Q ≃* π.ker) (g n : ℕ) (S : CuspidalExtension.ProPSurfaceGroup p g n Q), IsOpen (Γ : Set (padicAbsGaloisGroup p)) ∧
      Continuous π ∧ Function.Surjective π ∧ Continuous φ ∧ CrossedProductExtension.IsCurveE p π.ker.subtype π (fun i => φ (S.c i (ofAdd 1))) g ∧ (Cusp fun i => S.c i (ofAdd 1)) ⊆ ⋃₀ 𝓘 ∧
      ((∀ y ∈ ⋃₀ 𝓘, y = 1 ∨ ∃ i q t, y = q * S.c i t * q⁻¹) ∧ ∀ V, IsPlaceTrivialOnConstants k V → V.comap (algebraMap M Ω) ∈ C → n ≠ 0) ∧
      ∀ x, ∃ s : Ω ≃ₐ[M] Ω, (∀ y, θ ((π x).1 y) = s (θ y)) ∧ ∀ u v : Ge M, v.1 = s * u.1 * s⁻¹ → (φ (h v) : X) = x * φ (h u) * x⁻¹ := by
  classical
  have kp : ∀ V, IsPlaceTrivialOnConstants k V → ∀ s : Ge M, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → ∀ z, z ∈ V ↔ s.1 z ∈ V := fun V v s => by
    have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
    have : IsAlgClosed (algebraicClosure k Ω) := IsAlgClosure.isAlgClosed k
    have : CharZero (algebraicClosure k Ω) := charZero_of_injective_algebraMap (algebraMap k _).injective
    exact ((geometricGroup_comparison p k Ω M C H.1).2.2.2.1 V v s).2
  obtain ⟨ι, hι⟩ := exists_algEquiv_algebraicClosure_eq_algHom θ
  obtain ⟨N, _, _, _, _, _, _, _, e, ω, S, e1, e2, e3, mS, G⟩ := exists_curve_over_closure_of_constants H θ.toRingHom ι.toRingEquiv hι
  replace e1 : ∀ c, e (algebraMap N _ (algebraMap _ _ c)) = θ c := e1
  have ⟨hC, hc, sj, hk, _⟩ := H
  have := hC.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  have := compactSpace_Ge M
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap (Qb p) N).injective
  let Ω' := AlgebraicClosure N
  have al : ∀ z, IsAlgebraic k z → ∃ c, θ c = z := fun z a => ⟨ι.symm ⟨z, mem_algebraicClosure_iff.2 a⟩, by rw [← hι, ι.apply_symm_apply]⟩
  choose z hz using fun V W : Place (Qb p) N => show ∃ z, (z ∈ V.1 ↔ z ∈ W.1) → V = W by
    by_contra! o
    exact (o 0).2 (Subtype.ext (SetLike.ext fun z => (o z).1))
  let Z := (S ×ˢ S).image fun w => z w.1 w.2
  obtain ⟨L, _, _, _, _, l1, l2, l3⟩ := exists_subfield_generated_by_set M N Z
  have lf : ∀ (γ : Ω' ≃ₐ[L] Ω') y, (∃ x, algebraMap L N x = y) → γ (algebraMap N Ω' y) = algebraMap N Ω' y := fun γ y ⟨x, o⟩ => o ▸ γ.commutes x
  obtain ⟨t, tc, ht⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := ℚ_[p]) (L' := M) θ.toRingHom fun c => ⟨algebraMap k M (algebraMap _ k c), (θ.commutes _).symm⟩
  replace ht : ∀ s y, θ (t s y) = s (θ y) := ht
  obtain ⟨β, βc, hβ⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := M) (L' := L) e.symm.toRingHom fun c => (l1 c).imp fun _ o => (congrArg (algebraMap N Ω') o).trans (e.eq_symm_apply.2 (e2 c))
  replace hβ : ∀ γ y, β γ (e y) = e (γ y) := fun γ y => e.symm_apply_eq.1 ((hβ γ _).trans (congrArg γ (e.symm_apply_apply y)))
  have k1 : ∀ γ c, γ (algebraMap N Ω' (algebraMap (Qb p) N c)) = algebraMap N Ω' (algebraMap (Qb p) N (t (β γ) c)) := fun γ c => e.injective (by rw [← hβ, e1, e1, ht])
  let D : CuspidalExtension.FunctionFieldGaloisData := { k := Qb p, M := N, Ω := Ω', L := L, kp := fun γ c => ⟨_, k1 γ c⟩ }
  let d : ClassGroupPTorsion.GaM N →* (Ω' ≃ₐ[L] Ω') := CuspidalExtension.geometricGaloisInclusion₃ D
  have βd : ∀ δ, β (d δ) = (ω δ).1 := fun δ => AlgEquiv.ext (e.surjective.forall.2 fun y => (hβ _ y).trans (e3 δ y).symm)
  have βi : Function.Injective β := fun a b o => AlgEquiv.ext fun y => e.injective (by rw [← hβ, ← hβ, o])
  have tk : ∀ s, t s = 1 ↔ s ∈ Ge M := fun s => ⟨fun o => (mem_Ge_iff_fixes_algebraic M s).2 fun y a => by
    obtain ⟨c, rfl⟩ := al y a
    rw [← ht, o]; rfl, fun o => AlgEquiv.ext fun y => θ.injective ((ht s y).trans ((mem_Ge_iff_fixes_algebraic M s).1 o _ ((Algebra.IsAlgebraic.isAlgebraic y).algHom θ)))⟩
  have kd : ∀ γ, t (β γ) = 1 → ∃ δ, d δ = γ := fun γ o => ⟨ω.symm ⟨_, (tk _).1 o⟩, βi (by rw [βd, ω.apply_symm_apply])⟩
  have : Pf (Ω' ≃ₐ[L] Ω') := CuspidalExtension.curveGroupAuxiliary D
  obtain ⟨X, _, _, _, f, fs, fk⟩ := CuspidalExtension.exists_profinite_quotient_ker_eq ((h.ker.map (Ge M).subtype).comap β) (by rw [hk, proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out]; exact (normal_map_Nu M C p).comap β)
    (((isClosed_eq hc continuous_const).isCompact.image continuous_subtype_val).isClosed.preimage βc)
  have fd : ∀ δ, f (d δ) = 1 ↔ h (ω δ) = 1 := fun δ => ⟨fun o => by
    obtain ⟨u, a, b⟩ := fk.le o
    rwa [← show u = ω δ from Subtype.ext (b.trans (βd δ))], fun o => fk.ge ⟨_, o, (βd δ).symm⟩⟩
  obtain ⟨j, j1, j2⟩ := CurveSurfaceGroup.as_lift (h.comp ω.toMonoidHom) (f.toMonoidHom.comp d) G.1 G.2.1 (f.continuous.comp (CuspidalExtension.continuous_puncturedCurve_res D)) fun u o => (fd u).2 o
  obtain ⟨π, s1, s2⟩ := CurveSurfaceGroup.as_lift f.toMonoidHom (t.comp β).rangeRestrict f.continuous fs ((tc.comp βc).subtype_mk _) fun u o => by
    obtain ⟨v, -, b⟩ := fk.le o
    exact Subtype.ext ((tk _).2 (b ▸ v.2))
  replace j2 : ∀ δ, j (h (ω δ)) = f (d δ) := j2
  replace s2 : ∀ γ, (π (f γ)).1 = t (β γ) := fun γ => congrArg Subtype.val (s2 γ)
  have πs : Function.Surjective π := fun ⟨_, γ, o⟩ => ⟨f γ, Subtype.ext ((s2 γ).trans o)⟩
  obtain ⟨φ, φj⟩ : ∃ φ : Q ≃* π.ker, ∀ q, (φ q : X) = j q := ⟨.ofBijective (j.codRestrict _ (G.2.1.forall.2 fun δ => Subtype.ext ((congrArg (fun x => (π x).1) (j2 δ)).trans ((s2 _).trans ((tk _).2 (βd δ ▸ (ω δ).2))))))
    ⟨(injective_iff_map_eq_one _).2 (G.2.1.forall.2 fun δ o => (fd δ).1 ((j2 δ).symm.trans (congrArg Subtype.val o))), fun ⟨x, o⟩ => by
      obtain ⟨γ, rfl⟩ := fs x
      obtain ⟨δ, rfl⟩ := kd γ ((s2 γ).symm.trans (congrArg Subtype.val o))
      exact ⟨_, Subtype.ext (j2 δ)⟩⟩, fun _ => rfl⟩
  have h1 : Continuous φ := continuous_induced_rng.2 (j1.congr fun q => (φj q).symm)
  let b : Fin S.card → Place (Qb p) N := fun c => S.equivFin.symm c
  have bi : Function.Injective b := Subtype.val_injective.comp S.equivFin.symm.injective
  have bs : ∀ V, V ∈ S ↔ ∃ c, b c = V := fun V => ⟨fun o => ⟨S.equivFin ⟨V, o⟩, by simp [b]⟩, fun ⟨c, o⟩ => o ▸ (S.equivFin.symm c).2⟩
  obtain ⟨⟨ε, hε⟩, -, gx⟩ := CurveSurfaceGroup.curveGroupExists_holds p (Qb p) N Ω' S
  choose O hO using fun c => (CurveSurfaceGroup.inertia_image_finite_pGroup_holds p (Qb p) N Ω' ε (b c) hε).1
  choose ν hν using fun c => (gx Q _ G).2 ε hε _ _ (hO c)
  obtain ⟨pro, α, α', y, cj, pre, -⟩ := CurveSurfaceGroup.curveGroupMarkedType_holds p hp N Ω' Q _ S ε _ b (fun c => h (ω (ν c))) G hε ⟨bi, bs, fun c => ⟨_, ⟨_, hν c⟩, .refl _⟩⟩
  choose c hy using fun i => ((CuspidalExtension.padicPowersInProPGroups_holds p).2.2 Q (CuspidalExtension.Pp_of_proP pro) (y i)).exists
  obtain rfl : (fun i => c i (ofAdd 1)) = y := funext hy
  have pl := fun V (v : IsPlaceTrivialOnConstants k V) => exists_place_comap_eq e e2 mS v.1 fun y => (congrArg (· ∈ V) (e1 y)).mpr (v.2 _ ((Algebra.IsAlgebraic.isAlgebraic y).algHom θ))
  have ex : ∀ y ∈ ⋃₀ 𝓘, y = 1 ∨ ∃ i q t, y = q * c i t * q⁻¹ := by
    rintro _ ⟨_, m, y⟩
    obtain ⟨V, v, rfl⟩ := H.2.2.2.2.2.le m
    obtain ⟨s, hs, rfl⟩ := y
    obtain ⟨δ, rfl⟩ := ω.surjective s
    obtain ⟨W, -, O', m, w⟩ := pl V v
    have u : ∀ y, y ∈ O' ↔ δ y ∈ O' := fun y => by rw [m, m, ← e3]; exact kp V v (ω δ) hs (e y)
    exact inertia_image_trivial_or_conj_cusp (C := D) (CuspidalExtension.Pp_of_proP pro) G hε bs hν c cj ⟨w, u⟩
  refine ⟨_, X, _, _, ‹_›, π, φ, _, _, ⟨α, α', c, CuspidalExtension.Pp_of_proP pro, pre.1, pre.2⟩, ?_, s1, πs, h1, CuspidalExtension.image_curve_group_padicClosure p _ π πs Subtype.val_injective _ N L f.toMonoidHom f.continuous fs
    (fun γ y => (k1 γ y).trans (by rw [← s2]; rfl)) (fun γ o y => ?_) S b ε (φ.toMonoidHom.comp (h.comp ω.toMonoidHom)) hε
    ⟨h1.comp G.1, φ.surjective.comp G.2.1, fun δ => φ.map_eq_one_iff.trans (G.2.2 δ)⟩ ⟨bi, bs, fun i => ⟨_, ⟨_, hν i⟩, φ.toMonoidHom.map_isConj (cj i)⟩⟩ (fun δ => ((φj _).trans (j2 δ)).symm) fun γ i => ?_,
    fun w ⟨i, q, m⟩ => ?_, ⟨ex, fun V v o => (pl V v).elim fun W w => Finset.card_ne_zero_of_mem (w.1.2 o)⟩, fs.forall.2 fun γ => ⟨β γ, fun y => by rw [s2, ht], ω.surjective.forall₂.2 fun u v o => ?_⟩⟩
  · have o : IsOpen (t.range : Set (padicAbsGaloisGroup p)) := Subgroup.isOpen_mono (fun σ m => by
      obtain ⟨s, hs⟩ := restrictToConstants_surjective₂ M hC.2.2.1 ((ι.symm.trans (k.fixingSubgroupEquiv ⟨σ, m⟩)).trans ι)
      refine ⟨s, AlgEquiv.ext fun y => θ.injective ?_⟩
      show θ _ = θ _
      rw [ht, ← hι, ← hι, ← restrictToConstants_apply, hs]
      exact congrArg (fun z => (ι (σ z) : Ω)) (ι.symm_apply_apply y)) k.fixingSubgroup_isOpen
    have c2 : IsOpen {s : Ω ≃ₐ[M] Ω | ∀ y ∈ Z, s (e (algebraMap N Ω' y)) = e (algebraMap N Ω' y)} := by
      simp only [Set.ofPred_forall]
      exact isOpen_biInter_finset fun y _ => isOpen_stabilizer_algEquiv M _
    refine Subgroup.isOpen_of_mem_nhds _ (mem_of_superset ((wd_open t tc o).image_mem_nhds (c2.mem_nhds (x := 1) fun _ _ => rfl)) ?_)
    rintro _ ⟨s, hs, rfl⟩
    let u := e.toRingHom.comp (algebraMap N Ω')
    have le := l3 (RingHom.eqLocusField (s.toRingEquiv.toRingHom.comp u) u) (fun y => (congrArg s (e2 y)).trans ((s.commutes y).trans (e2 y).symm)) hs
    exact ⟨AlgEquiv.ofRingEquiv (f := (e.trans s.toRingEquiv).trans e.symm) fun y => e.symm_apply_eq.2 (le y),
      congrArg t (AlgEquiv.ext (e.surjective.forall.2 fun y => (hβ _ y).trans (e.apply_symm_apply _)))⟩
  · obtain ⟨δ, rfl⟩ := kd γ ((s2 γ).symm.trans (congrArg Subtype.val o))
    exact δ.commutes y
  · obtain ⟨W, hW⟩ := CuspidalExtension.exists_carriesPlace₂ (C := D) γ (b i)
    have m := (bs _).2 ⟨i, rfl⟩
    have m' : W ∈ S := (mS _).2 (by
      convert (mS _).1 m using 1
      exact ValuationSubring.ext _ _ fun y => (hW _ _ (lf γ _ (l1 y))).symm)
    obtain rfl := hz _ _ (hW _ _ (lf γ _ (l2 _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product m m')))))
    exact hW
  · obtain ⟨a, ha⟩ := isConj_iff.1 (cj i)
    have mO : ∀ y, e y ∈ (O i).comap e.symm.toRingHom ↔ y ∈ O i := fun y => .of_eq (congrArg (· ∈ O i) (e.symm_apply_apply y))
    refine mem_sUnion_of_mem_cyc_conj_stabilizer H (V := (O i).comap e.symm.toRingHom) ⟨fun o => (b i).2.2 (eq_top_iff.2 fun y _ => (hO i).le ((mO _).1 (o ▸ trivial))), fun y o => ?_⟩ (s := ω (ν i))
      (e.surjective.forall.2 fun y => by rw [e3, mO, mO]; exact (hν i).1.2 y) (q * a) (by rw [mul_inv_rev, mul_assoc q, mul_assoc q, ← mul_assoc _ a⁻¹, ← mul_assoc q, ha]; exact m)
    obtain ⟨y, rfl⟩ := al y o
    rw [← e1, mO]
    exact (hO i).ge ((b i).2.1 y)
  · have w : d v = γ * d u * γ⁻¹ := βi (by rw [map_mul β, map_mul β, map_inv β, βd, βd, o])
    rw [φj, φj, j2, j2, w, map_mul f, map_mul f, map_inv f]
end ProPGrothendieck.MotivicMarkedExtensions.W
