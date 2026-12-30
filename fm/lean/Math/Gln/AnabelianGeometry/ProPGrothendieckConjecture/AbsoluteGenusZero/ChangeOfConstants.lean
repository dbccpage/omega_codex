import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.PlacesBaseChange

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.NodalFibres ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.CuspidalExtension

theorem change_of_constants_adjoin {k k' Ω : Type} [Field k] [Field k'] [Field Ω] [Algebra k Ω] [Algebra k' Ω] [Algebra k k'] [IsScalarTower k k' Ω] [Algebra.IsAlgebraic k k']
    [CharZero k] [IsAlgClosed Ω] {Q : Type} [Group Q] [TopologicalSpace Q] {p : ℕ} {P 𝓘} {M : IntermediateField k Ω} {C} {h : Ge M →* Q}
    (hM : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p P 𝓘 M C h) {t : Finset Ω} (ht : adjoin k (t : Set Ω) = M) : ∃ (C' : _) (ρ : Ge (adjoin k' (t : Set Ω)) →* Ge M),
      SurfaceActionLimitTower.IsHyperbolicCurveProGroup p P 𝓘 (adjoin k' (t : Set Ω)) C' (h.comp ρ) ∧ ∀ s x, (ρ s).1 x = s.1 x := by
  obtain ⟨⟨-, hd, hb, ha, hC⟩, hc, hs, hk, ⟨x, y, hn⟩, hI⟩ := hM
  have h1 : Algebra.trdeg k Ω = 1 := by rw [← trdeg_add_eq k M (A := Ω), hd, trdeg_eq_zero, add_zero]
  have h2 : Algebra.trdeg k' Ω = 1 := by
    rw [← h1, ← trdeg_add_eq k k' (A := Ω), trdeg_eq_zero (R := k) (A := k'), zero_add]
  obtain ⟨u, hu⟩ := (trdeg_ne_zero_iff.1 (hd ▸ one_ne_zero : Algebra.trdeg k M ≠ 0)).transcendental
  have hu' : Transcendental k' (u : Ω) := fun h =>
    hu (IntermediateField.isAlgebraic_iff.2 ((isAlgebraic_iff_of_algebraic_base (k := k) (k' := k') _).1 h))
  obtain ⟨h3, h4⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h2 (adjoin k' (t : Set Ω)) (mem_adjoin_baseChange_of_mem ht u.1 u.2) hu'
  have hb' := algebraicClosure_adjoin_baseChange_eq_bot (k' := k') ht hb
  obtain ⟨r, rc, hr⟩ := exists_continuous_galois_hom_toRingEquiv_eq (L := M) (L' := adjoin k' (t : Set Ω)) (mem_adjoin_baseChange_of_mem ht)
  obtain ⟨C', fC, eC⟩ := places_over_finite_set_base_change h2 (M' := adjoin k' (t : Set Ω)) (mem_adjoin_baseChange_of_mem ht) ⟨t, rfl⟩ hC
  have hr1 : ∀ s x, r s x = s x := fun s x => DFunLike.congr_fun (hr s) x
  let M' := adjoin k' (t : Set Ω)
  let ρ : Ge M' →* Ge M := (r.comp (Ge M').subtype).codRestrict (Ge M) fun s =>
    (mem_Ge_iff_fixes_algebraic₂ _).2 fun x hx => by
      show r s.1 x = x
      rw [hr1]; exact (mem_Ge_iff_fixes_algebraic₂ s.1).1 s.2 x ((isAlgebraic_iff_of_algebraic_base (k := k) (k' := k') x).2 hx)
  have ρc : Continuous ρ := (rc.comp continuous_subtype_val).subtype_mk _
  have ρe : ∀ s x, (ρ s).1 x = s.1 x := fun s x => hr1 _ _
  let ι0 : Ge M →* (Ω ≃ₐ[M'] Ω) := MonoidHom.mk'
    (fun s => { s.1.toRingEquiv with commutes' := fun c => fixes_adjoin_baseChange_of_mem_Ge ht s.1 s.2 c.1 c.2 }) fun _ _ => rfl
  have ι0c : Continuous ι0 := continuous_of_continuousAt_one ι0 fun W hW => by
    rw [map_one] at hW
    obtain ⟨S, hS⟩ := (mem_nhds_one_galois_iff_exists_finset W).1 hW
    have hN : {σ : Ω ≃ₐ[M] Ω | ∀ x ∈ S, σ x = x} ∈ nhds (1 : Ω ≃ₐ[M] Ω) := (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S, fun σ h => h⟩
    rw [Filter.mem_map]
    exact Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hN) fun s hs => hS _ hs
  let ι1 : Ge M →* Ge M' := ι0.codRestrict (Ge M') fun s =>
    (mem_Ge_iff_fixes_algebraic₂ _).2 fun x hx => (mem_Ge_iff_fixes_algebraic₂ s.1).1 s.2 x ((isAlgebraic_iff_of_algebraic_base (k := k) (k' := k') x).1 hx)
  have ι1c : Continuous ι1 := ι0c.subtype_mk _
  have e1 : ∀ s, ι1 (ρ s) = s := fun s => Subtype.ext (AlgEquiv.ext fun x => hr1 _ _)
  have e2 : ∀ s, ρ (ι1 s) = s := fun s => Subtype.ext (AlgEquiv.ext fun x => hr1 _ _)
  have nu : ∀ P s, s ∈ NuS M' C' P ↔ ρ s ∈ NuS M C P := fun P s =>
    ⟨map_mem_nuS_of_base_change P (fun V a b => ⟨(pl_base_change_iff V).1 a, mt (eC V a).2 b⟩) ρ ρc ρe, fun o => e1 s ▸
      map_mem_nuS_of_base_change P (fun V a b => ⟨(pl_base_change_iff V).2 a, mt (eC V ((pl_base_change_iff V).2 a)).1 b⟩) ι1 ι1c (fun _ _ => rfl) o⟩
  refine ⟨C', ρ, ⟨⟨⟨t, rfl⟩, h3, hb', h4, fC⟩, hc.comp ρc, fun q => ?_, SetLike.ext fun s => ?_, ⟨ι1 x, ι1 y, fun o => hn ?_⟩, ?_⟩, ρe⟩
  · obtain ⟨s, rfl⟩ := hs q
    exact ⟨ι1 s, by rw [MonoidHom.comp_apply, e2]⟩
  · rw [nu, ← hk]; rfl
  · simpa only [map_mul, map_inv, e2] using (nu _ _).1 o
  · rw [hI]
    refine Set.ext fun H => exists_congr fun V => and_congr (pl_base_change_iff V).symm (iff_of_eq (congrArg (H = ·) (Set.ext fun q =>
      ⟨fun ⟨s, a, b⟩ => ⟨ι1 s, a, (congrArg h (e2 s)).trans b⟩, fun ⟨s, a, b⟩ => ⟨ρ s, fun z o => ?_, b⟩⟩)))
    rw [ρe]; exact a z o

theorem f0_adj {k F : Type} [Field k] [Field F] [Algebra k F] {γ : RingAut F} {g : k → k} (o : Og γ g) {t : Set F} (ht : ∀ z ∈ t, γ z = z) :
    ∀ z ∈ adjoin k t, γ z ∈ adjoin k t := by
  intro x hx
  induction hx using adjoin_induction with
  | mem x hx => rw [ht x hx]; exact subset_adjoin k _ hx
  | algebraMap c => rw [o c]; exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | inv x _ h1 => rw [map_inv₀]; exact inv_mem h1
  | mul x y _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2

theorem f0_res {K Ω κ : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Field κ] (ι : Ω →+* κ) (σ : κ ≃+* κ)
    (h : ∀ a : K, σ (ι (algebraMap K Ω a)) = ι (algebraMap K Ω a)) : ∃ τ : Ω ≃ₐ[K] Ω, ∀ y, ι (τ y) = σ (ι y) := by
  let _ : Algebra Ω κ := ι.toAlgebra
  let _ : Algebra K κ := (ι.comp (algebraMap K Ω)).toAlgebra
  have : IsScalarTower K Ω κ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let s : κ ≃ₐ[K] κ := { σ with commutes' := h }
  exact ⟨s.restrictNormal Ω, fun y => s.restrictNormal_commutes Ω y⟩

theorem f0_holds : F0 := by
  rintro p _ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X - κ ka ⟨L, k, _, _, _, _, ι, fd, ac, hK, F, _, _, _, M, C, θ, h, mc, H⟩
  let _ : Algebra ℚ_[p] k := ((algebraMap L k).comp (algebraMap ℚ_[p] L)).toAlgebra
  have : IsScalarTower ℚ_[p] L k := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure ℚ_[p] k := ⟨ac.1, Algebra.IsAlgebraic.trans ℚ_[p] L k⟩
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
  let e : k ≃ₐ[ℚ_[p]] PadicAlgCl p := IsAlgClosure.equiv ℚ_[p] k (PadicAlgCl p)
  let f : L →ₐ[ℚ_[p]] PadicAlgCl p := (e : k →ₐ[ℚ_[p]] PadicAlgCl p).comp (IsScalarTower.toAlgHom ℚ_[p] L k)
  let _ : Algebra L (PadicAlgCl p) := f.toRingHom.toAlgebra
  let g₀ : PadicAlgCl p →ₐ[L] k := { e.symm.toRingEquiv.toRingHom with commutes' := fun a => e.symm_apply_apply _ }
  let _ : Algebra (PadicAlgCl p) F := (θ.comp g₀).toRingHom.toAlgebra
  have : IsScalarTower L (PadicAlgCl p) F := IsScalarTower.of_algebraMap_eq fun a => ((θ.comp g₀).commutes a).symm
  have : Algebra.IsAlgebraic L (PadicAlgCl p) := Algebra.IsAlgebraic.of_injective g₀ g₀.injective
  obtain ⟨t, ht⟩ := mc.1.1
  obtain ⟨C', ρ, mc', hρ⟩ := change_of_constants_adjoin (k' := PadicAlgCl p) mc ht
  refine ⟨F, _, _, inferInstance, _, C', _, e.toRingEquiv.toRingHom.comp ι, f.fieldRange, t, mc', ?_, t.finite_toSet, subset_adjoin _ _, fun γ g o a b => ?_⟩
  · exact (AlgEquiv.ofInjectiveField f).toLinearEquiv.finiteDimensional
  have a' : ∀ c : L, g (e (algebraMap L k c)) = e (algebraMap L k c) := fun c => a _ ⟨c, rfl⟩
  let s : F ≃ₐ[M] F := { γ with
    commutes' := fun c => ringEquiv_fixes_adjoin_of_fixes_generators (F := L) γ t (fun c => by
      rw [IsScalarTower.algebraMap_apply L (PadicAlgCl p) F, o]; exact congrArg _ (a' c)) b c.1 (ht ▸ c.2) }
  let σ : k ≃ₐ[L] k := { (e.toRingEquiv.trans g).trans e.toRingEquiv.symm with
    commutes' := fun c => e.symm_apply_eq.2 (a' c) }
  obtain ⟨τ, hτ⟩ := f0_res (K := K) ι σ.toRingEquiv fun c => by
    obtain ⟨d, hd⟩ := hK c
    rw [← hd]; exact σ.commutes d
  obtain ⟨x, rfl⟩ := X.surj τ
  obtain ⟨q, hq⟩ := H s σ (κ x).1.1 (fun y => (o (e y)).symm.trans (congrArg (fun z => γ (θ z)) (e.symm_apply_apply y))) ⟨x, hτ, (ka.1 x).1⟩
  refine ⟨X.j q * x, fun y => ?_, fun z => ⟨fun m => ?_, f0_adj o b z⟩, fun u v w => ?_⟩
  · rw [map_mul, (X.ex _).2 ⟨q, rfl⟩, one_mul]
    exact (congrArg e (hτ y)).trans (e.apply_symm_apply _)
  · have := f0_adj (γ := γ.symm) (g := g.symm) (fun c => γ.symm_apply_eq.2 (by rw [o, g.apply_symm_apply])) (fun z m => γ.symm_apply_eq.2 (b z m).symm) _ m
    rwa [γ.symm_apply_apply] at this
  · refine (hq (ρ u) (ρ v) (eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z => ?_))).trans (X.inj ?_)
    · exact (hρ v _).trans ((w z).trans (congrArg γ (hρ u z).symm))
    · rw [(ka.1 _).1, map_mul, map_mul, (ka.1 _).1, map_inv]
      simp only [MonoidHom.comp_apply, mul_inv_rev, mul_assoc]
end ProPGrothendieck.AbsoluteGenusZero
