import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.Covers.CuspsOfCover

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup
theorem profinite_of_isOpen_subgroup_cover {P : Type} [Group P] [TopologicalSpace P] [Pf P] (O : Subgroup P) (o : IsOpen (O : Set P)) : Pf O :=
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  {}
theorem localCurveCoverLemma_of : ProPSurfaceSubgroupLemma → LocalCurveCoverLemma := by
  classical
  intro hS p _ n k L V O s q e hn n0 oV oO le nm cs
  obtain ⟨C, i, ⟨ic, hg, hχ, S, b, ε, π, hε, hπ, hb, hi⟩, is⟩ := L.dm
  replace hi : ∀ δ, i (geometricGaloisInclusion₃ C δ) = L.N.j (π δ) := hi
  rw [Subgroup.comap_top, MonoidHom.range_eq_top] at is
  let := ((algebraMap C.M C.Ω).comp (algebraMap C.k C.M)).toAlgebra
  have : IsScalarTower C.k C.M C.Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨Z, _, _, _, _, _, _, _, _, _, _, _, z1, z2, z3, z4⟩ := exists_layer_isUniformiser_of_inertia_le C.k (O.comap π) (oO.preimage hπ.1)
  have zi := (algebraMap Z C.Ω).injective
  have a1 := IsScalarTower.algebraMap_apply C.k Z C.Ω
  have : IsScalarTower C.k C.M Z := .of_algebraMap_eq fun c => zi (by rw [← a1, ← IsScalarTower.algebraMap_apply]; rfl)
  have := Module.Finite.of_restrictScalars_finite (RatFunc C.k) C.M Z
  let ρ : (C.Ω ≃ₐ[Z] C.Ω) →* C.H := ⟨⟨fun δ => δ.restrictScalars C.M, rfl⟩, fun _ _ => rfl⟩
  have hρ : ∀ γ z, ρ γ z = γ z := fun _ _ => rfl
  replace z2 : ∀ δ, π δ ∈ O ↔ ∃ γ, ρ γ = δ := z2
  obtain ⟨K, hK⟩ : ∃ K : IntermediateField C.L C.Ω, K.fixingSubgroup = V.comap i :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨_, (V.isClosed_of_isOpen oV).preimage ic⟩⟩
  let τ : (C.Ω ≃ₐ[K] C.Ω) →* C.G := ⟨⟨fun δ => δ.restrictScalars C.L, rfl⟩, fun _ _ => rfl⟩
  have t1 : ∀ γ, i (τ γ) ∈ V := fun γ => hK.le γ.commutes
  obtain ⟨f, hf⟩ : ∃ f : K →+* Z, ∀ z, algebraMap Z C.Ω (f z) = z := by
    choose f hf using fun z : K => z3 z fun δ m => hK.ge (show i (geometricGaloisInclusion₃ C δ) ∈ V from hi δ ▸ le ⟨_, m, rfl⟩) z
    exact ⟨⟨⟨⟨f, zi (by simp [hf])⟩, fun _ _ => zi (by simp [hf])⟩, zi (by simp [hf]), fun _ _ => zi (by simp [hf])⟩, hf⟩
  let := f.toAlgebra
  have : IsScalarTower K Z C.Ω := .of_algebraMap_eq fun z => (hf z).symm
  have : Normal K (IsScalarTower.toAlgHom K Z C.Ω).fieldRange := IntermediateField.normal_iff_forall_map_le'.2 fun γ => by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    refine z3 _ fun δ m => ?_
    obtain ⟨c, -, hc⟩ := exists_conj_geometricGaloisInclusion (τ γ)⁻¹
    obtain ⟨x, x1, x2⟩ := (nm (inv_mem (t1 γ)) _).1 ⟨_, m, rfl⟩
    obtain ⟨μ, w⟩ := (z2 (c δ)).1 (L.N.inj (x2.trans (by rw [← hi (c δ), hc, map_mul, map_mul, hi, map_inv, map_inv, map_inv]; rfl)) ▸ x1)
    have := apply_apply_of_geometricGaloisInclusion_eq_conj (hc δ) (γ (algebraMap Z C.Ω z))
    rw [← w, hρ, show (τ γ)⁻¹ (γ _) = _ from γ.symm_apply_apply _, μ.commutes] at this
    exact γ.symm_apply_eq.1 this.symm
  have : Normal K Z := .of_algEquiv (IsScalarTower.toAlgHom K Z C.Ω).equivFieldRange.symm
  let C' : FunctionFieldGaloisData := ⟨C.k, Z, C.Ω, K, fun γ c => (C.kp (τ γ) c).imp fun c' h => by rw [← a1, ← a1]; exact h⟩
  have := profinite_of_isOpen_subgroup_cover O oO
  have := profinite_of_isOpen_subgroup_cover V oV
  obtain ⟨y, y1, y2, y3⟩ := exists_cusps_of_cover L.N.S hε hπ hb hρ z2 oO cs
  choose μ m1 m2 using y3
  have mS : ∀ W, W ∈ Finset.univ.image y ↔ ∃ a, y a = W := fun W => by simp
  let π' : C'.H →* O := (π.comp ρ).codRestrict O fun γ => (z2 _).2 ⟨γ, rfl⟩
  have gr := cover_group_eq_openSubgroup hρ z2 oO L.N.S.pro (fun W => (mS W).trans (y2 W)) hπ π' fun _ => rfl
  obtain ⟨a₀, -⟩ := cs.2 ⟨0, n0⟩ 1
  obtain ⟨g, T, g1, g2, -⟩ := exists_system_cusps_isConj_and_eq (C := C') (x := fun a => π' (μ a)) hε gr ⟨y1, mS, fun a => ⟨_, m1 a, .refl _⟩⟩ a₀
  obtain ⟨h, T', h1, -⟩ := ((hS p _ n _ L.N.S O hn n0 oO).2 k s q e cs).1
  have ct := riemann_hurwitz_unramified_outside S _ (fun W => (mS W).trans (y2 W)) fun W x t a c => by
    obtain ⟨X, d⟩ := (inertia_image_finite_pGroup_holds p C.k Z C.Ω ε x hε).1
    exact z4 W x X t ((valuationSubring_comap_eq_place_comap d).trans c) d fun δ m => show π δ ∈ O from (hπ.2.2 δ).2 (inG_of_inertia_of_not_mem p a m) ▸ O.one_mem
  rw [Finset.card_image_of_injective _ y1, show S = Finset.univ.image b from Finset.ext fun W => by simp [hb.2.1], Finset.card_image_of_injective _ hb.1, z1,
    Subgroup.index_comap_of_surjective _ hπ.2.1, hg, Finset.card_fin, Finset.card_fin] at ct
  have h2 : 2 < 2 * h + k := by
    have := O.quotient_finite_of_isOpen oO
    have := Nat.mul_pos (Nat.pos_of_ne_zero O.index_ne_zero_of_finite) (Nat.sub_pos_of_lt hn)
    omega
  have gz : gen C.k Z = h := by
    zify [hn.le] at h1 ⊢
    linarith
  obtain rfl := genus_eq_of_isProPSurfaceGroup_of_le T T' (gz ▸ g1)
  let j : O →ₜ* V := ⟨(L.N.j.toMonoidHom.comp O.subtype).codRestrict V fun x => le ⟨_, x.2, rfl⟩, (L.N.j.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have ji : Function.Injective j := fun a b w => Subtype.ext (L.N.inj (congrArg Subtype.val w))
  let i' : C'.G →* V := (i.comp τ).codRestrict V t1
  have i1 : Function.Surjective i' := fun ⟨x, m⟩ => by
    obtain ⟨γ, rfl⟩ := is x
    exact ⟨{ γ with commutes' := hK.ge m }, rfl⟩
  have i2 : ∀ δ, i' (geometricGaloisInclusion₃ C' δ) = j (π' δ) := fun δ => Subtype.ext (hi (ρ δ))
  obtain ⟨B, _, _, _, r, rs, rk⟩ := exists_profinite_quotient_ker_eq j.toMonoidHom.range ⟨by
    rintro _ ⟨x, rfl⟩ v
    obtain ⟨x', x1, x2⟩ := (nm v.2 _).1 ⟨_, x.2, rfl⟩
    exact ⟨⟨x', x1⟩, Subtype.ext x2⟩⟩ (isCompact_range j.continuous).isClosed
  have r1 : ∀ x, L.χ (L.N.π (L.N.j x)) = 1 := fun x => by rw [(L.N.ex _).2 ⟨x, rfl⟩, map_one]
  obtain ⟨χ, r2⟩ : ∃ χ : B →* ℤ_[p]ˣ, ∀ x, χ (r x) = L.χ (L.N.π x) := ⟨_, r.toMonoidHom.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv rs)
    ⟨L.χ.comp (L.N.π.toMonoidHom.comp V.subtype), rk.le.trans (by rintro _ ⟨x, rfl⟩; exact r1 x)⟩⟩
  have r3 : ∀ γ, χ (r (i' γ)) = cy p C'.L C'.Ω γ := fun γ => (r2 _).trans (hχ (τ γ))
  have cu : IsCuspGeneratorFamily p ε _ π' y fun a => T.c a (ofAdd 1) := ⟨y1, mS, fun a => ⟨_, m1 a, g2 a⟩⟩
  have mk : ∀ γ σ, (∀ x, j (σ x) = i' γ * j x * (i' γ)⁻¹) → T.HasCuspExponent σ (χ (r (i' γ))) := fun γ σ w => by
    rw [r3]
    exact cuspExponent_cyclotomicCharacter (C := C') T hε gr cu h2 a₀.pos gz (j := j.toMonoidHom) ji i2 (fun δ => by rw [← r3, r2, i2]; exact r1 _) γ σ w
  have tc : Continuous τ := continuous_algEquiv_of_eventually_eq _ fun x z => (isOpen_setOf_algEquiv_apply_eq z (x z)).mem_nhds rfl
  let N : CuspidalExtension.Mx χ g k O V := ⟨T, j, r, ji, rs, SetLike.ext_iff.1 rk, i1.forall.2 mk⟩
  have dm : CuspidalExtension.IsImageOfCurveGroupOver N ⊤ := ⟨C', i', ⟨(ic.comp tc).subtype_mk _, gz, r3, _, y, ε, π', hε, gr, cu, i2⟩, (MonoidHom.range_eq_top.2 i1).trans (Subgroup.comap_top _).symm⟩
  refine ⟨⟨B, O, V, χ, g, N, dm⟩, ⟨V.subtype, continuous_subtype_val⟩, Subtype.val_injective, V.range_subtype,
    Subgroup.ext fun x => ⟨fun ⟨a, w⟩ => ⟨a.1, a.2, w⟩, fun ⟨a, m, w⟩ => ⟨⟨a, m⟩, w⟩⟩, fun x => (r2 x).symm, fun a => ?_⟩
  obtain ⟨v, w⟩ := isConj_iff.1 (g2 a)
  rw [← m2]
  exact ⟨v, v.2, congrArg L.N.j (congrArg Subtype.val w.symm)⟩
end ProPGrothendieck.OrbifoldSurfaceGroup
