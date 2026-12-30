import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.Layers.Part05

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point.Config
open Multiplicative ProPGrothendieck.CuspidalExtension
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (gen)
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily Eps NuO Ine as_lift curveGroupExists_holds inertia_image_finite_pGroup_holds)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Pointwise

theorem smul_eq_self_iff {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {γ : Ω ≃ₐ[L] Ω}
    {O : ValuationSubring Ω} : γ • O = O ↔ ∀ z, z ∈ O ↔ γ z ∈ O := by
  rw [smul_eq_iff_eq_inv_smul, SetLike.ext_iff]
  simp only [ValuationSubring.mem_inv_pointwise_smul_iff, AlgEquiv.smul_def]

variable {p : ℕ} [Fact p.Prime] {g : ℕ} {B Δ E P E₂ : Type} [Group B] [TopologicalSpace B] [Group Δ]
  [TopologicalSpace Δ] [Group E] [TopologicalSpace E] [Group P] [TopologicalSpace P] [Group E₂]
  [TopologicalSpace E₂] {χ : B →* ℤ_[p]ˣ} {M : Mx χ g 0 Δ E}

theorem exists_hom_of_equivariant {T P' E' : Type} [Group T] [TopologicalSpace T] [Group P']
    [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E'] [Pf E] [Pf P] [Pf E₂]
    (hg : 2 ≤ g) {r : T →* E} (hr : Continuous r) {A : AddedCusp M r P' E'}
    {U : AddedCusp M (MonoidHom.id E) P E₂} {α : P' ≃ₜ* P} (h : IsAddedCuspEquivariantIso A U r ⊤ α) :
    ∃ Θ : E' →* E₂, Continuous Θ ∧ Θ.range = r.range.comap U.N.π.toMonoidHom ∧
      (∀ q, Θ (A.N.j q) = U.N.j (α q)) ∧ ∀ e, U.f (Θ e) = A.f e := by
  choose Θ hπ hf hc using fun e => h.2.2.2 e trivial
  replace hc (e q) : KernelConj U.N (Θ e) (α q) = α (KernelConj A.N e q) :=
    U.N.inj ((j_kernelConj ..).trans (hc e q _ (j_kernelConj ..).symm))
  have ext {a b : E₂} (h₁ : U.N.π a = U.N.π b)
      (h₂ : ∀ q, KernelConj U.N a (α q) = KernelConj U.N b (α q)) : a = b := by
    obtain ⟨q, hq⟩ := (U.N.ex (a⁻¹ * b)).1 (by simp [h₁])
    have hconj : MulAut.conj q = 1 := by
      rw [← kernelConj_j_eq_conj U.N, hq, map_mul, map_inv, inv_mul_eq_one]
      exact MulEquiv.ext (α.surjective.forall.2 h₂)
    obtain rfl : q = 1 := (unitriangular_CU_holds p g _ P U.N.S (by omega)).1.le
      (Subgroup.mem_center_iff.2 fun y =>
        (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun hconj y)).symm)
    exact inv_mul_eq_one.1 (hq.symm.trans (map_one _))
  have hmul (a b) : Θ (a * b) = Θ a * Θ b := ext (by simp [hπ]) fun q => by
    rw [hc, map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, hc, hc]
  have hj (q) : Θ (A.N.j q) = U.N.j (α q) :=
    ext (by rw [hπ, Mx_proj_comp_j, Mx_proj_comp_j, map_one]) fun y => by rw [hc, kernelConj_j_eq_conj, kernelConj_j_eq_conj]; simp
  refine ⟨.mk' Θ hmul, ?_, le_antisymm ?_ ?_, hj, hf⟩
  · have hemb : Topology.IsClosedEmbedding fun e : E₂ => (U.N.π e, fun q => KernelConj U.N e (α q)) :=
      (U.N.π.continuous.prodMk
        (continuous_pi fun _ => continuous_kernelConj_apply U.N continuous_id continuous_const)).isClosedEmbedding
        fun a b e => ext (congrArg Prod.fst e) (congrFun (congrArg Prod.snd e))
    refine hemb.continuous_iff.2 ?_
    simp only [Function.comp_def, MonoidHom.mk'_apply, hπ, hc]
    exact (hr.comp A.N.π.continuous).prodMk
      (continuous_pi fun _ => α.continuous.comp (continuous_kernelConj_apply A.N continuous_id continuous_const))
  · rintro _ ⟨e, rfl⟩
    exact ⟨_, (hπ e).symm⟩
  · rintro b ⟨t, ht⟩
    obtain ⟨e, rfl⟩ := A.N.surj t
    obtain ⟨q, hq⟩ := (U.N.ex ((Θ e)⁻¹ * b)).1 (by
      rw [map_mul, map_inv, hπ]; exact inv_mul_eq_one.2 ht)
    exact ⟨e * A.N.j (α.symm q), by simp [hmul, hj, hq]⟩

variable {C : FunctionFieldGaloisData} {η : Place C.k C.M} {O : ValuationSubring C.Ω} {π : C.H →* Δ} {i : C.G →* E}

omit [Fact p.Prime] in
theorem map_inertia_eq_one (hπ : Grp p (∅ : Finset (Place C.k C.M)) π) {δ : C.H} (h : Ine η O δ) :
    π δ = 1 :=
  (hπ.2.2 δ).2 fun _ _ _ _ hN => hN η O δ (Finset.notMem_empty _) h

omit [Fact p.Prime] [TopologicalSpace P] in
theorem cusps_singleton {π' : C.H →* P} {ε : ℕ → C.k} {ν : C.H} (hν : NuO p ε η O ν)
    {x : Fin 1 → P} (hx : ∀ a, x a = π' ν) : IsCuspGeneratorFamily p ε {η} π' (fun _ => η) x :=
  ⟨Function.injective_of_subsingleton _, by simp [eq_comm], fun a => ⟨ν, ⟨O, hν⟩, hx a ▸ .refl _⟩⟩

theorem exists_oriented_marking [Pf Δ] [Pf P] (S : ProPSurfaceGroup p g 0 Δ) (hg : 0 < g) (hgen : gen C.k C.M = g)
    (hO : O.comap (algebraMap C.M C.Ω) = η.1) {π' : C.H →* P} (hπ' : Grp p {η} π') {φ : P →ₜ* Δ}
    (hφ : Function.Surjective φ) (hI : ∀ δ, Ine η O δ → φ (π' δ) = 1) :
    ∃ (ε : ℕ → C.k) (ν : C.H) (T : ProPSurfaceGroup p g 1 P), Eps p ε ∧ NuO p ε η O ν ∧
      (∀ a, T.c a (ofAdd 1) = π' ν) ∧
      ∀ l m : Δ →ₜ* Multiplicative ℤ_[p], T.om (l ∘ φ) (m ∘ φ) = S.om l m := by
  obtain ⟨⟨ε, hε⟩, -, hgenerator⟩ := curveGroupExists_holds p C.k C.M C.Ω {η}
  have marking {ε} (hε : Eps p ε) :
      ∃ (ν : C.H) (T : ProPSurfaceGroup p g 1 P), NuO p ε η O ν ∧ ∀ a, T.c a (ofAdd 1) = π' ν := by
    obtain ⟨ν, hν⟩ := (hgenerator P π' hπ').2 ε hε η O hO
    obtain ⟨g', T, hle, -, hT⟩ := exists_system_cusps_isConj_and_eq hε hπ' (cusps_singleton hν fun _ => rfl) (Fin.last 0)
    obtain ⟨rfl, -⟩ := hopf_genus_eq_and_ker_eq_closure_last_cusp T S φ hφ (hgen ▸ hle) (hT ▸ hI ν hν.1)
    exact ⟨ν, T, hν, Fin.forall_fin_one.2 hT⟩
  obtain ⟨ν, T, hν, hT⟩ := marking hε
  have hcusp (a t) : φ (T.c a t) = 1 :=
    DFunLike.congr_fun (ProPGrothendieck.MeasureValuedCocycles.continuous_hom_padicInt_ext_one (φ.comp (T.c a)).toMonoidHom 1 (φ.comp (T.c a)).continuous
      continuous_const ((congrArg φ (hT a)).trans (hI ν hν.1))) t
  obtain ⟨u, hu⟩ := surfaceGroups_EO_holds p g 0 1 P Δ T S φ
  obtain ⟨hform, hunit, -⟩ := hu fun a => by rw [hcusp]; exact subset_closure (one_mem _)
  obtain ⟨u, rfl⟩ := hunit hφ hg
  obtain ⟨ν', T', hν', hT'⟩ := marking (rootSystem_pow_padic_unit hε u⁻¹)
  refine ⟨_, ν', T', rootSystem_pow_padic_unit hε u⁻¹, hν', hT', fun l m => ?_⟩
  have hconj (a) : IsConj (T.c a (ofAdd (u⁻¹ : ℤ_[p]ˣ))) (T'.c a (ofAdd 1)) := by
    rw [hT', puncturedCurve_key (u := (u⁻¹ : ℤ_[p]ˣ)) T.pro hπ'.1 hε hν hν'.1
      (fun t e r ht hr => by rw [hν'.2 t e r ht hr]; simp only [map_pow]) (T.c a).toMonoidHom (hT a)]
    exact .refl _
  obtain ⟨v, hv⟩ := surfaceGroups_EO_holds p g 1 1 P P T' T (.id P)
  obtain ⟨hform', -, hv⟩ := hv fun a => mem_closure_normalClosure_of_isConj_cusp T (hconj a)
  refine (hform' (l.comp φ) (m.comp φ) (by simp [hcusp]) (by simp [hcusp])).trans ?_
  rw [hv _ (.refl _) one_pos hg hconj fun a h => absurd ⟨a, rfl⟩ h]
  exact (congrArg _ (hform l m (·.elim0) (·.elim0))).trans (Units.inv_mul_cancel_left ..)

theorem isClosed_decomposition (O : ValuationSubring C.Ω) :
    IsClosed (MulAction.stabilizer C.G O : Set C.G) := by
  have : (MulAction.stabilizer C.G O : Set C.G) = ⋂ z, {γ : C.G | z ∈ O ↔ γ z ∈ O} :=
    Set.ext fun _ => smul_eq_self_iff.trans (by simp)
  refine this ▸ isClosed_iInter fun z => ⟨?_⟩
  exact (IsLocallyConstant.iff_isOpen_fiber (f := fun γ : C.G => γ z)).2 (AbsoluteGrothendieck.CurveSurfaceGroup.isOpen_setOf_algEquiv_apply_eq z)
    {y | z ∈ O ↔ y ∈ O}ᶜ

variable (M i π) in
structure IsGroupOf : Prop where
  two_le : 2 ≤ g
  genus : gen C.k C.M = g
  continuous : Continuous i
  cyclotomic : ∀ γ, χ (M.π (i γ)) = cy p C.L C.Ω γ
  eq_one_iff : ∀ γ, M.π (i γ) = 1 ↔ ∃ δ, geometricGaloisInclusion₃ C δ = γ
  geometric : Grp p (∅ : Finset (Place C.k C.M)) π
  comm : ∀ δ, i (geometricGaloisInclusion₃ C δ) = M.j (π δ)

variable [Pf B] (h : IsGroupOf M π i) (hO : O.comap (algebraMap C.M C.Ω) = η.1)
  (hη : ∀ γ : C.G, carriesPlace₅ γ η η)
include h hO hη

theorem IsGroupOf.exists_retraction :
    (∀ t : (MulAction.stabilizer C.G O).map i, M.π t = 1 → t = 1) ∧
    ∃ ρ : C.G →* (MulAction.stabilizer C.G O).map i, Continuous ρ ∧
      (∀ γ, M.π (ρ γ) = M.π (i γ)) ∧ ∀ γ : C.G, γ • O = O → ρ γ = i γ := by
  set T := (MulAction.stabilizer C.G O).map i
  have : CompactSpace T :=
    isCompact_iff_compactSpace.1 ((isClosed_decomposition O).isCompact.image h.continuous)
  have hker : ∀ t : T, M.π t = 1 → t = 1 := by
    rintro ⟨_, γ, hγ, rfl⟩ e
    obtain ⟨δ, rfl⟩ := (h.eq_one_iff γ).1 e
    refine Subtype.ext ((h.comm δ).trans ?_)
    rw [map_inertia_eq_one h.geometric (δ := δ) ⟨hO, (smul_eq_self_iff (γ := geometricGaloisInclusion₃ C δ)).1 hγ⟩]
    exact map_one _
  have hinj : Function.Injective fun t : T => M.π t :=
    (injective_iff_map_eq_one (M.π.toMonoidHom.comp T.subtype)).2 hker
  have hlift (γ : C.G) : ∃ t : T, M.π t = M.π (i γ) := by
    obtain ⟨ε, hε⟩ := (curveGroupExists_holds p C.k C.M C.Ω ∅).1
    obtain ⟨δ, hδ⟩ := (inertia_image_finite_pGroup_holds p C.k C.M C.Ω ε η hε).2.1 O (O.comap γ.toRingHom) hO (by
      ext z
      obtain ⟨z', hz⟩ := exists_apply_algebraMap_eq_algebraMap γ z
      rw [hη γ z z' hz, ← hO]
      exact (congrArg (· ∈ O) hz).to_iff)
    exact ⟨⟨_, γ * geometricGaloisInclusion₃ C δ, smul_eq_self_iff.2 hδ, rfl⟩, by simp [h.comm, Mx_proj_comp_j]⟩
  choose ρ hρ using hlift
  refine ⟨hker, .mk' ρ fun a b => hinj (by simp [hρ]), ?_, hρ, fun γ hγ =>
    congrArg Subtype.val (hinj (a₂ := ⟨_, γ, hγ, rfl⟩) (hρ γ))⟩
  exact ((M.π.continuous.comp continuous_subtype_val).isClosedEmbedding hinj).continuous_iff.2
    ((M.π.continuous.comp h.continuous).congr fun γ => (hρ γ).symm)

variable [Pf Δ]

theorem IsGroupOf.exists_puncture [Pf P] [Pf ((MulAction.stabilizer C.G O).map i)] {π' : C.H →* P}
    (hπ' : Grp p {η} π') :
    ∃ (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E')
      (A : AddedCusp M ((MulAction.stabilizer C.G O).map i).subtype P E') (i' : C.G →* E'),
      IsProPCurveGroup₂ A.N C i' ∧ Function.Surjective i' ∧ (∀ δ, i' (geometricGaloisInclusion₃ C δ) = A.N.j (π' δ)) ∧
      (∀ γ, A.f (i' γ) = i γ) ∧ ∃ ν, Ine η O ν ∧ π' ν ≠ 1 := by
  have hg := h.two_le
  obtain ⟨hker, ρ, ρc, hρ, hρO⟩ := h.exists_retraction hO hη
  have ρs : ∀ t, ∃ γ : C.G, γ • O = O ∧ ρ γ = t := fun ⟨_, γ, hγ, e⟩ =>
    ⟨γ, hγ, Subtype.ext ((hρO γ hγ).trans e)⟩
  have ρk (γ) : ρ γ = 1 ↔ ∃ δ, geometricGaloisInclusion₃ C δ = γ := by
    rw [← h.eq_one_iff, ← hρ]
    exact ⟨fun e => by simp [e], hker _⟩
  obtain ⟨φ, φc, hφ⟩ := as_lift π' π hπ'.1 hπ'.2.1 h.geometric.1 fun δ hδ =>
    map_eq_one_of_unramified_outside M.S.pro h.geometric.1 (fun _ _ _ _ => map_inertia_eq_one h.geometric) ((hπ'.2.2 δ).1 hδ)
  have φs : Function.Surjective φ := h.geometric.2.1.forall.2 fun δ => ⟨_, hφ δ⟩
  have hI (δ) (hδ : Ine η O δ) : φ (π' δ) = 1 := (hφ δ).trans (map_inertia_eq_one h.geometric hδ)
  obtain ⟨ε, ν, T, hε, hν, hT, hform⟩ :=
    exists_oriented_marking M.S (by omega) h.genus hO hπ' (φ := ⟨φ, φc⟩) φs hI
  obtain ⟨E', _, _, _, N, i', rfl, hs, hbase, hj, hcurve⟩ := exists_markedExtension_puncturedCurve (.inr ⟨one_pos, surfaceGroups_EO_holds⟩)
    (χ.comp (M.π.toMonoidHom.comp (Subgroup.subtype _))) ρ ρc (fun t => (ρs t).imp fun _ => And.right)
    ρk (fun γ => (congrArg χ (hρ γ)).trans (h.cyclotomic γ)) h.genus {η} _ ε π' T hε hπ'
    (cusps_singleton hν hT) fun γ V V' hV e =>
      Finset.mem_singleton.2 (puncturedCurve_Tr_unique (Finset.mem_singleton.1 e ▸ hV) (hη γ))
  replace hj : ∀ δ, i' (geometricGaloisInclusion₃ C δ) = N.j (π' δ) := hj
  obtain ⟨f, fc, hf⟩ := as_lift i' i hcurve.1 hs h.continuous fun γ e => by
    obtain ⟨δ, rfl⟩ := (ρk γ).1 (by rw [← hbase, e, map_one])
    rw [hj, map_eq_one_iff _ N.inj] at e
    rw [h.comm, ← hφ, e, map_one, map_one]
  refine ⟨E', _, _, ‹_›, ⟨N, ⟨f, fc⟩, ⟨φ, φc⟩, hπ'.2.1.forall.2 fun δ => ?_, hs.forall.2 fun γ => ?_,
    φs, (hopf_genus_eq_and_ker_eq_closure_last_cusp N.S M.S ⟨φ, φc⟩ φs le_rfl ((congrArg φ (hT _)).trans (hI ν hν.1))).2, (·.elim0),
    fun l m _ _ => hform l m, fun t => ?_⟩, i', hcurve, hs, hj, hf, ν, hν.1, ?_⟩
  · change f _ = M.j (φ _)
    rw [← hj, hf, h.comm, hφ]
  · change M.π (f _) = _
    rw [hf, hbase]
    exact (hρ γ).symm
  · obtain ⟨γ, hγ, rfl⟩ := ρs t
    obtain ⟨c, -, hc⟩ := exists_conj_geometricGaloisInclusion γ
    refine ⟨i' γ, hbase γ, (hf γ).trans (hρO γ hγ).symm, ?_⟩
    rw [hT, ← hj, ← map_inv, ← map_mul, ← map_mul, ← hc, hj, Subgroup.subtype_apply, hρ, h.cyclotomic]
    exact congrArg _ (map_conj_inertia_generator_eq_cyclotomic N.S.pro hπ'.1 hε hν (smul_eq_self_iff.1 hγ) (hc ν) _ (hT _))
  · rw [← hT 0, Ne, map_eq_one_iff _ ((unitriangular_CU_holds p g 1 P N.S (by omega)).2.2 0).1]
    simp

theorem IsGroupOf.exists_fibre [Pf E] [Pf P] [Pf E₂] (U : AddedCusp M (MonoidHom.id E) P E₂)
    (hχ : Continuous χ) (hinf : ∃ γ, ¬ IsOfFinOrder (χ (M.π (i γ)))) :
    ∃ (Θ : C.G →* E₂) (π' : C.H →* P), Continuous Θ ∧
      Θ.range = ((MulAction.stabilizer C.G O).map i).comap U.N.π.toMonoidHom ∧ Grp p {η} π' ∧
      (∀ δ, Θ (geometricGaloisInclusion₃ C δ) = U.N.j (π' δ)) ∧ (∀ γ, U.f (Θ γ) = i γ) ∧
      ∃ ν, Ine η O ν ∧ π' ν ≠ 1 := by
  have hg := h.two_le
  have : CompactSpace ((MulAction.stabilizer C.G O).map i) :=
    isCompact_iff_compactSpace.1 ((isClosed_decomposition O).isCompact.image h.continuous)
  have : Pf ((MulAction.stabilizer C.G O).map i) := {}
  obtain ⟨P', _, _, _, _, _, _, π', hπ'⟩ := (curveGroupExists_holds p C.k C.M C.Ω {η}).2.1
  have : Pf P' := {}
  obtain ⟨E', _, _, _, A, i', hcurve, hs, hj, hf, ν, hν, hne⟩ := h.exists_puncture hO hη hπ'
  obtain ⟨hker, ρ, -, hρ, -⟩ := h.exists_retraction hO hη
  obtain ⟨γ, hγ⟩ := hinf
  obtain ⟨α, hα⟩ := ProPGrothendieck.OrbifoldSurfaceGroup.orbifoldExtensionLemma1_holds p g 0 B Δ E _ P' E' P E₂ χ M _ A U (by omega) hχ
    continuous_subtype_val hker ⟨ρ γ, by rwa [Subgroup.subtype_apply, hρ]⟩
    ⟨C, i', hcurve, MonoidHom.range_eq_top.2 hs⟩
  obtain ⟨Θ, Θc, Θr, Θj, Θf⟩ := exists_hom_of_equivariant hg (A := A) continuous_subtype_val hα
  have hone (q) : α q = 1 ↔ q = 1 := map_eq_one_iff α α.injective
  refine ⟨Θ.comp i', α.toMonoidHom.comp π', Θc.comp hcurve.1, ?_,
    ⟨α.continuous.comp hπ'.1, α.surjective.comp hπ'.2.1, fun δ => (hone _).trans (hπ'.2.2 δ)⟩,
    fun δ => (congrArg Θ (hj δ)).trans (Θj _), fun γ => (Θf _).trans (hf γ), ν, hν,
    mt (hone _).1 hne⟩
  rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 hs, ← MonoidHom.range_eq_map, Θr,
    Subgroup.range_subtype]

end MainClauses.AnabelianReciprocity.PadicSection.Point.Config
