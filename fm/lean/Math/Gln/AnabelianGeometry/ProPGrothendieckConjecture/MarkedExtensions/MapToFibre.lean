import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.LocalisationAtPlaces

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
variable {p : ℕ} [Fact p.Prime] {g n : ℕ}
theorem mem_filtration_of_commutator_mem {B F : Type} [Group B] [Group F] [TopologicalSpace F] [Pf F] (S : CuspidalExtension.ProPSurfaceGroup p g n F) (h : 2 < 2 * g + n) {la : B →* ℤ_[p]ˣ} {ac : B →* MulAut F} (Γ : MeasureFilteredGroup₂ la ac)
    (a : B) (ha : a ∈ Γ.H 1) (j : ℕ) (hq : ∀ q, ∃ σ, la σ = 1 ∧ ac σ = MulAut.conj q ∧ a * σ * a⁻¹ * σ⁻¹ ∈ Γ.H j) : a ∈ Γ.H j := by
  induction j with
  | zero => exact Γ.anti 0 ha
  | succ j ih =>
    have ih := ih fun q => (hq q).imp fun _ h => ⟨h.1, h.2.1, Γ.anti _ h.2.2⟩
    refine (Γ.ker j a ih).2 fun k φ => functional_eq_zero_of_sub_const ⟨Γ.ms j a ih, Γ.co j a ih⟩ φ (CI_holds p g n F S j k (AddMonoidHom.mk' (Γ.pr j a k) ((Γ.ms j a ih).1 k)) h (fun q φ ψ hψ => ?_) _ (sub_self (φ 1)))
    obtain ⟨σ, h1, h2, h3⟩ := hq q
    have h4 := Γ.mul j k φ _ (Γ.anti _ h3) _ ((Γ.no j).conj_mem a ih σ)
    rwa [(Γ.ker j _ (Γ.anti _ h3)).1 h3, zero_add, Γ.cj σ j a ih k φ ψ (fun t => by simp [h1, h2, hψ]),
      show a * σ * a⁻¹ * σ⁻¹ * (σ * a * σ⁻¹) = a * (σ * σ⁻¹) by group, mul_inv_cancel, mul_one] at h4
theorem exists_hom_compatible_with_action (X : HyperbolicMarkedExtension p g n) {B P E : Type} [Group B] [TopologicalSpace B] [Pf B] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
    {r : B →* X.E} (hr : Continuous r) (A : AddedCusp X.M r P E) : ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : Pf Q) (la : Q →* ℤ_[p]ˣ) (ac : Q →* MulAut X.F) (Γ : MeasureFilteredGroup₂ la ac) (σ : B →* Q),
      IsCompactModel Γ ∧ Continuous σ ∧ (∀ x, la (σ x) = X.χ (X.M.π (r x)) ∧ ac (σ x) = KernelConj X.M (r x)) ∧ ∀ x, (∀ j, σ x ∈ Γ.H j) → ∃ e, A.N.π e = x ∧ A.f e = r x ∧ KernelConj A.N e = 1 := by
  have : CompactSpace (LastCuspNormalisingLifts A) := isCompact_iff_compactSpace.1 (isClosed_subgroupD A hr (X.ct.comp (X.M.π.continuous.comp hr))).isCompact
  let π : LastCuspNormalisingLifts A →* B := A.N.π.toMonoidHom.comp (LastCuspNormalisingLifts A).subtype
  have ps : Function.Surjective π := fun x => by
    obtain ⟨e, h1, h2⟩ := exists_mem_subgroupD_proj_eq A x
    exact ⟨⟨e, h1⟩, h2⟩
  obtain ⟨C, Γ, _, _, hC, hI, c1, c2, c3, c4, c5, c6⟩ := gradedQuotients_GX_holds p g n P X.F (FilledGroupOfAddedCusp A X.hy)
  obtain ⟨Q, _, _, _, u, la, ac, Γ', -, q1, q2, q3, q4, go⟩ := exists_filtration_quotient_leadingTerm Γ c2 (fun f => by
    obtain ⟨q, rfl⟩ := A.onto f
    exact (A.φ.continuous.comp (c1.comp (Continuous.prodMk_left q))).congr fun b => ((hC _).1 b.2).2.1 q) c3 c5 c6
  let ρ : LastCuspNormalisingLifts A →* C := (((KernelConj A.N).comp (LastCuspNormalisingLifts A).subtype).prod ((((KernelConj X.M).comp r).prod (X.χ.comp (X.M.π.toMonoidHom.comp r))).comp π)).codRestrict C
    fun x => (hC _).2 (Bl_congr_kernelConj A A unitriangular_CU_holds X.hy _ (filledGroup_N_refl A) x.1 x.2)
  obtain ⟨σ, s1, s2⟩ := exists_continuous_monoidHom_lift_of_surjective π (A.N.π.continuous.comp continuous_subtype_val) ps (u.toMonoidHom.comp ρ)
    (u.continuous.comp (c4 _ _ fun q => continuous_kernelConj_apply A.N continuous_subtype_val continuous_const)) fun x hx => q1 _ ((hI _).2 (by
      obtain ⟨q, hq⟩ := (A.N.ex x).1 hx
      have h1 := x.2.2 1
      rw [show A.N.π x = 1 from hx, ← hq, kernelConj_j_eq_conj, map_one r, map_one X.M.π, map_one X.χ, Units.val_one, one_mul] at h1
      obtain ⟨t, rfl⟩ := ((unitriangular_CU_holds p g (n + 1) P A.N.S (X.hy.trans (by omega))).2.2 (Fin.last n)).2.1 q (mul_inv_eq_iff_eq_mul.1 h1)
      exact ⟨toAdd t, Prod.ext ((congrArg (KernelConj A.N) hq.symm).trans (kernelConj_j_eq_conj _ _)) ((congrArg (((KernelConj X.M).comp r).prod (X.χ.comp (X.M.π.toMonoidHom.comp r))) hx).trans (map_one _))⟩))
  refine ⟨Q, _, _, ‹_›, la, ac, Γ', σ, go, s1, ps.forall.2 fun x => by rw [s2]; exact ⟨q2 _, q3 _⟩, ps.forall.2 fun x o => ?_⟩
  obtain ⟨t, ht⟩ := (hI _).1 fun j => (q4 j (ρ x)).1 (s2 x ▸ o j :)
  have h1 : KernelConj A.N x = MulAut.conj (A.N.S.c (Fin.last n) (ofAdd t)) := congrArg Prod.fst ht
  refine ⟨(A.N.j (A.N.S.c (Fin.last n) (ofAdd t)))⁻¹ * x, by rw [map_mul, map_inv, Mx_proj_comp_j, inv_one, one_mul]; rfl, ?_, by rw [map_mul, map_inv, kernelConj_j_eq_conj, h1, inv_mul_cancel]⟩
  rw [map_mul, map_inv, A.fj, phi_last_cusp_generator_eq_one, map_one, inv_one, one_mul]; exact x.2.1
theorem exists_continuousMonoidHom_ker_to_fibre (X : HyperbolicMarkedExtension p g n) {G : Type} [Group G] [TopologicalSpace G] (r : G →ₜ* X.E) : ∃ t : (X.M.π.comp r).toMonoidHom.ker →ₜ* X.F, (∀ y, X.M.j (t y) = r y) ∧
    (Function.Surjective r → Function.Surjective t) := by
  choose t ht using fun y : (X.M.π.comp r).toMonoidHom.ker => (X.M.ex (r y)).1 y.2
  refine ⟨⟨MonoidHom.mk' t fun a b => X.M.inj (by rw [map_mul, ht, ht, ht]; exact map_mul r _ _), (X.M.j.continuous.isClosedEmbedding X.M.inj).isInducing.continuous_iff.2
    ((r.continuous.comp continuous_subtype_val).congr fun y => (ht y).symm)⟩, ht, fun h q => ?_⟩
  obtain ⟨y, hy⟩ := h (X.M.j q)
  exact ⟨⟨y, (congrArg X.M.π hy).trans (Mx_proj_comp_j _ q)⟩, X.M.inj ((ht _).trans hy)⟩
theorem Tg_top_of_Tg {G : Type} [Group G] [TopologicalSpace G] {L : Subgroup G} (h : IsTopologicallyFinitelyGenerated₂ L) : IsTopologicallyFinitelyGenerated₂ (⊤ : Subgroup L) := by
  classical
  obtain ⟨Y, hY⟩ := h
  refine ⟨Y.subtype (· ∈ L), (Set.eq_univ_of_forall fun x => ?_).symm⟩
  rw [closure_subtype]
  erw [← Subgroup.coe_map (f := L.subtype), MonoidHom.map_closure]
  refine closure_mono (SetLike.coe_subset_coe.2 (Subgroup.closure_mono fun y hy => ?_)) (hY.le x.2)
  exact ⟨⟨y, hY.ge (subset_closure (Subgroup.subset_closure hy))⟩, by simpa using hy, rfl⟩
theorem kernelActsTrivially_of_layersAreSpread (ly : LayersStatement) (sn : LayersAreSpread) : KernelActsTrivially := by
  intro p _ g n X B P E _ _ _ _ _ _ _ _ _ r A ⟨y, hy⟩ hs tg pp x hx
  obtain ⟨Q, _, _, _, la, ac, Γ, σ, go, s1, s2, s3⟩ := exists_hom_compatible_with_action X r.continuous A
  obtain ⟨ψ, rfl⟩ := X.M.surj.comp hs y
  have cD : IsClosed ((X.M.π.comp r).toMonoidHom.ker : Set B) := isClosed_singleton.preimage (X.M.π.comp r).continuous
  have := profinite_of_isClosed_subgroup _ cD
  obtain ⟨t, t1, t2⟩ := exists_continuousMonoidHom_ker_to_fibre X r
  obtain ⟨Z, hZ⟩ := finitelyManyRelations_holds p g n X.F X.M.S _ t pp (Tg_top_of_Tg tg) (t2 hs)
  have k : ∀ j, ∀ x ∈ r.toMonoidHom.ker, σ x ∈ Γ.H (j + 1) := fun j => by
    induction j with
    | zero => exact fun x h => mem_filtration_one_iff.2 (by rw [(s2 x).1, (s2 x).2, show r.toMonoidHom x = 1 from h]; simp)
    | succ j ih =>
      obtain ⟨N, _, _, _, a, μ, ν, l, -, ca, n1, n2⟩ := ly p X.F Q la ac Γ j go
      intro x h
      have := profiniteModuleActionStatement_holds B N (a.comp σ) r.toMonoidHom.ker _ Z ψ (ν.comp ⟨(σ.comp (Subgroup.subtype _)).codRestrict _ fun x => ih _ x.2, (s1.comp continuous_subtype_val).subtype_mk _⟩)
        (ca.comp (s1.prodMap continuous_id)) inferInstance inferInstance (fun x h => (congrArg X.M.π h).trans (map_one _))
        (hZ ▸ Set.ext fun y => ⟨fun h => X.M.inj ((t1 y).trans (h.trans (map_one _).symm)), fun h => (t1 y).symm.trans ((congrArg _ h).trans (map_one _))⟩)
        (fun z x y e => n2 _ _ _ ((congrArg σ e).trans (by rw [map_mul, map_mul, map_inv]; rfl)))
        ((sn p g n X.F X.M.S B N (la.comp σ) (ac.comp σ) _ j μ _ ψ X.hy ((continuous_kernelConj_apply X.M (r.continuous.comp continuous_fst) continuous_snd).congr fun z => by rw [MonoidHom.comp_apply, (s2 _).2]; rfl)
          (fun x => by rw [MonoidHom.comp_apply, MonoidHom.comp_apply, (s2 x).1, (s2 x).2]; exact X.M.mark _ _ (j_kernelConj _ _)) ⟨l.1, l.2.1, l.2.2.1, l.2.2.2.1, fun z => l.2.2.2.2 _⟩).2
          inferInstance cD (fun x h => (s2 x).1.trans ((congrArg X.χ h).trans (map_one _))) (by rwa [MonoidHom.comp_apply, (s2 ψ).1])) ⟨x, h⟩
      have e : Γ.pr _ (σ x) = Γ.pr _ 1 := (n1 ⟨_, ih x h⟩).symm.trans ((congrArg μ (this.trans (map_one ν).symm)).trans (n1 1))
      exact (Γ.ker _ _ (ih x h)).2 (e ▸ (Γ.ker _ _ (one_mem _)).1 (one_mem _))
  obtain ⟨e, e1, e2, e3⟩ := s3 x fun j => Γ.anti j (k j x hx)
  exact ⟨hx, e, e1, e2.trans hx, fun q => mul_inv_eq_iff_eq_mul.1 (by rw [← j_kernelConj, e3]; rfl)⟩
theorem movingCuspBasicProperties_of_hypothesis (cc : SurfaceGroupCuspidalElements) : MovingCuspBasicProperties := by
  intro p _ g n X U
  have h1 : ∀ x y, X.M.π x = X.M.π y → ∃ e, U.A.N.π e = x ∧ U.A.f e = y := fun x y h => by
    obtain ⟨e, rfl⟩ := U.A.N.surj x
    obtain ⟨q, hq⟩ := (X.M.ex (y * (U.A.f e)⁻¹)).1 (by rw [map_mul, map_inv, U.A.base, ← h]; exact mul_inv_cancel _)
    obtain ⟨q, rfl⟩ := U.A.onto q
    exact ⟨U.A.N.j q * e, by simp [Mx_proj_comp_j], by simp [U.A.fj, hq]⟩
  refine ⟨h1, fun i y => ?_, fun d hd => ?_, fun e s t hs h => ?_, Tg_ker_comp _ _ U.A.N.surj (Tg_ker_projection U.fo) (Tg_ker_projection X), ?_⟩
  · suffices h : ∃ e, U.A.N.π e = X.M.j y ∧ IsConj (U.A.N.S.c i (ofAdd 1)) (KernelConj U.A.N e (U.A.N.S.c i (ofAdd 1))) by
      obtain ⟨e, e1, e2⟩ := h
      obtain ⟨q, hq⟩ := isConj_iff.1 e2
      refine ⟨(U.A.N.j q)⁻¹ * e, by simp [Mx_proj_comp_j, e1], fun s => mul_inv_eq_iff_eq_mul.1 ?_⟩
      have := map_apply_ofAdd_eq_conj_of_one _ _ (KernelConj U.A.N e).toMonoidHom (continuous_kernelConj_apply _ continuous_const continuous_id) 1 q hq.symm s.toAdd
      rw [← j_kernelConj, map_mul, map_inv, kernelConj_j_eq_conj, MulAut.mul_apply]
      erw [this]; simp [mul_assoc]
    induction i using Fin.lastCases with
    | last =>
      obtain ⟨e, e1, -, e3⟩ := U.A.pt (X.M.j y)
      rw [← j_kernelConj, MonoidHom.id_apply, Mx_proj_comp_j, map_one X.χ] at e3
      exact ⟨e, e1, by rw [U.A.N.inj e3]; rfl⟩
    | cast i =>
      obtain ⟨e, e1, e2⟩ := h1 (X.M.j y) 1 (by rw [Mx_proj_comp_j, map_one])
      obtain ⟨k, h⟩ := (U.A.N.mark e _ (j_kernelConj _ e)).1 i.castSucc
      rw [show (X.χ.comp (X.M.π.toMonoidHom.comp (MonoidHom.id _))) (U.A.N.π e) = 1 from e1 ▸ (congrArg X.χ (Mx_proj_comp_j _ y)).trans (map_one _)] at h
      have h2 := U.A.φ.toMonoidHom.map_isConj h
      erw [phi_kernelConj_eq_kernelConj_phi U.A, e2, map_one (KernelConj X.M)] at h2
      have h3 := (U.A.old i).trans h2.symm
      refine ⟨e, e1, ?_⟩
      induction k using Fin.lastCases with
      | last =>
        erw [phi_last_cusp_generator_eq_one U.A] at h3
        simpa using ((unitriangular_CU_holds p g _ X.F X.M.S X.hy).2.2 _).1 ((isConj_one_left.1 h3).trans (map_one _).symm)
      | cast k => rwa [(((unitriangular_CU_holds p g _ X.F X.M.S X.hy).2.2 k).2.2 i 1 (h3.trans (U.A.old k).symm)).1] at h ⊢
  · obtain ⟨Q, _, _, _, la, ac, Γ, σ, -, -, s2, s3⟩ := exists_hom_compatible_with_action X continuous_id U.A
    have m := X.M.mark d _ (j_kernelConj _ d)
    rw [hd, ← map_one MulAut.conj] at m
    obtain ⟨e, e1, -, e3⟩ := s3 d fun j => mem_filtration_of_commutator_mem X.M.S X.hy Γ _ (mem_filtration_one_iff.2 ⟨(s2 d).1.trans (unit_eq_one_of_inner unitriangular_CU_holds surfaceGroupBasicProperties_holds X.hy _ _ m), (s2 d).2.trans hd⟩) j fun q =>
      ⟨σ (X.M.j q), (s2 _).1.trans ((congrArg X.χ (Mx_proj_comp_j _ q)).trans (map_one _)), (s2 _).2.trans (kernelConj_j_eq_conj _ q), by
        rw [← map_inv σ d, ← map_mul, ← map_mul, ← j_kernelConj, hd]; simp⟩
    exact ⟨e, e1, e3⟩
  · obtain ⟨e', ⟨a, b⟩, c⟩ := exists_mem_subgroupD_proj_eq U.A (U.A.N.π e)
    obtain ⟨q, hq⟩ := (U.A.N.ex (e * e'⁻¹)).1 (by rw [map_mul, map_inv, c, mul_inv_cancel])
    obtain rfl := eq_mul_inv_iff_mul_eq.1 hq
    rw [map_mul, kernelConj_j_eq_conj, MulAut.mul_apply] at h
    erw [b s.toAdd] at h
    obtain ⟨-, -, u, rfl⟩ := (cc p g _ U.P U.A.N.S U.fo.hy).2.2.1 _ _ _ _ q (fun c => mul_ne_zero (Units.ne_zero _) (show s.toAdd ≠ 0 from hs) (congrArg toAdd c)) h
    rw [map_mul, map_mul, U.A.fj, Mx_proj_comp_j, a]
    erw [phi_last_cusp_generator_eq_one U.A]; simp
  · have := profinite_of_isClosed_subgroup (X.M.π.comp U.A.N.π).toMonoidHom.ker (isClosed_singleton.preimage (X.M.π.comp U.A.N.π).continuous)
    obtain ⟨t, t1, t2⟩ := exists_continuousMonoidHom_ker_to_fibre X U.A.N.π
    refine Pp_of_pow_prime_pow_mem_nhds fun x O hO => ?_
    obtain ⟨V, hV⟩ := exists_openNormalSubgroup_coset_subset_nhds hO
    have := V.isNormal'
    have ho : IsOpenMap t := MonoidHom.isOpenMap_of_sigmaCompact t.toMonoidHom (t2 U.A.N.surj) t.continuous
    obtain ⟨k, v, hv, e⟩ := exists_pow_prime_pow_mem_nhds_one X.M.S.pro (t x) ((ho _ V.isOpen).mem_nhds ⟨1, V.toSubgroup.one_mem, map_one t⟩)
    obtain ⟨m, hm⟩ := (U.A.N.ex (x ^ p ^ k * v⁻¹ :)).1 (by rw [← t1, map_mul, map_inv, map_pow, e, mul_inv_cancel, map_one])
    let i : U.P →* (X.M.π.comp U.A.N.π).toMonoidHom.ker := U.A.N.j.toMonoidHom.codRestrict _ fun q => (congrArg X.M.π (Mx_proj_comp_j _ q)).trans (map_one _)
    obtain ⟨l, hl⟩ := exists_pow_prime_pow_mem_nhds_one U.A.N.S.pro m ((V.isOpen.preimage (f := i) (U.A.N.j.continuous.subtype_mk _)).mem_nhds (show i 1 ∈ V.toSubgroup from map_one i ▸ one_mem _))
    refine ⟨k + l, hV _ ?_⟩
    have a : QuotientGroup.mk' V.toSubgroup v = 1 := (QuotientGroup.eq_one_iff _).2 hv
    have b : QuotientGroup.mk' V.toSubgroup (i (m ^ p ^ l)) = 1 := (QuotientGroup.eq_one_iff _).2 hl
    rw [pow_add, pow_mul, ← eq_mul_inv_iff_mul_eq.1 (show i m = x ^ p ^ k * v⁻¹ from Subtype.ext hm), map_pow, map_mul, a, mul_one, ← map_pow, ← map_pow, b, map_one]
end ProPGrothendieck.MarkedExtensions₂
