import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.CoinducedModule
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.TypeAStatement
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.ArithmeticModules
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter

set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace ContinuousAuxiliaryCharacter
variable {k : Fld} [NumberField k] {A : Type} [AddCommGroup A]

def chi (f : Gal k → A) (hf : ∀ g h, f (g * h) = f g + f h) : Gal k →* Multiplicative A :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (f g)) fun a b => by rw [hf]; rfl

lemma chi_apply (f : Gal k → A) (hf : ∀ g h, f (g * h) = f g + f h) (g : Gal k) :
    chi f hf g = Multiplicative.ofAdd (f g) := rfl

lemma chi_cont [TopologicalSpace (Multiplicative A)] [DiscreteTopology (Multiplicative A)]
    (f : Gal k → A) (hf : ∀ g h, f (g * h) = f g + f h)
    (hN : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal k, (g : G) ∈ Gal N → f g = 0) :
    Continuous (chi f hf) := by
  obtain ⟨N, fN, hN⟩ := hN
  refine continuous_of_continuousAt_one (chi f hf) ?_
  rw [ContinuousAt, map_one, nhds_discrete (Multiplicative A), tendsto_pure]
  exact Filter.mem_of_superset (((isOpen_Gal N).preimage continuous_subtype_val).mem_nhds
    (show ((1 : Gal k) : G) ∈ Gal N from one_mem _)) fun g hg => by
      simp [chi_apply, hN g hg]

lemma cut (f : Gal k → A) (hf : ∀ g h, f (g * h) = f g + f h)
    (hN : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal k, (g : G) ∈ Gal N → f g = 0) :
    ∃ Ω : Fld, FiniteDimensional ℚ Ω ∧ k ≤ Ω ∧ ∀ g : Gal k, ((g : G) ∈ Gal Ω ↔ f g = 0) := by
  obtain ⟨N, fN, hN⟩ := hN
  let ξ := chi f hf
  let H : Subgroup G := ξ.ker.map (Gal k).subtype
  have fd : FiniteDimensional ℚ ((N ⊔ k : Fld)) := inferInstance
  have hH : IsOpen (H : Set G) := Subgroup.isOpen_mono (H₁ := Gal (N ⊔ k))
    (fun g hg => by
      rw [Gal_sup] at hg
      have hg := Subgroup.mem_inf.1 hg
      exact ⟨⟨g, hg.2⟩, by simp [ξ, chi_apply, hN ⟨g, hg.2⟩ hg.1], rfl⟩) (isOpen_Gal _)
  let k' : Fld := IntermediateField.fixedField H
  have e : Gal k' = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩
  have hle : k ≤ k' := fun x hx => by
    rw [IntermediateField.mem_fixedField_iff]
    rintro _ ⟨g, -, rfl⟩; exact mem_Gal.1 g.2 x hx
  have fd' : FiniteDimensional ℚ k' :=
    (InfiniteGalois.isOpen_iff_finite k').1 (by change IsOpen (Gal k' : Set G); rwa [e])
  refine ⟨k', fd', hle, fun g => ?_⟩
  rw [e]
  simp [H, ξ, chi_apply]

lemma loc_one [TopologicalSpace (Multiplicative A)] [DiscreteTopology (Multiplicative A)]
    (hA : ∀ a : A, 2 • a = 0) (f : Gal k → A) (hf : ∀ g h, f (g * h) = f g + f h)
    (hN : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal k, (g : G) ∈ Gal N → f g = 0)
    (v : HeightOneSpectrum (𝓞 k)) (b : (v.adicCompletion k)ˣ) (hb : (b : v.adicCompletion k) = -1)
    (P : Ideal Zb) (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal)
    (h : (∀ g : Gal k, (g : G) ∈ Dec P → f g = 0) ∨ (∀ g : Gal k, (g : G) ∈ Ine P → f g = 0) ∨
      AutomorphyLiftingStatement.loc k P ≤ Gal (cyc 4)) :
    hecke k (chi f hf) (atI v b) = 1 := by
  have hχ := chi_cont f hf hN
  let x : Pt := ⟨k, inferInstance, v, P, hP, ho⟩
  obtain ⟨g, hg⟩ := WeilDeligneTheory.F.toAb_surj (localArtinMap₂ x b)
  have e1 : hecke k (chi f hf) (atI v b) = (chi f hf ⟨g, g.2.2⟩)⁻¹ :=
    WeilDeligneTheory.F.hecke_spec hχ _ _ ((WeilDeligneTheory.F.globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).2.1 v P hP ho b _ g (isLocalIdeleAtFinitePlace_localIdele v b) hg)
  rw [e1, inv_eq_one, chi_apply, ofAdd_eq_one]
  rcases h with h | h | h
  · exact h _ g.2.1
  · obtain ⟨Ω, fΩ, hle, hΩ⟩ := cut f hf hN
    let y : Pt := ptP Ω fΩ P hP
    have hxy : x.IsLocalExtension y := ⟨hle, rfl⟩
    have hAb : x.Ab y := ⟨hxy, fun a ha c hc => by
      replace ha := Subgroup.mem_inf.1 ha
      replace hc := Subgroup.mem_inf.1 hc
      exact Subgroup.mem_inf.2 ⟨mul_mem (mul_mem (mul_mem ha.1 hc.1) (inv_mem ha.1))
      (inv_mem hc.1), (hΩ ⟨_, mul_mem (mul_mem (mul_mem ha.2 hc.2) (inv_mem ha.2)) (inv_mem hc.2)⟩).2
      (by
        rw [← ofAdd_eq_one, ← chi_apply f hf]
        change chi f hf (⟨a, ha.2⟩ * ⟨c, hc.2⟩ * (⟨a, ha.2⟩ : Gal k)⁻¹ * (⟨c, hc.2⟩ : Gal k)⁻¹) = 1
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, mul_inv_cancel])⟩⟩
    have hII : LocalInertiaGroup x.k x.P ≤ y.D := fun t ht =>
      Subgroup.mem_inf.2 ⟨Ine_le_Dec P ht.1, (hΩ ⟨t, ht.2⟩).2 (h ⟨t, ht.2⟩ ht.1)⟩
    have hu : b ∈ WeilDeligneTheory.F.CompletionUnits x.v := by
      show WeilDeligneTheory.F.od b = 0
      simp [WeilDeligneTheory.F.od, hb]
    have hnm := ClassFieldsTheory.locUnr ClassFieldsTheory.herbrandQuotientProperties_holds x y hxy hII b hu
    have := ((WeilDeligneTheory.F.phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr x).2 y hAb).1 b g hg
    exact (hΩ ⟨g, g.2.2⟩).1 (this.2 hnm).2
  · have fdy : FiniteDimensional ℚ ((k ⊔ cyc 4 : Fld)) := by
      have := AutomorphyLiftingStatement.fd_cyc (n := 4) (by norm_num); infer_instance
    let y : Pt := ptP (k ⊔ cyc 4) fdy P hP
    have hxy : x.IsLocalExtension y := ⟨le_sup_left, rfl⟩
    have e : y.D = x.D := Subgroup.ext fun t => by
      change t ∈ Dec P ⊓ Gal (k ⊔ cyc 4) ↔ t ∈ Dec P ⊓ Gal k
      rw [Gal_sup, Subgroup.mem_inf, Subgroup.mem_inf, Subgroup.mem_inf]
      exact ⟨fun ht => ⟨ht.1, ht.2.1⟩, fun ht => ⟨ht.1, ht.2, h (Subgroup.mem_inf.2 ht)⟩⟩
    obtain ⟨Φ, -⟩ := ClassFieldsTheory.D.deg1 ClassFieldsTheory.classFieldTheory_of_reciprocity hxy e
    obtain ⟨i, hi⟩ : ∃ i : Qb, i ^ 2 = -1 := IsAlgClosed.exists_pow_nat_eq (-1) (by norm_num)
    have hi4 : i ∈ (k ⊔ cyc 4 : Fld) := (le_sup_right : cyc 4 ≤ k ⊔ cyc 4)
      (IntermediateField.subset_adjoin ℚ _ (show i ^ 4 = 1 by
        rw [show 4 = 2 * 2 from rfl, pow_mul, hi]; norm_num))
    let ι : y.K := algebraMap y.k y.K ⟨i, hi4⟩
    have hι : ι ^ 2 = -1 := by
      rw [← map_pow, show (⟨i, hi4⟩ : y.k) ^ 2 = -1 from Subtype.ext hi, map_neg, map_one]
    have hs : (Φ.symm ι) ^ 2 = -1 := by rw [← map_pow, hι, map_neg, map_one]
    have hs0 : Φ.symm ι ≠ 0 := fun h0 => by
      rw [h0] at hs; norm_num at hs
    have hbs : b = Units.mk0 _ hs0 ^ 2 := Units.ext (by simp [hb, hs])
    let χD : x.D →* Multiplicative A := (chi f hf).comp (Subgroup.inclusion inf_le_right)
    have hχD : Continuous χD := hχ.comp (continuous_subtype_val.subtype_mk _)
    obtain ⟨Ψ, -, hΨ⟩ := ab_lift χD hχD
    have h1 : χD g = 1 := by
      rw [← hΨ, ← hg, hbs, map_pow, map_pow]
      rw [← toAdd_eq_zero, toAdd_pow, hA]
    exact ofAdd_eq_one.1 h1

end ContinuousAuxiliaryCharacter

theorem recipNeg : T.RecipNeg := by
  intro k _ c A _ f hTR hc hA hf hN hloc
  let _ : TopologicalSpace (Multiplicative A) := ⊥
  have : DiscreteTopology (Multiplicative A) := ⟨rfl⟩
  have hχ := ContinuousAuxiliaryCharacter.chi_cont f hf hN
  obtain ⟨Φ, h1, -, h3⟩ := WeilDeligneTheory.F.hecke_lift hχ
  have hμc : Continuous (hecke k (ContinuousAuxiliaryCharacter.chi f hf)) :=
    (continuous_of_discreteTopology.comp (h1.comp (WeilDeligneTheory.F.globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).1)).congr
      fun a => (h3 a).symm
  have hμp : ∀ u, hecke k (ContinuousAuxiliaryCharacter.chi f hf) (principalIdele₄ k u) = 1 := fun u => by
    simpa using WeilDeligneTheory.F.hecke_spec hχ _ 1 ((ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).2.1 u)
  obtain ⟨hR, hC⟩ := WeilDeligneTheory.hecke_inf ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k hχ
  have hv : ∀ v, hecke k (ContinuousAuxiliaryCharacter.chi f hf) (atI v (evI v (principalIdele₄ k (-1)))) = 1 := fun v => by
    obtain ⟨P, hP, ho⟩ := WeilDeligneTheory.exists_over k v
    exact ContinuousAuxiliaryCharacter.loc_one hA f hf hN v _ (by rw [ideleComponent_principalIdele₂]; simp) P hP ho (hloc P hP)
  have hfin : hecke k (ContinuousAuxiliaryCharacter.chi f hf) ((1, (principalIdele₄ k (-1)).2)) = 1 := by
    have t := (hμc.tendsto _).comp (tends_prod (principalIdele₄ k (-1)))
    refine tendsto_nhds_unique t (tendsto_const_nhds.congr fun S => ?_)
    simp only [Function.comp, map_prod, hv, Finset.prod_const_one]
  have hre : ∀ w : {w : InfinitePlace k // w.IsReal},
      hecke k (ContinuousAuxiliaryCharacter.chi f hf) (atR w ((principalIdele₄ k (-1)).1.1 w)) = ContinuousAuxiliaryCharacter.chi f hf (c w.1) := fun w =>
    (hR w _).2 (by simp [principalIdele₄]) (c w.1) (hc w.1)
  have key := hμp (-1)
  rw [idele_eq_real_mul_complex_mul_finite₂ (principalIdele₄ k (-1)), map_mul, map_mul, map_prod, hfin, hC, mul_one, mul_one] at key
  simp only [hre, ContinuousAuxiliaryCharacter.chi_apply] at key
  have hs : ∑ w : {w : InfinitePlace k // w.IsReal}, f (c w.1) = 0 := by
    rw [← ofAdd_eq_one, ofAdd_sum]; exact key
  exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun v => hTR.2.isReal v) _ _ fun _ => rfl).symm.trans hs

end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.U
variable {Γ Γ₁ Γ₂ : Type} [Group Γ] [Group Γ₁] [Group Γ₂] {σ : Γ →* Γ₁} {π : Γ₂ →* Γ₁}
  {H : Type} [Group H] [Fintype Γ] {l : ℕ} {p : H →* Γ} {X J Kx Y T R : Type} [AddCommGroup X]
  [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup J] [Module (IntegralGroupRing₂ Γ) J] [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx] [MulAction Γ Y]
  [Fintype T] [Fintype R] {r : H → X} {Φ : J →ₗ[IntegralGroupRing₂ Γ] X} {κ : Kx →ₗ[IntegralGroupRing₂ Γ] J} {pr : Y → J →+ J}
  {U : Submodule (IntegralGroupRing₂ Γ) J} {D : T → Subgroup H} {y : T → Y} {ρ : T → H → J} {c : R → H}
  {k M : Type} [Field k] [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M] [Module k M] [SMulCommClass (IntegralGroupRing₂ Γ) k M]
  [Finite M] [Finite k] {n : ℕ} {ι : (Fin n → M) → Γ₂}

set_option maxHeartbeats 1000000 in
theorem abstract_obstruction_bound (h1 : GreenbergWilesCohomology.T.AlgebraicObstructionBound) (h2 : GreenbergWilesCohomology.T.Build) (h5 : GreenbergWilesCohomology.T.SplittingQuotientExistence) (hF : Form l p r Φ κ pr U D y ρ c)
    (hl : l ≠ 2) (hk : (l : k) = 0) (e : Ext σ π ι) (τ : T → H → Γ₂)
    (t1 : ∀ i, ∀ g ∈ D i, ∀ h ∈ D i, τ i (g * h) = τ i g * τ i h)
    (t2 : ∀ i, ∀ g ∈ D i, π (τ i g) = σ (p g))
    (t3 : ∀ i, ∀ g ∈ D i, p g = 1 → ρ i g = 0 → τ i g = 1)
    (d : Sp p D ρ →ₗ[IntegralGroupRing₂ Γ] BB p r c T) (d1 : ∀ a, d (inJ p D ρ a) = bX p r c T (Φ a))
    (d2 : ∀ i g, d (dd p D ρ i g) = bd p r c T g - (o (p g) - 1) • bb p r c T (Sum.inl i))
    (hc : Nat.card ((BB p r c T ⧸ (SpU p D ρ U).map d) →ₗ[IntegralGroupRing₂ Γ] M) * Nat.card (M →ₗ[IntegralGroupRing₂ Γ] Kx) <
      Nat.card k ^ n * Nat.card M) :
    ∃ u : Fin n → k, u ≠ 0 ∧ ∃ (s : H → Γ₂) (β : T → Fin n → M) (f : J →ₗ[IntegralGroupRing₂ Γ] Fin n → M),
      (∀ i, ∀ g ∈ D i, p g = 1 → ι (f (ρ i g)) = τ i g) ∧
      (∀ a, (∀ i (γ : Γ), pr (γ • y i) a = 0) → f a = 0) ∧ (∀ g, π (s g) = σ (p g)) ∧
      (∀ g h, ∃ v, ∑ i, u i • v i = 0 ∧ s (g * h) = ι v * s g * s h) ∧
      (∀ g, ∀ a ∈ U, p g = 1 → r g = Φ a → ∃ v, ∑ i, u i • v i = 0 ∧ s g = ι v * ι (f a)) ∧
      ∀ i, ∀ g ∈ D i, ∃ v, ∑ i, u i • v i = 0 ∧ s g = ι v * (ι (β i) * τ i g * (ι (β i))⁻¹) := by
  have hV : ∀ v : Fin n → M, l • v = 0 := fun v => by
    rw [← Nat.cast_smul_eq_nsmul k, hk, zero_smul]
  choose ct hct hct2 using fun j => e.invol (hF.prime.odd_of_ne_two hl) hV (p (c j))
    (by rw [← map_mul, hF.c_sq, map_one])
  let tg : ∀ i, D i → GroupFibreProduct σ π := fun i g => mkG (p g) (τ i g) (t2 i g g.2)
  have tgm : ∀ i g h, tg i (g * h) = tg i g * tg i h := fun i g h =>
    Subtype.ext (Prod.ext (map_mul p _ _) (t1 i _ g.2 _ h.2))
  have hι : ∀ i, ∀ g ∈ D i, p g = 1 → ι (Function.invFun ι (τ i g)) = τ i g := fun i g hg h =>
    Function.invFun_eq ((e.ker _).1 (by rw [t2 i g hg, h, map_one]))
  have tinv : ∀ i, ∀ g ∈ D i, τ i g⁻¹ = (τ i g)⁻¹ := fun i g hg => by
    have a := t1 i 1 (one_mem _) 1 (one_mem _)
    rw [mul_one, left_eq_mul] at a
    rw [eq_inv_iff_mul_eq_one, ← t1 i _ (inv_mem hg) _ hg, inv_mul_cancel, a]
  obtain ⟨f, f1, f2⟩ := ex_f hF (fun i g => Function.invFun ι (τ i g)) (fun i => ⟨fun a ha b hb x x' =>
    e.inj (by rw [e.add, hι i _ ha x, hι i _ hb x', hι i _ (mul_mem ha hb) (by simp [x, x']), t1 i _ ha _ hb]),
    fun g hg a ha x => e.inj (by
      rw [← e.conj _ _ (t2 i g hg), hι i _ ha x, hι i _ (mul_mem (mul_mem hg ha) (inv_mem hg)) (by simp [x]),
        t1 i _ (mul_mem hg ha) _ (inv_mem hg), t1 i _ hg _ ha, tinv i g hg])⟩)
    fun i g hg x z => e.inj (by rw [hι i g hg x, t3 i g hg x z, e.zero])
  obtain ⟨ji, je⟩ := h5 Γ (GroupFibreProduct σ π) (Fin n → M) R T (pt σ π) (rt σ π ι) ct (fun j => p (c j)) hct
    e.pt_surj e.eqv hct2 hF.c_ne
  set j := bX (pt σ π) (rt σ π ι) ct T with hj
  set v' := vp (pt σ π) (rt σ π ι) ct T (fun j => p (c j)) hct with hv'
  set v := vp p r c T (fun j => p (c j)) fun _ => rfl with hv
  have vb : ∀ (g : H) (z : GroupFibreProduct σ π), pt σ π z = p g → v (bd p r c T g) = v' (bd _ _ ct T z) :=
    fun g z h => by rw [hv, hv', vp, vp, BB.lift_bd, BB.lift_bd, h]
  have vs : ∀ s, v (bb p r c T s) = v' (bb _ _ ct T s) := fun s => by
    rw [hv, hv', vp, vp, BB.lift_apply_framingGenerator, BB.lift_apply_framingGenerator]
  have vX : ∀ a, v (bX p r c T a) = 0 := fun a => by rw [hv, vp, BB.lift_apply_moduleInclusion]; rfl
  have vr : ∀ z, v z ∈ LinearMap.range v' := BB.top ((LinearMap.range v').comap v)
    (fun a => by rw [Submodule.mem_comap, vX]; exact zero_mem _)
    (fun g => let ⟨z, hz⟩ := e.pt_surj (p g); ⟨_, (vb g z hz).symm⟩) fun s => ⟨_, (vs s).symm⟩
  let τ' : Sp p D ρ →ₗ[IntegralGroupRing₂ Γ] BB (pt σ π) (rt σ π ι) ct T := Sp.lift (j ∘ₗ f)
    (fun i g => bd _ _ ct T (tg i g) - (o (p g) - 1) • bb _ _ ct T (Sum.inl i))
    (fun i g h => by
      rw [tgm, bd_mul, show pt σ π (tg i g) = p g from rfl, Subgroup.coe_mul, map_mul, map_mul]
      simp only [sub_smul, smul_sub, mul_smul, one_smul]; abel)
    fun i g h => by
      rw [bd_ker _ (show pt σ π (tg i g) = 1 from h), h, map_one, sub_self, zero_smul, sub_zero,
        LinearMap.comp_apply, f1 i g g.2 h]; rfl
  have τJ : ∀ a, τ' (inJ p D ρ a) = j (f a) := fun a => Sp.lift_inJ _ _ _ _ a
  have τd : ∀ i g, τ' (dd p D ρ i g) = bd _ _ ct T (tg i g) - (o (p g) - 1) • bb _ _ ct T (Sum.inl i) :=
    fun i g => Sp.lift_universalCocycle _ _ _ _ i g
  have vt : v' ∘ₗ τ' = v ∘ₗ d := Sp.ext
    (fun a => by rw [LinearMap.comp_apply, LinearMap.comp_apply, τJ, d1, vX, je.apply_apply_eq_zero])
    fun i g => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, τd, d2, map_sub, map_sub, map_smul, map_smul, vs,
        vb g (tg i g) rfl]
  obtain ⟨u, hu, Vu, hVu, x, x1, x2⟩ := h1 l Γ _ _ _ (SpU p D ρ U) d _ k M _ _ n
    (v.codRestrict _ vr) v'.rangeRestrict j (τ' ∘ₗ (SpU p D ρ U).subtype)
    (h2 l Γ H p X J Kx Y T R r Φ κ pr U D y ρ c hF d d1 d2) hk v'.surjective_rangeRestrict ji
    (fun z => by rw [← je z, Subtype.ext_iff]; rfl)
    (fun z => Subtype.ext (LinearMap.congr_fun vt z)) hc
  have x2' : ∀ b, ∃ w, x b = Submodule.Quotient.mk w ∧ v' w = v b := fun b =>
    let ⟨w, a, b⟩ := x2 b; ⟨w, a, congrArg Subtype.val b⟩
  have K2 : ∀ g, ∃ z : GroupFibreProduct σ π, pt σ π z = p g ∧ x (bd p r c T g) = Submodule.Quotient.mk (bd _ _ ct T z) := by
    intro g
    obtain ⟨w, a, b⟩ := x2' (bd p r c T g)
    obtain ⟨z, hz⟩ := e.pt_surj (p g)
    obtain ⟨q, hq⟩ := (je (w - bd _ _ ct T z)).1 (by rw [map_sub, b, vb g z hz, sub_self])
    refine ⟨mkG 1 (ι q) (e.pi q) * z, by rw [map_mul, hz]; exact one_mul _, ?_⟩
    rw [e.bd_ι, a, ← hj, hq, sub_add_cancel]
  have K3 : ∀ z z' : GroupFibreProduct σ π, pt σ π z = pt σ π z' → (Submodule.Quotient.mk (bd _ _ ct T z) : _ ⧸ Vu.map j) =
      Submodule.Quotient.mk (bd _ _ ct T z') → ∃ q, ∑ i, u i • q i = 0 ∧ z.1.2 = ι q * z'.1.2 := by
    intro z z' h h'
    obtain ⟨q, rfl⟩ := e.split h
    rw [Submodule.Quotient.eq, e.bd_ι, add_sub_cancel_right] at h'
    obtain ⟨q', a, b⟩ := h'
    obtain rfl := ji b
    exact ⟨q', (hVu _).1 a, rfl⟩
  choose s s1 s2 using K2
  have K4 : ∀ i, ∃ b, x (bb p r c T (Sum.inl i)) = Submodule.Quotient.mk (bb _ _ ct T (Sum.inl i) + j b) := by
    intro i
    obtain ⟨w, a, b⟩ := x2' (bb p r c T (Sum.inl i))
    obtain ⟨q, hq⟩ := (je (w - bb _ _ ct T (Sum.inl i))).1 (by rw [map_sub, b, vs, sub_self])
    exact ⟨q, a.trans (congrArg _ (by rw [hq]; abel))⟩
  choose b hb using K4
  refine ⟨u, hu, fun g => (s g).1.2, fun i => -b i, f, fun i g hg h => by rw [f1 i g hg h, hι i g hg h], f2,
    fun g => by rw [(s g).eq, s1], fun g h => ?_, fun g a ha h h' => ?_, fun i g hg => ?_⟩
  · obtain ⟨q, a, b⟩ := K3 (s (g * h)) (s g * s h) (by rw [map_mul, s1, s1, s1, map_mul]) (by
      rw [← s2, bd_mul, bd_mul, map_add, map_smul, s2, s2, s1]; rfl)
    exact ⟨q, a, b.trans (mul_assoc _ _ _).symm⟩
  · refine K3 (s g) (mkG 1 (ι (f a)) (e.pi _)) ((s1 g).trans h) ?_
    have := x1 ⟨inJ p D ρ a, mem_SpU.2 (Submodule.mem_sup_left ⟨a, ha, rfl⟩)⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply, τJ, d1] at this
    rw [← s2, bd_ker _ h, h', this, bd_ker _ rfl, e.rt_mkG_one]
  · have := x1 ⟨dd p D ρ i ⟨g, hg⟩, mem_SpU.2 (Submodule.mem_sup_right (Submodule.subset_span ⟨i, _, rfl⟩))⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply, τd, d2, map_sub, map_smul, hb, sub_eq_iff_eq_add] at this
    obtain ⟨q, a, z⟩ := K3 (s g) (mkG 1 (ι (o (p g) • b i - b i)) (e.pi _) * tg i ⟨g, hg⟩)
      (by rw [s1, map_mul]; exact (one_mul _).symm) (by
        rw [← s2, this, e.bd_ι, ← hj, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add, map_sub,
          map_smul]
        congr 1; simp only [sub_smul, smul_add, one_smul]; abel)
    refine ⟨q, a, z.trans (congrArg _ ?_)⟩
    change ι _ * τ i g = _
    rw [← e.neg, neg_neg, sub_eq_neg_add, e.add, ← e.conj _ _ (t2 i g hg)]; group
end PolarisedDeformation.GreenbergWilesCohomology.U
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.U
variable {l : ℕ} {E : Dat l} (O : Obj E)

theorem off {P : Ideal Zb} (hP : P.IsMaximal) (h : Out E.F E.T P) (i : E.T) (γ : E.Γ) :
    γ • E.y i ≠ IsPerfectModEll.ptK E P hP := fun e => by
  obtain ⟨g, rfl⟩ := E.p_surj γ
  rw [IsPerfectModEll.y_eq, IsPerfectModEll.smul_pt] at e
  obtain ⟨n, hn, e⟩ := IsPerfectModEll.pt_same E _ _ e
  exact h i.1 i.2 ⟨n * g, mul_mem (IsPerfectModEll.gal_le hn) g.2, by rw [e, mul_smul]⟩

theorem inertia_from_local_units {P : Ideal Zb} (hP : P.IsMaximal) (h : Out E.F E.T P) (g : Gal E.F) (hg : (g : G) ∈ Ine P) :
    E.p g = 1 ∧ ∃ a ∈ O.U, O.r g = O.Φ a ∧ ∀ i (γ : E.Γ), O.pr (γ • E.y i) a = 0 := by
  have hK : (g : G) ∈ Gal E.K := E.unr P hP h ⟨hg, g.2⟩
  let x := ptP E.K E.fd P hP
  have hI : (g : G) ∈ LocalInertiaGroup x.k x.P := ⟨hg, hK⟩
  let σ : x.D := ⟨g, (weil.le x).2 ((weil.le x).1 hI)⟩
  obtain ⟨u, hu⟩ := unit_surj ClassFieldsTheory.classFieldTheory_of_reciprocity.le (phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr x) (σ := σ) hI
  have h0 : od u = 0 := by
    rw [← weil.uniq x _ _ (phi_deg (phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr x) hu)]
    exact (weil.ker x _ ((weil.le x).1 hI)).1.2 hI
  have h1 : globalArtinMap₂ E.K (atI x.v u) = toAb ⟨g, hK⟩ :=
    (globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr E.K).2.1 x.v P hP x.ov u _ σ (isLocalIdeleAtFinitePlace_localIdele _ _) hu
  obtain ⟨w₀, u₀, h0, h1, h2⟩ : ∃ (w₀ : ClassFieldsTheory.Pl E.K) (u₀ : (FinitePlaceCompletion w₀)ˣ), od u₀ = 0 ∧
    globalArtinMap₂ E.K (atI w₀ u₀) = toAb ⟨g, hK⟩ ∧ ∀ i (γ : E.Γ), γ • E.y i ≠ w₀ :=
    ⟨IsPerfectModEll.ptK E P hP, u, h0, h1, off hP h⟩
  have e1 : O.pr w₀ (GroupRingModuleOfAction.mk _ (atI w₀ u₀).2) = GroupRingModuleOfAction.mk _ (atI w₀ u₀).2 := GroupRingModuleOfAction.ext (by
    rw [O.hpr, GroupRingModuleOfAction.val_mk, IsPerfectModEll.one_at, (isLocalIdeleAtFinitePlace_localIdele _ _).self])
  refine ⟨E.p_one.2 hK, GroupRingModuleOfAction.mk _ (atI w₀ u₀).2, (O.hU _).2 fun w _ => ?_, GroupRingModuleOfAction.ext ?_, fun i γ => ?_⟩
  · rw [GroupRingModuleOfAction.val_mk, IsPerfectModEll.one_at]
    by_cases e : w = w₀
    · subst e; rw [(isLocalIdeleAtFinitePlace_localIdele _ _).self]; exact h0
    · rw [(isLocalIdeleAtFinitePlace_localIdele _ _).ne e]; exact one_mem _
  · rw [IsPerfectModEll.r_of O g hK, O.hΦ, GroupRingModuleOfAction.val_mk, GroupRingModuleOfAction.val_mk, IsPerfectModEll.one_at, h1]
  · rw [← e1]; exact idele_pr_pr_of_ne E O _ _ _ (h2 i γ)

theorem exists_open_kernel_of_vanishing {V : Type} [AddCommGroup V] [Module (IntegralGroupRing₂ E.Γ) V] (f : GroupRingModuleOfAction O.aJ →ₗ[IntegralGroupRing₂ E.Γ] V)
    (h0 : ∀ a, (∀ i (γ : E.Γ), O.pr (γ • E.y i) a = 0) → f a = 0)
    (h1 : ∀ i, ∃ s ∈ 𝓝 (1 : (FinitePlaceCompletion (E.y i))ˣ), ∀ b ∈ s, f (GroupRingModuleOfAction.mk _ (atI (E.y i) b).2) = 0) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal E.F, (g : G) ∈ Gal E.K → (g : G) ∈ Gal N →
      ∃ a ∈ O.U, O.r g = O.Φ a ∧ f a = 0 := by
  have h2 : ∀ s : E.T × E.Γ, ∃ t ∈ 𝓝 (1 : (FinitePlaceCompletion (s.2 • E.y s.1))ˣ), ∀ b ∈ t,
      f (GroupRingModuleOfAction.mk _ (atI (s.2 • E.y s.1) b).2) = 0 := by
    rintro ⟨i, γ⟩
    obtain ⟨t, ht, H⟩ := h1 i
    have ov : PlaceLiesOverAlong₂ (γ⁻¹).1.toRingHom (γ • E.y i) (E.y i) := by
      have := IsPerfectModEll.ovS E γ⁻¹ (γ • E.y i); rwa [inv_smul_smul] at this
    obtain ⟨φ, hφ⟩ := ov.ex
    have hc : Continuous (un φ) := Units.continuous_map hφ.1
    refine ⟨un φ ⁻¹' t, hc.continuousAt.preimage_mem_nhds (by rwa [map_one]), fun b hb => ?_⟩
    have : o γ⁻¹ • (GroupRingModuleOfAction.mk O.aJ (atI (γ • E.y i) b).2) = GroupRingModuleOfAction.mk _ (atI (E.y i) (un φ b)).2 :=
      GroupRingModuleOfAction.ext (by rw [GroupRingModuleOfAction.val_smul, GroupRingModuleOfAction.val_mk, GroupRingModuleOfAction.val_mk, IsPerfectModEll.aJ_atI O _ ov hφ])
    rw [← o_one_smul (Γ := E.Γ) (GroupRingModuleOfAction.mk O.aJ _), ← mul_inv_cancel γ, ← o_smul_smul, this, map_smul, H _ hb,
      smul_zero]
  choose t ht H using h2
  let Z₀ : Subgroup (IdeleGroup₄ E.K) :=
    { carrier := {a | ArithmeticModuleLemmas.jm E O a ∈ O.U ∧ f (ArithmeticModuleLemmas.jm E O a) = 0}
      one_mem' := ⟨O.U.zero_mem, map_zero f⟩
      mul_mem' := fun {a b} ha hb => ⟨O.U.add_mem ha.1 hb.1, by rw [ArithmeticModuleLemmas.ideleModuleMap_mul₂, map_add, ha.2, hb.2, add_zero]⟩
      inv_mem' := fun {a} ha => by
        have e : ArithmeticModuleLemmas.jm E O a⁻¹ = -ArithmeticModuleLemmas.jm E O a := GroupRingModuleOfAction.ext rfl
        exact ⟨e ▸ O.U.neg_mem ha.1, by rw [e, map_neg, ha.2, neg_zero]⟩ }
  have ho : IsOpen (Z₀ : Set (IdeleGroup₄ E.K)) := by
    have m1 : ((IdelesUnitOutside₂ ∅ : Subgroup (IdeleGroup₄ E.K)) : Set (IdeleGroup₄ E.K)) ∈ 𝓝 (1 : IdeleGroup₄ E.K) :=
      (isOpen_idelesUnitOutside ∅).mem_nhds (one_mem _)
    have m2 : (⋂ s : E.T × E.Γ, evI (s.2 • E.y s.1) ⁻¹' t s) ∈ 𝓝 (1 : IdeleGroup₄ E.K) :=
      iInter_mem.2 fun s => (continuous_ideleComponent₄ (s.2 • E.y s.1)).continuousAt.preimage_mem_nhds
        (by rw [map_one]; exact ht s)
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset (inter_mem m1 m2)
      fun a ha => ⟨ArithmeticModuleLemmas.mem_U O ha.1, ?_⟩)
    let S : Finset (ClassFieldsTheory.Pl E.K) := Finset.univ.image fun s : E.T × E.Γ => s.2 • E.y s.1
    have e : f (ArithmeticModuleLemmas.jm E O a - ∑ w ∈ S, O.pr w (ArithmeticModuleLemmas.jm E O a)) = 0 := h0 _ fun i γ => by
      rw [map_sub, map_sum, Finset.sum_eq_single_of_mem (γ • E.y i)
        (Finset.mem_image.2 ⟨(i, γ), Finset.mem_univ _, rfl⟩) fun w _ ne => idele_pr_pr_of_ne E O _ _ _ ne.symm,
        idele_pr_idem, sub_self]
    rw [map_sub, map_sum, Finset.sum_eq_zero fun w hw => ?_, sub_zero] at e
    · exact e
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hw
      rw [← H s _ (Set.mem_iInter.1 ha.2 s)]
      exact congrArg f (GroupRingModuleOfAction.ext (O.hpr _ _))
  have ho' : IsOpen ((Z₀ ⊔ (principalIdele₄ E.K).range : Subgroup (IdeleGroup₄ E.K)) : Set (IdeleGroup₄ E.K)) :=
    Subgroup.isOpen_mono le_sup_left ho
  obtain ⟨L, hL, e⟩ := ClassFieldsTheory.classFieldTheory_of_reciprocity.ge E.K _ ho' ((ClassFieldsTheory.openSub _ _ ho').2.2.1 le_sup_right) le_sup_right
  refine ⟨L, hL.2.1, fun g hK hN => ?_⟩
  obtain ⟨a, ha⟩ := ArithmeticModuleLemmas.phi_surj' (ArithmeticModuleLemmas.noReal E) ⟨g, hK⟩
  obtain ⟨z, hz, _, ⟨u, rfl⟩, e2⟩ := Subgroup.mem_sup.1
    ((e a).2 ((((ClassFieldsTheory.classFieldTheory_of_reciprocity.gr E.K).2.2 L hL).1 a _ ha).1 hN))
  refine ⟨ArithmeticModuleLemmas.jm E O z, hz.1, GroupRingModuleOfAction.ext ?_, hz.2⟩
  rw [IsPerfectModEll.r_of O g hK, GroupRingModuleOfAction.val_mk, ArithmeticModuleLemmas.val_Φ, ← ha, ← e2, map_mul, (ClassFieldsTheory.classFieldTheory_of_reciprocity.gr E.K).2.1, mul_one]

theorem smooth_weilGroup_hom_eq_one {A : Type} [CommGroup A] (i : E.T) (t : G → A) (N : Fld) [FiniteDimensional ℚ N]
    (h1 : ∀ a ∈ (E.x i).W, ∀ b ∈ (E.x i).W, t (a * b) = t a * t b)
    (h2 : ∀ a ∈ (E.x i).W, a ∈ Gal N → t a = 1) : ∃ s ∈ 𝓝 (1 : (FinitePlaceCompletion (E.y i))ˣ),
      ∀ g : Gal E.F, g ∈ E.D i → E.p g = 1 → ∀ b ∈ s, O.ρ i g = GroupRingModuleOfAction.mk _ (atI (E.y i) b).2 → t g = 1 := by
  obtain ⟨χ, ⟨s, hs, H⟩, hχ⟩ := fac_rec ClassFieldsTheory.classFieldTheory_of_reciprocity (x := E.x i)
    (MonoidHom.mk' (fun w => t w) fun a b => h1 a a.2 b b.2) N fun g _ h => h2 g g.2 h
  refine ⟨s, hs, fun g hg e b hb h => ?_⟩
  have m := IsPerfectModEll.mem_weil_of_mem_decomposition hg e
  rw [IsPerfectModEll.ρ_of O i g m] at h
  have h' := congrArg (fun z : GroupRingModuleOfAction O.aJ => evI (E.y i) (1, z.val)) h
  simp only [GroupRingModuleOfAction.val_mk, IsPerfectModEll.one_at, (isLocalIdeleAtFinitePlace_localIdele _ _).self] at h'
  have := hχ ⟨g, m⟩
  rw [← inv_inv (weilReciprocityMap _ _), map_inv, show (weilReciprocityMap (E.x i) ⟨g, m⟩)⁻¹ = b from h', H b hb, inv_one] at this
  exact this.symm
end PolarisedDeformation.GreenbergWilesCohomology.U
end
end
section

open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F NumberField IsDedekindDomain
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.GroupRingAuxiliaryCharacter

theorem od_evI_prin {K : Fld} [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (u : Kˣ) :
    od (evI v (principalIdele₄ K u)) = ord v u := by
  rw [ideleComponent_principalIdele₂]
  show -WithZero.log (Valued.v (algebraMap K (FinitePlaceCompletion v) (u : K))) = _
  rw [val_alg]; rfl

end PolarisedDeformation.GreenbergWilesCohomology.GroupRingAuxiliaryCharacter

namespace PolarisedDeformation.GreenbergWilesCohomology
open GroupRingAuxiliaryCharacter

theorem dualCocyclesOfKummerGenerators_holds : T.DualCocyclesOfKummerGenerators := by
  intro l E k M M' _ _ _ _ _ a a' B Q e w hS _ hQ hcyc hfix hpow
  have := Fact.mk hS.prime
  obtain ⟨ζ, hζ, lam, hlam, hb⟩ := exists_psi hS
  let th := (Equiv.ofBijective _ hb).symm
  have pt : ∀ μ, psi ζ hζ lam B (th μ) = μ := (Equiv.ofBijective _ hb).apply_symm_apply
  have ps0 : psi ζ hζ lam B 0 = 0 := AddMonoidHom.ext fun m => by
    rw [psi_apply, map_zero, map_zero, map_zero]; rfl
  have th0 : th 0 = 0 := by
    rw [← ps0]; exact (Equiv.ofBijective _ hb).symm_apply_apply 0
  refine ⟨fun φ g => th (φ g), ?_⟩
  intro S
  refine ⟨fun φ _ ψ _ h => funext fun g => (Equiv.ofBijective _ hb).symm.injective (congrFun h g),
    fun φ hφ => ?_⟩
  obtain ⟨hcoc, htor, hkum⟩ := hφ
  choose α b hαb hgal hord hloc using hkum
  have tor : ∀ g m, ((Additive.toMul (φ g m) : Qbˣ) : Qb) ^ l = 1 := fun g m => by
    rw [← Units.val_pow_eq_pow_val, ← toMul_nsmul, htor g m]; rfl
  have kill : ∀ (g : Gal E.F) m, (g : G) ∈ Gal E.K → (g : G) (α m : Qb) = α m → φ g m = 0 := by
    intro g m hgK hf
    have h1 := hgal m g hgK
    rw [hf] at h1
    have h2 : ((Additive.toMul (φ g m) : Qbˣ) : Qb) = 1 :=
      mul_right_cancel₀ (α m).ne_zero (h1.trans (one_mul _).symm)
    apply Additive.toMul.injective
    exact Units.ext h2
  have kill' : ∀ g : Gal E.F, (∀ m, φ g m = 0) → th (φ g) = 0 := fun g h => by
    rw [show φ g = 0 from AddMonoidHom.ext h, th0]
  refine ⟨⟨fun g h => ?_, ?_⟩, fun P hP hout g hg => ?_, fun P hPQ g hfr => ?_⟩
  ·
    apply (Equiv.ofBijective _ hb).injective
    change psi ζ hζ lam B (th _) = psi ζ hζ lam B (_ + _)
    rw [pt, psi_add, pt]
    refine AddMonoidHom.ext fun m => ?_
    apply Additive.toMul.injective
    apply Units.ext
    rw [AddMonoidHom.add_apply, toMul_add, Units.val_mul, psi_tw ζ hζ hS lam g.2, pt, hcoc]
  ·
    have := hS.fin
    have := hS.fd
    have : Finite M := Module.finite_of_finite k
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range fun m => (α m : Qb))) :=
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    refine ⟨E.K ⊔ IntermediateField.adjoin ℚ (Set.range fun m => (α m : Qb)), inferInstance, fun g hg => ?_⟩
    have hgK : (g : G) ∈ Gal E.K := Gal_anti le_sup_left hg
    exact kill' g fun m => kill g m hgK (mem_Gal.1 (Gal_anti le_sup_right hg) _
      (IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩))
  ·
    have := hP
    have hgK : (g : G) ∈ Gal E.K := E.unr P hP hout ⟨hg, g.2⟩
    refine kill' g fun m => kill g m hgK ?_
    refine inertia_fixes_root_of_dvd_ord₃ (hS.ell P hP hout) (b m) ?_ (hαb m) hgK hg
    have hv := hord m (placeUnderMaximalIdeal₃ E.K P) (fun i γ => U.off hP hout i γ)
    rwa [od_evI_prin] at hv
  ·
    obtain ⟨hPmax, hPout, hPw⟩ := hQ P hPQ
    have := hPmax
    have hloc' : (g : G) ∈ AutomorphyLiftingStatement.loc E.F P := WeilDeligneTheory.frob_loc hfr
    have hcg : (g : G) ∈ Gal (AutomorphyLiftingStatement.cyc l) := hcyc P hPQ hloc'
    have hμ : ∀ z : Qb, z ^ l = 1 → (g : G) z = z := fun z hz =>
      mem_Gal.1 hcg z (IntermediateField.subset_adjoin _ _ hz)
    obtain ⟨n, hn, hgn⟩ := hpow P hPQ g hloc'
    show B (e P) (th (φ g)) = 0
    refine B_zero ζ hζ lam B hlam _ _ fun t => ?_
    rw [pt]
    have hm : a g (t • e P) = t • e P := by rw [map_smul, hfix P hPQ g hloc']
    have hinv : (a g)⁻¹ (t • e P) = t • e P := by
      nth_rewrite 1 [← hm]; exact (a g).symm_apply_apply _
    have hpw : ∀ j, 1 ≤ j → φ (g ^ j) (t • e P) = j • φ g (t • e P) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        rw [pow_succ', succ_nsmul']
        apply Additive.toMul.injective
        apply Units.ext
        rw [hcoc, hinv, hμ _ (tor _ _), ih, toMul_add, Units.val_mul]
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun h => hn (h ▸ dvd_zero l)
    obtain ⟨z, hz⟩ := hloc (t • e P) P hPQ ⟨t, rfl⟩
    rw [ideleComponent_principalIdele₂] at hz
    obtain ⟨c, hc⟩ := CharactersWithLocalConditions.approx (w P) (b (t • e P)) z hz
    have hw : placeUnderMaximalIdeal₃ E.K P = w P := HeightOneSpectrum.ext hPw
    rw [← hw] at hc
    have hgnK : ((g ^ n : Gal E.F) : G) ∈ Gal E.K := by rw [Subgroup.coe_pow]; exact hgn
    have hfixα : ((g ^ n : Gal E.F) : G) (α (t • e P) : Qb) = α (t • e P) := by
      refine WeilDeligneTheory.B.root_fixed_of_approximation₂ (hS.ell P hPmax hPout) (b (t • e P)) hc (hαb _) hgnK ?_ fun x hx => ?_
      · rw [Subgroup.coe_pow]; exact pow_mem hloc'.1 n
      · apply NumberField.RingOfIntegers.ext
        rw [Subgroup.coe_pow]
        exact mem_Gal.1 (pow_mem hcg n) _ (IntermediateField.subset_adjoin _ _
          (show (x : Qb) ^ l = 1 by exact_mod_cast congrArg (fun y : Zb => (y : Qb)) hx))
    have h0 := kill (g ^ n) (t • e P) hgnK hfixα
    rw [hpw n hn1] at h0
    have d1 := addOrderOf_dvd_of_nsmul_eq_zero h0
    have d2 := addOrderOf_dvd_of_nsmul_eq_zero (htor g (t • e P))
    have cop : Nat.Coprime n l :=
      Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hS.prime).2 hn)
    have d3 := Nat.dvd_gcd d1 d2
    rw [Nat.Coprime.gcd_eq_one cop] at d3
    simpa using addOrderOf_dvd_iff_nsmul_eq_zero.1 d3

end PolarisedDeformation.GreenbergWilesCohomology
end
end
