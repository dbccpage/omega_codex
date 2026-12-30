import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.RiemannForms
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.RingValuedPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Torsion.JacobianTorsionFiniteEtaleSubscheme
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyCriterion
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.EndomorphismBaseChange
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter Topology
noncomputable section
namespace UnitaryShimuraModels.ContinuousPointFamilies
open UnitaryShimuraModels UnitaryShimuraModels.PeriodMap₃ UnitarySimilitudeShimura.RingValuedSectionValues
variable {Z : Type} [TopologicalSpace Z]

theorem val_of {A : SmallScheme₄} {s : Sp ℂ ⟶ A} {U : A.Opens} (h : ⊤ ≤ s ⁻¹ᵁ U) (φ : Γ(A, U)) :
    val s U φ = evalAt s U h φ := dif_pos h

theorem continuousFamily_comp {A A' : SmallScheme₄} (h : A ⟶ A') (s : Z → (Sp ℂ ⟶ A)) (hs : CF s) : CF fun z => s z ≫ h := by
  intro z₀ U hU
  obtain ⟨h1, h2⟩ := hs z₀ (h ⁻¹ᵁ U) hU
  refine ⟨h1, fun φ => ?_⟩
  refine (h2 (h.appLE U (h ⁻¹ᵁ U) le_rfl φ)).congr ?_
  filter_upwards [h1] with z hz
  have hz' : ⊤ ≤ (s z ≫ h) ⁻¹ᵁ U := hz
  rw [val_of hz, val_of hz']
  exact (evalAt_comp (s z) h le_rfl hz hz' φ).symm

theorem in_basicOpen {X : SmallScheme₄} (x : Sp ℂ ⟶ X) {U : X.Opens} (φ : Γ(X, U)) (h : ⊤ ≤ x ⁻¹ᵁ U) :
    ⊤ ≤ x ⁻¹ᵁ X.basicOpen φ ↔ evalAt x U h φ ≠ 0 := by
  have e1 := Scheme.basicOpen_appLE x ⊤ U h φ
  rw [top_inf_eq] at e1
  rw [← e1]
  have hs : evalAt x U h φ = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (x.appLE U ⊤ h φ) := rfl
  rw [hs]
  generalize x.appLE U ⊤ h φ = s
  constructor
  · intro h1 h0
    have : s = 0 := by
      have h2 := Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of ℂ)) s
      rw [h0, map_zero] at h2
      exact h2.symm
    rw [this, Scheme.basicOpen_zero] at h1
    exact h1 (Set.mem_univ (IsLocalRing.closedPoint ℂ))
  · intro h0
    have hu : IsUnit s := by
      have h2 := Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of ℂ)) s
      rw [← h2]
      exact (isUnit_iff_ne_zero.2 h0).map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
    rw [Scheme.basicOpen_of_isUnit _ hu]

theorem evalAt_specMap {T : Type} [CommRing T] (σ : T →+* ℂ) (h : ⊤ ≤ spm σ ⁻¹ᵁ ⊤) (g : Γ(Sp T, ⊤)) :
    evalAt (spm σ) ⊤ h g = σ ((Scheme.ΓSpecIso (CommRingCat.of T)).hom g) := by
  have e := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ)) g
  exact e

theorem top_le_spm_preimage_top {T : Type} [CommRing T] (σ : T →+* ℂ) : (⊤ : (Sp ℂ).Opens) ≤ spm σ ⁻¹ᵁ ⊤ :=
  le_top.trans (Scheme.Hom.preimage_top _).ge

theorem continuousFamily_specMap {T : Type} [CommRing T] (σ : Z → (T →+* ℂ)) (hc : ∀ t, Continuous fun z => σ z t) :
    CF fun z => spm (σ z) := by
  intro z₀ U hU
  have hx : (spm (σ z₀)) (IsLocalRing.closedPoint ℂ) ∈ U := hU (Set.mem_univ _)
  obtain ⟨f, hfU, hxf⟩ := (isAffineOpen_top (Sp T)).exists_basicOpen_le ⟨_, hx⟩ trivial
  set iso := (Scheme.ΓSpecIso (CommRingCat.of T)).hom with hiso
  have hne : ∀ z, ⊤ ≤ spm (σ z) ⁻¹ᵁ (Sp T).basicOpen f ↔ σ z (iso f) ≠ 0 := fun z => by
    rw [in_basicOpen _ f (top_le_spm_preimage_top _), evalAt_specMap]
  have h0 : σ z₀ (iso f) ≠ 0 := (hne z₀).1 (by
    intro p _
    have : p = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    rw [this]; exact hxf)
  have ev : ∀ᶠ z in 𝓝 z₀, σ z (iso f) ≠ 0 := (hc _).continuousAt.eventually_ne h0
  have hle : ∀ z, σ z (iso f) ≠ 0 → ⊤ ≤ spm (σ z) ⁻¹ᵁ U := fun z hz =>
    ((hne z).2 hz).trans fun p hp => hfU hp
  refine ⟨ev.mono hle, fun φ => ?_⟩
  have := (isAffineOpen_top (Sp T)).isLocalization_basicOpen f
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers f)
    ((Sp T).presheaf.map (homOfLE hfU).op φ)
  have hcont : ContinuousAt (fun z => σ z (iso a) / σ z (iso f) ^ n) z₀ :=
    (hc _).continuousAt.div ((hc _).continuousAt.pow n) (pow_ne_zero _ h0)
  refine hcont.congr ?_
  filter_upwards [ev] with z hz
  have hD := (hne z).2 hz
  have e1 := congrArg (evalAt (spm (σ z)) _ hD) ha
  simp only [evalAt_mul, map_pow] at e1
  rw [evalAt_res _ hfU hD (hle z hz) φ] at e1
  have e2 : ∀ b : Γ(Sp T, ⊤), evalAt (spm (σ z)) _ hD (algebraMap Γ(Sp T, ⊤) Γ(Sp T, (Sp T).basicOpen f) b) =
      σ z (iso b) := fun b => by
    rw [← evalAt_specMap (σ z) (top_le_spm_preimage_top _)]
    exact evalAt_res _ _ hD (top_le_spm_preimage_top _) b
  simp only [evalAt_pow, e2] at e1
  rw [val_of (hle z hz), div_eq_iff (pow_ne_zero _ hz)]
  exact e1.symm

theorem periodMap_continuousFamilyCalculus : UnitaryShimuraModels.PeriodMap₃.ContinuousFamilyCalculus := fun _ _ =>
  ⟨fun _ _ h s hs => continuousFamily_comp h s hs, fun _ _ σ hc => continuousFamily_specMap σ hc⟩

theorem cont_of_closed {R : Type} [CommRing R] {A : SmallScheme₄} (i : Sp R ⟶ A) [IsClosedImmersion i]
    (u : Z → (R →+* ℂ)) (h : CF fun z => spm (u z) ≫ i) (a : R) : Continuous fun z => u z a := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  obtain ⟨U, hU, hp, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := (spm (u z₀) ≫ i) (IsLocalRing.closedPoint ℂ)) (U := ⊤) trivial
  have hU0 : ⊤ ≤ (spm (u z₀) ≫ i) ⁻¹ᵁ U := fun p _ => by
    have : p = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    rw [this]; exact hp
  obtain ⟨h1, h2⟩ := h z₀ U hU0
  have hr : (i ⁻¹ᵁ U) ≤ ⊤ := le_top
  obtain ⟨φ, hφ⟩ := i.app_surjective U hU
    ((Sp R).presheaf.map (homOfLE hr).op ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a))
  refine (h2 φ).congr ?_
  filter_upwards [h1] with z hz
  have hz' : ⊤ ≤ spm (u z) ⁻¹ᵁ (i ⁻¹ᵁ U) := hz
  rw [val_of hz, evalAt_comp (spm (u z)) i (le_refl _) hz' hz φ, Scheme.Hom.appLE_eq_app, hφ,
    evalAt_res _ hr hz' (top_le_spm_preimage_top _), evalAt_specMap]
  simp
end UnitaryShimuraModels.ContinuousPointFamilies
end
end
section
open TensorProduct
noncomputable section
namespace UnitaryShimuraModels.ContinuousPointFamilies
variable {T R : Type} [CommRing T] [CommRing R] [Algebra T R]

def pairHom (a b : R →+* ℂ) (h : a.comp (algebraMap T R) = b.comp (algebraMap T R)) : R ⊗[T] R →+* ℂ :=
  letI := (a.comp (algebraMap T R)).toAlgebra
  (Algebra.TensorProduct.productMap
    ({ a with commutes' := fun _ => rfl } : R →ₐ[T] ℂ)
    ({ b with commutes' := fun t => (congrArg (fun f : T →+* ℂ => f t) h).symm } : R →ₐ[T] ℂ)).toRingHom

@[simp] theorem pairHom_tmul (a b : R →+* ℂ) (h : a.comp (algebraMap T R) = b.comp (algebraMap T R)) (x y : R) :
    pairHom a b h (x ⊗ₜ y) = a x * b y := by
  let := (a.comp (algebraMap T R)).toAlgebra
  exact Algebra.TensorProduct.productMap_apply_tmul _ _ x y

theorem pairHom_cont {Z : Type} [TopologicalSpace Z] (a b : Z → (R →+* ℂ))
    (h : ∀ z, (a z).comp (algebraMap T R) = (b z).comp (algebraMap T R))
    (ha : ∀ x, Continuous fun z => a z x) (hb : ∀ x, Continuous fun z => b z x) (w : R ⊗[T] R) :
    Continuous fun z => pairHom (a z) (b z) (h z) w := by
  induction w with
  | zero => simpa using continuous_const
  | tmul x y => simpa using (ha x).fun_mul (hb y)
  | add x y hx hy => simpa using hx.fun_add hy

theorem pairHom_self (a : R →+* ℂ) (h : a.comp (algebraMap T R) = a.comp (algebraMap T R)) (w : R ⊗[T] R) :
    pairHom a a h w = a (Algebra.TensorProduct.lmul' T w) := by
  induction w with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp [hx, hy]

theorem eq_of_unram {Z : Type} [TopologicalSpace Z] [PreconnectedSpace Z] [Algebra.EssFiniteType T R]
    [Algebra.FormallyUnramified T R] (a b : Z → (R →+* ℂ))
    (h : ∀ z, (a z).comp (algebraMap T R) = (b z).comp (algebraMap T R))
    (ha : ∀ x, Continuous fun z => a z x) (hb : ∀ x, Continuous fun z => b z x) (z₀ : Z) (h0 : a z₀ = b z₀)
    (z : Z) : a z = b z := by
  set e := Algebra.FormallyUnramified.elem T R with he
  set v : Z → ℂ := fun z => pairHom (a z) (b z) (h z) e with hv
  have hvc : Continuous v := pairHom_cont a b h ha hb e
  have hlm : Algebra.TensorProduct.lmul' T e = 1 := Algebra.FormallyUnramified.lmul_elem
  have heq : ∀ z, v z ≠ 0 → a z = b z := fun z hz => by
    ext x
    have h1 := congrArg (pairHom (a z) (b z) (h z)) (Algebra.FormallyUnramified.one_tmul_sub_tmul_one_mul_elem (R := T) x)
    rw [map_mul, map_sub, pairHom_tmul, pairHom_tmul, map_one, map_one, map_zero, _root_.mul_one, _root_.one_mul] at h1
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hz)).symm
  have hone : ∀ z, a z = b z → v z = 1 := fun z hz => by
    have h1 : ∀ (b' : R →+* ℂ) (hb' : a z = b') (hh), pairHom (a z) b' hh e = 1 := by
      rintro _ rfl hh
      rw [pairHom_self, hlm, map_one]
    exact h1 _ hz _
  have hcl : IsClopen {z | v z ≠ 0} := by
    refine ⟨?_, isOpen_ne_fun hvc continuous_const⟩
    have : {z | v z ≠ 0} = v ⁻¹' {1} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => hone z (heq z h), fun h => by rw [h]; exact one_ne_zero⟩
    rw [this]
    exact isClosed_singleton.preimage hvc
  have huniv := hcl.eq_univ ⟨z₀, by
    show v z₀ ≠ 0
    rw [hone z₀ h0]; exact one_ne_zero⟩
  exact heq z (by
    have : z ∈ {z | v z ≠ 0} := by rw [huniv]; trivial
    exact this)
end UnitaryShimuraModels.ContinuousPointFamilies
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.ContinuousPointFamilies
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PeriodMap₃

theorem exists_ring {R : Type} [CommRing R] (u : Sp ℂ ⟶ Sp R) : ∃ r : R →+* ℂ, spm r = u :=
  ⟨(Spec.preimage u).hom, by simp [spm]⟩

theorem specMap_comp_specMap₁₀ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (a : A →+* B) (b : B →+* C) :
    spm b ≫ spm a = spm (b.comp a) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem ringHom_eq_of_specMap_eq₄ {A B : Type} [CommRing A] [CommRing B] {a b : A →+* B} (h : spm a = spm b) : a = b := by
  have := Spec.map_injective h
  exact congrArg CommRingCat.Hom.hom this

theorem isUnit_m (T : Type) [CommRing T] [Algebra ℂ T] {m : ℕ} (hm : 0 < m) : IsUnit ((m : ℕ) : T) := by
  have : IsUnit ((m : ℕ) : ℂ) := (Nat.cast_ne_zero.2 hm.ne').isUnit
  simpa using this.map (algebraMap ℂ T)

section
variable {T : Type} [CommRing T] {g : ℕ} {X : AbS T g} {R : Type} [CommRing R] [Algebra T R] (i : Sp R ⟶ X.A)
  (hi : i ≫ X.f = spm (algebraMap T R))
include hi
theorem lift_ring {σ : T →+* ℂ} (s : X.Pt (spm σ)) (hs : ∃ u : Sp ℂ ⟶ Sp R, u ≫ i = s.1) :
    ∃ r : R →+* ℂ, spm r ≫ i = s.1 ∧ r.comp (algebraMap T R) = σ := by
  obtain ⟨u, hu⟩ := hs
  obtain ⟨r, rfl⟩ := exists_ring u
  refine ⟨r, hu, ringHom_eq_of_specMap_eq₄ ?_⟩
  rw [← specMap_comp_specMap₁₀, ← hi, ← Category.assoc, hu]
  exact s.2
end

theorem torsionContinuity_holds : TorsionFamilyRigidity := by
  intro Z _ _ T _ _ g X σ s s' m hm hs hs' cf cf' z₀ h0 z
  obtain ⟨R, _, _, _, _, i, hi, _, hB⟩ :=
    AbelianSchemePropertyBundle.exists_finite_etale_isClosedImmersion_nsmul_eq_one_iff_of_isUnit
      X.L X.comm X.bundle g X.dim m hm (isUnit_m T hm)
  have ex : ∀ (s : ∀ z, X.Pt (spm (σ z))), (∀ z, m • s z = 0) → ∀ z, ∃ r : R →+* ℂ,
      spm r ≫ i = (s z).1 ∧ r.comp (algebraMap T R) = σ z := fun s hs z =>
    lift_ring i hi (s z) ((hB _ _ (s z)).1 (hs z))
  choose a ha ha' using ex s hs
  choose b hb hb' using ex s' hs'
  have ca : ∀ x, Continuous fun z => a z x := cont_of_closed i a (by simpa only [ha] using cf)
  have cb : ∀ x, Continuous fun z => b z x := cont_of_closed i b (by simpa only [hb] using cf')
  have h1 : a z₀ = b z₀ := ringHom_eq_of_specMap_eq₄ ((cancel_mono i).1 (by rw [ha, hb, h0]))
  have h2 := eq_of_unram a b (fun z => (ha' z).trans (hb' z).symm) ca cb z₀ h1 z
  exact Subtype.ext (by rw [← ha, ← hb, h2])
end UnitaryShimuraModels.ContinuousPointFamilies
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.ContinuousPointFamilies
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PeriodMap₃ UnitaryShimuraModels.Lvc UnitaryShimuraModels.Cl UnitaryShimuraModels.Adm

theorem nil_root {L : Type} [CommRing L] [IsLocalRing L] (e : ℂ →+* L) {m : ℕ} (hm : 0 < m) {c : L}
    (hn : IsNilpotent (c ^ m - 1)) : ∃ ζ : ℂ, IsNilpotent (c - e ζ) := by
  classical
  set F := Polynomial.nthRootsFinset m (1 : ℂ) with hF
  have hprod : c ^ m - 1 = ∏ ζ ∈ F, (c - e ζ) := by
    have h := Polynomial.X_pow_sub_one_eq_prod hm (Complex.isPrimitiveRoot_exp m hm.ne')
    have h2 := congrArg (fun p => Polynomial.eval₂ e c p) h
    simpa [Polynomial.eval₂_finsetProd, Polynomial.eval₂_sub, Polynomial.eval₂_pow] using h2
  have hnu : ¬ IsUnit (c ^ m - 1) := hn.not_isUnit
  rw [hprod] at hnu
  obtain ⟨ζ, hζ, hu⟩ : ∃ ζ ∈ F, ¬ IsUnit (c - e ζ) := by
    by_contra hh
    push Not at hh
    exact hnu (IsUnit.prod_iff.2 hh)
  refine ⟨ζ, ?_⟩
  have hothers : IsUnit (∏ ζ' ∈ F.erase ζ, (c - e ζ')) := by
    refine IsUnit.prod_iff.2 fun ζ' h' => ?_
    have h1 : IsUnit (e (ζ - ζ')) := (isUnit_iff_ne_zero.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase h').symm)).map e
    have hs : (c - e ζ') + -(c - e ζ) = e (ζ - ζ') := by rw [map_sub]; ring
    rw [← hs] at h1
    exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add h1).resolve_right fun h => hu ((IsUnit.neg_iff _).1 h)
  rw [hprod, ← Finset.mul_prod_erase F _ hζ] at hn
  obtain ⟨k, hk⟩ := hn
  rw [mul_pow] at hk
  exact ⟨k, (hothers.pow k).mul_left_eq_zero.1 hk⟩

def Val {S : Type} [CommRing S] {g : ℕ} (X : AbS S g) (M : X.A.Modules) (m : ℕ) (x y : X.Pt (𝟙 (Sp S)))
    {Ω : Type} [Field Ω] (φ : S →+* Ω) (c : Ω) : Prop :=
  ∀ (X' : AbS Ω g) (gA : X'.A ⟶ X.A), IsBC φ X X' gA → ∀ M' : X'.A.Modules, Nonempty (pb gA M ≅ M') →
    ∀ x' y' : X'.P Ω, x'.1 ≫ gA = spm φ ≫ x.1 → y'.1 ≫ gA = spm φ ≫ y.1 → W X' M' m x' y' c

section
variable {S L : Type} [CommRing S] [CommRing L] {φ : S →+* L} {g : ℕ} {X : AbS S g} {X' : AbS L g}
  {gL : X'.A ⟶ X.A}

theorem exists_section_baseChange (hb : IsBC φ X X' gL) (x : X.Pt (𝟙 (Sp S))) :
    ∃ x' : X'.Pt (𝟙 (Sp L)), x'.1 ≫ gL = spm φ ≫ x.1 := by
  obtain ⟨x', h⟩ := push_surj hb (𝟙 (Sp L)) (Pt.res X (spm φ) (by simp) x)
  exact ⟨x', congrArg Subtype.val h⟩

theorem torsion_nsmul_eq_zero_of_baseChange₂ (hb : IsBC φ X X' gL) {x : X.Pt (𝟙 (Sp S))} {x' : X'.Pt (𝟙 (Sp L))}
    (h : x'.1 ≫ gL = spm φ ≫ x.1) {m : ℕ} (hx : m • x = 0) : m • x' = 0 := by
  have e : push hb _ x' = Pt.res X (spm φ) (by simp) x := Subtype.ext h
  refine Md.push_inj hb _ ?_
  rw [map_nsmul, e, ← map_nsmul, hx, map_zero, map_zero]

theorem pt_lift {Ω : Type} [Field Ω] (hb : IsBC φ X X' gL) {ψ : L →+* Ω} {X₂ : AbS Ω g} {g' : X₂.A ⟶ X'.A}
    (w : g' ≫ X'.f = X₂.f ≫ spm ψ) (x₂ : X₂.P Ω) (x' : X'.Pt (𝟙 (Sp L)))
    (h : (x₂.1 ≫ g') ≫ gL = (spm ψ ≫ x'.1) ≫ gL) : x₂.1 ≫ g' = spm ψ ≫ x'.1 := by
  refine hb.pb.hom_ext h ?_
  have e : x₂.1 ≫ X₂.f = 𝟙 _ := x₂.2.trans (alg_self Ω)
  rw [Category.assoc, w, ← Category.assoc, e, Category.assoc, x'.2, Category.id_comp, Category.comp_id]
end

theorem local_val {S : Type} [CommRing S] (e : ℂ →+* S) {g : ℕ} (X : AbS S g) {M : X.A.Modules} (hM : Inv M)
    {m : ℕ} (hm : 0 < m) {x y : X.Pt (𝟙 (Sp S))} (hx : m • x = 0) (hy : m • y = 0) (𝔭 : Ideal S) [𝔭.IsPrime] :
    ∃ ζ : ℂ, ∀ (Ω : Type) [Field Ω] (φ : S →+* Ω), (∀ s ∉ 𝔭, φ s ≠ 0) → Val X M m x y φ (φ (e ζ)) := by
  let L := Localization.AtPrime 𝔭
  let a : S →+* L := algebraMap S L
  obtain ⟨X', gL, hb⟩ := bcEx_holds S L a g X
  obtain ⟨x', hx'⟩ := exists_section_baseChange hb x
  obtain ⟨y', hy'⟩ := exists_section_baseChange hb y
  have hu : IsUnit ((m : ℕ) : L) := by
    have : IsUnit ((m : ℕ) : ℂ) := (Nat.cast_ne_zero.2 hm.ne').isUnit
    simpa using this.map (a.comp e)
  obtain ⟨c, -, hn, hc⟩ := Adm.weil_unit' X' (invertible_pullback gL hM) hu (torsion_nsmul_eq_zero_of_baseChange₂ hb hx' hx) (torsion_nsmul_eq_zero_of_baseChange₂ hb hy' hy)
  obtain ⟨ζ, hζ⟩ := nil_root (a.comp e) hm hn
  refine ⟨ζ, fun Ω _ φ hφ X₂ g₂ hb₂ M₂ hM₂ x₂ y₂ h1 h2 => ?_⟩
  let φL : L →+* Ω := IsLocalization.lift (M := 𝔭.primeCompl) (g := φ) fun s => isUnit_iff_ne_zero.2 (hφ s s.2)
  have hcomp : φL.comp a = φ := IsLocalization.lift_comp _
  have hw : g₂ ≫ X.f = (X₂.f ≫ spm φL) ≫ spm a := by
    rw [Category.assoc, specMap_comp_specMap₁₀, hcomp]; exact hb₂.pb.w
  let g' := hb.pb.lift g₂ (X₂.f ≫ spm φL) hw
  have hg : g' ≫ gL = g₂ := hb.pb.lift_fst _ _ _
  have hw' : g' ≫ X'.f = X₂.f ≫ spm φL := hb.pb.lift_snd _ _ _
  have hb₃ : IsBC φL X' X₂ g' := IsBC.cancel hb (by rw [hcomp, hg]; exact hb₂) hw'
  obtain ⟨e₂⟩ := hM₂
  have e₃ : pb g' (pb gL M) ≅ M₂ := ((Scheme.Modules.pullbackComp g' gL).app M) ≪≫
    (Scheme.Modules.pullbackCongr hg).app M ≪≫ e₂
  have lift : ∀ (p : X.Pt (𝟙 (Sp S))) (p' : X'.Pt (𝟙 (Sp L))) (q : X₂.P Ω), p'.1 ≫ gL = spm a ≫ p.1 →
      q.1 ≫ g₂ = spm φ ≫ p.1 → q.1 ≫ g' = spm φL ≫ p'.1 := fun p p' q hp hq =>
    pt_lift hb hw' q p' (by
      rw [Category.assoc, Category.assoc, hg, hq, hp, ← Category.assoc, specMap_comp_specMap₁₀, hcomp])
  have hW := hc Ω φL X₂ g' hb₃ M₂ ⟨e₃⟩ x₂ y₂ (lift x x' x₂ hx' h1) (lift y y' y₂ hy' h2)
  have hv : φL c = φ (e ζ) := by
    have h0 : IsNilpotent (φL (c - (a.comp e) ζ)) := hζ.map φL
    rw [isNilpotent_iff_eq_zero, map_sub, sub_eq_zero] at h0
    rw [h0, ← hcomp]; rfl
  rwa [hv] at hW
end UnitaryShimuraModels.ContinuousPointFamilies
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.ContinuousPointFamilies
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PeriodMap₃ UnitaryShimuraModels.Lvc UnitaryShimuraModels.Cl UnitaryShimuraModels.Adm

theorem locConst_of_gen {S : Type} [CommRing S] [IsNoetherianRing S] {α : Type} (ζ : PrimeSpectrum S → α)
    (h : ∀ 𝔮 𝔭 : PrimeSpectrum S, 𝔮.asIdeal ≤ 𝔭.asIdeal → ζ 𝔮 = ζ 𝔭) : IsLocallyConstant ζ := by
  set Mn : Set (PrimeSpectrum S) := {𝔮 | 𝔮.asIdeal ∈ minimalPrimes S} with hMn
  have hfin : Mn.Finite := Set.Finite.preimage (fun _ _ _ _ e => PrimeSpectrum.ext e)
    (Ideal.finite_minimalPrimes_of_isNoetherianRing S ⊥)
  have hex : ∀ 𝔭 : PrimeSpectrum S, ∃ 𝔮 ∈ Mn, 𝔮.asIdeal ≤ 𝔭.asIdeal := fun 𝔭 => by
    obtain ⟨q, hq, hle⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := 𝔭.asIdeal) bot_le
    exact ⟨⟨q, Ideal.IsMinimalPrime.isPrime hq⟩, hq, hle⟩
  have hcl : ∀ A : Set α, IsClosed (ζ ⁻¹' A) := fun A => by
    have : ζ ⁻¹' A = ⋃ 𝔮 ∈ Mn ∩ ζ ⁻¹' A, PrimeSpectrum.zeroLocus (𝔮.asIdeal : Set S) := by
      ext 𝔭
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, exists_prop, PrimeSpectrum.mem_zeroLocus,
        SetLike.coe_subset_coe]
      constructor
      · intro hp
        obtain ⟨𝔮, hq, hle⟩ := hex 𝔭
        exact ⟨𝔮, ⟨hq, (h _ _ hle).symm ▸ hp⟩, hle⟩
      · rintro ⟨𝔮, ⟨-, hq⟩, hle⟩
        exact h _ _ hle ▸ hq
    rw [this]
    exact (hfin.inter_of_left _).isClosed_biUnion fun _ _ => PrimeSpectrum.isClosed_zeroLocus _
  intro A
  have := (hcl Aᶜ).isOpen_compl
  simpa [← Set.preimage_compl] using this

theorem loc_const {S : Type} [CommRing S] [IsNoetherianRing S] (e : ℂ →+* S) {g : ℕ} (X : AbS S g)
    {M : X.A.Modules} (hM : Inv M) {m : ℕ} (hm : 0 < m) {x y : X.Pt (𝟙 (Sp S))} (hx : m • x = 0) (hy : m • y = 0) :
    ∃ ζ : PrimeSpectrum S → ℂ, IsLocallyConstant ζ ∧ ∀ (𝔭 : PrimeSpectrum S) (Ω : Type) [Field Ω] (φ : S →+* Ω),
      (∀ s ∉ 𝔭.asIdeal, φ s ≠ 0) → Val X M m x y φ (φ (e (ζ 𝔭))) := by
  choose ζ hζ using fun 𝔭 : PrimeSpectrum S => local_val e X hM hm hx hy 𝔭.asIdeal
  refine ⟨ζ, locConst_of_gen ζ fun 𝔮 𝔭 hle => ?_, hζ⟩
  let κ := 𝔮.asIdeal.ResidueField
  let φ : S →+* AlgebraicClosure κ := (algebraMap κ (AlgebraicClosure κ)).comp (algebraMap S κ)
  have hφ : ∀ s ∉ 𝔮.asIdeal, φ s ≠ 0 := fun s hs h0 => by
    have h00 : algebraMap S κ s = 0 := (algebraMap κ (AlgebraicClosure κ)).injective (by rw [map_zero]; exact h0)
    exact hs (Ideal.algebraMap_residueField_eq_zero.1 h00)
  obtain ⟨X', gA, x', y', hb, he, h1, h2⟩ := geom_pts X (M := M) x y φ
  have a1 := hζ 𝔮 _ φ hφ X' gA hb _ he x' y' h1 h2
  have a2 := hζ 𝔭 _ φ (fun s hs => hφ s fun h => hs (hle h)) X' gA hb _ he x' y' h1 h2
  have : CharZero (AlgebraicClosure κ) := charZero_of_injective_ringHom (φ.comp e).injective
  have := (W.existsUnique_weilPairing_value (invertible_pullback gA hM) hm (nsmul_eq_zero_of_baseChange₃ hb h1 hx) (nsmul_eq_zero_of_baseChange₃ hb h2 hy)).unique a1 a2
  exact (φ.comp e).injective this
end UnitaryShimuraModels.ContinuousPointFamilies
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.ContinuousPointFamilies
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PeriodMap₃ UnitaryShimuraModels.Lvc UnitaryShimuraModels.Cl UnitaryShimuraModels.Adm

section
variable {S L : Type} [CommRing S] [CommRing L] {φ : S →+* L} {g : ℕ} {X : AbS S g} {X' : AbS L g}
  {gL : X'.A ⟶ X.A} {m : ℕ}
theorem sec_of_pt (hb : IsBC φ X X' gL) (p : X.Pt (spm φ)) (hp : m • p = 0) :
    ∃ x' : X'.Pt (𝟙 (Sp L)), x'.1 ≫ gL = p.1 ∧ m • x' = 0 := by
  obtain ⟨x', h⟩ := push_surj hb (𝟙 (Sp L)) (Pt.res X (𝟙 _) (by simp) p)
  refine ⟨x', ?_, Md.push_inj hb _ ?_⟩
  · exact (congrArg Subtype.val h).trans (Category.id_comp _)
  · rw [map_nsmul, h, ← map_nsmul, hp, map_zero, map_zero]

theorem to_tors {Y : AbS ℂ g} {gA : Y.A ⟶ X.A} {σ : S →+* ℂ} (hb : IsBC σ X Y gA) (p : Y.P ℂ) (hp : m • p = 0) :
    ∃ s : X.Pt (spm σ), s.1 = p.1 ≫ gA ∧ m • s = 0 := by
  have e : 𝟙 (Sp ℂ) ≫ spm (algebraMap ℂ ℂ) ≫ spm σ = spm σ := by rw [alg_self]; simp
  refine ⟨Pt.res X (𝟙 _) e (push hb _ p), Category.id_comp _, ?_⟩
  rw [← map_nsmul, ← map_nsmul, hp, map_zero, map_zero]
end

theorem continuous_ker {Z S : Type} [TopologicalSpace Z] [CommRing S] (ρ : Z → (S →+* ℂ))
    (hρ : ∀ s, Continuous fun z => ρ z s) :
    Continuous fun z => (⟨RingHom.ker (ρ z), RingHom.ker_isPrime _⟩ : PrimeSpectrum S) := by
  refine PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.2 ?_
  rintro _ ⟨f, rfl⟩
  have : (fun z => (⟨RingHom.ker (ρ z), RingHom.ker_isPrime _⟩ : PrimeSpectrum S)) ⁻¹'
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum S)) = {z | ρ z f ≠ 0} := by
    ext z
    simp [RingHom.mem_ker]
  rw [this]
  exact isOpen_ne_fun (hρ f) continuous_const

theorem weilPairingContinuity_holds : WeilPairingConstantInFamilies := by
  intro Z _ _ T _ _ _ g X M σ Y gA M' x y m hm hM hbc hMz hx hy cx cy z₀ w hw z
  obtain ⟨R, _, _, _, _, i, hi, _, hB⟩ :=
    AbelianSchemePropertyBundle.exists_finite_etale_isClosedImmersion_nsmul_eq_one_iff_of_isUnit
      X.L X.comm X.bundle g X.dim m hm (isUnit_m T hm)
  have ex : ∀ p : ∀ z, (Y z).P ℂ, (∀ z, m • p z = 0) → ∀ z, ∃ r : R →+* ℂ,
      spm r ≫ i = (p z).1 ≫ gA z ∧ r.comp (algebraMap T R) = (σ z).toRingHom := fun p hp z => by
    obtain ⟨s, hs, hs0⟩ := to_tors (hbc z) (p z) (hp z)
    obtain ⟨r, h1, h2⟩ := lift_ring i hi s ((hB _ _ s).1 hs0)
    exact ⟨r, h1.trans hs, h2⟩
  choose a ha ha' using ex x hx
  choose b hb hb' using ex y hy
  have ca : ∀ r, Continuous fun z => a z r := cont_of_closed i a (by simpa only [ha] using cx)
  have cb : ∀ r, Continuous fun z => b z r := cont_of_closed i b (by simpa only [hb] using cy)
  have hab : ∀ z, (a z).comp (algebraMap T R) = (b z).comp (algebraMap T R) := fun z =>
    (ha' z).trans (hb' z).symm
  have : IsNoetherianRing (R ⊗[T] R) := IsNoetherianRing.of_finite T _
  let aS : T →+* R ⊗[T] R := algebraMap T _
  let j₁ : R →+* R ⊗[T] R := (Algebra.TensorProduct.includeLeft : R →ₐ[T] R ⊗[T] R).toRingHom
  let j₂ : R →+* R ⊗[T] R := (Algebra.TensorProduct.includeRight : R →ₐ[T] R ⊗[T] R).toRingHom
  have e₁ : j₁.comp (algebraMap T R) = aS := (Algebra.TensorProduct.includeLeft : R →ₐ[T] R ⊗[T] R).comp_algebraMap
  have e₂ : j₂.comp (algebraMap T R) = aS := (Algebra.TensorProduct.includeRight : R →ₐ[T] R ⊗[T] R).comp_algebraMap
  obtain ⟨XS, gS, hS⟩ := bcEx_holds T (R ⊗[T] R) aS g X
  have pt : ∀ j : R →+* R ⊗[T] R, j.comp (algebraMap T R) = aS →
      ∃ x' : XS.Pt (𝟙 (Sp (R ⊗[T] R))), x'.1 ≫ gS = spm j ≫ i ∧ m • x' = 0 := fun j hj => by
    have hover : (spm j ≫ i) ≫ X.f = spm aS := by
      rw [Category.assoc, hi, specMap_comp_specMap₁₀, hj]
    exact sec_of_pt hS ⟨spm j ≫ i, hover⟩ ((hB _ _ ⟨spm j ≫ i, hover⟩).2 ⟨_, rfl⟩)
  obtain ⟨xS, hxS, txS⟩ := pt j₁ e₁
  obtain ⟨yS, hyS, tyS⟩ := pt j₂ e₂
  obtain ⟨ζ, hlc, hζ⟩ := loc_const (aS.comp (algebraMap ℂ T)) XS (invertible_pullback gS hM) hm txS tyS
  let ρ : Z → (R ⊗[T] R →+* ℂ) := fun z => pairHom (a z) (b z) (hab z)
  have cρ : ∀ s, Continuous fun z => ρ z s := pairHom_cont a b hab ca cb
  have r₀ : ∀ z, (ρ z).comp aS = (σ z).toRingHom := fun z => by
    ext t
    have h1 : aS t = algebraMap T R t ⊗ₜ 1 := Algebra.TensorProduct.algebraMap_apply t
    rw [RingHom.comp_apply, h1]
    simp only [ρ, pairHom_tmul, map_one, _root_.mul_one]
    exact congrArg (fun f : T →+* ℂ => f t) (ha' z)
  have r₁ : ∀ z, (ρ z).comp j₁ = a z := fun z => by
    ext r
    show ρ z (r ⊗ₜ 1) = a z r
    simp [ρ]
  have r₂ : ∀ z, (ρ z).comp j₂ = b z := fun z => by
    ext r
    show ρ z (1 ⊗ₜ r) = b z r
    simp [ρ]
  let 𝔭 : Z → PrimeSpectrum (R ⊗[T] R) := fun z => ⟨RingHom.ker (ρ z), RingHom.ker_isPrime _⟩
  have hconst : ∀ z z', ζ (𝔭 z) = ζ (𝔭 z') :=
    (hlc.comp_continuous (continuous_ker ρ cρ)).apply_eq_of_preconnectedSpace
  have hval : ∀ z, W (Y z) (M' z) m (x z) (y z) (ζ (𝔭 z)) := fun z => by
    have hV := hζ (𝔭 z) ℂ (ρ z) (fun s hs h0 => hs h0)
    have hw₀ : gA z ≫ X.f = ((Y z).f ≫ spm (ρ z)) ≫ spm aS := by
      rw [Category.assoc, specMap_comp_specMap₁₀, r₀]; exact (hbc z).pb.w
    let g' := hS.pb.lift (gA z) ((Y z).f ≫ spm (ρ z)) hw₀
    have hg : g' ≫ gS = gA z := hS.pb.lift_fst _ _ _
    have hg' : g' ≫ XS.f = (Y z).f ≫ spm (ρ z) := hS.pb.lift_snd _ _ _
    have hb₃ : IsBC (ρ z) XS (Y z) g' := IsBC.cancel hS (by rw [r₀, hg]; exact hbc z) hg'
    obtain ⟨e₂⟩ := hMz z
    have e₃ : pb g' (pb gS M) ≅ M' z := ((Scheme.Modules.pullbackComp g' gS).app M) ≪≫
      (Scheme.Modules.pullbackCongr hg).app M ≪≫ e₂
    have lift : ∀ (p : XS.Pt (𝟙 (Sp (R ⊗[T] R)))) (q : (Y z).P ℂ) (j : R →+* R ⊗[T] R) (c : R →+* ℂ),
        p.1 ≫ gS = spm j ≫ i → (ρ z).comp j = c → spm c ≫ i = q.1 ≫ gA z → q.1 ≫ g' = spm (ρ z) ≫ p.1 :=
      fun p q j c hp hc hq => pt_lift hS hg' q p (by
        rw [Category.assoc, Category.assoc, hg, hp, ← hq, ← Category.assoc, specMap_comp_specMap₁₀, hc])
    have hW := hV (Y z) g' hb₃ (M' z) ⟨e₃⟩ (x z) (y z) (lift xS _ j₁ _ hxS (r₁ z) (ha z))
      (lift yS _ j₂ _ hyS (r₂ z) (hb z))
    have hc : ρ z ((aS.comp (algebraMap ℂ T)) (ζ (𝔭 z))) = ζ (𝔭 z) := by
      rw [RingHom.comp_apply, ← RingHom.comp_apply (ρ z), r₀]
      exact (σ z).commutes _
    rwa [hc] at hW
  obtain ⟨e₀⟩ := hMz z₀
  have hw₁ : w = ζ (𝔭 z₀) := (W.existsUnique_weilPairing_value (invertible_pullback (gA z₀) hM) hm (hx z₀) (hy z₀)).unique (W.iso e₀ hw) (W.iso e₀ (hval z₀))
  rw [hw₁, hconst z₀ z]
  exact hval z
end UnitaryShimuraModels.ContinuousPointFamilies
end
end
section
namespace UnitaryShimuraModels.PeriodMap₃
theorem continuousFamilyCalculus_holds : ContinuousFamilyCalculus := ContinuousPointFamilies.periodMap_continuousFamilyCalculus
theorem torsion_continuity : TorsionFamilyRigidity := ContinuousPointFamilies.torsionContinuity_holds
theorem weilPairing_continuity : WeilPairingConstantInFamilies := ContinuousPointFamilies.weilPairingContinuity_holds
end UnitaryShimuraModels.PeriodMap₃
end
