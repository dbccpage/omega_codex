import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BasicModuleResolution.ResolvedModules
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.NeatLevelAdelicPowers
open CategoryTheory Topology Filter ArtinAllFields.EF.Sh

variable {R G₁ T : Type} [CommRing R] [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
  [Group T] [TopologicalSpace T] [IsTopologicalGroup T] (κ : G₁ →* G₁) (J : Subgroup G₁)

def 𝔅c : Set (G₁ × J × R) := {b | κ b.1 = ↑b.2.1 ∧ b.2.2 = 1}

def PreimageLevelSubgroup : Subgroup G₁ := J.comap κ

def φc : G₁ → J := fun g => if h : κ g ∈ J then ⟨κ g, h⟩ else 1

theorem φc_of {g : G₁} (h : g ∈ PreimageLevelSubgroup κ J) : φc κ J g = ⟨κ g, h⟩ := dif_pos h

theorem isGraph_c (oL : IsOpen (PreimageLevelSubgroup κ J : Set G₁)) : IsGraph (𝔅c (R := R) κ J) (PreimageLevelSubgroup κ J) (φc κ J) where
  isOpen := oL
  mem b hb := by
    obtain ⟨e1, e2⟩ := hb
    have m : b.1 ∈ PreimageLevelSubgroup κ J := by change κ b.1 ∈ J; rw [e1]; exact b.2.1.2
    exact ⟨m, by rw [φc_of κ J m]; exact Subtype.ext e1.symm, e2⟩
  gr l hl := ⟨by rw [φc_of κ J hl], rfl⟩
  mul l hl l' hl' := by
    rw [φc_of κ J hl, φc_of κ J hl', φc_of κ J ((PreimageLevelSubgroup κ J).mul_mem hl hl')]
    exact Subtype.ext (map_mul κ _ _)

theorem isSmoothAlong_c (cκ : Continuous κ) {W : Rep.{0} R J} (sm : IsSmoothRep W) : IsSmoothAlong (PreimageLevelSubgroup κ J) (φc κ J) W := fun w => by
  have e := sm w
  rw [nhds_subtype, Filter.eventually_comap, Subgroup.coe_one] at e
  have t : Tendsto κ (𝓝 1) (𝓝 1) := by simpa using cκ.tendsto (1 : G₁)
  filter_upwards [t.eventually e] with x hx m
  rw [φc_of κ J m]
  exact hx ⟨κ x, m⟩ rfl

def inflateFst (π : Rep.{0} R G₁) : Rep.{0} R (G₁ × T) := Rep.of (π.ρ.comp (MonoidHom.fst G₁ T))

abbrev LevelProdTorus : Subgroup (G₁ × T) := (PreimageLevelSubgroup κ J).prod ⊤

def ψJ : LevelProdTorus (T := T) κ J →* J where
  toFun l := ⟨κ l.1.1, (Subgroup.mem_prod.1 l.2).1⟩
  map_one' := Subtype.ext (map_one κ)
  map_mul' a b := Subtype.ext (map_mul κ _ _)

theorem ψJ_apply (l : LevelProdTorus (T := T) κ J) : ((ψJ κ J l : J) : G₁) = κ l.1.1 := rfl

variable (p : ℕ)

def pW (W : Type) [AddCommGroup W] [Module R W] : Submodule R W := LinearMap.range ((p : R) • LinearMap.id)

theorem pW_invariant {W : Type} [AddCommGroup W] [Module R W] (f : W →ₗ[R] W) : pW (R := R) p W ≤ (pW p W).comap f := by
  rintro _ ⟨y, rfl⟩
  exact ⟨f y, by simp⟩

def U₀ (W : Rep.{0} R J) : Rep.{0} R (LevelProdTorus (T := T) κ J) :=
  Rep.of (Representation.quotient (W.ρ.comp (ψJ κ J)) (pW p W) fun g => pW_invariant p _)

theorem U₀_rho_mk (W : Rep.{0} R J) (l : LevelProdTorus (T := T) κ J) (w : W) :
    (U₀ κ J p W).ρ l (Submodule.Quotient.mk w) = Submodule.Quotient.mk (W.ρ (ψJ κ J l) w) := rfl

theorem nsmul_mem_pMultiples {W : Type} [AddCommGroup W] [Module R W] (y : W) : p • y ∈ pW (R := R) p W :=
  ⟨y, by simp [nsmul_eq_mul, Nat.cast_smul_eq_nsmul]⟩

theorem ker_mapRange_mkQ (ι : Type) :
    LinearMap.ker (Finsupp.mapRange.linearMap (M := R) (Submodule.mkQ (Ideal.span {(p : R)})) : (ι →₀ R) →ₗ[R] _) =
      pW (R := R) p (ι →₀ R) := by
  ext c
  simp only [LinearMap.mem_ker]
  constructor
  · intro hc
    have h0 : ∀ i, c i ∈ Ideal.span {(p : R)} := fun i => by
      have := congrArg (fun d => d i) hc
      simp at this
      exact Ideal.Quotient.eq_zero_iff_mem.1 this
    refine ⟨Finsupp.mapRange (ringDivByNat p) (ringDivByNat_zero p) c, ?_⟩
    ext i
    simp [natCast_mul_ringDivByNat p (h0 i)]
  · rintro ⟨y, rfl⟩
    ext i
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Finsupp.smul_apply, Submodule.mkQ_apply, Finsupp.coe_zero, Pi.zero_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

def quotFree (ι : Type) : ((ι →₀ R) ⧸ pW (R := R) p (ι →₀ R)) ≃ₗ[R] (ι →₀ R ⧸ Ideal.span {(p : R)}) :=
  (Submodule.quotEquivOfEq _ _ (ker_mapRange_mkQ p ι).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (Finsupp.mapRange_surjective _ (map_zero _) (Submodule.mkQ_surjective _)))

def quotEquiv {W ι : Type} [AddCommGroup W] [Module R W] (e : W ≃ₗ[R] ι →₀ R) :
    (W ⧸ pW (R := R) p W) ≃ₗ[R] (ι →₀ R ⧸ Ideal.span {(p : R)}) :=
  (Submodule.Quotient.equiv _ _ e (by
    ext x
    simp only [Submodule.mem_map, pW, LinearMap.mem_range, LinearMap.smul_apply, LinearMap.id_apply]
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨e y, by simp⟩
    · rintro ⟨y, rfl⟩; exact ⟨_, ⟨e.symm y, rfl⟩, by simp⟩)).trans (quotFree p ι)

theorem isSmoothTrivialFreeModQuotient_reduction (cκ : Continuous κ) {W : Rep.{0} R J} (sm : IsSmoothRep W) [Module.Free R W] (H : Subgroup (G₁ × T))
    (J₀ : Subgroup G₁) (hH : ∀ x ∈ H, κ x.1 ∈ J₀) (hJ₀ : ∀ g : J, g.1 ∈ J₀ → ∀ w, ∃ y, W.ρ g w = w + p • y) :
    IsSmoothTrivialFreeModQuotient (LevelProdTorus (T := T) κ J) (Ideal.span {(p : R)}) H (U₀ κ J p W) where
  sm v := by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    have c : Continuous (ψJ (T := T) κ J) :=
      Continuous.subtype_mk (cκ.comp (continuous_fst.comp continuous_subtype_val)) _
    have t : Tendsto (ψJ (T := T) κ J) (𝓝 1) (𝓝 1) := by simpa using c.tendsto 1
    filter_upwards [t.eventually (sm w)] with l hl
    rw [U₀_rho_mk, hl]
  triv l hl := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [U₀_rho_mk]
    obtain ⟨y, hy⟩ := hJ₀ (ψJ κ J l) (hH _ hl) w
    rw [hy]
    change Submodule.Quotient.mk (w + p • y) = (Submodule.Quotient.mk w : W ⧸ pW p W)
    rw [Submodule.Quotient.eq]
    simpa using nsmul_mem_pMultiples p y
  free := ⟨_, ⟨quotEquiv p (Module.Free.chooseBasis R W).repr⟩⟩

abbrev compactInductionAlong (W : Rep.{0} R J) : Rep.{0} R G₁ := (ind (𝔅c (R := R) κ J)).obj W

theorem isOpen_productLevel_of_preimageLevelSubgroup (oL : IsOpen (PreimageLevelSubgroup κ J : Set G₁)) : IsOpen (LevelProdTorus (T := T) κ J : Set (G₁ × T)) := by
  rw [Subgroup.coe_prod]; exact oL.prod isOpen_univ

def phiFun (W : Rep.{0} R J) (f : indSub (𝔅c (R := R) κ J) W) : G₁ × T → U₀ (T := T) κ J p W :=
  fun g => (Submodule.Quotient.mk (f.1 g.1) : W ⧸ pW p W)

theorem phiFun_mem (oL : IsOpen (PreimageLevelSubgroup κ J : Set G₁)) (W : Rep.{0} R J) (f : indSub (𝔅c (R := R) κ J) W) :
    phiFun κ J p W f ∈ indSub (gP (R := R) (LevelProdTorus (T := T) κ J)) (U₀ κ J p W) := by
  have hc := isGraph_c (R := R) κ J oL
  obtain ⟨a, c, C, k, e⟩ := hc.mem_iff.1 f.2
  refine (isGraph_of_isOpen_subgroup _ (isOpen_productLevel_of_preimageLevelSubgroup κ J oL)).mem_iff.2 ⟨fun l hl g => ?_, ?_, ?_⟩
  · rw [φP_of _ hl]
    change (U₀ κ J p W).ρ _ (Submodule.Quotient.mk (f.1 (g * l).1)) = _
    rw [U₀_rho_mk]
    have m1 : l.1 ∈ PreimageLevelSubgroup κ J := (Subgroup.mem_prod.1 hl).1
    have : ψJ κ J ⟨l, hl⟩ = φc κ J l.1 := by rw [φc_of κ J m1]; rfl
    rw [this, Prod.fst_mul, a _ m1]
    rfl
  · have t : Tendsto (Prod.fst : G₁ × T → G₁) (𝓝 1) (𝓝 1) := continuous_fst.tendsto _
    filter_upwards [t.eventually c] with x hx g
    change (Submodule.Quotient.mk (f.1 (x * g).1) : W ⧸ pW p W) = Submodule.Quotient.mk (f.1 g.1)
    rw [Prod.fst_mul, hx]
  · refine ⟨C ×ˢ {1}, k.prod isCompact_singleton, fun g hg => ?_⟩
    change (Submodule.Quotient.mk (f.1 g.1) : W ⧸ pW p W) = 0
    rw [e g.1 fun l hl m => hg (l, g.2⁻¹) (Subgroup.mem_prod.2 ⟨hl, trivial⟩) ⟨m, by simp⟩]
    rfl

def phiHom (oL : IsOpen (PreimageLevelSubgroup κ J : Set G₁)) (W : Rep.{0} R J) :
    inflateFst (T := T) (compactInductionAlong κ J W) ⟶ indP (LevelProdTorus (T := T) κ J) (U₀ κ J p W) :=
  mkHom
    { toFun := fun f => ⟨phiFun κ J p W f, phiFun_mem κ J p oL W f⟩
      map_add' := fun f f' => rfl
      map_smul' := fun r f => rfl }
    fun a f => rfl

theorem phiHom_apply (oL : IsOpen (PreimageLevelSubgroup κ J : Set G₁)) (W : Rep.{0} R J) (f : inflateFst (T := T) (compactInductionAlong κ J W)) (g : G₁ × T) :
    ((phiHom κ J p oL W).hom f).1 g = (Submodule.Quotient.mk ((f : indSub (𝔅c (R := R) κ J) W).1 g.1) : W ⧸ pW p W) := rfl

theorem free_compactInductionAlong (oL : IsOpen (PreimageLevelSubgroup κ J : Set G₁)) (cκ : Continuous κ) {W : Rep.{0} R J} (sm : IsSmoothRep W) [Module.Free R W] :
    Module.Free R (compactInductionAlong κ J W) :=
  Module.Free.of_equiv ((isGraph_c κ J oL).sumEquiv W (isSmoothAlong_c κ J cκ sm)).symm

def moduleDivByP {W : Type} [AddCommGroup W] [Module R W] (w : W) : W :=
  if h : w ∈ pW (R := R) p W ∧ w ≠ 0 then Classical.choose h.1 else 0

theorem moduleDivByP_zero {W : Type} [AddCommGroup W] [Module R W] : moduleDivByP (R := R) p (0 : W) = 0 := by simp [moduleDivByP]

theorem moduleDivByP_spec {W : Type} [AddCommGroup W] [Module R W] {w : W} (h : w ∈ pW (R := R) p W) : p • moduleDivByP (R := R) p w = w := by
  unfold moduleDivByP
  split_ifs with h'
  · have := Classical.choose_spec h'.1
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at this
    rw [← Nat.cast_smul_eq_nsmul R]; exact this
  · push Not at h'; simp [h' h]

theorem phiHom_exact (oL : IsOpen (PreimageLevelSubgroup κ J : Set G₁)) (cκ : Continuous κ) {W : Rep.{0} R J} (sm : IsSmoothRep W) :
    Function.Exact (fun v : inflateFst (T := T) (compactInductionAlong κ J W) => p • v) (phiHom κ J p oL W).hom := by
  have hc := isGraph_c (R := R) κ J oL
  have sW := isSmoothAlong_c κ J cκ sm
  intro f
  constructor
  · intro hf
    have h0 : ∀ x : G₁, (f : indSub (𝔅c (R := R) κ J) W).1 x ∈ pW p W := fun x => by
      have := congrArg (fun φ : indP (LevelProdTorus (T := T) κ J) (U₀ κ J p W) => φ.1 (x, 1)) hf
      rw [phiHom_apply] at this
      exact (Submodule.Quotient.mk_eq_zero _).1 this
    refine ⟨(hc.sumEquiv W sW).symm (Finsupp.mapRange (moduleDivByP (R := R) p) (moduleDivByP_zero (R := R) p) (hc.sumEquiv W sW f)), ?_⟩
    change p • (hc.sumEquiv W sW).symm _ = f
    apply (hc.sumEquiv W sW).injective
    rw [map_nsmul, LinearEquiv.apply_symm_apply]
    ext x
    simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, IsGraph.sumEquiv_apply]
    exact moduleDivByP_spec p (h0 _)
  · rintro ⟨v, rfl⟩
    refine Subtype.ext (funext fun g => ?_)
    change ((phiHom κ J p oL W).hom (p • v)).1 g = 0
    rw [phiHom_apply]
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    exact nsmul_mem_pMultiples p _

def moduleLiftModP {W : Type} [AddCommGroup W] [Module R W] (v : W ⧸ pW (R := R) p W) : W :=
  if v = 0 then 0 else Function.surjInv (Submodule.Quotient.mk_surjective _) v

theorem mk_moduleLiftModP {W : Type} [AddCommGroup W] [Module R W] (v : W ⧸ pW (R := R) p W) :
    (Submodule.Quotient.mk (moduleLiftModP p v) : W ⧸ pW p W) = v := by
  unfold moduleLiftModP; split_ifs with h
  · simp [h]
  · exact Function.surjInv_eq _ v

theorem moduleLiftModP_ne {W : Type} [AddCommGroup W] [Module R W] {v : W ⧸ pW (R := R) p W} (h : moduleLiftModP p v ≠ 0) : v ≠ 0 :=
  fun e => h (by simp [moduleLiftModP, e])

theorem phiHom_surjective (oL : IsOpen (PreimageLevelSubgroup κ J : Set G₁)) (cκ : Continuous κ) {W : Rep.{0} R J} (sm : IsSmoothRep W) :
    Function.Surjective (phiHom (T := T) κ J p oL W).hom := by
  intro φ
  have hc := isGraph_c (R := R) κ J oL
  have sW := isSmoothAlong_c κ J cκ sm
  have oP := isOpen_productLevel_of_preimageLevelSubgroup (T := T) κ J oL
  have hG := isGraph_of_isOpen_subgroup (R := R) (LevelProdTorus (T := T) κ J) oP
  let m : G₁ ⧸ PreimageLevelSubgroup κ J → (G₁ × T) ⧸ LevelProdTorus (T := T) κ J := fun x => (((x.out : G₁), (1 : T)) : (G₁ × T) ⧸ LevelProdTorus (T := T) κ J)
  have fin : (Function.support fun x : G₁ ⧸ PreimageLevelSubgroup κ J => moduleLiftModP p (φ.1 ((x.out : G₁), (1 : T)))).Finite := by
    refine (Set.Finite.preimage (f := m) (fun x _ y _ e => ?_) (hG.finite_supp φ.2)).subset fun x hx => ?_
    · have e' := QuotientGroup.eq.1 e
      rw [Subgroup.mem_prod] at e'
      rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, QuotientGroup.eq]
      simpa using e'.1
    · change φ.1 ((m x).out) ≠ 0
      obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul (LevelProdTorus (T := T) κ J) ((x.out : G₁), (1 : T))
      rw [hl, hG.equivariant φ.2 l.2]
      intro z
      refine moduleLiftModP_ne p hx ?_
      have := congrArg ((U₀ κ J p W).ρ (φP _ l.1)) z
      rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply, map_zero] at this
  let u : G₁ ⧸ PreimageLevelSubgroup κ J →₀ W := Finsupp.ofSupportFinite _ fin
  refine ⟨(⟨ext (PreimageLevelSubgroup κ J) (φc κ J) W u, hc.ext_mem sW u⟩ : indSub (𝔅c (R := R) κ J) W), Subtype.ext (funext fun g => ?_)⟩
  change (Submodule.Quotient.mk (ext (PreimageLevelSubgroup κ J) (φc κ J) W u g.1) : W ⧸ pW p W) = φ.1 g
  set c := ((g.1 : G₁ ⧸ PreimageLevelSubgroup κ J)).out
  have mc : c⁻¹ * g.1 ∈ PreimageLevelSubgroup κ J := out_inv_mul_mem _ _
  have mℓ : (c⁻¹ * g.1, g.2) ∈ LevelProdTorus (T := T) κ J := Subgroup.mem_prod.2 ⟨mc, trivial⟩
  have eg : g = (c, (1 : T)) * (c⁻¹ * g.1, g.2) := by ext <;> simp
  conv_rhs => rw [eg, hG.equivariant φ.2 mℓ, φP_of _ mℓ, ← mk_moduleLiftModP p (φ.1 (c, 1)), U₀_rho_mk]
  rw [ext_apply]
  have hu : u (g.1 : G₁ ⧸ PreimageLevelSubgroup κ J) = moduleLiftModP p (φ.1 (c, 1)) := by
    simp only [u, Finsupp.ofSupportFinite_coe]
    rfl
  rw [hu, map_inv (ψJ κ J), show ψJ κ J ⟨_, mℓ⟩ = φc κ J (c⁻¹ * g.1) from by rw [φc_of κ J mc]; rfl]

section iso
variable {π : Rep.{0} R G₁} {W : Rep.{0} R J}

def repIsoLinearEquiv {H : Type} [Group H] {A B : Rep.{0} R H} (e : A ≅ B) : A ≃ₗ[R] B :=
  LinearEquiv.ofLinearMap e.hom.hom.toLinearMap e.inv.hom.toLinearMap
    (LinearMap.ext fun x => congrArg (fun f : B ⟶ B => f.hom x) e.inv_hom_id)
    (LinearMap.ext fun x => congrArg (fun f : A ⟶ A => f.hom x) e.hom_inv_id)

theorem repIsoLinearEquiv_apply {H : Type} [Group H] {A B : Rep.{0} R H} (e : A ≅ B) (x : A) : repIsoLinearEquiv e x = e.hom.hom x := rfl

theorem modP_inflateFst (oL : IsOpen (PreimageLevelSubgroup κ J : Set G₁)) (cκ : Continuous κ) (sm : IsSmoothRep W) [Module.Free R W]
    (e : π ≅ compactInductionAlong κ J W) : ModP' p (inflateFst (T := T) π) (indP (LevelProdTorus (T := T) κ J) (U₀ κ J p W)) := by
  have := free_compactInductionAlong κ J oL cκ sm
  let eI : inflateFst (T := T) π ≃ₗ[R] inflateFst (T := T) (compactInductionAlong κ J W) :=
    { toFun := fun v => e.hom.hom v
      invFun := fun v => e.inv.hom v
      map_add' := fun a b => map_add e.hom.hom a b
      map_smul' := fun r a => map_smul e.hom.hom r a
      left_inv := fun v => congrArg (fun f : π ⟶ π => f.hom v) e.hom_inv_id
      right_inv := fun v => congrArg (fun f : compactInductionAlong κ J W ⟶ compactInductionAlong κ J W => f.hom v) e.inv_hom_id }
  have : Module.Free R (inflateFst (T := T) (compactInductionAlong κ J W)) := this
  refine ⟨Module.Free.of_equiv eI.symm, mkHom ((phiHom (T := T) κ J p oL W).hom.toLinearMap ∘ₗ eI.toLinearMap)
    fun g v => ?_, ?_, ?_⟩
  · have h1 : eI ((inflateFst (T := T) π).ρ g v) = (inflateFst (T := T) (compactInductionAlong κ J W)).ρ g (eI v) := Rep.hom_comm_apply e.hom g.1 v
    change (phiHom (T := T) κ J p oL W).hom (eI ((inflateFst (T := T) π).ρ g v)) = _
    rw [h1]
    exact Rep.hom_comm_apply (phiHom (T := T) κ J p oL W) g (eI v)
  · intro y
    obtain ⟨x, rfl⟩ := phiHom_surjective κ J p oL cκ sm y
    exact ⟨eI.symm x, congrArg (phiHom (T := T) κ J p oL W).hom (eI.apply_symm_apply x)⟩
  · intro v
    have ex := phiHom_exact (T := T) κ J p oL cκ sm (eI v)
    change (phiHom (T := T) κ J p oL W).hom (eI v) = 0 ↔ _
    rw [ex]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨eI.symm u, ?_⟩
      change p • eI.symm u = v
      rw [← map_nsmul]
      change eI.symm (p • u) = v
      rw [show p • u = eI v from hu, LinearEquiv.symm_apply_apply]
    · rintro ⟨u, rfl⟩
      exact ⟨eI u, by change p • eI u = eI (p • u); rw [map_nsmul]⟩

theorem iso_conj (e : π ≅ compactInductionAlong κ J W) (y : G₁) (v : π) :
    π.ρ y v = e.inv.hom ((compactInductionAlong κ J W).ρ y (e.hom.hom v)) := by
  have h2 : e.inv.hom (e.hom.hom v) = v := congrArg (fun f : π ⟶ π => f.hom v) e.hom_inv_id
  calc π.ρ y v = π.ρ y (e.inv.hom (e.hom.hom v)) := by rw [h2]
    _ = e.inv.hom ((compactInductionAlong κ J W).ρ y (e.hom.hom v)) := (Rep.hom_comm_apply e.inv y _).symm

theorem isSmooth_inflation_of_iso_compactInduction (e : π ≅ compactInductionAlong κ J W) : IsSmoothRep (inflateFst (T := T) π) := fun v => by
  have h := isSmooth_ind_obj₂ (𝔅c (R := R) κ J) W (e.hom.hom v)
  have t : Tendsto (Prod.fst : G₁ × T → G₁) (𝓝 1) (𝓝 1) := continuous_fst.tendsto _
  filter_upwards [t.eventually h] with g hg
  change π.ρ g.1 v = v
  rw [iso_conj κ J e g.1 v]
  have h2 : e.inv.hom (e.hom.hom (v : π)) = v := congrArg (fun f : π ⟶ π => f.hom v) e.hom_inv_id
  exact (congrArg e.inv.hom hg).trans h2

theorem rho_idem_pi (oL : IsOpen (PreimageLevelSubgroup κ J : Set G₁)) (idem : ∀ x, κ (κ x) = κ x) (e : π ≅ compactInductionAlong κ J W) (x : G₁) :
    π.ρ (κ x) = π.ρ x := by
  have hc := isGraph_c (R := R) κ J oL
  have h : (compactInductionAlong κ J W).ρ (κ x) = (compactInductionAlong κ J W).ρ x := rho_idem κ idem (fun f hf g k hk => by
    have mk : k ∈ PreimageLevelSubgroup κ J := by change κ k ∈ J; rw [hk]; exact J.one_mem
    rw [hc.equivariant hf mk, φc_of κ J mk]
    have : (⟨κ k, mk⟩ : J) = 1 := Subtype.ext hk
    rw [this, inv_one, map_one, Module.End.one_apply]) x
  refine LinearMap.ext fun v => ?_
  rw [iso_conj κ J e (κ x) v, iso_conj κ J e x v, h]

end iso

end ArtinAllFieldsProofs.NeatLevelAdelicPowers
