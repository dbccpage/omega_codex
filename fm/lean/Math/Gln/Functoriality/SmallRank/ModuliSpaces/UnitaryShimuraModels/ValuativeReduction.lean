import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ReductionValuativeLifting
open AbS Cl

theorem existsUnique_valuative_lift {Ω : Type} [Field Ω] (𝒪 : ValuationSubring Ω) {X Y : SmallScheme₄} (f : X ⟶ Y) [IsProper f]
    (x : Sp Ω ⟶ X) (t : Sp 𝒪 ⟶ Y) (h : x ≫ f = spm 𝒪.subtype ≫ t) :
    ∃! y : Sp 𝒪 ⟶ X, y ≫ f = t ∧ spm 𝒪.subtype ≫ y = x := by
  have hv : ValuativeCriterion f := by
    have := (IsProper.eq_valuativeCriterion ▸ (inferInstance : IsProper f) :
      (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) f)
    exact this.1.1.1
  let S : ValuativeCommSq f := ⟨𝒪, Ω, x, t, ⟨h⟩⟩
  obtain ⟨u⟩ := hv S
  refine ⟨u.default.l, ⟨u.default.fac_right, u.default.fac_left⟩, fun y hy => ?_⟩
  have := u.uniq ⟨y, hy.2, hy.1⟩
  exact congrArg CommSq.LiftStruct.l this

theorem exists_affine {T : Type} [CommRing T] [IsLocalRing T] {X : SmallScheme₄} (x : Sp T ⟶ X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ ⊤ ≤ x ⁻¹ᵁ U := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := x.base (closedPoint T)) (U := ⊤) trivial
  refine ⟨U, hU, fun q _ => ?_⟩
  have hs : q ⤳ closedPoint T := specializes_closedPoint q
  exact (hs.map x.continuous).mem_open U.2 hx

theorem isBaseChange_iso_comp {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'} {g : ℕ} {X : AbS R g} {X' X'' : AbS R' g}
    {gA : X'.A ⟶ X.A} (hb : IsBC φ X X' gA) (e : Hom X'' X') (he : IsIso (Hom.m e)) :
    IsBC φ X X'' (Hom.m e ≫ gA) := by
  have := hb.comp (ShimuraModelExistence.isBaseChange_id_of_isIso e he)
  simpa using this

end ReductionValuativeLifting
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ReductionValuativeLifting
open AbS Cl

theorem specMap_algebraMap_field_self {K : Type} [Field K] : spm (algebraMap K K) = 𝟙 _ := by
  rw [Algebra.algebraMap_self]; exact specMap_id₁₀

theorem exists_specialisation_addMonoidHom {Ω : Type} [Field Ω] (𝒪 : ValuationSubring Ω) {O : Type} [CommRing O] (ι : O →+* 𝒪) {g : ℕ}
    (X : AbS O g) (XΩ : AbS Ω g) (W : AbS (ResidueField 𝒪) g) (gX : XΩ.A ⟶ X.A) (gW : W.A ⟶ X.A)
    (φ : O →+* Ω) (hφ : 𝒪.subtype.comp ι = φ) (hX : IsBC φ X XΩ gX) (hW : IsBC ((residue 𝒪).comp ι) X W gW) :
    ∃ f : XΩ.P Ω →+ W.P (ResidueField 𝒪), ∀ x, ∃ z : Sp 𝒪 ⟶ X.A, z ≫ X.f = spm ι ∧
      spm 𝒪.subtype ≫ z = x.1 ≫ gX ∧ spm (residue 𝒪) ≫ z = (f x).1 ≫ gW := by
  have := X.bundle.proper
  subst hφ
  let t : Sp 𝒪 ⟶ Sp O := spm ι
  let res1 : X.Pt t →+ X.Pt (spm 𝒪.subtype ≫ t) := Pt.res X (spm 𝒪.subtype) rfl
  have bij : Function.Bijective res1 := by
    constructor
    · intro a b hab
      have h1 : spm 𝒪.subtype ≫ a.1 = spm 𝒪.subtype ≫ b.1 := congrArg Subtype.val hab
      have hu := (existsUnique_valuative_lift 𝒪 X.f (spm 𝒪.subtype ≫ a.1) t (by rw [Category.assoc, a.2])).unique
        ⟨a.2, rfl⟩ ⟨b.2, h1.symm⟩
      exact Subtype.ext hu
    · intro b
      obtain ⟨a, ⟨h1, h2⟩, -⟩ := existsUnique_valuative_lift 𝒪 X.f b.1 t b.2
      exact ⟨⟨a, h1⟩, Subtype.ext h2⟩
  let e1 := AddEquiv.ofBijective res1 bij
  let a : XΩ.P Ω →+ X.Pt (spm 𝒪.subtype ≫ t) :=
    (Pt.res X (𝟙 _) (by rw [Category.id_comp, specMap_algebraMap_field_self, Category.id_comp, AbS.specMap_comp₂₈])).comp
      (UnitaryAlgebraSetting.toB hX (spm (algebraMap Ω Ω)))
  let b : X.Pt t →+ X.Pt (spm (residue 𝒪) ≫ t) := Pt.res X (spm (residue 𝒪)) rfl
  obtain ⟨d, hd⟩ := bcPt_holds _ _ ((residue 𝒪).comp ι) g X W gW hW _ (spm (algebraMap (ResidueField 𝒪) (ResidueField 𝒪)))
  let cst : X.Pt (spm (residue 𝒪) ≫ t) →+ X.Pt (spm (algebraMap (ResidueField 𝒪) (ResidueField 𝒪)) ≫ spm ((residue 𝒪).comp ι)) :=
    Pt.res X (𝟙 _) (by rw [Category.id_comp, specMap_algebraMap_field_self, Category.id_comp, AbS.specMap_comp₂₈])
  refine ⟨(d.symm.toAddMonoidHom.comp cst).comp (b.comp (e1.symm.toAddMonoidHom.comp a)), fun x => ?_⟩
  refine ⟨(e1.symm (a x)).1, (e1.symm (a x)).2, ?_, ?_⟩
  · have : res1 (e1.symm (a x)) = a x := e1.apply_symm_apply (a x)
    have h2 := congrArg Subtype.val this
    refine h2.trans ?_
    show 𝟙 _ ≫ x.1 ≫ gX = _
    rw [Category.id_comp]
  · have h3 := hd (d.symm (cst (b (e1.symm (a x)))))
    rw [AddEquiv.apply_symm_apply] at h3
    refine Eq.trans ?_ h3
    show _ = 𝟙 _ ≫ _
    rw [Category.id_comp]
    rfl

variable {c : Ctx}

@[reducible] def modelOfBaseChange (B : c.B) (p : c.P) (u : PObj c.D c.t B.O) (va : Scheme.Modules.ClosedImmersionBySections u.L u.X.f)
    (kott : KottwitzCondition₂ c.D B.s₀ u.X u.i) (gA : p.X.A ⟶ u.X.A) (bc : IsBC B.O.subtype u.X p.X gA)
    (lin : ∀ b, Hom.m (End.h (p.i b)) ≫ gA = gA ≫ Hom.m (End.h (u.i b)))
    (pol : LocallyIsomorphicOnBase p.X (pb gA u.L) (tp p.L c.t)) (v : PObj c.D c.t c.κ) (gv : v.X.A ⟶ u.X.A)
    (bcv : u.IsPolarisedObjectBaseChange ((residue c.𝒪).comp B.inc) v gv) : c.M B p :=
  have E := exists_specialisation_addMonoidHom c.𝒪 B.inc u.X p.X v.X gA gv B.O.subtype (RingHom.ext B.inc_val) bc bcv.1
  { u := u, va := va, kott := kott, gA := gA, bc := bc, lin := lin, pol := pol, v := v, gv := gv, bcv := bcv
    sp := (Classical.choose E).comp p.μ.η
    specialisation_spec := fun y => Classical.choose_spec E (p.μ.η y) }

theorem specialisation_unique {B : c.B} {p : c.P} (M : c.M B p) (y : c.D.V) (z : Sp c.𝒪 ⟶ M.u.X.A) (hz : z ≫ M.u.X.f = spm B.inc)
    (h1 : spm c.𝒪.subtype ≫ z = (p.μ.η y).1 ≫ M.gA) (x : M.v.X.P c.κ) (h2 : spm (residue c.𝒪) ≫ z = x.1 ≫ M.gv) :
    M.sp y = x := by
  obtain ⟨z', a, b, e⟩ := M.specialisation_spec y
  have := M.u.X.bundle.proper
  have hu := (existsUnique_valuative_lift c.𝒪 M.u.X.f _ (spm B.inc) (by rw [Category.assoc, hz])).unique
    (y₁ := z) (y₂ := z') ⟨hz, rfl⟩ ⟨a, b.trans h1.symm⟩
  subst hu
  exact UnitaryAlgebraSetting.pt_ext M.bcv.1 (e.symm.trans h2)

end ReductionValuativeLifting
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ReductionValuativeLifting
open AbS Cl
variable {c : Ctx} (h : ProjectiveModelSetting c)

abbrev ιR : h.R →+* c.Ω := c.𝒪.subtype.comp h.r

theorem ιR_inj : Function.Injective (ιR h) := Subtype.val_injective.comp h.inj

theorem ιR_mem (a : h.R) : ιR h a ∈ c.𝒪 := (h.r a).2

theorem not_unit_ϖ {ϖ : h.R} (hϖ : Irreducible ϖ) {x : c.Ω} (hx : x ∈ c.𝒪) (e : ιR h ϖ * x = 1) : False := by
  have : IsUnit (h.r ϖ) := IsUnit.of_mul_eq_one (⟨x, hx⟩ : c.𝒪) (Subtype.ext e)
  exact hϖ.not_isUnit (isUnit_of_map_unit h.r _ this)

theorem arch {ϖ : h.R} (hϖ : Irreducible ϖ) {y : c.Ω} (hy : y ∈ c.𝒪) (h0 : y ≠ 0) :
    ∃ n : ℕ, ∀ d ∈ c.𝒪, y ≠ ιR h ϖ ^ n * d := by
  have hal : IsAlgebraic (ιR h).range y := h.alg y
  obtain ⟨t, ht, r, hr, e⟩ := hal.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero h0)
  have key : ∀ t ∈ Algebra.adjoin (ιR h).range {y}, t ∈ c.𝒪 := fun t ht => by
    induction ht using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact hy
    | algebraMap x => obtain ⟨a, ha⟩ := x.2; rw [show algebraMap _ c.Ω x = x.1 from rfl, ← ha]; exact ιR_mem h a
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have ht' := key t ht
  obtain ⟨a, ha⟩ := r.2
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hr; apply Subtype.ext; rw [← ha]; simp
  obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
  refine ⟨m + 1, fun d hd ey => ?_⟩
  have e2 : ιR h a = y * t := by rw [ha]; exact e.symm
  rw [hu, ey, map_mul, map_pow] at e2
  have hne : ιR h ϖ ^ m ≠ 0 := pow_ne_zero _ (fun h0' => hϖ.ne_zero (ιR_inj h (by rw [h0', map_zero])))
  have e3 : ιR h u = ιR h ϖ * (d * t) := by
    apply mul_right_cancel₀ hne
    rw [mul_comm _ (ιR h ϖ ^ m)] at e2
    rw [mul_comm, e2, pow_succ]; ring
  have hui : ιR h (↑u⁻¹ : h.R) * ιR h u = 1 := by rw [← map_mul]; simp
  refine not_unit_ϖ h hϖ (x := ιR h (↑u⁻¹ : h.R) * (d * t))
    (mul_mem (ιR_mem h _) (mul_mem hd ht')) ?_
  rw [e3] at hui
  rw [← hui]; ring

theorem fixed_all (σ : c.Ω ≃+* c.Ω) (hσ : ∀ x, σ x ∈ c.𝒪 ↔ x ∈ c.𝒪) {ϖ : h.R} (hϖ : Irreducible ϖ)
    (h1 : σ (ιR h ϖ) = ιR h ϖ) (h2 : ∀ a : 𝓞 c.k, σ (ιR h (h.s₀ a)) = ιR h (h.s₀ a)) (x : h.R) :
    σ (ιR h x) = ιR h x := by
  have step : ∀ (n : ℕ) (a : h.R), ∃ a' b : h.R, σ (ιR h a') = ιR h a' ∧ a = a' + ϖ ^ n * b := by
    intro n
    induction n with
    | zero => exact fun a => ⟨0, a, by simp, by simp⟩
    | succ n ih =>
      intro a
      obtain ⟨a', b, ha', e⟩ := ih a
      obtain ⟨q, hq⟩ := h.res b
      have hm : b - h.s₀ q ∈ Ideal.span {ϖ} := by
        rwa [← hϖ.maximalIdeal_eq]
      obtain ⟨b', hb'⟩ := Ideal.mem_span_singleton'.1 hm
      refine ⟨a' + ϖ ^ n * h.s₀ q, b', ?_, ?_⟩
      · simp only [map_add, map_mul, map_pow] at ha' ⊢
        rw [ha']; simp only [h1]
        have := h2 q
        rw [this]
      · rw [e, pow_succ]
        have : b = h.s₀ q + b' * ϖ := by rw [hb']; ring
        rw [this]; ring
  by_contra hne
  have hy : σ (ιR h x) - ιR h x ∈ c.𝒪 := sub_mem ((hσ _).2 (ιR_mem h x)) (ιR_mem h x)
  obtain ⟨n, hn⟩ := arch h hϖ hy (sub_ne_zero.2 hne)
  obtain ⟨a', b, ha', e⟩ := step n x
  refine hn (σ (ιR h b) - ιR h b) (sub_mem ((hσ _).2 (ιR_mem h b)) (ιR_mem h b)) ?_
  rw [e]
  simp only [map_add, map_mul, map_pow, ha', h1]
  ring

theorem fixed_R : ∃ F : Finset c.Ω, ∀ σ : c.Ω ≃+* c.Ω, (∀ x, σ x ∈ c.𝒪 ↔ x ∈ c.𝒪) → (∀ x ∈ F, σ x = x) →
    ∀ x, σ (ιR h x) = ιR h x := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible h.R
  obtain ⟨G, hG⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ (𝓞 c.k)).FG)
  classical
  refine ⟨insert (ιR h ϖ) (G.image fun a => ιR h (h.s₀ a)), fun σ hσ hF x => ?_⟩
  refine fixed_all h σ hσ hϖ (hF _ (Finset.mem_insert_self _ _)) (fun a => ?_) x
  have ha : a ∈ Submodule.span ℤ (G : Set (𝓞 c.k)) := by rw [hG]; trivial
  induction ha using Submodule.span_induction with
  | mem x hx => exact hF _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul n x _ hx => simp only [zsmul_eq_mul, map_mul, map_intCast, hx]

def dbR : c.B :=
  have e : h.R ≃+* (ιR h).range := RingEquiv.ofBijective (ιR h).rangeRestrict
    ⟨fun a b e => ιR_inj h (congrArg (fun z : (ιR h).range => z.1) e), (ιR h).rangeRestrict_surjective⟩
  have hd : IsDiscreteValuationRing (ιR h).range := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  have hmem : ∀ x : (ιR h).range, (x : c.Ω) ∈ c.𝒪 := fun x => by
    obtain ⟨a, ha⟩ := x.2; rw [← ha]; exact ιR_mem h a
  let inc : (ιR h).range →+* c.𝒪 := (ιR h).range.subtype.codRestrict c.𝒪 hmem
  have hloc : IsLocalHom inc := ⟨fun x hx => by
    obtain ⟨a, rfl⟩ := (ιR h).rangeRestrict_surjective x
    have e1 : inc ((ιR h).rangeRestrict a) = h.r a := Subtype.ext rfl
    rw [e1] at hx
    exact (isUnit_of_map_unit h.r _ hx).map (ιR h).rangeRestrict⟩
  { O := (ιR h).range
    dvr := hd
    inc := inc
    inc_val := fun _ => rfl
    loc := hloc
    alg := h.alg
    s₀ := (ιR h).rangeRestrict.comp h.s₀
    s_eq := by
      rw [← h.hs]; ext a; rfl
    fin := by
      obtain ⟨F, hF⟩ := fixed_R h
      refine ⟨F, fun σ hσ _ hx x hxO => ?_⟩
      obtain ⟨a, ha⟩ := hxO
      rw [← ha]
      exact hF σ hσ hx a }

theorem mem_of_mul_eq_of_mem_valuationSubring (B : c.B) {x a b : c.Ω} (hx : x ∈ c.𝒪) (ha : a ∈ B.O) (hb : b ∈ B.O) (h0 : b ≠ 0) (e : x * b = a) :
    x ∈ B.O := by
  by_cases ha0 : a = 0
  · have : x = 0 := by rw [ha0] at e; exact (mul_eq_zero.1 e).resolve_right h0
    rw [this]; exact zero_mem _
  obtain ⟨d, hd⟩ := ValuationRing.cond (⟨a, ha⟩ : B.O) ⟨b, hb⟩
  rcases hd with hd | hd
  · have e1 : a * d.1 = b := congrArg Subtype.val hd
    have e2 : x * d.1 = 1 := by
      apply mul_left_cancel₀ ha0
      have : a * (x * d.1) = x * (a * d.1) := by ring
      rw [this, e1, e, mul_one]
    have hu : IsUnit (B.inc d) := IsUnit.of_mul_eq_one (⟨x, hx⟩ : c.𝒪) (Subtype.ext (by
      rw [MulMemClass.coe_mul, B.inc_val]; rw [mul_comm]; exact e2))
    obtain ⟨u, hu⟩ := isUnit_of_map_unit B.inc _ hu
    have e3 : x = ((u⁻¹ : (B.O)ˣ) : B.O).1 := by
      have : ((u⁻¹ : (B.O)ˣ) : B.O).1 * d.1 = 1 := by
        rw [← hu, ← MulMemClass.coe_mul]; simp
      exact (mul_right_cancel₀ (right_ne_zero_of_mul_eq_one this) (e2.trans this.symm))
    rw [e3]; exact Subtype.property _
  · have e1 : b * d.1 = a := congrArg Subtype.val hd
    have : x = d.1 := mul_right_cancel₀ h0 (by rw [e, ← e1, mul_comm])
    rw [this]; exact d.2

end ReductionValuativeLifting
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ReductionValuativeLifting
open AbS Cl
variable {c : Ctx} (h : ProjectiveModelSetting c)

theorem comp_r_eq {A : Type} [CommRing A] {ψ : A →+* c.𝒪} {ρ : h.R →+* A} (e : spm ψ ≫ spm ρ = spm h.r) :
    ψ.comp ρ = h.r := by
  rw [← AbS.specMap_comp₂₈] at e
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)

theorem exists_over (hDB : ModelUniquenessDescent) {Y : SmallScheme₄} (f : Y ⟶ Sp h.R) [LocallyOfFiniteType f] (y : Sp c.𝒪 ⟶ Y)
    (hy : y ≫ f = spm h.r) : ∃ (B : c.B) (r₀ : h.R →+* B.O) (y₀ : Sp B.O ⟶ Y), B.IsStrictlyHenselianSubring ∧ B.inc.comp r₀ = h.r ∧
      y₀ ≫ f = spm r₀ ∧ spm B.inc ≫ y₀ = y := by
  obtain ⟨U, hU, hyU⟩ := exists_affine y
  set ρ := ((Scheme.ΓSpecIso (.of h.R)).inv ≫ f.appLE ⊤ U le_top).hom with hρ
  have hf : hU.fromSpec ≫ f = spm ρ := ShimuraModelExistence.fromSpec_f f hU
  have H : Set.range y ⊆ Set.range hU.fromSpec := by
    rw [IsAffineOpen.range_fromSpec]; rintro _ ⟨p, rfl⟩; exact hyU (show p ∈ (⊤ : (Sp c.𝒪).Opens) from trivial)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Γ(Y, U) →+* c.𝒪, y = spm ψ ≫ hU.fromSpec :=
    ⟨(Spec.preimage (IsOpenImmersion.lift hU.fromSpec y H)).hom, (IsOpenImmersion.lift_fac hU.fromSpec y H).symm.trans (by
      congr 1; exact (Spec.map_preimage _).symm)⟩
  have hψρ : ψ.comp ρ = h.r := comp_r_eq h (by rw [← hf, ← Category.assoc, ← hψ, hy])
  have hft : ρ.FiniteType := by
    have h1 : (f.appLE ⊤ U le_top).hom.FiniteType :=
      Scheme.Hom.finiteType_appLE f (isAffineOpen_top _) hU le_top
    have h2 : (Scheme.ΓSpecIso (.of h.R)).inv.hom.FiniteType :=
      RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of h.R)).inv).2
    exact h1.comp h2
  let _ := ρ.toAlgebra
  have hfa : Algebra.FiniteType h.R Γ(Y, U) := hft
  obtain ⟨G, hG⟩ := hfa.out
  classical
  obtain ⟨B, hSH, hle, -, hfr⟩ := (hDB c).1 (dbR h) (dbR h) (G.image fun a => (ψ a : c.Ω))
  have key : ∀ a ∈ G, (ψ a : c.Ω) ∈ B.O := fun a ha => by
    obtain ⟨x, hx, b, hb, h0, e⟩ := hfr _ (Finset.mem_image_of_mem _ ha)
    exact mem_of_mul_eq_of_mem_valuationSubring B (ψ a).2 hx hb h0 e
  have all : ∀ a, (ψ a : c.Ω) ∈ B.O := fun a => by
    have ha : a ∈ Algebra.adjoin h.R (G : Set Γ(Y, U)) := by rw [hG]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact key x hx
    | algebraMap x =>
      have : ψ (algebraMap h.R _ x) = h.r x := RingHom.congr_fun hψρ x
      rw [this]
      exact hle ⟨x, rfl⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let ψ' : Γ(Y, U) →+* B.O := (c.𝒪.subtype.comp ψ).codRestrict B.O all
  have hinc : B.inc.comp ψ' = ψ := RingHom.ext fun a => Subtype.ext (B.inc_val _)
  refine ⟨B, ψ'.comp ρ, spm ψ' ≫ hU.fromSpec, hSH, ?_, ?_, ?_⟩
  · rw [← RingHom.comp_assoc, hinc, hψρ]
  · rw [Category.assoc, hf]; exact (AbS.specMap_comp₂₈ ρ ψ').symm
  · rw [hψ, ← Category.assoc, ← AbS.specMap_comp₂₈, hinc]

end ReductionValuativeLifting
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ReductionValuativeLifting
open AbS Cl
structure Hy : Prop where
  ob : ModuliObjectBaseChange
  sh : ShEx
  lv : LevelStructureCalculus
  ent : Entry
  rc : RelCalc
  db : ModelUniquenessDescent
  sl : SpecialPointIsReduction
  cl : FlatClosureGenericFibre
variable {c : Ctx} (h : ProjectiveModelSetting c)

theorem s_w {x : 𝓞 c.k} (hx : x ∈ c.w.asIdeal) : c.s x ∈ maximalIdeal c.𝒪 := c.ov x hx

theorem unit_of_not_w {x : 𝓞 c.k} (hx : x ∉ c.w.asIdeal) : IsUnit (c.s x) := by
  obtain ⟨a, ha⟩ := c.w.isMaximal.exists_inv hx
  obtain ⟨b, hb, e⟩ := ha
  by_contra hu
  have h1 : c.s x ∈ maximalIdeal c.𝒪 := hu
  have h2 := s_w hb
  have : (1 : c.𝒪) ∈ maximalIdeal c.𝒪 := by
    have e' : c.s (a * x + b) = 1 := by rw [e, map_one]
    rw [← e', map_add, map_mul]
    exact add_mem (Ideal.mul_mem_left _ _ h1) h2
  exact (maximalIdeal.isMaximal c.𝒪).ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem unit_nat {n : ℕ} (hn : ¬ c.l.p ∣ n) : IsUnit ((n : ℕ) : c.𝒪) := by
  have hc : IsCoprime (n : ℤ) (c.l.p : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd c.l.prime).2 hn).symm
  obtain ⟨a, b, e⟩ := hc
  have : (n : 𝓞 c.k) ∉ c.w.asIdeal := fun hm => by
    have h1 : (1 : 𝓞 c.k) ∈ c.w.asIdeal := by
      have e' : (1 : 𝓞 c.k) = (a : 𝓞 c.k) * n + (b : 𝓞 c.k) * c.l.p := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 c.k) e.symm
      rw [e']
      exact add_mem (Ideal.mul_mem_left _ _ hm) (Ideal.mul_mem_left _ _ c.l.p_mem)
    exact c.w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  simpa using unit_of_not_w this

include h in
theorem unit_R {x : h.R} (hx : IsUnit (h.r x)) : IsUnit x := isUnit_of_map_unit h.r _ hx

theorem ok : h.i.Ok h.s₀ := by
  refine ⟨unit_R h ?_, unit_R h ?_, unit_R h ?_⟩
  · rw [map_natCast]; exact unit_nat h.good.1
  · rw [map_natCast]; exact unit_nat h.good.2.1
  · have : h.r (h.s₀ c.D.dis) = c.s c.D.dis := RingHom.congr_fun h.hs _
    rw [this]; exact unit_of_not_w c.l.dis_notMem

theorem s_eq' : (ιR h).comp h.s₀ = c.𝒪.subtype.comp c.s := by
  rw [RingHom.comp_assoc, h.hs]

theorem isUnit_subtype_comp_discriminant : IsUnit ((c.𝒪.subtype.comp c.s) c.D.dis) := (unit_of_not_w c.l.dis_notMem).map c.𝒪.subtype

theorem specMap_iota_eq_comp : spm (ιR h) = spm c.𝒪.subtype ≫ spm h.r := AbS.specMap_comp₂₈ _ _

instance : IsProper h.S.f := h.proper
instance : Mono h.S.c := by have := h.S.cl; infer_instance

theorem red_ex (H : Hy) (p : c.P) : ∃ (u : NaiveModuliObject₂ h.i c.Ω) (y : Sp c.𝒪 ⟶ h.S.X), IsImageAtLevel₂ h.i p u ∧ y ≫ h.S.f = spm h.r ∧
    spm c.𝒪.subtype ≫ y ≫ h.S.c = h.S.pt (c.𝒪.subtype.comp h.r) u := by
  obtain ⟨u, hu⟩ := H.ent c.k c.D c.Ω _ h.i p
  have hadm : u.Adm (c.𝒪.subtype.comp c.s) := ((H.lv c.k c.D c.Ω _ h.i (isUnit_subtype_comp_discriminant)).1 u).2 ⟨p, hu⟩
  rw [← s_eq' h] at hadm
  obtain ⟨x, hx⟩ := (h.S.adm (ιR h) u (ιR_inj h)).2 hadm
  obtain ⟨y, ⟨h1, h2⟩, -⟩ := existsUnique_valuative_lift c.𝒪 h.S.f x (spm h.r) (by
    rw [Sh.f, ← Category.assoc, hx, h.S.pt_over]; exact specMap_iota_eq_comp h)
  exact ⟨u, y, hu, h1, by rw [← Category.assoc, h2]; exact hx⟩

theorem red_uniq (H : Hy) {p : c.P} {u u' : NaiveModuliObject₂ h.i c.Ω} {y y' : Sp c.𝒪 ⟶ h.S.X} (l : IsImageAtLevel₂ h.i p u) (l' : IsImageAtLevel₂ h.i p u')
    (a : y ≫ h.S.f = spm h.r) (a' : y' ≫ h.S.f = spm h.r) (b : spm c.𝒪.subtype ≫ y ≫ h.S.c = h.S.pt (ιR h) u)
    (b' : spm c.𝒪.subtype ≫ y' ≫ h.S.c = h.S.pt (ιR h) u') : y = y' := by
  have hiso : u.Iso u' := ((H.lv c.k c.D c.Ω _ h.i isUnit_subtype_comp_discriminant).2.2 p p u u' l l').2
    ⟨1, one_mem _, (H.rc c.k c.D c.Ω _).1 p⟩
  have e := (h.S.pt_iff (ιR h) u u').2 hiso
  rw [← b, ← b', ← Category.assoc, ← Category.assoc] at e
  have e' := (cancel_mono h.S.c).1 e
  exact (existsUnique_valuative_lift c.𝒪 h.S.f (spm c.𝒪.subtype ≫ y) (spm h.r) (by rw [Category.assoc, a])).unique ⟨a, rfl⟩ ⟨a', e'.symm⟩

theorem red_uniq' (H : Hy) (p : c.P) (z z' : Sp c.κ ⟶ h.S.X) (a : h.Red p z) (b : h.Red p z') : z = z' := by
  obtain ⟨u, y, l, h1, h2, rfl⟩ := a
  obtain ⟨u', y', l', h1', h2', rfl⟩ := b
  rw [red_uniq h H l l' h1 h1' h2 h2']

theorem red_of_y (H : Hy) (z : Sp c.κ ⟶ h.S.X) (y : Sp c.𝒪 ⟶ h.S.X) (a : y ≫ h.S.f = spm h.r)
    (b : spm (residue c.𝒪) ≫ y = z) : ∃ p, h.Red p z := by
  obtain ⟨u, hu⟩ := h.S.pt_surj (ιR h) ((spm c.𝒪.subtype ≫ y) ≫ h.S.c) (by
    rw [Category.assoc, Category.assoc]
    have := a
    rw [Sh.f] at this
    rw [this]; exact (specMap_iota_eq_comp h).symm)
  have hadm : u.Adm ((ιR h).comp h.s₀) := (h.S.adm (ιR h) u (ιR_inj h)).1 ⟨_, hu.symm⟩
  rw [s_eq' h] at hadm
  obtain ⟨p, hp⟩ := ((H.lv c.k c.D c.Ω _ h.i (isUnit_subtype_comp_discriminant)).1 u).1 hadm
  exact ⟨p, u, y, hp, a, by rw [← Category.assoc]; exact hu.symm, b⟩

theorem red_surj (H : Hy) (z : Sp c.κ ⟶ h.S.X) (hz : z ≫ h.S.f = spm ((residue _).comp h.r)) : ∃ p, h.Red p z := by
  have hfl : Flat h.S.f := h.S.flat
  obtain ⟨y, hy, hy0⟩ := ((H.cl h.R (FractionRing h.R)).2 h.S.X _ h.S.f (pullback.snd h.S.f (spm (algebraMap h.R (FractionRing h.R))))
    (pullback.fst h.S.f (spm (algebraMap h.R (FractionRing h.R))))
    (IsPullback.of_hasPullback h.S.f (spm (algebraMap h.R (FractionRing h.R))))).2.1 (z.base (closedPoint _))
  let _ : Algebra h.R c.Ω := (ιR h).toAlgebra
  have : FaithfulSMul h.R c.Ω := (faithfulSMul_iff_algebraMap_injective h.R c.Ω).2 (ιR_inj h)
  have : Algebra.IsAlgebraic h.R c.Ω := ⟨fun x => (h.alg x).of_ringHom_of_comp_eq (ιR h).rangeRestrict (RingHom.id c.Ω)
    (ιR h).rangeRestrict_surjective Function.injective_id rfl⟩
  obtain ⟨y₁, h1, h2⟩ := H.sl h.R c.Ω c.𝒪 h.r rfl h.S.X h.S.f z hz ⟨y, hy, hy0⟩
  exact red_of_y h H z y₁ h1 h2

theorem over_ex (H : Hy) (p : c.P) : ∃ (B : c.B) (y : _), B.IsStrictlyHenselianSubring ∧ h.Over B p y := by
  obtain ⟨u, y, l, a, b⟩ := red_ex h H p
  obtain ⟨B, r₀, y₀, hSH, e, e1, e2⟩ := exists_over h H.db h.S.f y a
  refine ⟨B, y₀, hSH, u, r₀, l, e, e1, ?_⟩
  rw [← b, ← e2]
  have : spm B.O.subtype = spm c.𝒪.subtype ≫ spm B.inc := by
    rw [← AbS.specMap_comp₂₈]; congr 1; exact (RingHom.ext B.inc_val).symm
  rw [this]; simp only [Category.assoc]

theorem red_of_over {B : c.B} {p : c.P} {y : _} (o : h.Over B p y) : h.Red p (spm ((residue _).comp B.inc) ≫ y) := by
  obtain ⟨u, r₀, l, e, e1, e2⟩ := o
  refine ⟨u, spm B.inc ≫ y, l, ?_, ?_, ?_⟩
  · rw [Category.assoc, e1, ← AbS.specMap_comp₂₈, e]
  · rw [← e2]
    have : spm B.O.subtype = spm c.𝒪.subtype ≫ spm B.inc := by
      rw [← AbS.specMap_comp₂₈]; congr 1; exact (RingHom.ext B.inc_val).symm
    rw [this]; simp only [Category.assoc]
  · rw [AbS.specMap_comp₂₈]; simp only [Category.assoc]

end ReductionValuativeLifting
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ReductionValuativeLifting
open AbS Cl

section liso
variable {T T' : Type} [CommRing T] [CommRing T'] {g : ℕ}
theorem lIso_pb_of_lIso {X : AbS T g} {X' : AbS T' g} (m : X'.A ⟶ X.A) (φ : Sp T' ⟶ Sp T) (w : m ≫ X.f = X'.f ≫ φ)
    {M N : X.A.Modules} (h : LocallyIsomorphicOnBase X M N) : LocallyIsomorphicOnBase X' (pb m M) (pb m N) :=
  Polarisation.LocIsoOnBase.pullback_of_comp_eq X'.f m φ w h
theorem lIso_transitive {X : AbS T g} {M N P : X.A.Modules} (h : LocallyIsomorphicOnBase X M N) (h' : LocallyIsomorphicOnBase X N P) : LocallyIsomorphicOnBase X M P :=
  (Polarisation.LocIsoOnBase.equivalence X.f).trans h h'
theorem lIso_symmetric {X : AbS T g} {M N : X.A.Modules} (h : LocallyIsomorphicOnBase X M N) : LocallyIsomorphicOnBase X N M :=
  (Polarisation.LocIsoOnBase.equivalence X.f).symm h
theorem pullback_pullback_iso {A B C : SmallScheme₄} (a : A ⟶ B) (b : B ⟶ C) (e : A ⟶ C) (he : a ≫ b = e) {M : C.Modules} (hM : Inv M) :
    Nonempty (pb a (pb b M) ≅ pb e M) := by
  subst he
  exact cl_eq.1 (by
    rw [cl_pullback₂ a (invertible_pullback b hM) (invertible_pullback a (invertible_pullback b hM)), cl_pullback₂ b hM (invertible_pullback b hM),
      cl_pullback₂ (a ≫ b) hM (invertible_pullback _ hM), picPullback_comp])
theorem lIso_of_nonempty_iso {X : AbS T g} {M N : X.A.Modules} (h : Nonempty (M ≅ N)) : LocallyIsomorphicOnBase X M N := locIso_of_iso _ h
end liso

variable {c : Ctx} (h : ProjectiveModelSetting c)

abbrev toP {T : Type} [CommRing T] (u : NaiveModuliObject₂ h.i T) (hk : KEq u.X u.u.pol c.t) : PObj c.D c.t T :=
  ⟨u.X, u.ι, u.u.pol, u.u.pol_isInvertible, hk, u.nrm, u.ros⟩

theorem kEq_pol_ct_of_kEq_pol {T : Type} [CommRing T] {u : NaiveModuliObject₂ h.i T} (hk : KEq u.X u.u.pol h.i.t) : KEq u.X u.u.pol c.t := by
  have e := h.ht
  exact e ▸ hk

structure Can (B : c.B) (p : c.P) : Type 1 where
  v : NaiveModuliObject₂ h.i B.O
  w : NaiveModuliObject₂ h.i c.κ
  gw : w.X.A ⟶ v.X.A
  r₀ : h.R →+* B.O
  hk : KEq v.X v.u.pol c.t
  hkw : KEq w.X w.u.pol c.t
  kott : KottwitzCondition₂ c.D B.s₀ v.X v.ι
  gA : p.X.A ⟶ v.X.A
  bc : IsBC B.O.subtype v.X p.X gA
  lin : ∀ b, Hom.m (End.h (p.i b)) ≫ gA = gA ≫ Hom.m (End.h (v.ι b))
  pol : LocallyIsomorphicOnBase p.X (pb gA v.u.pol) (tp p.L c.t)
  bcw : v.IsNaiveObjectBaseChange₂ ((residue c.𝒪).comp B.inc) w gw
  pP : ∀ j, (p.μ.η ((h.i.n : ℚ)⁻¹ • c.D.e j)).1 ≫ gA = spm B.O.subtype ≫ (v.u.P j).1
  pQ : ∀ s, (p.μ.η (h.i.x s)).1 ≫ gA = spm B.O.subtype ≫ (v.Q s).1

theorem specMap_subtype_eq_comp (B : c.B) : spm B.O.subtype = spm c.𝒪.subtype ≫ spm B.inc := by
  rw [← AbS.specMap_comp₂₈]; congr 1; exact (RingHom.ext B.inc_val).symm

theorem inc_inj (B : c.B) : Function.Injective B.inc := fun a b e =>
  Subtype.ext (by rw [← B.inc_val a, ← B.inc_val b, e])

variable {h}
namespace Can
variable {B : c.B} {p : c.P} (C : Can h B p)

@[reducible] def M : c.M B p :=
  modelOfBaseChange B p (toP h C.v C.hk) C.v.u.pol_veryAmple C.kott C.gA C.bc C.lin C.pol (toP h C.w C.hkw) C.gw
    ⟨C.bcw.1, C.bcw.2.1, lIso_of_nonempty_iso C.bcw.2.2.1⟩

theorem specialization_point_eq (y : c.D.V) (x : Sp B.O ⟶ C.v.X.A) (hx : x ≫ C.v.X.f = 𝟙 _) (hy : (p.μ.η y).1 ≫ C.gA = spm B.O.subtype ≫ x)
    (x' : Sp c.κ ⟶ C.w.X.A) (hx' : x' ≫ C.w.X.f = 𝟙 _) (e : x' ≫ C.gw = spm ((residue c.𝒪).comp B.inc) ≫ x) :
    (C.M.sp y).1 = x' := by
  have := specialisation_unique C.M y (spm B.inc ≫ x) (by
      show (spm B.inc ≫ x) ≫ C.v.X.f = _
      rw [Category.assoc, hx, Category.comp_id])
    (by
      show _ = _ ≫ C.gA
      rw [hy, specMap_subtype_eq_comp, Category.assoc]) ⟨x', by rw [specMap_algebraMap_field_self]; exact hx'⟩ (by
      show _ = x' ≫ C.gw
      rw [e, AbS.specMap_comp₂₈, Category.assoc])
  exact congrArg Subtype.val this

theorem specialization_levelPoint (j) : (C.M.sp ((h.i.n : ℚ)⁻¹ • c.D.e j)).1 = (C.w.u.P j).1 :=
  C.specialization_point_eq _ _ (C.v.u.P j).2 (C.pP j) _ (C.w.u.P j).2 (C.bcw.2.2.2.1 j)

theorem specialization_markedPoint (s) : (C.M.sp (h.i.x s)).1 = (C.w.Q s).1 :=
  C.specialization_point_eq _ _ (C.v.Q s).2 (C.pQ s) _ (C.w.Q s).2 (C.bcw.2.2.2.2 s)

end Can

end ReductionValuativeLifting
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ReductionValuativeLifting
open AbS Cl
variable {c : Ctx} {h : ProjectiveModelSetting c}

theorem exists_can (H : Hy) {B : c.B} {p : c.P} {y : Sp B.O ⟶ h.S.X} (o : h.Over B p y) :
    ∃ C : Can h B p, B.inc.comp C.r₀ = h.r ∧ y ≫ h.S.c = h.S.pt C.r₀ C.v := by
  obtain ⟨u, r₀, l, e, e1, e2⟩ := o
  obtain ⟨v, hv⟩ := h.S.pt_surj r₀ (y ≫ h.S.c) (by rw [Category.assoc]; exact e1)
  obtain ⟨U, hU, hyU⟩ := exists_affine y
  obtain ⟨hKo, hKe⟩ := ((H.sh c.k c.D h.i h.R h.s₀ h.inj₀ (ok h)).2 h.S).2 B.O r₀ v y U hU hyU hv.symm
  have hs₀ : r₀.comp h.s₀ = B.s₀ := by
    refine RingHom.ext fun a => inc_inj B ?_
    have h1 := RingHom.congr_fun B.s_eq a
    have h2 := RingHom.congr_fun e (h.s₀ a)
    have h3 := RingHom.congr_fun h.hs a
    simp only [RingHom.comp_apply] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
  rw [hs₀] at hKo
  obtain ⟨v', gA', hb⟩ := (H.ob c.k c.D B.O c.Ω B.O.subtype).1 h.i v
  have hs : B.O.subtype.comp r₀ = ιR h := by
    refine RingHom.ext fun a => ?_
    have h2 := RingHom.congr_fun e a
    simp only [RingHom.comp_apply] at h2
    show ((r₀ a : B.O) : c.Ω) = ((h.r a : c.𝒪) : c.Ω)
    rw [← h2]; exact (B.inc_val _).symm
  have hpt : h.S.pt (ιR h) v' = h.S.pt (ιR h) u := by
    rw [← e2, ← hs, h.S.pt_bc r₀ B.O.subtype v v' gA' hb, hv]
  obtain ⟨θ', hθ', hlin', hL', hP', hQ'⟩ := (h.S.pt_iff (ιR h) v' u).1 hpt
  obtain ⟨θ, hθ, hlin, hL, hP, hQ⟩ := l
  obtain ⟨θi, hθi⟩ := Lvc.exists_inv θ'
  have hθi' : IsIso (Hom.m θi) := by rw [hθi]; infer_instance
  let ε : Hom p.X v'.X := Hom.comp θi θ
  have hε : Hom.m ε = Hom.m θ ≫ inv (Hom.m θ') := by rw [Hom.comp_m, hθi]
  have hεi : IsIso (Hom.m ε) := by rw [hε]; infer_instance
  obtain ⟨w, gw, hbw⟩ := (H.ob c.k c.D B.O c.κ ((residue c.𝒪).comp B.inc)).1 h.i v
  have hkv := kEq_pol_ct_of_kEq_pol h hKe
  have hkw : KEq w.X w.u.pol c.t := ((H.ob c.k c.D B.O c.κ ((residue c.𝒪).comp B.inc)).2.2 v.X w.X gw v.ι w.ι hbw.1 hbw.2.1).2 _ _ c.t
    v.u.pol_isInvertible w.u.pol_isInvertible (lIso_of_nonempty_iso hbw.2.2.1) hkv
  have hPt : ∀ (x : Sp c.Ω ⟶ p.X.A) (a : Sp c.Ω ⟶ u.X.A) (b : Sp c.Ω ⟶ v'.X.A) (d : Sp B.O ⟶ v.X.A),
      x ≫ Hom.m θ = spm (algebraMap c.Ω c.Ω) ≫ a → b ≫ Hom.m θ' = a → b ≫ gA' = spm B.O.subtype ≫ d →
      x ≫ Hom.m ε ≫ gA' = spm B.O.subtype ≫ d := fun x a b d h1 h2 h3 => by
    rw [hε, Category.assoc, ← Category.assoc x, h1, specMap_algebraMap_field_self, Category.id_comp, ← h2]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    exact h3
  refine ⟨⟨v, w, gw, r₀, hkv, hkw, hKo, Hom.m ε ≫ gA', isBaseChange_iso_comp hb.1 ε hεi, fun b => ?_, ?_, hbw,
    fun j => hPt _ _ _ _ (hP j) (hP' j) (hb.2.2.2.1 j), fun s => hPt _ _ _ _ (hQ s) (hQ' s) (hb.2.2.2.2 s)⟩, e, hv.symm⟩
  · have h1 := congrArg Hom.m (hlin b)
    have h2 := congrArg Hom.m (hlin' b)
    simp only [Hom.comp_m] at h1 h2
    have h3 : Hom.m (End.h (u.ι b)) ≫ inv (Hom.m θ') = inv (Hom.m θ') ≫ Hom.m (End.h (v'.ι b)) := by
      rw [IsIso.eq_inv_comp, ← Category.assoc, ← h2]; simp
    rw [hε]
    simp only [Category.assoc]
    rw [← Category.assoc _ (Hom.m θ), h1, Category.assoc, ← Category.assoc _ (inv (Hom.m θ')), h3]
    simp only [Category.assoc]
    rw [hb.2.1 b]
  · have ht : tp p.L h.i.t = tp p.L c.t := by rw [h.ht]
    rw [ht] at hL
    have hw : Hom.m ε ≫ v'.X.f = p.X.f ≫ 𝟙 _ := by rw [Hom.over, Category.comp_id]
    have a1 := lIso_pb_of_lIso (Hom.m ε) (𝟙 _) hw (lIso_of_nonempty_iso (X := v'.X) hb.2.2.1)
    have a2 := lIso_pb_of_lIso (Hom.m ε) (𝟙 _) hw hL'
    have a3 : Nonempty (pb (Hom.m ε) (pb (Hom.m θ') u.u.pol) ≅ pb (Hom.m θ) u.u.pol) :=
      pullback_pullback_iso _ _ _ (by rw [hε]; simp) u.u.pol_isInvertible
    have a4 : Nonempty (pb (Hom.m ε) (pb gA' v.u.pol) ≅ pb (Hom.m ε ≫ gA') v.u.pol) :=
      pullback_pullback_iso _ _ _ rfl v.u.pol_isInvertible
    exact lIso_transitive (lIso_of_nonempty_iso (Nonempty.map Iso.symm a4)) (lIso_transitive a1
      (lIso_transitive (lIso_symmetric a2) (lIso_transitive (lIso_of_nonempty_iso a3) hL)))

end ReductionValuativeLifting
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ReductionValuativeLifting
open AbS Cl Lvc
section iso
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {t : ℕ} {T T' : Type} [CommRing T] [CommRing T']

theorem nonempty_pullback_id_iso {A : SmallScheme₄} {M : A.Modules} (hM : Inv M) : Nonempty (pb (𝟙 A) M ≅ M) :=
  (cl_eq (h := invertible_pullback _ hM) (h' := hM)).1 (by rw [cl_pullback₂ _ hM (invertible_pullback _ hM), picPullback_id])

theorem over_id {X Y : AbS T D.g} (a : Hom X Y) : Hom.m a ≫ Y.f = X.f ≫ 𝟙 _ := by
  rw [Hom.over, Category.comp_id]

theorem isoBy_comp {u u' u'' : PObj D t T} {a : Hom u.X u'.X} {b : Hom u'.X u''.X} (ha : PObj.IsIsoBy u u' a)
    (hb : PObj.IsIsoBy u' u'' b) : PObj.IsIsoBy u u'' (Hom.comp b a) := by
  have := ha.1
  have := hb.1
  refine ⟨by rw [Hom.comp_m]; infer_instance, isOrderLinearHom_iff.2 fun x => ?_, ?_⟩
  · have h1 := isOrderLinearHom_iff.1 ha.2.1 x
    have h2 := isOrderLinearHom_iff.1 hb.2.1 x
    rw [Hom.comp_m, ← Category.assoc, h1, Category.assoc, h2, Category.assoc]
  · exact lIso_transitive (lIso_of_nonempty_iso (Nonempty.map Iso.symm (pullback_pullback_iso _ _ _ (Hom.comp_m b a).symm u''.inv)))
      (lIso_transitive (lIso_pb_of_lIso (Hom.m a) (𝟙 _) (over_id a) hb.2.2) ha.2.2)

theorem isoBy_inv {u u' : PObj D t T} {a : Hom u.X u'.X} (ha : PObj.IsIsoBy u u' a) :
    ∃ b : Hom u'.X u.X, PObj.IsIsoBy u' u b ∧ Hom.m a ≫ Hom.m b = 𝟙 _ ∧ Hom.m b ≫ Hom.m a = 𝟙 _ := by
  have := ha.1
  obtain ⟨b, hb⟩ := exists_inv a
  refine ⟨b, ⟨by rw [hb]; infer_instance, isOrderLinearHom_iff.2 fun x => ?_, ?_⟩, by rw [hb]; simp, by rw [hb]; simp⟩
  · have h1 := isOrderLinearHom_iff.1 ha.2.1 x
    rw [hb, IsIso.eq_inv_comp, ← Category.assoc, ← h1]; simp
  · have e1 := lIso_pb_of_lIso (Hom.m b) (𝟙 _) (over_id b) ha.2.2
    have e2 : Nonempty (pb (Hom.m b) (pb (Hom.m a) u'.L) ≅ pb (𝟙 _) u'.L) := pullback_pullback_iso _ _ _ (by rw [hb]; simp) u'.inv
    exact lIso_symmetric (lIso_transitive (lIso_of_nonempty_iso (Nonempty.map Iso.symm (nonempty_pullback_id_iso u'.inv))) (lIso_transitive (lIso_of_nonempty_iso (Nonempty.map Iso.symm e2)) e1))

theorem exists_iso_of_baseChange {φ : T →+* T'} {u : PObj D t T} {u₁ u₂ : PObj D t T'} {g₁ : u₁.X.A ⟶ u.X.A} {g₂ : u₂.X.A ⟶ u.X.A}
    (h1 : u.IsPolarisedObjectBaseChange φ u₁ g₁) (h2 : u.IsPolarisedObjectBaseChange φ u₂ g₂) : ∃ e, PObj.IsIsoBy u₁ u₂ e ∧ Hom.m e ≫ g₂ = g₁ := by
  obtain ⟨b, hb⟩ := bcHom_holds _ _ φ _ _ u.X u₁.X g₁ u.X u₂.X g₂ h1.1 h2.1
  let e := b (Hom.id u.X)
  have he : Hom.m e ≫ g₂ = g₁ := by simpa using (hb (Hom.id u.X)).1
  have hιs : Hom.m e = (IsPullback.isoIsPullback _ _ h1.1.pb h2.1.pb).hom := by
    apply h2.1.pb.hom_ext
    · rw [he, IsPullback.isoIsPullback_hom_fst]
    · rw [Hom.over, IsPullback.isoIsPullback_hom_snd]
  have hi : IsIso (Hom.m e) := by rw [hιs]; infer_instance
  refine ⟨e, ⟨hi, isOrderLinearHom_iff.2 fun x => ?_, ?_⟩, he⟩
  · apply h2.1.pb.hom_ext
    · simp only [Category.assoc]
      rw [he, h1.2.1 x, h2.2.1 x, ← Category.assoc, he]
    · simp only [Category.assoc, Hom.over]
  · have a1 := lIso_pb_of_lIso (Hom.m e) (𝟙 _) (over_id e) h2.2.2
    have a2 : Nonempty (pb (Hom.m e) (pb g₂ u.L) ≅ pb g₁ u.L) := pullback_pullback_iso _ _ _ he u.inv
    exact lIso_transitive (lIso_symmetric a1) (lIso_transitive (lIso_of_nonempty_iso a2) h1.2.2)

theorem baseChange_comp_of_isIsoBy {φ : T →+* T'} {u₁ u₂ : PObj D t T} {u₁' u₂' : PObj D t T'} {a : Hom u₂.X u₁.X} {b : Hom u₁'.X u₂'.X}
    {g : u₂'.X.A ⟶ u₂.X.A} (ha : PObj.IsIsoBy u₂ u₁ a) (hb : PObj.IsIsoBy u₁' u₂' b) (h : u₂.IsPolarisedObjectBaseChange φ u₂' g) :
    u₁.IsPolarisedObjectBaseChange φ u₁' (Hom.m b ≫ g ≫ Hom.m a) := by
  refine ⟨?_, fun x => ?_, ?_⟩
  · have h1 := (ShimuraModelExistence.isBaseChange_id_of_isIso a ha.1).comp h.1
    have h2 := isBaseChange_iso_comp h1 b hb.1
    simpa using h2
  · have h1 := isOrderLinearHom_iff.1 ha.2.1 x
    have h2 := isOrderLinearHom_iff.1 hb.2.1 x
    rw [← Category.assoc, h2, Category.assoc, ← Category.assoc _ g, h.2.1 x]
    simp only [Category.assoc]
    rw [h1]
  · have w : (Hom.m b ≫ g) ≫ u₂.X.f = u₁'.X.f ≫ spm φ := by
      rw [Category.assoc, h.1.pb.w, ← Category.assoc, Hom.over]
    have a1 := lIso_pb_of_lIso (Hom.m b ≫ g) (spm φ) w ha.2.2
    have a2 : Nonempty (pb (Hom.m b ≫ g) (pb (Hom.m a) u₁.L) ≅ pb (Hom.m b ≫ g ≫ Hom.m a) u₁.L) :=
      pullback_pullback_iso _ _ _ (by simp) u₁.inv
    have a3 : Nonempty (pb (Hom.m b) (pb g u₂.L) ≅ pb (Hom.m b ≫ g) u₂.L) := pullback_pullback_iso _ _ _ rfl u₂.inv
    have a4 := lIso_pb_of_lIso (Hom.m b) (𝟙 _) (over_id b) h.2.2
    exact lIso_transitive (lIso_of_nonempty_iso (Nonempty.map Iso.symm a2)) (lIso_transitive a1
      (lIso_transitive (lIso_of_nonempty_iso (Nonempty.map Iso.symm a3)) (lIso_transitive a4 hb.2.2)))
end iso

end ReductionValuativeLifting
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ReductionValuativeLifting
open AbS Cl Lvc
variable {c : Ctx} {h : ProjectiveModelSetting c}

theorem isoBy_id {k : Type} [Field k] [NumberField k] {D : Dat k} {t : ℕ} {T : Type} [CommRing T] (u : PObj D t T) :
    PObj.IsIsoBy u u (Hom.id u.X) :=
  ⟨by rw [Hom.m_id]; infer_instance, fun b => Hom.ext' (by simp), lIso_of_nonempty_iso (nonempty_pullback_id_iso u.inv)⟩

variable (h) in
abbrev J : Type := Fin (2 * c.D.g) ⊕ Fin h.i.r
variable (h) in
def yJ : J h → c.D.V
  | .inl j => (h.i.n : ℚ)⁻¹ • c.D.e j
  | .inr s => h.i.x s
def sJ {T : Type} [CommRing T] (u : NaiveModuliObject₂ h.i T) : J h → (Sp T ⟶ u.X.A)
  | .inl j => (u.u.P j).1
  | .inr s => (u.Q s).1
theorem sJ_comp_structureMap {T : Type} [CommRing T] (u : NaiveModuliObject₂ h.i T) (j : J h) : sJ u j ≫ u.X.f = 𝟙 _ := by
  cases j with
  | inl j => exact (u.u.P j).2
  | inr s => exact (u.Q s).2
theorem pts_iff {y : c.D.V} : h.i.Pts y ↔ ∃ j, y = yJ h j := by
  constructor
  · rintro (⟨j, rfl⟩ | ⟨s, rfl⟩)
    · exact ⟨.inl j, rfl⟩
    · exact ⟨.inr s, rfl⟩
  · rintro ⟨j | s, rfl⟩
    · exact .inl ⟨j, rfl⟩
    · exact .inr ⟨s, rfl⟩
theorem iso_iff {T : Type} [CommRing T] {u u' : NaiveModuliObject₂ h.i T} (hk : KEq u.X u.u.pol c.t) (hk' : KEq u'.X u'.u.pol c.t) :
    u.Iso u' ↔ ∃ θ, PObj.IsIsoBy (toP h u hk) (toP h u' hk') θ ∧ ∀ j, sJ u j ≫ Hom.m θ = sJ u' j := by
  constructor
  · rintro ⟨θ, a, b, d, e, f⟩
    refine ⟨θ, ⟨a, b, d⟩, ?_⟩
    rintro (j | s)
    · exact e j
    · exact f s
  · rintro ⟨θ, ⟨a, b, d⟩, e⟩
    exact ⟨θ, a, b, d, fun j => e (.inl j), fun s => e (.inr s)⟩
theorem sJ_comp_of_baseChange {T T' : Type} [CommRing T] [CommRing T'] {φ : T →+* T'} {u : NaiveModuliObject₂ h.i T} {u' : NaiveModuliObject₂ h.i T'}
    {g : u'.X.A ⟶ u.X.A} (hb : u.IsNaiveObjectBaseChange₂ φ u' g) (j : J h) : sJ u' j ≫ g = spm φ ≫ sJ u j := by
  cases j with
  | inl j => exact hb.2.2.2.1 j
  | inr s => exact hb.2.2.2.2 s
theorem toP_baseChange {T T' : Type} [CommRing T] [CommRing T'] {φ : T →+* T'} {u : NaiveModuliObject₂ h.i T} {u' : NaiveModuliObject₂ h.i T'}
    {g : u'.X.A ⟶ u.X.A} (hb : u.IsNaiveObjectBaseChange₂ φ u' g) (hk : KEq u.X u.u.pol c.t) (hk' : KEq u'.X u'.u.pol c.t) :
    (toP h u hk).IsPolarisedObjectBaseChange φ (toP h u' hk') g := ⟨hb.1, hb.2.1, lIso_of_nonempty_iso hb.2.2.1⟩
theorem kEq_pol_of_baseChange (H : Hy) {T T' : Type} [CommRing T] [CommRing T'] {φ : T →+* T'} {u : NaiveModuliObject₂ h.i T} {u' : NaiveModuliObject₂ h.i T'}
    {g : u'.X.A ⟶ u.X.A} (hb : u.IsNaiveObjectBaseChange₂ φ u' g) (hk : KEq u.X u.u.pol c.t) : KEq u'.X u'.u.pol c.t :=
  ((H.ob c.k c.D T T' φ).2.2 u.X u'.X g u.ι u'.ι hb.1 hb.2.1).2 _ _ c.t
    u.u.pol_isInvertible u'.u.pol_isInvertible (lIso_of_nonempty_iso hb.2.2.1) hk

theorem Can.sp {B : c.B} {p : c.P} (C : Can h B p) (j : J h) : (C.M.sp (yJ h j)).1 = sJ C.w j := by
  cases j with
  | inl j => exact C.specialization_levelPoint j
  | inr s => exact C.specialization_markedPoint s

def spv {B : c.B} {p : c.P} (M : c.M B p) (y : c.D.V) : Sp c.κ ⟶ M.v.X.A := (M.sp y).1

theorem specialization_comp_structureMap {B : c.B} {p : c.P} (M : c.M B p) (y : c.D.V) : spv M y ≫ M.v.X.f = 𝟙 _ :=
  (M.sp y).2.trans specMap_algebraMap_field_self

theorem red_obj (H : Hy) {B : c.B} {p : c.P} {z : Sp c.κ ⟶ h.S.X} (M : c.M B p) (r : h.Red p z) :
    ∃ (w : NaiveModuliObject₂ h.i c.κ) (hkw : KEq w.X w.u.pol c.t) (θ : Hom M.v.X w.X),
      z ≫ h.S.c = h.S.pt ((residue _).comp h.r) w ∧ PObj.IsIsoBy M.v (toP h w hkw) θ ∧
      ∀ j, spv M (yJ h j) ≫ Hom.m θ = sJ w j := by
  obtain ⟨u, y, l, a, b, rfl⟩ := r
  obtain ⟨B₂, r₀, y₀, hSH, e, e1, e2⟩ := exists_over h H.db h.S.f y a
  have o : h.Over B₂ p y₀ := ⟨u, r₀, l, e, e1, by
    rw [← b, ← e2, specMap_subtype_eq_comp]; simp only [Category.assoc]⟩
  obtain ⟨C, hr, hy⟩ := exists_can H o
  obtain ⟨θ, hθ, hs⟩ := (H.db c).2.2.1 B B₂ p M C.M
  refine ⟨C.w, C.hkw, θ, ?_, hθ, fun j => ?_⟩
  · have h1 := h.S.pt_bc C.r₀ ((residue c.𝒪).comp B₂.inc) C.v C.w C.gw C.bcw
    have h2 : ((residue c.𝒪).comp B₂.inc).comp C.r₀ = (residue c.𝒪).comp h.r := by
      rw [RingHom.comp_assoc, hr]
    rw [h2] at h1
    rw [h1, ← hy, ← e2, AbS.specMap_comp₂₈]; simp only [Category.assoc]
  · have e3 : spv M (yJ h j) ≫ Hom.m θ = spv C.M (yJ h j) := congrArg Subtype.val (hs (yJ h j) trivial)
    exact e3.trans (C.sp j)

theorem match_iff (H : Hy) {B B' : c.B} {p p' : c.P} (M : c.M B p) (M' : c.M B' p') {z z' : Sp c.κ ⟶ h.S.X}
    (r : h.Red p z) (r' : h.Red p' z') : z = z' ↔ ∃ θ, M.Match M' h.i.Pts θ := by
  obtain ⟨w, hkw, θ₁, a₁, b₁, c₁⟩ := red_obj H M r
  obtain ⟨w', hkw', θ₂, a₂, b₂, c₂⟩ := red_obj H M' r'
  obtain ⟨θ₁i, b₁i, e₁, e₁'⟩ := isoBy_inv b₁
  obtain ⟨θ₂i, b₂i, e₂, e₂'⟩ := isoBy_inv b₂
  constructor
  · rintro rfl
    obtain ⟨ψ, hψ, hj⟩ := (iso_iff hkw hkw').1 ((h.S.pt_iff _ w w').1 (a₁.symm.trans a₂))
    refine ⟨Hom.comp θ₂i (Hom.comp ψ θ₁), isoBy_comp (isoBy_comp b₁ hψ) b₂i, fun y hy => Subtype.ext ?_⟩
    obtain ⟨j, rfl⟩ := pts_iff.1 hy
    show spv M (yJ h j) ≫ Hom.m (Hom.comp θ₂i (Hom.comp ψ θ₁)) = spv M' (yJ h j)
    rw [Hom.comp_m, Hom.comp_m, ← Category.assoc, ← Category.assoc, c₁, hj, ← c₂, Category.assoc, e₂,
      Category.comp_id]
  · rintro ⟨θ, hθ, hs⟩
    have hiso : w.Iso w' := (iso_iff hkw hkw').2 ⟨Hom.comp θ₂ (Hom.comp θ θ₁i), isoBy_comp (isoBy_comp b₁i hθ) b₂, fun j => by
      have h3 : spv M (yJ h j) ≫ Hom.m θ = spv M' (yJ h j) := congrArg Subtype.val (hs _ (pts_iff.2 ⟨j, rfl⟩))
      rw [Hom.comp_m, Hom.comp_m, ← c₁, ← c₂, ← h3]
      simp only [Category.assoc]
      rw [reassoc_of% e₁]⟩
    have := (h.S.pt_iff ((residue _).comp h.r) w w').2 hiso
    rw [← a₁, ← a₂] at this
    exact (cancel_mono h.S.c).1 this

theorem frob_iff (H : Hy) {B B' : c.B} {p p' : c.P} (M : c.M B p) (M' : c.M B' p') {z z' : Sp c.κ ⟶ h.S.X}
    (σ : c.κ →+* c.κ) (r : h.Red p z) (r' : h.Red p' z')
    (hσ : σ.comp ((residue _).comp h.r) = (residue _).comp h.r) :
    z' = spm σ ≫ z ↔ M.FrMatch M' σ h.i.Pts := by
  obtain ⟨w, hkw, θ₁, a₁, b₁, c₁⟩ := red_obj H M r
  obtain ⟨w', hkw', θ₂, a₂, b₂, c₂⟩ := red_obj H M' r'
  obtain ⟨θ₁i, b₁i, e₁, e₁'⟩ := isoBy_inv b₁
  obtain ⟨θ₂i, b₂i, e₂, e₂'⟩ := isoBy_inv b₂
  obtain ⟨w₂, g₂, hb₂⟩ := (H.ob c.k c.D c.κ c.κ σ).1 h.i w
  have hk₂ := kEq_pol_of_baseChange H hb₂ hkw
  have hpt : h.S.pt ((residue _).comp h.r) w₂ = spm σ ≫ z ≫ h.S.c := by
    have := h.S.pt_bc ((residue _).comp h.r) σ w w₂ g₂ hb₂
    rw [hσ] at this
    rw [this, a₁]
  have hP := toP_baseChange hb₂ hkw hk₂
  constructor
  · intro e
    have hi : w'.Iso w₂ := (h.S.pt_iff _ w' w₂).1 (by rw [hpt, ← a₂, e, Category.assoc])
    obtain ⟨ψ, hψ, hj⟩ := (iso_iff hkw' hk₂).1 hi
    refine ⟨_, baseChange_comp_of_isIsoBy b₁i (isoBy_comp b₂ hψ) hP, fun y hy => ?_⟩
    obtain ⟨j, rfl⟩ := pts_iff.1 hy
    show spv M' (yJ h j) ≫ _ = spm σ ≫ spv M (yJ h j)
    rw [Hom.comp_m]
    simp only [Category.assoc]
    rw [← Category.assoc _ (Hom.m θ₂), c₂, ← Category.assoc _ (Hom.m ψ), hj, ← Category.assoc _ g₂, sJ_comp_of_baseChange hb₂ j,
      ← c₁]
    simp only [Category.assoc]
    rw [e₁, Category.comp_id]
  · rintro ⟨g, hg, hs⟩
    have hb3 := baseChange_comp_of_isIsoBy b₁ (isoBy_id M'.v) hg
    obtain ⟨e, he, he'⟩ := exists_iso_of_baseChange hb3 hP
    have hi : w'.Iso w₂ := (iso_iff hkw' hk₂).2 ⟨Hom.comp e θ₂i, isoBy_comp b₂i he, fun j => by
      have h3 : spv M' (yJ h j) ≫ g = spm σ ≫ spv M (yJ h j) := hs _ (pts_iff.2 ⟨j, rfl⟩)
      apply hb₂.1.pb.hom_ext
      · rw [Hom.comp_m, ← c₂]
        simp only [Category.assoc]
        rw [he', reassoc_of% e₂]
        rw [Hom.m_id, Category.id_comp, ← Category.assoc, h3, sJ_comp_of_baseChange hb₂ j, Category.assoc, c₁]
      · simp only [Category.assoc, Hom.over]
        exact (sJ_comp_structureMap _ _).trans (sJ_comp_structureMap _ _).symm⟩
    apply (cancel_mono h.S.c).1
    rw [a₂, Category.assoc, ← hpt]
    exact (h.S.pt_iff _ w' w₂).2 hi

end ReductionValuativeLifting
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
namespace ReductionValuativeLifting
open AbS Cl Lvc

theorem pt_eq_dom {A A' : Type} [CommRing A] [IsReduced A] [CommRing A'] (ψ : A →+* A') (hψ : Function.Injective ψ)
    {Y Z : SmallScheme₄} (f : Y ⟶ Z) [IsSeparated f] (a b : Sp A ⟶ Y) (hab : a ≫ f = b ≫ f) (e : spm ψ ≫ a = spm ψ ≫ b) :
    a = b := by
  have : IsDominant (spm ψ) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical ψ).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot ψ).1 hψ]; exact bot_le)⟩
  exact ext_of_isDominant_of_isSeparated f hab (spm ψ) e

section lift
variable {T : Type} [CommRing T] {g : ℕ} (X : AbS T g)

theorem P_map_comp {A B C : Type} [CommRing A] [Algebra T A] [CommRing B] [Algebra T B] [CommRing C] [Algebra T C]
    (f : A →ₐ[T] B) (f' : B →ₐ[T] C) (x : X.P A) : P.map X f' (P.map X f x) = P.map X (f'.comp f) x :=
  Subtype.ext (by
    show spm f'.toRingHom ≫ spm f.toRingHom ≫ x.1 = spm (f'.comp f).toRingHom ≫ x.1
    rw [← Category.assoc, ← AbS.specMap_comp₂₈]; rfl)

variable {X}
theorem tau_D {A : Type} [CommRing A] [Algebra T A] (d : X.Lie) (ϕ : Hom X X) (Dϕ : Module.End T d.V)
    (hD : Lie.IsDifferentialOf d d ϕ Dϕ) (I : Ideal A) (hI : I * I = ⊥) (ξ : I ⊗[T] d.V) :
    Hom.app ϕ _ (d.τ A I hI ξ) = d.τ A I hI (LinearMap.lTensor I Dϕ ξ) := by
  induction ξ using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => exact hD A I hI a v
  | add x y hx hy => simp only [map_add, hx, hy]

theorem lift_step {A : Type} [CommRing A] [Algebra T A] (d : X.Lie) (ϕ : Hom X X) (Dϕ G : Module.End T d.V)
    (hD : Lie.IsDifferentialOf d d ϕ Dϕ) (hG : G * Dϕ = 1) (I : Ideal A) (hI : I * I = ⊥) (x : X.P A) (hx : Hom.app ϕ _ x = 0)
    (h0 : P.map X (Ideal.Quotient.mkₐ T I) x = 0) : x = 0 := by
  obtain ⟨ξ, rfl⟩ := (d.range A I hI x).2 h0
  rw [tau_D d ϕ Dϕ hD] at hx
  have h1 : LinearMap.lTensor I Dϕ ξ = 0 := d.inj A I hI (by rw [hx, map_zero])
  have h2 : ξ = 0 := by
    have := congrArg (LinearMap.lTensor I G) h1
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp] at this
    have e : G.comp Dϕ = LinearMap.id := hG
    rwa [e, LinearMap.lTensor_id, LinearMap.id_apply] at this
  rw [h2, map_zero]

theorem lift_zero (d : X.Lie) (ϕ : Hom X X) (Dϕ G : Module.End T d.V) (hD : Lie.IsDifferentialOf d d ϕ Dϕ) (hG : G * Dϕ = 1)
    (I : Ideal T) (hI : ∃ n, I ^ n = ⊥) (x : X.P T) (hx : Hom.app ϕ _ x = 0)
    (h0 : P.map X (Ideal.Quotient.mkₐ T I) x = 0) : x = 0 := by
  obtain ⟨n, hn⟩ := hI
  have key : ∀ k : ℕ, 0 < k → P.map X (Ideal.Quotient.mkₐ T (I ^ k)) x = 0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [pow_one]; exact h0
    | succ k hk ih =>
      let J := (I ^ k).map (Ideal.Quotient.mk (I ^ (k + 1)))
      have hJ : J * J = ⊥ := by
        rw [← Ideal.map_mul, ← pow_add, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
        exact Ideal.pow_le_pow_right (by omega)
      refine lift_step d ϕ Dϕ G hD hG J hJ _ ?_ ?_
      · refine (Hom.app_res ϕ _ _ x).trans ?_
        rw [hx]; exact map_zero _
      · rw [P_map_comp]
        let q : (T ⧸ I ^ k) →ₐ[T] ((T ⧸ I ^ (k + 1)) ⧸ J) := Ideal.Quotient.liftₐ (I ^ k)
          ((Ideal.Quotient.mkₐ T J).comp (Ideal.Quotient.mkₐ T (I ^ (k + 1)))) (fun a ha => by
            show Ideal.Quotient.mk J (Ideal.Quotient.mk _ a) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.mem_map_of_mem _ ha)
        have e : (Ideal.Quotient.mkₐ T J).comp (Ideal.Quotient.mkₐ T (I ^ (k + 1))) =
            q.comp (Ideal.Quotient.mkₐ T (I ^ k)) := by
          ext
        rw [e, ← P_map_comp, ih, map_zero]
  have hk := key (n + 1) (by omega)
  have h3 : I ^ (n + 1) = ⊥ := by rw [pow_succ, hn]; simp
  rw [h3] at hk
  have hbot : (⊥ : Ideal T) * ⊥ = ⊥ := by simp
  obtain ⟨ξ, rfl⟩ := (d.range T ⊥ hbot x).2 hk
  have : ∀ ξ : (⊥ : Ideal T) ⊗[T] d.V, ξ = 0 := fun ξ => by
    induction ξ using TensorProduct.induction_on with
    | zero => rfl
    | tmul a v => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [this ξ, map_zero]
end lift

end ReductionValuativeLifting
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
namespace ReductionValuativeLifting
open AbS Cl Lvc

theorem et_comm {C : Type} [CommRing C] (A α α' u' ec σ σ' dc dπ db₁ db₂ ν₁ ν₂ : C) (hu : u' * (α - α') = 1)
    (hσ : σ' * σ = 1) (h2 : (ec - σ) * (A - α') = 0) (h3 : ec * dc = 1 + dπ * db₁ + ν₂ * db₂)
    (h4 : (dπ - ν₁) * (α - A) = 0) (n₁ : IsNilpotent ν₁) (n₂ : IsNilpotent ν₂) : IsUnit ec := by
  have e : (u' * (A - α') * σ' + u' * (α - A) * dc) * ec =
      1 + (ν₁ * (u' * (α - A) * db₁) + ν₂ * (u' * (α - A) * db₂)) := by
    linear_combination (u' * σ') * h2 + (u' * (α - A)) * h3 + (u' * (A - α')) * hσ + hu + (u' * db₁) * h4
  have hn : IsNilpotent (ν₁ * (u' * (α - A) * db₁) + ν₂ * (u' * (α - A) * db₂)) :=
    (Commute.all _ _).isNilpotent_add ((Commute.all _ _).isNilpotent_mul_right n₁)
      ((Commute.all _ _).isNilpotent_mul_right n₂)
  have hU := hn.isUnit_one_add
  rw [← e] at hU
  exact isUnit_of_mul_isUnit_right hU

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k}

theorem et_inv {T : Type} [CommRing T] (l : Loc D w) (s : 𝓞 k →+* T) (hu : ∀ x, x ∉ w.asIdeal → IsUnit (s x))
    (hn : ∀ x ∈ w.asIdeal, IsNilpotent (s x)) {V : Type} [AddCommGroup V] [Module T V]
    (Dv : D.O →+* Module.End T V)
    (hz : ∀ (z : D.Z) (v : V), Dv D.a v = s (D.τ D.a) • v → Dv z v = s (D.τ z) • v) (cc : D.Z) (hc : l.EtC cc) :
    ∃ G, G * Dv cc = 1 := by
  let dz : D.Z →+* Module.End T V := Dv.comp (Subring.subtype _)
  let Sg : Set (Module.End T V) := Set.range dz
  let C : Subalgebra T (Module.End T V) := Algebra.adjoin T Sg
  let _ : CommRing C := Algebra.adjoinCommRingOfComm T (by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
    show dz x * dz y = dz y * dz x
    rw [← map_mul, mul_comm, map_mul])
  let dc : D.Z →+* C := dz.codRestrict C fun x => Algebra.subset_adjoin ⟨x, rfl⟩
  let Ψ : D.Z →+* C := (algebraMap T C).comp (s.comp D.τ)
  obtain ⟨c', b₁, b₂, e3⟩ := hc.2
  have hsum : (D.a + D.a' : D.Z) = (D.t₀ : D.Z) := by simp [Dat.a']
  have hprod : (D.a * D.a' : D.Z) = (D.m₀ : D.Z) := by
    apply Subtype.ext
    have h1 : star (D.a : D.O) = D.t₀ - D.a := eq_sub_of_add_eq' D.a_tr
    have e1 : (((D.t₀ : D.Z) - D.a : D.Z) : D.O) = star (D.a : D.O) := by rw [h1]; simp
    have e2 : ((D.m₀ : D.Z) : D.O) = D.m₀ := by simp
    show (D.a : D.O) * (((D.t₀ : D.Z) - D.a : D.Z) : D.O) = _
    rw [e1, e2]; exact D.a_mul_star
  have hA : dc D.a + dc D.a' = (D.t₀ : C) := by rw [← map_add, hsum, map_intCast]
  have hA' : dc D.a * dc D.a' = (D.m₀ : C) := by rw [← map_mul, hprod, map_intCast]
  have hB : Ψ D.a + Ψ D.a' = (D.t₀ : C) := by rw [← map_add, hsum, map_intCast]
  have hB' : Ψ D.a * Ψ D.a' = (D.m₀ : C) := by rw [← map_mul, hprod, map_intCast]
  have h1 : (dc D.a - Ψ D.a) * (dc D.a - Ψ D.a') = 0 := by
    linear_combination (dc D.a) * hA - hA' - (dc D.a) * hB + hB'
  obtain ⟨u', hu'⟩ : ∃ u' : C, u' * (Ψ D.a - Ψ D.a') = 1 := by
    have := (hu _ l.dis_notMem).map (algebraMap T C)
    obtain ⟨u, hu⟩ := this
    refine ⟨↑u⁻¹, ?_⟩
    have e : Ψ D.a - Ψ D.a' = ↑u := by
      rw [hu]; simp [Ψ, Dat.dis]
    rw [e]; simp
  obtain ⟨σ', hσ'⟩ : ∃ σ' : C, σ' * Ψ cc = 1 := by
    obtain ⟨u, hu⟩ := (hu _ hc.1).map (algebraMap T C)
    refine ⟨↑u⁻¹, ?_⟩
    have e : Ψ cc = ↑u := by rw [hu]; rfl
    rw [e]; simp
  have h2 : (dc cc - Ψ cc) * (dc D.a - Ψ D.a') = 0 := by
    refine Subtype.ext (LinearMap.ext fun v => ?_)
    let x : V := ((dc D.a - Ψ D.a' : C) : Module.End T V) v
    have hx : Dv D.a x - s (D.τ D.a) • x = 0 := LinearMap.congr_fun (congrArg Subtype.val h1) v
    have := hz cc x (sub_eq_zero.1 hx)
    show Dv cc x - s (D.τ cc) • x = 0
    exact sub_eq_zero.2 this
  have h4 : (dc (l.π') - Ψ (D.a - (l.r : D.Z))) * (Ψ D.a - dc D.a) = 0 := by
    have e1 : dc (l.π') = dc D.a' - (l.r : C) := by
      simp [Loc.π']
    have e2 : Ψ (D.a - (l.r : D.Z)) = Ψ D.a - (l.r : C) := by simp
    rw [e1, e2]
    linear_combination (Ψ D.a - dc D.a) * (hA - hB) + h1
  have n₁ : IsNilpotent (Ψ (D.a - (l.r : D.Z))) := by
    have : (D.τ (D.a - (l.r : D.Z))) ∈ w.asIdeal := by
      rw [map_sub, map_intCast]; exact l.r_mem
    exact (hn _ this).map (algebraMap T C)
  have n₂ : IsNilpotent ((l.p : ℕ) : C) := by
    have := (hn _ l.p_mem).map (algebraMap T C)
    simpa using this
  have h3 : dc cc * dc c' = 1 + dc (l.π') * dc b₁ + ((l.p : ℕ) : C) * dc b₂ := by
    rw [← map_mul, e3]; simp
  obtain ⟨u, hu₁⟩ := et_comm (dc D.a) (Ψ D.a) (Ψ D.a') u' (dc cc) (Ψ cc) σ' (dc c') (dc l.π') (dc b₁) (dc b₂) _ _ hu'
    hσ' h2 h3 h4 n₁ n₂
  refine ⟨((↑u⁻¹ : C) : Module.End T V), ?_⟩
  have := congrArg (Subtype.val) (Units.inv_mul u)
  rw [hu₁] at this
  exact this

end ReductionValuativeLifting
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
namespace ReductionValuativeLifting
open AbS Cl Lvc

section sec
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k}

theorem sec_eq {T : Type} [CommRing T] (l : Loc D w) (s : 𝓞 k →+* T) (hu : ∀ x, x ∉ w.asIdeal → IsUnit (s x))
    (hn : ∀ x ∈ w.asIdeal, IsNilpotent (s x)) {X : AbS T D.g} {ι : D.O →+* End X} (hK : KottwitzCondition₂ D s X ι)
    (cc : D.Z) (hc : l.EtC cc) {F : Type} [CommRing F] [IsReduced F] (ψ : T →+* F)
    (hψ : ∃ n, (RingHom.ker ψ) ^ n = ⊥) (a b : X.P T) (ha : orderActionOnPoints ι (cc : D.O) a = 0) (hb : orderActionOnPoints ι (cc : D.O) b = 0)
    (hred : spm ψ ≫ a.1 = spm ψ ≫ b.1) : a = b := by
  obtain ⟨d, Dv, hD, hz, -⟩ := hK
  obtain ⟨G, hG⟩ := et_inv l s hu hn Dv hz cc hc
  have hsep := X.bundle.proper
  have hred' : IsReduced (T ⧸ RingHom.ker ψ) := isReduced_of_injective (RingHom.kerLift ψ) (RingHom.kerLift_injective ψ)
  have h0 : P.map X (Ideal.Quotient.mkₐ T (RingHom.ker ψ)) a = P.map X (Ideal.Quotient.mkₐ T (RingHom.ker ψ)) b := by
    apply Subtype.ext
    refine pt_eq_dom (RingHom.kerLift ψ) (RingHom.kerLift_injective ψ) X.f _ _
      (((P.map X (Ideal.Quotient.mkₐ T (RingHom.ker ψ))) a).2.trans ((P.map X (Ideal.Quotient.mkₐ T (RingHom.ker ψ))) b).2.symm) ?_
    show spm (RingHom.kerLift ψ) ≫ spm (Ideal.Quotient.mkₐ T (RingHom.ker ψ)).toRingHom ≫ a.1 =
      spm (RingHom.kerLift ψ) ≫ spm (Ideal.Quotient.mkₐ T (RingHom.ker ψ)).toRingHom ≫ b.1
    have e : spm (RingHom.kerLift ψ) ≫ spm (Ideal.Quotient.mkₐ T (RingHom.ker ψ)).toRingHom = spm ψ := by
      rw [← AbS.specMap_comp₂₈]; congr 1
    rw [← Category.assoc, ← Category.assoc, e, hred]
  have := lift_zero d (End.h (ι cc)) (Dv cc) G (hD cc) hG (RingHom.ker ψ) hψ (a - b)
    (by
      have e : Hom.app (End.h (ι (cc : D.O))) _ (a - b) = orderActionOnPoints ι (cc : D.O) a - orderActionOnPoints ι (cc : D.O) b := map_sub _ _ _
      rw [e, ha, hb, sub_zero]) (by rw [map_sub, h0, sub_self])
  exact sub_eq_zero.1 this
end sec

section gen
variable {R R' : Type} [CommRing R] [CommRing R'] [IsNoetherianRing R] {g g' : ℕ}
theorem hom_gen (rig : Rigid) (φ : R →+* R') (hφ : Function.Injective φ) {X : AbS R g} {Y : AbS R g'} {X' : AbS R' g}
    {gX : X'.A ⟶ X.A} (hb : IsBC φ X X' gX) (u u' : Hom X Y) (e : gX ≫ Hom.m u = gX ≫ Hom.m u') : u = u' := by
  let x : X.Pt (X'.f ≫ spm φ) := ⟨gX, hb.pb.w⟩
  have e1 : Hom.app u _ x = Hom.app u' _ x := Subtype.ext e
  have e2 : Hom.app (u - u') _ x = Hom.app (0 : Hom X Y) _ x := by
    rw [Hom.app_sub, e1, sub_self, Hom.app_zero]
  have := rig.1 R R' φ g g' X X' gX Y (u - u') hb (Or.inr hφ) (congrArg Subtype.val e2)
  exact sub_eq_zero.1 this
end gen

variable {c : Ctx}

theorem exists_model_iso (rig : Rigid) (cr : ClRigid) (hDB : ModelUniquenessDescent) {B : c.B} {p : c.P} (hSH : B.IsStrictlyHenselianSubring) (M M' : c.M B p) :
    ∃ e, PObj.IsIsoBy M.u M'.u e ∧ M.gA ≫ Hom.m e = M'.gA := by
  obtain ⟨φ₀, h0⟩ := (hDB c).2.2.2 B _ _ M.u.X M'.u.X p.X p.X M.gA M'.gA (Hom.id p.X) hSH M.bc M'.bc
  obtain ⟨φ₁, h1⟩ := (hDB c).2.2.2 B _ _ M'.u.X M.u.X p.X p.X M'.gA M.gA (Hom.id p.X) hSH M'.bc M.bc
  simp only [Hom.m_id, Category.id_comp] at h0 h1
  have hinj : Function.Injective B.O.subtype := Subtype.val_injective
  have e1 : Hom.comp φ₁ φ₀ = Hom.id _ := hom_gen rig _ hinj M.bc _ _ (by
    rw [Hom.comp_m, ← Category.assoc, ← h0, ← h1]; simp)
  have e2 : Hom.comp φ₀ φ₁ = Hom.id _ := hom_gen rig _ hinj M'.bc _ _ (by
    rw [Hom.comp_m, ← Category.assoc, ← h1, ← h0]; simp)
  have hi : IsIso (Hom.m φ₀) := ⟨Hom.m φ₁, congrArg Hom.m e1, congrArg Hom.m e2⟩
  refine ⟨φ₀, ⟨hi, fun b => ?_, ?_⟩, h0.symm⟩
  · refine hom_gen rig _ hinj M.bc _ _ ?_
    rw [Hom.comp_m, Hom.comp_m, ← Category.assoc, ← M.lin b, Category.assoc, ← h0, ← Category.assoc, ← h0, M'.lin b]
  · have hI : Inv (pb (Hom.m φ₀) M'.u.L) := invertible_pullback _ M'.u.inv
    refine ((cr _ _ _ _ M.u.X p.X M.gA _ _ M.bc hI M.u.inv).2.2 inferInstance hinj).2 ?_
    have a1 : Nonempty (pb M.gA (pb (Hom.m φ₀) M'.u.L) ≅ pb M'.gA M'.u.L) := pullback_pullback_iso _ _ _ h0.symm M'.u.inv
    exact lIso_transitive (lIso_of_nonempty_iso a1) (lIso_transitive M'.pol (lIso_symmetric M.pol))

theorem baseChange_of_baseChange_comp {k : Type} [Field k] [NumberField k] {D : Dat k} {t : ℕ} {T T' T'' : Type} [CommRing T] [CommRing T']
    [CommRing T''] {φ : T →+* T'} {ψ : T' →+* T''} {u : PObj D t T} {u₁ : PObj D t T'} {u₂ : PObj D t T''}
    {g₁ : u₁.X.A ⟶ u.X.A} {g₂ : u₂.X.A ⟶ u₁.X.A} (h1 : u.IsPolarisedObjectBaseChange φ u₁ g₁) (h12 : u.IsPolarisedObjectBaseChange (ψ.comp φ) u₂ (g₂ ≫ g₁))
    (w : g₂ ≫ u₁.X.f = u₂.X.f ≫ spm ψ) : u₁.IsPolarisedObjectBaseChange ψ u₂ g₂ := by
  refine ⟨h1.1.cancel h12.1 w, fun b => ?_, ?_⟩
  · apply h1.1.pb.hom_ext
    · have e := h12.2.1 b
      simp only [Category.assoc] at e ⊢
      rw [h1.2.1 b]; exact e
    · simp only [Category.assoc, Hom.over]
      rw [w, ← Category.assoc, Hom.over]
  · have a1 := lIso_pb_of_lIso g₂ (spm ψ) w h1.2.2
    have a2 : Nonempty (pb g₂ (pb g₁ u.L) ≅ pb (g₂ ≫ g₁) u.L) := pullback_pullback_iso _ _ _ rfl u.inv
    exact lIso_transitive (lIso_symmetric a1) (lIso_transitive (lIso_of_nonempty_iso a2) h12.2.2)

end ReductionValuativeLifting
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
namespace ReductionValuativeLifting
open AbS Cl Lvc

theorem eq_of_pts {A : Type} [CommRing A] {Y Z : SmallScheme₄} (f : Y ⟶ Z) [IsSeparated f] (a b : Sp A ⟶ Y) (hab : a ≫ f = b ≫ f)
    (hp : ∀ x : A, x ≠ 0 → ∃ (K : Type) (_ : Field K) (φ : A →+* K), φ x ≠ 0 ∧ spm φ ≫ a = spm φ ≫ b) : a = b := by
  have hred : IsReduced A := ⟨fun x hx => by
    by_contra h0
    obtain ⟨K, _, φ, h1, -⟩ := hp x h0
    exact h1 (hx.map φ).eq_zero⟩
  choose K inst φ h1 h2 using fun i : {x : A // x ≠ 0} => hp i.1 i.2
  let ι : (∐ fun i => Sp (K i)) ⟶ Sp A := Sigma.desc fun i => spm (φ i)
  have hd : IsDominant ι := ⟨by
    rw [denseRange_iff_closure_range, ← Set.univ_subset_iff] 
    refine (PrimeSpectrum.isTopologicalBasis_basic_opens.dense_iff.2 fun o ho hne => ?_).closure_eq.ge
    obtain ⟨x, rfl⟩ := ho
    have hx : x ≠ 0 := by
      rintro rfl
      obtain ⟨q, hq⟩ := hne
      exact hq (by simp)
    have e : Sigma.ι (fun i => Sp (K i)) ⟨x, hx⟩ ≫ ι = spm (φ ⟨x, hx⟩) := Sigma.ι_desc _ _
    refine ⟨(Sigma.ι (fun i => Sp (K i)) ⟨x, hx⟩ ≫ ι).base (closedPoint _), ?_, ⟨_, rfl⟩⟩
    rw [e]
    show x ∉ Ideal.comap (φ ⟨x, hx⟩) (closedPoint (K ⟨x, hx⟩)).asIdeal
    intro hm
    have hm' : φ ⟨x, hx⟩ x ∈ maximalIdeal (K ⟨x, hx⟩) := hm
    exact (IsLocalRing.mem_maximalIdeal _).1 hm' (isUnit_iff_ne_zero.2 (h1 ⟨x, hx⟩))⟩
  refine ext_of_isDominant_of_isSeparated f hab ι (Sigma.hom_ext _ _ fun i => ?_)
  simp only [ι, ← Category.assoc, Sigma.ι_desc]
  exact h2 i

variable {c : Ctx} {h : ProjectiveModelSetting c}

def IsSectionKilledBy {T : Type} [CommRing T] (u : NaiveModuliObject₂ h.i T) (j : J h) (cc : c.D.Z) : Prop :=
  sJ u j ≫ Hom.m (End.h (u.ι (cc : c.D.O))) = e0 u.X

theorem e0_comp_of_isBC {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'} {g : ℕ} {X : AbS R g} {X' : AbS R' g}
    {gA : X'.A ⟶ X.A} (hb : IsBC φ X X' gA) : e0 X' ≫ gA = spm φ ≫ e0 X := by
  have h1 := congrArg Subtype.val (map_zero (UnitaryAlgebraSetting.toB hb (𝟙 _)))
  rw [zero_val] at h1
  exact h1.trans (by simp)

theorem Ez_iff_of_baseChange {T T' : Type} [CommRing T] [CommRing T'] {φ : T →+* T'} {u : NaiveModuliObject₂ h.i T} {u' : NaiveModuliObject₂ h.i T'}
    {g : u'.X.A ⟶ u.X.A} (hb : u.IsNaiveObjectBaseChange₂ φ u' g) {j : J h} {cc : c.D.Z} :
    IsSectionKilledBy u' j cc ↔ spm φ ≫ sJ u j ≫ Hom.m (End.h (u.ι (cc : c.D.O))) = spm φ ≫ e0 u.X := by
  have key : (sJ u' j ≫ Hom.m (End.h (u'.ι (cc : c.D.O)))) ≫ g =
      spm φ ≫ sJ u j ≫ Hom.m (End.h (u.ι (cc : c.D.O))) := by
    rw [Category.assoc, hb.2.1, ← Category.assoc, sJ_comp_of_baseChange hb j, Category.assoc]
  constructor
  · intro e
    rw [← key, ← e0_comp_of_isBC hb.1]
    exact congrArg (· ≫ g) e
  · intro e
    apply hb.1.pb.hom_ext
    · rw [key, e, e0_comp_of_isBC hb.1]
    · rw [Category.assoc, Hom.over, sJ_comp_structureMap, e0_f]

theorem isSectionKilledBy_of_iso {T : Type} [CommRing T] {u u' : NaiveModuliObject₂ h.i T} {θ : Hom u.X u'.X} (hi : IsIso (Hom.m θ)) (lin : IsOrderLinearHom u.ι u'.ι θ)
    (hj : ∀ j, sJ u j ≫ Hom.m θ = sJ u' j) {j : J h} {cc : c.D.Z} (E : IsSectionKilledBy u' j cc) : IsSectionKilledBy u j cc := by
  apply (cancel_mono (Hom.m θ)).1
  have h1 : e0 u.X ≫ Hom.m θ = e0 u'.X := congrArg Subtype.val (map_zero (Hom.app θ (𝟙 _)))
  rw [h1, Category.assoc, isOrderLinearHom_iff.1 lin, ← Category.assoc, hj]
  exact E

theorem isSectionKilledBy_of_adm {Ω : Type} [Field Ω] {s : 𝓞 c.k →+* Ω} {u : NaiveModuliObject₂ h.i Ω} (hA : u.Adm s) (j : J h)
    (cc : c.D.Z) (hm : (cc : c.D.O) • yJ h j ∈ c.D.Λ) : IsSectionKilledBy u j cc := by
  obtain ⟨-, μ, hP, hQ⟩ := hA
  have hy : (μ.η (yJ h j)).1 = sJ u j := by
    cases j with
    | inl j => exact (hP j).trans (by rw [specMap_algebraMap_field_self, Category.id_comp]; rfl)
    | inr s => exact (hQ s).trans (by rw [specMap_algebraMap_field_self, Category.id_comp]; rfl)
  have h1 : orderActionOnPoints u.ι (cc : c.D.O) (μ.η (yJ h j)) = 0 := by rw [← μ.lin, (μ.ker _).2 hm]
  have h2 := congrArg Subtype.val h1
  rw [Hom.app_val, hy, zero_val, specMap_algebraMap_field_self, Category.id_comp] at h2
  exact h2

theorem isSectionKilledBy_of_point (H : Hy) {T : Type} [CommRing T] (s : h.R →+* T) (u : NaiveModuliObject₂ h.i T) (x : Sp T ⟶ h.S.X) (U : h.S.X.Opens)
    (hU : IsAffineOpen U) (hxU : ⊤ ≤ x ⁻¹ᵁ U) (hx : x ≫ h.S.c = h.S.pt s u) (j : J h) (cc : c.D.Z)
    (hm : (cc : c.D.O) • yJ h j ∈ c.D.Λ) : IsSectionKilledBy u j cc := by
  obtain ⟨T₀, _, _, sU, e, he, hfac, hpts⟩ := ShimuraModelExistence.affPts H.cl h.S U hU
  obtain ⟨ψ, hψ⟩ := hfac T x hxU
  obtain ⟨uU, huU⟩ := h.S.pt_surj sU (e ≫ h.S.c) (by rw [Category.assoc]; exact he)
  have KU : IsSectionKilledBy uU j cc := by
    have hsep := uU.X.bundle.proper
    refine eq_of_pts uU.X.f _ _ (by rw [Category.assoc, Hom.over, sJ_comp_structureMap, e0_f]) fun f hf => ?_
    obtain ⟨κ', _, φ, hφf, hinj⟩ := hpts f hf
    have : CharZero h.R := ⟨fun a b e => Nat.cast_injective (R := c.Ω) (by
      have := congrArg (ιR h) e
      simpa using this)⟩
    have : CharZero κ' := ShimuraModelExistence.charZero_of_inj _ hinj
    let σ := (algebraMap κ' (AlgebraicClosure κ')).comp φ
    obtain ⟨u', gA, hbc⟩ := (H.ob c.k c.D T₀ (AlgebraicClosure κ') σ).1 h.i uU
    have hadm := ShimuraModelExistence.adm_of_pt h.S sU uU e huU.symm σ u' gA hbc ((algebraMap κ' _).injective.comp hinj)
    exact ⟨AlgebraicClosure κ', inferInstance, σ,
      fun h0 => hφf ((algebraMap κ' (AlgebraicClosure κ')).injective (by rw [map_zero]; exact h0)),
      (Ez_iff_of_baseChange hbc).1 (isSectionKilledBy_of_adm hadm j cc hm)⟩
  obtain ⟨u'', g'', hbc''⟩ := (H.ob c.k c.D T₀ T ψ).1 h.i uU
  have hs : ψ.comp sU = s := by
    have h1 : spm (ψ.comp sU) = spm s := by
      rw [AbS.specMap_comp₂₈, ← he, ← h.S.pt_over s u, ← hx, hψ]; simp only [Sh.f, Category.assoc]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  subst hs
  have hiso : u.Iso u'' := (h.S.pt_iff _ u u'').1 (by
    rw [h.S.pt_bc sU ψ uU u'' g'' hbc'', huU, ← Category.assoc, ← hψ, hx])
  obtain ⟨θ, a, b, -, d, f⟩ := hiso
  have E'' : IsSectionKilledBy u'' j cc := (Ez_iff_of_baseChange hbc'').2 (congrArg (spm ψ ≫ ·) KU)
  refine isSectionKilledBy_of_iso a b ?_ E''
  rintro (j | s)
  · exact d j
  · exact f s

end ReductionValuativeLifting
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ReductionValuativeLifting
open AbS Cl Lvc
variable {c : Ctx} {h : ProjectiveModelSetting c}

theorem not_w_nat {n : ℕ} (hn : ¬ c.l.p ∣ n) : ∃ a b : ℤ, (n : 𝓞 c.k) ∉ c.w.asIdeal ∧ (n : ℤ) * a + c.l.p * b = 1 := by
  have hc : IsCoprime (n : ℤ) (c.l.p : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd c.l.prime).2 hn).symm
  obtain ⟨a, b, e⟩ := hc
  refine ⟨a, b, fun hm => ?_, by rw [← e]; ring⟩
  have h1 : (1 : 𝓞 c.k) ∈ c.w.asIdeal := by
    have e' : (1 : 𝓞 c.k) = (a : 𝓞 c.k) * n + (b : 𝓞 c.k) * c.l.p := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 c.k) e.symm
    rw [e']
    exact add_mem (Ideal.mul_mem_left _ _ hm) (Ideal.mul_mem_left _ _ c.l.p_mem)
  exact c.w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem et_J (j : J h) : ∃ cc : c.D.Z, c.l.EtC cc ∧ (cc : c.D.O) • yJ h j ∈ c.D.Λ := by
  cases j with
  | inr s => exact h.good.2.2 s
  | inl j =>
    obtain ⟨a, b, h1, e⟩ := not_w_nat h.good.1
    refine ⟨(h.i.n : c.D.Z), ⟨by rwa [map_natCast], (a : c.D.Z), 0, -(b : c.D.Z), ?_⟩, ?_⟩
    · have := congrArg (Int.cast : ℤ → c.D.Z) e
      push_cast at this
      rw [mul_zero, add_zero, ← this]; ring
    · have e1 : (((h.i.n : c.D.Z)) : c.D.O) = (h.i.n : c.D.O) := by simp
      rw [e1, Nat.cast_smul_eq_nsmul]
      show _ • ((h.i.n : ℚ)⁻¹ • c.D.e j) ∈ _
      rw [nsmul_inv _ (by have := h.i.hn; omega)]
      exact c.D.e_mem j

variable (B : c.B) (j : ℕ) (hj : 0 < j)

abbrev MaximalIdealPowQuotient₂ : Type := B.O ⧸ maximalIdeal B.O ^ j
abbrev maximalIdealPowQuotientMap : B.O →+* MaximalIdealPowQuotient₂ B j := Ideal.Quotient.mk _
abbrev ρB : B.O →+* c.κ := (residue c.𝒪).comp B.inc

theorem ρB_max {a : B.O} (ha : a ∈ maximalIdeal B.O) : ρB B a = 0 := by
  have h1 : B.inc a ∈ maximalIdeal c.𝒪 := by
    by_contra hu
    exact ha (isUnit_of_map_unit B.inc _ (by simpa using hu))
  exact (residue_eq_zero_iff _).2 h1

include hj in
theorem ρB_pow {a : B.O} (ha : a ∈ maximalIdeal B.O ^ j) : ρB B a = 0 :=
  ρB_max B (Ideal.pow_le_self hj.ne' ha)

def rb : MaximalIdealPowQuotient₂ B j →+* c.κ := Ideal.Quotient.lift _ (ρB B) fun _ ha => ρB_pow B j hj ha

theorem rb_comp_qB : (rb B j hj).comp (maximalIdealPowQuotientMap B j) = ρB B := RingHom.ext fun _ => rfl

theorem exists_ker_pow_eq_bot : ∃ n, (RingHom.ker (rb B j hj)) ^ n = ⊥ := by
  refine ⟨j, le_bot_iff.1 ?_⟩
  have h1 : RingHom.ker (rb B j hj) ≤ (maximalIdeal B.O).map (maximalIdealPowQuotientMap B j) := by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine Ideal.mem_map_of_mem _ ?_
    by_contra hu
    have hu' : IsUnit a := by simpa using hu
    have : IsUnit (ρB B a) := hu'.map (ρB B)
    have e : ρB B a = 0 := hx
    rw [e] at this
    exact not_isUnit_zero this
  refine (Ideal.pow_right_mono h1 j).trans ?_
  rw [← Ideal.map_pow]
  exact (Ideal.map_quotient_self (maximalIdeal B.O ^ j)).le

theorem B_unit {x : 𝓞 c.k} (hx : x ∉ c.w.asIdeal) : IsUnit (B.s₀ x) := by
  have : B.inc (B.s₀ x) = c.s x := RingHom.congr_fun B.s_eq x
  exact isUnit_of_map_unit B.inc _ (by rw [this]; exact unit_of_not_w hx)

theorem B_max {x : 𝓞 c.k} (hx : x ∈ c.w.asIdeal) : B.s₀ x ∈ maximalIdeal B.O := fun hu => by
  have : B.inc (B.s₀ x) = c.s x := RingHom.congr_fun B.s_eq x
  exact (s_w hx) (by rw [← this]; exact IsUnit.map B.inc hu)

end ReductionValuativeLifting
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ReductionValuativeLifting
open AbS Cl Lvc
variable {c : Ctx} {h : ProjectiveModelSetting c}

theorem Can.pJ {B : c.B} {p : c.P} (C : Can h B p) (j : J h) :
    (p.μ.η (yJ h j)).1 ≫ C.gA = spm B.O.subtype ≫ sJ C.v j := by
  cases j with
  | inl j => exact C.pP j
  | inr s => exact C.pQ s

theorem specialization_eq_reduction_section {B : c.B} {p : c.P} (M : c.M B p) (C : Can h B p) (e : Hom M.u.X C.v.X) (he : M.gA ≫ Hom.m e = C.gA)
    (j : J h) : spv M (yJ h j) ≫ M.gv ≫ Hom.m e = spm (ρB B) ≫ sJ C.v j := by
  obtain ⟨z, a, b, d⟩ := M.specialisation_spec (yJ h j)
  have := C.v.X.bundle.proper
  have hz : z ≫ Hom.m e = spm B.inc ≫ sJ C.v j := by
    refine (existsUnique_valuative_lift c.𝒪 C.v.X.f _ (spm B.inc) (by rw [Category.assoc, Category.assoc, Hom.over, a])).unique
      (y₁ := z ≫ Hom.m e) (y₂ := spm B.inc ≫ sJ C.v j)
      ⟨by rw [Category.assoc, Hom.over, a], rfl⟩ ⟨by rw [Category.assoc, sJ_comp_structureMap, Category.comp_id], ?_⟩
    rw [← Category.assoc, ← specMap_subtype_eq_comp, ← C.pJ j, ← Category.assoc, b, Category.assoc, he]
  show spv M (yJ h j) ≫ M.gv ≫ Hom.m e = _
  have d' : spm (residue c.𝒪) ≫ z = spv M (yJ h j) ≫ M.gv := d
  rw [← Category.assoc, ← d', Category.assoc, hz, AbS.specMap_comp₂₈, Category.assoc]

theorem side (H : Hy) (rig : Rigid) (cr : ClRigid) {B : c.B} {p : c.P} (hSH : B.IsStrictlyHenselianSubring) (M : c.M B p) (C : Can h B p) (j : ℕ)
    (hj : 0 < j) : ∃ (n : NaiveModuliObject₂ h.i (MaximalIdealPowQuotient₂ B j)) (hkn : KEq n.X n.u.pol c.t) (gn : n.X.A ⟶ C.v.X.A) (ei : Hom C.v.X M.u.X)
      (h₁ : M.v.X.A ⟶ n.X.A), C.v.IsNaiveObjectBaseChange₂ (maximalIdealPowQuotientMap B j) n gn ∧ M.u.IsPolarisedObjectBaseChange (maximalIdealPowQuotientMap B j) (toP h n hkn) (gn ≫ Hom.m ei) ∧
      (toP h n hkn).IsPolarisedObjectBaseChange (rb B j hj) M.v h₁ ∧ h₁ ≫ gn ≫ Hom.m ei = M.gv ∧
      ∀ j', spv M (yJ h j') ≫ h₁ = spm (rb B j hj) ≫ sJ n j' := by
  obtain ⟨e, he, he'⟩ : ∃ e : Hom M.u.X C.v.X, PObj.IsIsoBy M.u (toP h C.v C.hk) e ∧ M.gA ≫ Hom.m e = C.gA :=
    exists_model_iso rig cr H.db hSH M C.M
  obtain ⟨ei, hei, e1, e2⟩ := isoBy_inv he
  obtain ⟨n, gn, hbn⟩ := (H.ob c.k c.D B.O (MaximalIdealPowQuotient₂ B j) (maximalIdealPowQuotientMap B j)).1 h.i C.v
  have hkn := kEq_pol_of_baseChange H hbn C.hk
  have hPn := toP_baseChange hbn C.hk hkn
  have bU := baseChange_comp_of_isIsoBy hei (isoBy_id (toP h n hkn)) hPn
  have bV := baseChange_comp_of_isIsoBy he (isoBy_id M.v) M.bcv
  simp only [Hom.m_id, Category.id_comp] at bU bV
  have w : (M.gv ≫ Hom.m e) ≫ C.v.X.f = (M.v.X.f ≫ spm (rb B j hj)) ≫ spm (maximalIdealPowQuotientMap B j) := by
    rw [Category.assoc, Hom.over, M.bcv.1.pb.w, Category.assoc, ← AbS.specMap_comp₂₈, rb_comp_qB]
  let h₁ := hbn.1.pb.lift _ _ w
  have f1 : h₁ ≫ gn = M.gv ≫ Hom.m e := hbn.1.pb.lift_fst _ _ _
  have f2 : h₁ ≫ n.X.f = M.v.X.f ≫ spm (rb B j hj) := hbn.1.pb.lift_snd _ _ _
  have bW : (toP h n hkn).IsPolarisedObjectBaseChange (rb B j hj) M.v h₁ := by
    refine baseChange_of_baseChange_comp hPn ?_ f2
    rw [rb_comp_qB, f1]; exact bV
  refine ⟨n, hkn, gn, ei, h₁, hbn, bU, bW, ?_, fun j' => ?_⟩
  · rw [← Category.assoc, f1, Category.assoc]
    erw [e1]
    rw [Category.comp_id]
  · apply hbn.1.pb.hom_ext
    · rw [Category.assoc, f1, specialization_eq_reduction_section M C e he' j', Category.assoc, sJ_comp_of_baseChange hbn j', ← Category.assoc,
        ← AbS.specMap_comp₂₈, rb_comp_qB]
    · rw [Category.assoc, f2, ← Category.assoc, specialization_comp_structureMap, Category.assoc, sJ_comp_structureMap]
      simp

theorem lift_mono {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'} (hφ : Function.Surjective φ) {g : ℕ} {X : AbS R g}
    {X' : AbS R' g} {gA : X'.A ⟶ X.A} (hb : IsBC φ X X' gA) {W : SmallScheme₄} (a b : W ⟶ X'.A) (e : a ≫ gA = b ≫ gA) : a = b := by
  have : IsClosedImmersion (spm φ) := IsClosedImmersion.spec_of_surjective _ hφ
  apply hb.pb.hom_ext e
  apply (cancel_mono (spm φ)).1
  rw [Category.assoc, Category.assoc, ← hb.pb.w, ← Category.assoc, e, Category.assoc]

end ReductionValuativeLifting
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ReductionValuativeLifting
open AbS Cl Lvc
variable {c : Ctx} {h : ProjectiveModelSetting c}

theorem spm_algebraMap_self {K : Type} [CommRing K] : spm (algebraMap K K) = 𝟙 _ := by
  rw [Algebra.algebraMap_self]; exact specMap_id₁₀

theorem sect_eq (H : Hy) {B : c.B} (j : ℕ) (hj : 0 < j) {n n' : NaiveModuliObject₂ h.i (MaximalIdealPowQuotient₂ B j)} {ψ : Hom n.X n'.X} (hl : IsOrderLinearHom n.ι n'.ι ψ)
    (hK : KottwitzCondition₂ c.D ((maximalIdealPowQuotientMap B j).comp B.s₀) n'.X n'.ι) (j' : J h) (cc : c.D.Z) (hE : c.l.EtC cc) (E : IsSectionKilledBy n j' cc)
    (E' : IsSectionKilledBy n' j' cc) (hred : spm (rb B j hj) ≫ sJ n j' ≫ Hom.m ψ = spm (rb B j hj) ≫ sJ n' j') :
    sJ n j' ≫ Hom.m ψ = sJ n' j' := by
  have over₁ : (sJ n j' ≫ Hom.m ψ) ≫ n'.X.f = spm (algebraMap _ _) := by
    rw [Category.assoc, Hom.over, sJ_comp_structureMap, spm_algebraMap_self]
  have over₂ : sJ n' j' ≫ n'.X.f = spm (algebraMap _ _) := by rw [sJ_comp_structureMap, spm_algebraMap_self]
  let a₁ : n'.X.P (MaximalIdealPowQuotient₂ B j) := ⟨sJ n j' ≫ Hom.m ψ, over₁⟩
  let a₂ : n'.X.P (MaximalIdealPowQuotient₂ B j) := ⟨sJ n' j', over₂⟩
  have hz : (0 : n'.X.P (MaximalIdealPowQuotient₂ B j)).1 = e0 n'.X := by rw [zero_val, spm_algebraMap_self, Category.id_comp]
  have ha : orderActionOnPoints n'.ι (cc : c.D.O) a₁ = 0 := Subtype.ext (by
    show (sJ n j' ≫ Hom.m ψ) ≫ Hom.m (End.h (n'.ι (cc : c.D.O))) = _
    rw [hz, Category.assoc, ← isOrderLinearHom_iff.1 hl, ← Category.assoc]
    have E1 : sJ n j' ≫ Hom.m (End.h (n.ι (cc : c.D.O))) = e0 n.X := E
    rw [E1]
    exact congrArg Subtype.val (map_zero (Hom.app ψ (𝟙 _))))
  have hb : orderActionOnPoints n'.ι (cc : c.D.O) a₂ = 0 := Subtype.ext (by
    show sJ n' j' ≫ Hom.m (End.h (n'.ι (cc : c.D.O))) = _
    rw [hz]; exact E')
  have := sec_eq c.l ((maximalIdealPowQuotientMap B j).comp B.s₀) (fun x hx => (B_unit B hx).map (maximalIdealPowQuotientMap B j))
    (fun x hx => ⟨j, by
      rw [RingHom.comp_apply, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow (B_max B hx) j⟩) hK cc hE (rb B j hj) (exists_ker_pow_eq_bot B j hj) a₁ a₂ ha hb hred
  exact congrArg Subtype.val this

theorem cong_iff (H : Hy) (rig : Rigid) (cr : ClRigid) {B : c.B} {p p' : c.P} (M : c.M B p) (M' : c.M B p')
    {y y' : Sp B.O ⟶ h.S.X} (j : ℕ) (hSH : B.IsStrictlyHenselianSubring) (o : h.Over B p y) (o' : h.Over B p' y') (hj : 0 < j) :
    spm (Ideal.Quotient.mk (maximalIdeal B.O ^ j)) ≫ y = spm (Ideal.Quotient.mk (maximalIdeal B.O ^ j)) ≫ y' ↔
      ∃ θ, M.Match M' h.i.Pts θ ∧ M.Cong M' j θ := by
  obtain ⟨C, hr, hy⟩ := exists_can H o
  obtain ⟨C', hr', hy'⟩ := exists_can H o'
  have hr₀ : C.r₀ = C'.r₀ := RingHom.ext fun a => inc_inj B
    ((RingHom.congr_fun hr a).trans (RingHom.congr_fun hr' a).symm)
  obtain ⟨n, hkn, gn, ei, h₁, hbn, bU, bW, g1, sp1⟩ := side H rig cr hSH M C j hj
  obtain ⟨n', hkn', gn', ei', h₁', hbn', bU', bW', g1', sp1'⟩ := side H rig cr hSH M' C' j hj
  have hpt : h.S.pt ((maximalIdealPowQuotientMap B j).comp C.r₀) n = spm (maximalIdealPowQuotientMap B j) ≫ y ≫ h.S.c := by
    rw [h.S.pt_bc C.r₀ (maximalIdealPowQuotientMap B j) C.v n gn hbn, hy]
  have hpt' : h.S.pt ((maximalIdealPowQuotientMap B j).comp C.r₀) n' = spm (maximalIdealPowQuotientMap B j) ≫ y' ≫ h.S.c := by
    rw [hr₀, h.S.pt_bc C'.r₀ (maximalIdealPowQuotientMap B j) C'.v n' gn' hbn', hy']
  constructor
  · intro E
    have hiso : n.Iso n' := (h.S.pt_iff _ n n').1 (by
      rw [hpt, hpt', ← Category.assoc, E, Category.assoc])
    obtain ⟨ψ, hψ, hjs⟩ := (iso_iff hkn hkn').1 hiso
    have b3 := baseChange_comp_of_isIsoBy hψ (isoBy_id M.v) bW
    obtain ⟨θ, hθ, θe⟩ := exists_iso_of_baseChange b3 bW'
    simp only [Hom.m_id, Category.id_comp] at θe
    refine ⟨θ, ⟨hθ, fun z hz => ?_⟩, toP h n hkn, toP h n' hkn', _, _, h₁, h₁', ψ, bU, bU', g1, g1', hψ, θe.symm⟩
    obtain ⟨j', rfl⟩ := pts_iff.1 hz
    refine Subtype.ext ?_
    show spv M (yJ h j') ≫ Hom.m θ = spv M' (yJ h j')
    apply bW'.1.pb.hom_ext
    · rw [Category.assoc, θe, sp1' j', ← Category.assoc, sp1 j', Category.assoc]
      erw [hjs j']
    · rw [Category.assoc, Hom.over, specialization_comp_structureMap, specialization_comp_structureMap]
  · rintro ⟨θ, ⟨hθ, hs⟩, u₁, u₁', g, g', hh, hh', θ₁, b1, b1', c1, c1', hθ₁, cm⟩
    obtain ⟨a, ha, ae⟩ := exists_iso_of_baseChange b1 bU
    obtain ⟨a', ha', ae'⟩ := exists_iso_of_baseChange b1' bU'
    obtain ⟨ai, hai, ai1, ai2⟩ := isoBy_inv ha
    have hs₁ : Function.Surjective (maximalIdealPowQuotientMap B j) := Ideal.Quotient.mk_surjective
    have hhh : hh ≫ Hom.m a = h₁ := lift_mono hs₁ bU.1 _ _ (by
      rw [Category.assoc, ae, c1, g1])
    have hhh' : hh' ≫ Hom.m a' = h₁' := lift_mono hs₁ bU'.1 _ _ (by
      rw [Category.assoc, ae', c1', g1'])
    let ψ : Hom n.X n'.X := Hom.comp a' (Hom.comp θ₁ ai)
    have hψ : PObj.IsIsoBy (toP h n hkn) (toP h n' hkn') ψ := isoBy_comp (isoBy_comp hai hθ₁) ha'
    have hK : KottwitzCondition₂ c.D ((maximalIdealPowQuotientMap B j).comp B.s₀) n'.X n'.ι :=
      ((H.ob c.k c.D B.O (MaximalIdealPowQuotient₂ B j) (maximalIdealPowQuotientMap B j)).2.2 C'.v.X n'.X gn' C'.v.ι n'.ι hbn'.1 hbn'.2.1).1 B.s₀
        (B_unit B c.l.dis_notMem) C'.kott
    have sect : ∀ j', sJ n j' ≫ Hom.m ψ = sJ n' j' := fun j' => by
      obtain ⟨cc, hE, hm⟩ := et_J (h := h) j'
      obtain ⟨U, hU, hyU⟩ := exists_affine y
      obtain ⟨U', hU', hyU'⟩ := exists_affine y'
      have E1 := isSectionKilledBy_of_point H C.r₀ C.v y U hU hyU hy j' cc hm
      have E2 := isSectionKilledBy_of_point H C'.r₀ C'.v y' U' hU' hyU' hy' j' cc hm
      refine sect_eq H j hj hψ.2.1 hK j' cc hE ((Ez_iff_of_baseChange hbn).2 (congrArg (spm (maximalIdealPowQuotientMap B j) ≫ ·) E1))
        ((Ez_iff_of_baseChange hbn').2 (congrArg (spm (maximalIdealPowQuotientMap B j) ≫ ·) E2)) ?_
      have h3 : spv M (yJ h j') ≫ Hom.m θ = spv M' (yJ h j') := congrArg Subtype.val (hs _ (pts_iff.2 ⟨j', rfl⟩))
      have h4 : spv M (yJ h j') ≫ hh ≫ Hom.m θ₁ = spv M' (yJ h j') ≫ hh' := by
        rw [← h3, Category.assoc, ← cm]
      have A : spm (rb B j hj) ≫ sJ n j' = spv M (yJ h j') ≫ hh ≫ Hom.m a := by rw [← sp1 j', ← hhh]
      have A' : spm (rb B j hj) ≫ sJ n' j' = spv M' (yJ h j') ≫ hh' ≫ Hom.m a' := by rw [← sp1' j', ← hhh']
      have eψ : Hom.m ψ = Hom.m ai ≫ Hom.m θ₁ ≫ Hom.m a' := by
        show (Hom.m ai ≫ Hom.m θ₁) ≫ Hom.m a' = _
        rw [Category.assoc]
      rw [A', ← Category.assoc, A, eψ]
      have h5 := congrArg (· ≫ Hom.m a') h4
      simp only [Category.assoc] at h5 ⊢
      rw [reassoc_of% ai1]
      exact h5
    have hiso : n.Iso n' := (iso_iff hkn hkn').2 ⟨ψ, hψ, sect⟩
    have := (h.S.pt_iff ((maximalIdealPowQuotientMap B j).comp C.r₀) n n').2 hiso
    rw [hpt, hpt', ← Category.assoc, ← Category.assoc] at this
    exact (cancel_mono h.S.c).1 this

end ReductionValuativeLifting
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
open ReductionValuativeLifting

theorem redCalc_of_modelUniquenessDescent (hob : ModuliObjectBaseChange) (hsh : ShEx) (hlv : LevelStructureCalculus) (hent : Entry) (hrc : RelCalc) (hdb : ModelUniquenessDescent)
    (hsl : SpecialPointIsReduction) : RedCalc := by
  intro c h
  have H : Hy := ⟨hob, hsh, hlv, hent, hrc, hdb, hsl, clos_holds⟩
  have cr : ClRigid := clRigid_of_bcEx bcEx_holds
  refine ⟨fun p => ?_, fun z hz => red_surj h H z hz, over_ex h H, fun B p y o => ⟨?_, red_of_over h o⟩,
    fun B B' p p' M M' z z' σ r r' hσ => frob_iff H M M' σ r r' hσ,
    fun B B' p p' M M' z z' r r' => match_iff H M M' r r',
    fun B p p' M M' y y' j hSH o o' hj => cong_iff H rigid_holds₂ cr M M' j hSH o o' hj⟩
  · obtain ⟨u, y, l, a, b⟩ := red_ex h H p
    exact ⟨spm (residue c.𝒪) ≫ y, ⟨u, y, l, a, b, rfl⟩, fun z hz => red_uniq' h H p z _ hz ⟨u, y, l, a, b, rfl⟩⟩
  · exact ⟨(exists_can H o).choose.M⟩

end UnitaryShimuraModels
end
end
