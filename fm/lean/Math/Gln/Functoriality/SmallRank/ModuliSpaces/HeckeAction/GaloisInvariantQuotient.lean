import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.LevelGroupConjugation
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.StrictlyHenselianRings
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LevelStructure
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.HasseInvariant
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ValuationRingHomomorphisms
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.GaloisDescent
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing NumberField
open scoped Matrix
noncomputable section
namespace UnitaryShimuraModels
namespace CanonicalSubgroupRationality
open AbS Cl

theorem locIsoOnBase_tp {S : Type} [CommRing S] {A : SmallScheme₄} (f : A ⟶ Sp S) {M N : A.Modules}
    (h : Polarisation.LocIsoOnBase f M N) : ∀ n, Polarisation.LocIsoOnBase f (tp M n) (tp N n)
  | 0 => (Polarisation.LocIsoOnBase.equivalence _).refl _
  | n + 1 => (locIsoOnBase_tp f h n).tensor h

variable (c : Ctx) {B : c.B} {p p' : c.P}

theorem sub_eq (B : c.B) : B.O.subtype = c.𝒪.subtype.comp B.inc := RingHom.ext fun x => (B.inc_val x).symm

theorem twist_W (σ : c.Ω →+* c.Ω) (σ₀ : c.𝒪 →+* c.𝒪) (h1 : c.𝒪.subtype.comp σ₀ = σ.comp c.𝒪.subtype)
    (h2 : (residue c.𝒪).comp σ₀ = residue c.𝒪) (h3 : σ₀.comp B.inc = B.inc) (M : c.M B p)
    (hb : InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange σ p p') : ∃ M' : c.M B p', M'.W c.l = M.W c.l := by
  obtain ⟨g, hg, hη⟩ := hb
  have hfix : σ.comp B.O.subtype = B.O.subtype := by
    rw [sub_eq, ← RingHom.comp_assoc, ← h1, RingHom.comp_assoc, h3]
  have hinv : Inv p.L := p.inv
  refine ⟨{ u := M.u, va := M.va, kott := M.kott, gA := g ≫ M.gA, bc := ?_, lin := ?_, pol := ?_,
            v := M.v, gv := M.gv, bcv := M.bcv, sp := M.sp, specialisation_spec := ?_ }, rfl⟩
  · have := AbelianSchemeRigidity.IsBC.comp' M.bc hg.1
    rwa [hfix] at this
  · intro b
    rw [← Category.assoc, hg.2.1 b, Category.assoc, M.lin b, Category.assoc]
  · have E := Polarisation.LocIsoOnBase.equivalence (g := p'.X.f)
    have s1 : LocallyIsomorphicOnBase p'.X (pb (g ≫ M.gA) M.u.L) (pb g (pb M.gA M.u.L)) := E.symm (GaloisDescentOfHomomorphisms.locIsoOnBase_pb_pb_comp _ _ _ _)
    have s2 : LocallyIsomorphicOnBase p'.X (pb g (pb M.gA M.u.L)) (pb g (tp p.L c.t)) :=
      Polarisation.LocIsoOnBase.pullback_of_comp_eq p'.X.f g (spm σ) hg.1.pb.w M.pol
    have s3 : LocallyIsomorphicOnBase p'.X (pb g (tp p.L c.t)) (tp (pb g p.L) c.t) :=
      Cl.locIso_of_iso _ (LevelStructurePoints.nonempty_pb_tp_iso_tp_pb g hinv c.t)
    have s4 : LocallyIsomorphicOnBase p'.X (tp (pb g p.L) c.t) (tp p'.L c.t) := locIsoOnBase_tp _ hg.2.2 c.t
    exact E.trans s1 (E.trans s2 (E.trans s3 s4))
  · intro y
    obtain ⟨z, hz, hz1, hz2⟩ := M.specialisation_spec y
    refine ⟨spm σ₀ ≫ z, ?_, ?_, ?_⟩
    · rw [Category.assoc, hz, ← AbelianSchemeRigidity.specMap_comp₂₉, h3]
    · rw [← Category.assoc, ← AbelianSchemeRigidity.specMap_comp₂₉, h1, AbelianSchemeRigidity.specMap_comp₂₉, Category.assoc, hz1, ← Category.assoc,
        ← Category.assoc, hη y, Category.assoc]
    · rw [← Category.assoc, ← AbelianSchemeRigidity.specMap_comp₂₉, h2, hz2]

theorem col_zero_eq_zero_and_inv_col_zero_eq_zero {k : Type} [Field k] {N : ℕ} [NeZero N] {A A' : Matrix (Fin N) (Fin N) k}
    {W : Submodule k (Fin N → k)} (hW : W = Submodule.span k {Pi.single 0 1}) (hc : W = W.comap A.mulVecLin)
    (hAA : A * A' = 1) : (∀ i, i ≠ 0 → A i 0 = 0) ∧ ∀ i, i ≠ 0 → A' i 0 = 0 := by
  have e0 : (Pi.single 0 1 : Fin N → k) ∈ W := by rw [hW]; exact Submodule.mem_span_singleton_self _
  have col : ∀ (C : Matrix (Fin N) (Fin N) k), C.mulVec (Pi.single 0 1) ∈ W → ∀ i, i ≠ 0 → C i 0 = 0 := by
    intro C hC i hi
    rw [hW, Submodule.mem_span_singleton] at hC
    obtain ⟨a, ha⟩ := hC
    have := congrFun ha i
    simpa [Matrix.mulVec_single, hi] using this.symm
  refine ⟨col A ?_, col A' ?_⟩
  · have : (Pi.single 0 1 : Fin N → k) ∈ W.comap A.mulVecLin := hc ▸ e0
    exact this
  · rw [hc]
    show A.mulVecLin (A'.mulVec _) ∈ W
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
    exact e0

theorem det_diag {k : Type} [CommRing k] {N : ℕ} [NeZero N] {A : Matrix (Fin N) (Fin N) k}
    (h0 : ∀ i j, i ≠ j → A i j = 0) (h1 : ∀ i, i ≠ 0 → A i i = 1) : A.det = A 0 0 := by
  have : A = Matrix.diagonal fun i => A i i := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · rw [h0 i j h, Matrix.diagonal_apply_ne _ h]
  rw [this, Matrix.det_diagonal, Finset.prod_eq_single 0]
  · simp
  · intro i _ hi; simpa using h1 i hi
  · simp

theorem fix_pt (tc : TowerPointCalculus) (ob : ModuliObjectBaseChange) (lv : LevelStructureCalculus) (rc : RelCalc) (ig : IgusaCalculus) (h : ProjectiveModelSetting c) {q : c.P}
    (M : c.M B p) (y : Sp B.O ⟶ h.S.X) (d : c.D.G) (a₀ : ℕ) (hO : h.Over B p y) (hStd : M.Std c.l)
    (hR : Rel d p q) (hF : c.l.FrT d a₀) (hP : c.l.InP d)
    (hI : ∀ i j, i ≠ 0 → j ≠ 0 → c.l.cw d i j = if i = j then 1 else 0) (hD : ∀ j, j ≠ 0 → c.l.cw d 0 j = 0)
    (u : NaiveModuliObject₂ h.i c.Ω) (hu : IsImageAtLevel₂ h.i q u)
    (σ : c.Ω →+* c.Ω) (σ₀ : c.𝒪 →+* c.𝒪) (h1 : c.𝒪.subtype.comp σ₀ = σ.comp c.𝒪.subtype)
    (h2 : (residue c.𝒪).comp σ₀ = residue c.𝒪) (h3 : σ₀.comp B.inc = B.inc) :
    spm σ ≫ h.S.pt (c.𝒪.subtype.comp h.r) u = h.S.pt (c.𝒪.subtype.comp h.r) u := by
  obtain ⟨u₀, r₀, hL₀, hr, hy1, hy2⟩ := hO
  have hfixI : σ.comp (c.𝒪.subtype.comp B.inc) = c.𝒪.subtype.comp B.inc := by
    rw [← RingHom.comp_assoc, ← h1, RingHom.comp_assoc, h3]
  have hfix : σ.comp B.O.subtype = B.O.subtype := by rw [sub_eq, hfixI]
  have hs' : σ.comp (c.𝒪.subtype.comp c.s) = c.𝒪.subtype.comp c.s := by
    rw [← B.s_eq, ← RingHom.comp_assoc, ← RingHom.comp_assoc, ← RingHom.comp_assoc,
      show (σ.comp c.𝒪.subtype).comp B.inc = σ.comp (c.𝒪.subtype.comp B.inc) from rfl, hfixI]
  have hs : σ.comp (c.𝒪.subtype.comp h.r) = c.𝒪.subtype.comp h.r := by
    rw [← hr, ← RingHom.comp_assoc, ← RingHom.comp_assoc, ← RingHom.comp_assoc,
      show (σ.comp c.𝒪.subtype).comp B.inc = σ.comp (c.𝒪.subtype.comp B.inc) from rfl, hfixI]
  have hdis : IsUnit ((c.𝒪.subtype.comp c.s) c.D.dis) := by
    have := (GaloisDescentOfHomomorphisms.isUnit_structureMap_dis c B).map (c.𝒪.subtype.comp B.inc)
    have e : (c.𝒪.subtype.comp B.inc) (B.s₀ c.D.dis) = (c.𝒪.subtype.comp c.s) c.D.dis :=
      congrArg (fun f : 𝓞 c.k →+* c.𝒪 => ((f c.D.dis : c.𝒪) : c.Ω)) B.s_eq
    rwa [e] at this
  obtain ⟨T1, T2, -, T4, -⟩ := tc c.k c.D c.Ω c.Ω _ _ σ hs' hdis
  obtain ⟨p', hp'⟩ := T1 p
  obtain ⟨q', hq'⟩ := T1 q
  obtain ⟨u₀', g₀, hb₀⟩ := (ob c.k c.D c.Ω c.Ω σ).1 h.i u₀
  obtain ⟨u', g, hb⟩ := (ob c.k c.D c.Ω c.Ω σ).1 h.i u
  have hL₀' := T4 h.i p p' u₀ u₀' g₀ hp' hb₀ hL₀
  have hu' := T4 h.i q q' u u' g hq' hb hu
  have pb₀ := h.S.pt_bc (c.𝒪.subtype.comp h.r) σ u₀ u₀' g₀ hb₀
  have pb₁ := h.S.pt_bc (c.𝒪.subtype.comp h.r) σ u u' g hb
  rw [hs] at pb₀ pb₁
  have e₀ : h.S.pt (c.𝒪.subtype.comp h.r) u₀ = h.S.pt (c.𝒪.subtype.comp h.r) u₀' := by
    rw [pb₀, ← hy2, ← Category.assoc (spm σ), ← AbelianSchemeRigidity.specMap_comp₂₉, hfix]
  obtain ⟨-, -, L3⟩ := lv c.k c.D c.Ω _ h.i hdis
  obtain ⟨a, haK, hRa⟩ := (L3 p p' u₀ u₀' hL₀ hL₀').1 ((h.S.pt_iff _ _ _).1 e₀)
  obtain ⟨M', hW⟩ := twist_W c σ σ₀ h1 h2 h3 M hp'
  have hc := (ig c).1 B B p p' M M' a hRa
  rw [hW] at hc
  have hAA : c.l.cw a * c.l.cw a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  obtain ⟨hPa, hPa'⟩ := col_zero_eq_zero_and_inv_col_zero_eq_zero hStd hc hAA
  obtain ⟨-, r2, r3, -⟩ := rc c.k c.D c.Ω _
  have hRb : Rel (d⁻¹ * a * d) q q' := r2 _ _ _ _ _ (r2 _ _ _ _ _ (r3 _ _ _ hR) hRa) ((T2 p q p' q' d hp' hq').1 hR)
  have hd0 : ∀ i j, i ≠ j → c.l.cw d i j = 0 := fun i j hij => by
    by_cases hj : j = 0
    · subst hj; exact hP i hij
    · by_cases hi : i = 0
      · subst hi; exact hD j hj
      · rw [hI i j hi hj, if_neg hij]
  have hd1 : ∀ i, i ≠ 0 → c.l.cw d i i = 1 := fun i hi => by rw [hI i i hi hi, if_pos rfl]
  have hv : 1 ≤ Valued.v (c.l.cw d 0 0) := by
    rw [← det_diag hd0 hd1, hF.2.2.2]
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  have hK := conj_mem c.l h.i h.good haK hF.2.1 hPa hPa' hd0 hd1 hv
  have e₁ := (h.S.pt_iff (c.𝒪.subtype.comp h.r) _ _).2 ((L3 q q' u u' hu hu').2 ⟨_, hK, hRb⟩)
  rw [← pb₁, ← e₁]

end CanonicalSubgroupRationality
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped Pointwise
noncomputable section
namespace UnitaryShimuraModels
namespace CanonicalSubgroupRationality
open AbS

theorem desc_field {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] {X : SmallScheme₄} (x : Sp Ω ⟶ X)
    (h : ∀ σ : Ω ≃ₐ[K] Ω, spm ((σ : Ω →ₐ[K] Ω) : Ω →+* Ω) ≫ x = x) :
    ∃ xK : Sp K ⟶ X, spm (algebraMap K Ω) ≫ xK = x := by
  obtain ⟨U, hU, hx⟩ := ReductionValuativeLifting.exists_affine x
  have hr : Set.range x.base ⊆ Set.range hU.fromSpec.base := by
    rw [hU.range_fromSpec]
    rintro _ ⟨q, rfl⟩
    exact hx (show q ∈ (⊤ : (Sp Ω).Opens) from trivial)
  obtain ⟨x', hx'⟩ : ∃ x' : Sp Ω ⟶ Spec Γ(X, U), x' ≫ hU.fromSpec = x' ≫ hU.fromSpec ∧ x' ≫ hU.fromSpec = x :=
    ⟨IsOpenImmersion.lift hU.fromSpec x hr, rfl, IsOpenImmersion.lift_fac _ _ _⟩
  replace hx' := hx'.2
  obtain ⟨φ, rfl⟩ := Spec.map_surjective x'
  have hfix : ∀ (σ : Ω ≃ₐ[K] Ω) (a : Γ(X, U)), σ (φ.hom a) = φ.hom a := fun σ a => by
    have h1 := h σ
    rw [← hx', ← Category.assoc, cancel_mono] at h1
    have h2 : φ ≫ CommRingCat.ofHom ((σ : Ω →ₐ[K] Ω) : Ω →+* Ω) = φ := by
      apply Spec.map_injective
      rw [Spec.map_comp]; exact h1
    exact congrArg (fun t => t.hom a) h2
  have hmem : ∀ a, φ.hom a ∈ (algebraMap K Ω).range := fun a => by
    have := (InfiniteGalois.mem_bot_iff_fixed (k := K) (K := Ω) (φ.hom a)).2 fun σ => hfix σ a
    obtain ⟨z, hz⟩ := IntermediateField.mem_bot.1 this
    exact ⟨z, hz⟩
  let e : K ≃+* (algebraMap K Ω).range := RingEquiv.ofBijective (algebraMap K Ω).rangeRestrict
    ⟨fun a b hab => (algebraMap K Ω).injective (congrArg Subtype.val hab), (algebraMap K Ω).rangeRestrict_surjective⟩
  let φK : Γ(X, U) →+* K := e.symm.toRingHom.comp (φ.hom.codRestrict (algebraMap K Ω).range hmem)
  have hK : (algebraMap K Ω).comp φK = φ.hom := by
    ext a
    have := e.apply_symm_apply (φ.hom.codRestrict (algebraMap K Ω).range hmem a)
    exact congrArg Subtype.val this
  refine ⟨Spec.map (CommRingCat.ofHom φK) ≫ hU.fromSpec, ?_⟩
  rw [← hx', ← Category.assoc]
  congr 1
  rw [spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hK]
  rfl

theorem desc_pt {O Ω : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [HenselianLocalRing O]
    [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Algebra O Ω] [FaithfulSMul O Ω] [Algebra.IsAlgebraic O Ω]
    (𝒪 : ValuationSubring Ω) (ι : O →+* 𝒪) [IsLocalHom ι] (hι : 𝒪.subtype.comp ι = algebraMap O Ω)
    (hres : Function.Surjective ((residue 𝒪).comp ι)) {X : SmallScheme₄} {R : Type} [CommRing R] (f : X ⟶ Sp R)
    [IsProper f] (r₀ : R →+* O) (x : Sp Ω ⟶ X) (hx : x ≫ f = spm ((algebraMap O Ω).comp r₀))
    (hfix : ∀ (σ : Ω →+* Ω) (σ₀ : 𝒪 →+* 𝒪), 𝒪.subtype.comp σ₀ = σ.comp 𝒪.subtype →
      (residue 𝒪).comp σ₀ = residue 𝒪 → σ₀.comp ι = ι → spm σ ≫ x = x) :
    ∃ y : Sp O ⟶ X, y ≫ f = spm r₀ ∧ spm (algebraMap O Ω) ≫ y = x := by
  let K := FractionRing O
  let _ : Algebra K Ω := FractionRing.liftAlgebra O Ω
  have : IsScalarTower O K Ω := inferInstance
  have hιa : ∀ r : O, ((ι r : 𝒪) : Ω) = algebraMap O Ω r := fun r => congrArg (· r) hι
  have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective O K)
  have : CharZero K := (RingHom.charZero_iff (algebraMap K Ω).injective).2 inferInstance
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois K Ω := { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField, to_normal := IsAlgClosure.normal K Ω }
  let Ok : ValuationSubring K := 𝒪.comap (algebraMap K Ω)
  have hmem : ∀ r : O, algebraMap O K r ∈ Ok := fun r => by
    show algebraMap K Ω (algebraMap O K r) ∈ 𝒪
    rw [← IsScalarTower.algebraMap_apply, ← hιa]; exact (ι r).2
  let ρ : O →+* Ok := (algebraMap O K).codRestrict Ok.toSubring hmem
  let _ : Algebra O Ok := ρ.toAlgebra
  have hsurj : Function.Surjective (algebraMap O Ok) := by
    rintro ⟨x, hx⟩
    have hx' : algebraMap K Ω x ∈ 𝒪 := hx
    rcases ValuationRing.isInteger_or_isInteger O x with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨r, Subtype.ext hr⟩
    · by_cases h0 : x = 0
      · exact ⟨0, Subtype.ext (by show algebraMap O K 0 = x; rw [h0, map_zero])⟩
      have hu : IsUnit r := by
        apply isUnit_of_map_unit ι
        have e1 : ((ι r : 𝒪) : Ω) * algebraMap K Ω x = 1 := by
          rw [hιa, IsScalarTower.algebraMap_apply O K Ω, ← map_mul]
          show algebraMap K Ω (algebraMap O K r * x) = 1
          rw [hr, inv_mul_cancel₀ h0, map_one]
        exact IsUnit.of_mul_eq_one (⟨_, hx'⟩ : 𝒪) (Subtype.ext e1)
      obtain ⟨s, hs⟩ := hu.exists_right_inv
      refine ⟨s, Subtype.ext ?_⟩
      show algebraMap O K s = x
      have : algebraMap O K r * algebraMap O K s = 1 := by rw [← map_mul, hs, map_one]
      rw [hr] at this
      exact ((inv_mul_eq_one₀ h0).1 this).symm
  have : Algebra.IsIntegral O Ok := ⟨fun x => by obtain ⟨r, rfl⟩ := hsurj x; exact isIntegral_algebraMap⟩
  have : HenselianLocalRing Ok := HenselianLocalRing.of_isIntegral_of_isLocalRing (R := O)
  have hA : ∀ r : O, algebraMap O Ω r ∈ 𝒪 := fun r => by rw [← hιa]; exact (ι r).2
  have hin : ∀ σ : Ω ≃ₐ[K] Ω, σ ∈ 𝒪.inertiaSubgroupIn K := fun σ =>
    GaloisDescentOfHomomorphisms.mem_inertia 𝒪 Ok (fun x => Iff.rfl) (fun a => by
      obtain ⟨r, hr⟩ := hres (residue 𝒪 a)
      refine ⟨algebraMap O K r, by rw [← IsScalarTower.algebraMap_apply]; exact hA r, ?_⟩
      rw [← hr]
      show residue 𝒪 (ι r) = _
      congr 1
      apply Subtype.ext
      show ((ι r : 𝒪) : Ω) = algebraMap K Ω (algebraMap O K r)
      rw [hιa, IsScalarTower.algebraMap_apply O K Ω]) σ
  have e0 : (algebraMap K Ω).comp (algebraMap O K) = algebraMap O Ω := (IsScalarTower.algebraMap_eq O K Ω).symm
  obtain ⟨xK, hxK⟩ := desc_field (K := K) x (fun σ => by
    obtain ⟨h1, h2⟩ := (GaloisDescentOfHomomorphisms.mem_inertia_iff 𝒪 σ).1 (hin σ)
    let σ₀ : 𝒪 →+* 𝒪 := (((σ : Ω →ₐ[K] Ω) : Ω →+* Ω).comp 𝒪.subtype).codRestrict 𝒪.toSubring
      (fun a => (h1 a).2 a.2)
    refine hfix _ σ₀ rfl ?_ ?_
    · ext a
      show residue 𝒪 (σ₀ a) = residue 𝒪 a
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      exact (ValuationSubring.mem_nonunits_iff _).1 (h2 a a.2)
    · ext r
      show σ ((ι r : 𝒪) : Ω) = ((ι r : 𝒪) : Ω)
      rw [hιa, IsScalarTower.algebraMap_apply O K Ω]
      exact σ.commutes _)
  have hv : ValuativeCriterion f := by
    have := (IsProper.eq_valuativeCriterion ▸ (inferInstance : IsProper f) :
      (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) f)
    exact this.1.1.1
  have hw : xK ≫ f = spm (algebraMap O K) ≫ spm r₀ := by
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective (xK ≫ f)
    have h1 : spm (algebraMap K Ω) ≫ xK ≫ f = spm ((algebraMap O Ω).comp r₀) := by
      rw [← Category.assoc, hxK, hx]
    rw [← hψ] at h1 ⊢
    have h2 : ψ ≫ CommRingCat.ofHom (algebraMap K Ω) = CommRingCat.ofHom ((algebraMap O Ω).comp r₀) := by
      apply Spec.map_injective
      rw [Spec.map_comp]; exact h1
    have h3 : ψ = CommRingCat.ofHom ((algebraMap O K).comp r₀) := by
      ext a
      apply (algebraMap K Ω).injective
      have := congrArg (fun t => t.hom a) h2
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at this ⊢
      rw [this, ← e0]; rfl
    rw [h3, spm, spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let S : ValuativeCommSq f := ⟨O, K, xK, spm r₀, ⟨hw⟩⟩
  obtain ⟨u⟩ := hv S
  have hl : spm (algebraMap O K) ≫ u.default.l = xK := u.default.fac_left
  refine ⟨u.default.l, u.default.fac_right, ?_⟩
  rw [← e0, AbelianSchemeRigidity.specMap_comp₂₉, Category.assoc, hl, hxK]

end CanonicalSubgroupRationality
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
open AbS CanonicalSubgroupRationality

theorem canRat_of_towerPointCalculus_of_igusaCalculus (tc : TowerPointCalculus) (ob : ModuliObjectBaseChange) (lv : LevelStructureCalculus) (rc : RelCalc) (ig : IgusaCalculus) (en : Entry) : CanRat := by
  intro c h B p q M y d a₀ hSH hO hStd hR hF hP hI hD
  obtain ⟨u₀, r₀, hL₀, hr, hy1, hy2⟩ := id hO
  have hdis : IsUnit ((c.𝒪.subtype.comp c.s) c.D.dis) := by
    have := (GaloisDescentOfHomomorphisms.isUnit_structureMap_dis c B).map (c.𝒪.subtype.comp B.inc)
    have e : (c.𝒪.subtype.comp B.inc) (B.s₀ c.D.dis) = (c.𝒪.subtype.comp c.s) c.D.dis :=
      congrArg (fun f : 𝓞 c.k →+* c.𝒪 => ((f c.D.dis : c.𝒪) : c.Ω)) B.s_eq
    rwa [e] at this
  obtain ⟨u, hu⟩ := en c.k c.D c.Ω _ h.i q
  have hinj : Function.Injective (c.𝒪.subtype.comp h.r) := fun a b hab => h.inj (Subtype.ext hab)
  have hAd : u.Adm ((c.𝒪.subtype.comp h.r).comp h.s₀) := by
    rw [RingHom.comp_assoc, h.hs]
    exact ((lv c.k c.D c.Ω _ h.i hdis).1 u).2 ⟨q, hu⟩
  obtain ⟨x, hx⟩ := (h.S.adm _ u hinj).2 hAd
  have := hSH.1
  have : Algebra.IsAlgebraic B.O c.Ω := ⟨B.alg⟩
  have := h.proper
  have := h.S.cl
  have hxf : x ≫ h.S.f = spm ((algebraMap B.O c.Ω).comp r₀) := by
    rw [Sh.f, ← Category.assoc, hx, h.S.pt_over]
    congr 1
    rw [← hr]
    exact RingHom.ext fun z => B.inc_val _
  obtain ⟨y', hy'1, hy'2⟩ := desc_pt c.𝒪 B.inc (RingHom.ext fun x => B.inc_val x) hSH.2 h.S.f r₀ x hxf
    (fun σ σ₀ h1 h2 h3 => by
      rw [← cancel_mono h.S.c, Category.assoc, hx]
      exact fix_pt c tc ob lv rc ig h M y d a₀ hO hStd hR hF hP hI hD u hu σ σ₀ h1 h2 h3)
  refine ⟨y', u, r₀, hu, hr, hy'1, ?_⟩
  rw [← Category.assoc, ← hx]
  congr 1

end UnitaryShimuraModels
end
end
