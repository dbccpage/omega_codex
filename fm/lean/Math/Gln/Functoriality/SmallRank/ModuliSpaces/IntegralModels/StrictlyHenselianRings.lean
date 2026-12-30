import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ValuationRingHomomorphisms
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.GaloisDescent
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.DescentFromPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.ClosedImmersionBaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BirigidifiedClasses
section
open IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels.GaloisDescentOfHomomorphisms

theorem part1 (c : Ctx) (B B' : c.B) (F : Finset c.Ω) : ∃ B'' : c.B, B''.IsStrictlyHenselianSubring ∧ B.O ≤ B''.O ∧ B'.O ≤ B''.O ∧
    ∀ x ∈ F, ∃ a ∈ B''.O, ∃ b ∈ B''.O, b ≠ 0 ∧ x * b = a := by
  classical
  have : Fact c.l.p.Prime := ⟨c.l.prime⟩
  have hq : (c.l.p : c.Ω) ∈ c.𝒪.nonunits := by
    have h := c.ov _ c.l.p_mem
    rw [map_natCast, ValuationSubring.valuation_lt_one_iff] at h
    refine (ValuationSubring.mem_nonunits_iff _).2 ?_
    simpa using h
  obtain ⟨FB, hFB⟩ := B.fin
  obtain ⟨FB', hFB'⟩ := B'.fin
  obtain ⟨G, hG⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ (𝓞 c.k)).FG)
  let sv : 𝓞 c.k → c.Ω := fun x => ((c.s x : c.𝒪) : c.Ω)
  let S : Finset c.Ω := FB ∪ FB' ∪ F ∪ G.image sv
  obtain ⟨O₂, hd, hh, hle, hres, hfix, hmem⟩ := val1 c.alg c.𝒪 c.l.p hq S
  have hsfix : ∀ σ : c.Ω ≃+* c.Ω, (∀ x ∈ S, σ x = x) → ∀ x, σ (sv x) = sv x := by
    intro σ hσ x
    have hx : x ∈ Submodule.span ℤ (G : Set (𝓞 c.k)) := hG ▸ Submodule.mem_top
    let ring : 𝓞 c.k →+ c.Ω := c.𝒪.subtype.toAddMonoidHom.comp c.s.toAddMonoidHom
    have e : ∀ y, sv y = ring y := fun _ => rfl
    induction hx using Submodule.span_induction with
    | mem y hy => exact hσ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem sv hy))
    | zero => simp [sv]
    | add y z _ _ hy hz => simp only [e, map_add] at hy hz ⊢; rw [hy, hz]
    | smul a y _ hy => simp only [e, map_zsmul] at hy ⊢; rw [hy]
  have hs₀ : ∀ x, sv x ∈ O₂ := fun x => hmem _ (c.s x).2 fun σ _ hσ => hsfix σ hσ x
  have hinv : ∀ y ∈ O₂, y⁻¹ ∈ c.𝒪 → y⁻¹ ∈ O₂ := fun y hy hi => hmem _ hi fun σ h1 h2 => by
    rw [map_inv₀, hfix σ h1 h2 y hy]
  let inc : O₂ →+* c.𝒪 := O₂.subtype.codRestrict c.𝒪.toSubring fun x => hle x.2
  have hloc : IsLocalHom inc := ⟨fun x hx => by
    obtain ⟨y, hy⟩ := hx.exists_right_inv
    have e : (x : c.Ω) * (y : c.Ω) = 1 := congrArg (fun v : c.𝒪 => (v : c.Ω)) hy
    have hxi : (x : c.Ω)⁻¹ = y := inv_eq_of_mul_eq_one_right e
    have h2 : (x : c.Ω)⁻¹ ∈ O₂ := hinv _ x.2 (hxi ▸ y.2)
    exact IsUnit.of_mul_eq_one (⟨_, h2⟩ : O₂) (Subtype.ext (by
      show (x : c.Ω) * (x : c.Ω)⁻¹ = 1
      rw [hxi]; exact e))⟩
  have halg : ∀ x : c.Ω, IsAlgebraic O₂ x := fun x => by
    have h1 : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ c.Ω).2 (c.alg x)
    exact h1.extendScalars (fun a b hab => by
      have := congrArg (fun v : O₂ => (v : c.Ω)) hab
      simpa using this)
  let B₂ : c.B :=
    { O := O₂
      inc := inc
      inc_val := fun _ => rfl
      alg := halg
      s₀ := ((c.𝒪.subtype.comp c.s).codRestrict O₂ hs₀)
      s_eq := by ext x; rfl
      fin := ⟨S, fun σ h1 h2 h3 x hx => hfix σ ⟨h1, h2⟩ h3 x hx⟩ }
  have hin : ∀ (C : c.B) (FC : Finset c.Ω), FC ⊆ S → (∀ σ : c.Ω ≃+* c.Ω, (∀ x, σ x ∈ c.𝒪 ↔ x ∈ c.𝒪) →
      (∀ x ∈ c.𝒪, c.𝒪.valuation (σ x - x) < 1) → (∀ x ∈ FC, σ x = x) → ∀ x ∈ C.O, σ x = x) →
      C.O ≤ O₂ := fun C FC hsub hC x hx => hmem x (by
        show ((⟨x, hx⟩ : C.O) : c.Ω) ∈ c.𝒪
        rw [← C.inc_val]; exact (C.inc _).2) fun σ h1 h2 =>
          hC σ h1.1 h1.2 (fun y hy => h2 y (hsub hy)) x hx
  refine ⟨B₂, ⟨hh, fun r => ?_⟩, hin B FB (fun x hx => ?_) hFB, hin B' FB' (fun x hx => ?_) hFB', fun x hx => ?_⟩
  · obtain ⟨a, rfl⟩ := residue_surjective r
    obtain ⟨d, hd', hv⟩ := hres a a.2
    refine ⟨⟨d, hd'⟩, ?_⟩
    show residue c.𝒪 (inc ⟨d, hd'⟩) = residue c.𝒪 a
    rw [eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    exact hv
  · simp only [S, Finset.mem_union]; tauto
  · simp only [S, Finset.mem_union]; tauto
  · have hxS : x ∈ S := by simp only [S, Finset.mem_union]; tauto
    have hfx : ∀ σ : c.Ω ≃+* c.Ω, IsInertiaElement₂ c.𝒪 σ → (∀ y ∈ S, σ y = y) → σ x = x := fun σ _ h => h x hxS
    rcases c.𝒪.mem_or_inv_mem x with h | h
    · exact ⟨x, hmem x h hfx, 1, one_mem _, one_ne_zero, mul_one x⟩
    · by_cases h0 : x = 0
      · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by rw [h0, zero_mul]⟩
      refine ⟨1, one_mem _, x⁻¹, hmem _ h fun σ h1 h2 => by rw [map_inv₀, hfx σ h1 h2], inv_ne_zero h0,
        mul_inv_cancel₀ h0⟩

end UnitaryShimuraModels.GaloisDescentOfHomomorphisms
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels.GaloisDescentOfHomomorphisms
open AbS Cl

theorem locIsoOnBase_pb_pb_comp {S : Type} [CommRing S] {A B C : SmallScheme₄} (f : A ⟶ B) (g : B ⟶ C) (t : A ⟶ Sp S)
    (L : C.Modules) : Polarisation.LocIsoOnBase t (pb f (pb g L)) (pb (f ≫ g) L) :=
  locIso_of_iso t ⟨(Scheme.Modules.pullbackComp f g).app L⟩

theorem lift_lin {R R' S : Type} [CommRing R] [CommRing R'] [CommRing S] {n : ℕ} {φ : R →+* R'}
    {X : AbS R n} {X' : AbS R' n} {ga : X'.A ⟶ X.A} (hb : IsBC φ X X' ga) {W : AbS S n}
    {gW : W.A ⟶ X.A} {gW' : W.A ⟶ X'.A} {χ : Sp S ⟶ Sp R'} (e1 : gW' ≫ ga = gW)
    (e2 : gW' ≫ X'.f = W.f ≫ χ) {iW : Hom W W} {u : Hom X X} {u' : Hom X' X'}
    (hu : Hom.m u' ≫ ga = ga ≫ Hom.m u) (hW : Hom.m iW ≫ gW = gW ≫ Hom.m u) :
    Hom.m iW ≫ gW' = gW' ≫ Hom.m u' := by
  apply hb.pb.hom_ext
  · rw [Category.assoc, e1, hW, Category.assoc, hu, ← Category.assoc, e1]
  · rw [Category.assoc, Category.assoc, Hom.over, e2, ← Category.assoc, Hom.over]

theorem lIso_pb_pb_of_comp_eq {S : Type} [CommRing S] {n : ℕ} {W : AbS S n} {A B : SmallScheme₄} {ga : A ⟶ B} {gW : W.A ⟶ B}
    {gW' : W.A ⟶ A} (e1 : gW' ≫ ga = gW) {L : B.Modules} {N : W.A.Modules}
    (h : LocallyIsomorphicOnBase W (pb gW L) N) : LocallyIsomorphicOnBase W (pb gW' (pb ga L)) N := by
  subst e1
  exact (Polarisation.LocIsoOnBase.equivalence _).trans (locIsoOnBase_pb_pb_comp _ _ _ _) h

section
variable (c : Ctx) {B B' : c.B}

theorem inc_j (h : B.O ≤ B'.O) : B'.inc.comp (Subring.inclusion h) = B.inc :=
  RingHom.ext fun x => Subtype.ext ((B'.inc_val _).trans (B.inc_val x).symm)

theorem s_j (h : B.O ≤ B'.O) : (Subring.inclusion h).comp B.s₀ = B'.s₀ := by
  ext x
  show ((B.s₀ x : B.O) : c.Ω) = ((B'.s₀ x : B'.O) : c.Ω)
  rw [← B.inc_val, ← B'.inc_val]
  have e1 := congrArg (fun f : 𝓞 c.k →+* c.𝒪 => ((f x : c.𝒪) : c.Ω)) B.s_eq
  have e2 := congrArg (fun f : 𝓞 c.k →+* c.𝒪 => ((f x : c.𝒪) : c.Ω)) B'.s_eq
  exact e1.trans e2.symm

theorem isUnit_structureMap_dis (B : c.B) : IsUnit (B.s₀ c.D.dis) := by
  apply isUnit_of_map_unit B.inc
  have e : B.inc (B.s₀ c.D.dis) = c.s c.D.dis := congrArg (fun f : 𝓞 c.k →+* c.𝒪 => f c.D.dis) B.s_eq
  rw [e]
  by_contra hn
  have hle : c.w.asIdeal ≤ (maximalIdeal c.𝒪).comap c.s := fun x hx => c.ov x hx
  have hne : (maximalIdeal c.𝒪).comap c.s ≠ ⊤ := (Ideal.comap_isPrime c.s (maximalIdeal c.𝒪)).ne_top
  have heq := c.w.isMaximal.eq_of_le hne hle
  exact c.l.dis_notMem (heq ▸ ((mem_maximalIdeal _).2 hn : c.s c.D.dis ∈ maximalIdeal c.𝒪))

variable {p : c.P}

def upMk (h : B.O ≤ B'.O) (M : c.M B p) (u' : PObj c.D c.t B'.O) (g : u'.X.A ⟶ M.u.X.A)
    (hb : IsBC (Subring.inclusion h) M.u.X u'.X g)
    (hlin : ∀ b, Hom.m (End.h (u'.i b)) ≫ g = g ≫ Hom.m (End.h (M.u.i b)))
    (hL : u'.L = pb g M.u.L) : c.M B' p :=
  have e₁ : B'.O.subtype.comp (Subring.inclusion h) = B.O.subtype := RingHom.ext fun _ => rfl
  have e₂ : ((residue c.𝒪).comp B'.inc).comp (Subring.inclusion h) = (residue c.𝒪).comp B.inc := by
    rw [RingHom.comp_assoc, inc_j c h]
  have w₁ : M.gA ≫ M.u.X.f = (p.X.f ≫ spm B'.O.subtype) ≫ spm (Subring.inclusion h) := by
    rw [M.bc.pb.w, Category.assoc, ← AbelianSchemeRigidity.specMap_comp₂₉, e₁]
  have w₂ : M.gv ≫ M.u.X.f = (M.v.X.f ≫ spm ((residue c.𝒪).comp B'.inc)) ≫ spm (Subring.inclusion h) := by
    rw [M.bcv.1.pb.w, Category.assoc, ← AbelianSchemeRigidity.specMap_comp₂₉, e₂]
  have a₁ := hb.pb.lift_fst _ _ w₁
  have a₂ := hb.pb.lift_snd _ _ w₁
  have b₁ := hb.pb.lift_fst _ _ w₂
  have b₂ := hb.pb.lift_snd _ _ w₂
  { u := u'
    va := by
      rw [hL]
      exact Scheme.Modules.ClosedImmersionBySections.pullback_of_isPullback _ g hb.pb M.va
    kott := by
      have := Obj.kottwitzCondition_baseChange₂ c.D (Subring.inclusion h) hb hlin B.s₀ (isUnit_structureMap_dis c B) M.kott
      rwa [s_j c h] at this
    gA := hb.pb.lift _ _ w₁
    bc := IsBC.cancel hb (by rw [e₁, a₁]; exact M.bc) a₂
    lin := fun b => lift_lin hb a₁ a₂ (hlin b) (M.lin b)
    pol := by
      rw [hL]
      exact lIso_pb_pb_of_comp_eq a₁ M.pol
    v := M.v
    gv := hb.pb.lift _ _ w₂
    bcv := ⟨IsBC.cancel hb (by rw [e₂, b₁]; exact M.bcv.1) b₂,
      fun b => lift_lin hb b₁ b₂ (hlin b) (M.bcv.2.1 b), by
        rw [hL]
        exact lIso_pb_pb_of_comp_eq b₁ M.bcv.2.2⟩
    sp := M.sp
    specialisation_spec := fun y => by
      obtain ⟨z, hz, hz1, hz2⟩ := M.specialisation_spec y
      have w₃ : z ≫ M.u.X.f = spm B'.inc ≫ spm (Subring.inclusion h) := by
        rw [hz, ← AbelianSchemeRigidity.specMap_comp₂₉, inc_j c h]
      refine ⟨hb.pb.lift _ _ w₃, hb.pb.lift_snd _ _ w₃, ?_, ?_⟩
      · apply hb.pb.hom_ext
        · rw [Category.assoc, hb.pb.lift_fst, hz1, Category.assoc, a₁]
        · rw [Category.assoc, hb.pb.lift_snd, Category.assoc, a₂, ← Category.assoc, (p.μ.η y).2,
            ← AbelianSchemeRigidity.specMap_comp₂₉, ← AbelianSchemeRigidity.specMap_comp₂₉]
          congr 1
          exact RingHom.ext fun _ => B'.inc_val _
      · apply hb.pb.hom_ext
        · rw [Category.assoc, hb.pb.lift_fst, hz2, Category.assoc, b₁]
        · rw [Category.assoc, hb.pb.lift_snd, Category.assoc, b₂, ← Category.assoc, (M.sp y).2,
            ← AbelianSchemeRigidity.specMap_comp₂₉, ← AbelianSchemeRigidity.specMap_comp₂₉] }

theorem exists_pobj_isBaseChange {T T' : Type} [CommRing T] [CommRing T'] (φ : T →+* T') (t : ℕ) (u : PObj c.D t T) :
    ∃ (u' : PObj c.D t T') (gA : u'.X.A ⟶ u.X.A), IsBC φ u.X u'.X gA ∧
      (∀ b, Hom.m (End.h (u'.i b)) ≫ gA = gA ≫ Hom.m (End.h (u.i b))) ∧ u'.L = pb gA u.L := by
  obtain ⟨X', gA, hb⟩ := bcEx_holds T T' φ c.D.g u.X
  obtain ⟨e, he⟩ := Obj.exists_endRingHom_baseChange bcHom_holds hb
  have hr : LocallyIsomorphicOnBase X' (pb gA u.L) (pb gA u.L) := (Polarisation.LocIsoOnBase.equivalence _).refl _
  exact ⟨⟨X', e.comp u.i, pb gA u.L, invertible_pullback gA u.inv, Obj.kEq_of_isBC_of_lIso hb u.inv (invertible_pullback gA u.inv) hr u.ker,
    Obj.normalised_baseChange symmetricPullback_holds hb (fun b => he (u.i b)) _ u.inv u.nrm, Obj.ros_pb_of_isBC rosatiCompatiblePullback_holds hb (fun b => he (u.i b)) u.inv u.ros⟩,
    gA, hb, fun b => he (u.i b), rfl⟩
end

end UnitaryShimuraModels.GaloisDescentOfHomomorphisms
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels.GaloisDescentOfHomomorphisms
open AbS Cl

theorem part4 (c : Ctx) (B : c.B) (g g' : ℕ) (X : AbS B.O g) (Y : AbS B.O g') (X' : AbS c.Ω g)
    (Y' : AbS c.Ω g') (gX : X'.A ⟶ X.A) (gY : Y'.A ⟶ Y.A) (φ : Hom X' Y') (hSH : B.IsStrictlyHenselianSubring)
    (hX : IsBC B.O.subtype X X' gX) (hY : IsBC B.O.subtype Y Y' gY) :
    ∃ φ₀ : Hom X Y, Hom.m φ ≫ gY = gX ≫ Hom.m φ₀ := by
  have := hSH.1
  have : Algebra.IsAlgebraic B.O c.Ω := ⟨B.alg⟩
  exact hom_desc c.𝒪 B.inc (RingHom.ext fun x => B.inc_val x) hSH.2 X Y X' Y' gX gY hX hY φ

theorem ext_inj {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (hφ : Function.Injective φ)
    {g g' : ℕ} {X : AbS R g} {X' : AbS R' g} {gX : X'.A ⟶ X.A} (Y : AbS R g') (hb : IsBC φ X X' gX)
    (f f' : X.A ⟶ Y.A) (hf : f ≫ Y.f = X.f) (hf' : f' ≫ Y.f = X.f) (h : gX ≫ f = gX ≫ f') : f = f' := by
  have := X.bundle.smooth
  have := Y.bundle.proper
  have : IsSchemeTheoreticallyDominant (spm φ) := AbelianSchemeRigidity.std_spec φ hφ
  have : IsSchemeTheoreticallyDominant gX := IsSchemeTheoreticallyDominant.of_isPullback hb.pb.flip
  exact AbelianSchemeRigidity.ext_of_std _ _ Y.f (by rw [hf, hf']) gX h

theorem core (c : Ctx) (B : c.B) (hSH : B.IsStrictlyHenselianSubring) (p : c.P) (M M' : c.M B p) :
    ∃ θ, M.Match M' (fun _ => True) θ := by
  have hinj : Function.Injective B.O.subtype := Subtype.val_injective
  obtain ⟨a, ha⟩ := part4 c B _ _ M.u.X M'.u.X p.X p.X M.gA M'.gA (Hom.id p.X) hSH M.bc M'.bc
  obtain ⟨b, hb⟩ := part4 c B _ _ M'.u.X M.u.X p.X p.X M'.gA M.gA (Hom.id p.X) hSH M'.bc M.bc
  have ha' : M.gA ≫ Hom.m a = M'.gA := by rw [← ha, Hom.m_id, Category.id_comp]
  have hb' : M'.gA ≫ Hom.m b = M.gA := by rw [← hb, Hom.m_id, Category.id_comp]
  have hab : Hom.m a ≫ Hom.m b = 𝟙 _ := ext_inj _ hinj M.u.X M.bc _ _
    (by rw [Category.assoc, Hom.over, Hom.over]) (Category.id_comp _)
    (by rw [← Category.assoc, ha', hb', Category.comp_id])
  have hba : Hom.m b ≫ Hom.m a = 𝟙 _ := ext_inj _ hinj M'.u.X M'.bc _ _
    (by rw [Category.assoc, Hom.over, Hom.over]) (Category.id_comp _)
    (by rw [← Category.assoc, hb', ha', Category.comp_id])
  have hlin : ∀ r, Hom.m (End.h (M.u.i r)) ≫ Hom.m a = Hom.m a ≫ Hom.m (End.h (M'.u.i r)) := fun r =>
    ext_inj _ hinj M'.u.X M.bc _ _ (by rw [Category.assoc, Hom.over, Hom.over])
      (by rw [Category.assoc, Hom.over, Hom.over])
      (by rw [← Category.assoc, ← M.lin r, Category.assoc, ha', ← Category.assoc, ha', M'.lin r])
  have E := Polarisation.LocIsoOnBase.equivalence p.X.f
  have hLp : LocallyIsomorphicOnBase p.X (pb M.gA (pb (Hom.m a) M'.u.L)) (pb M.gA M.u.L) :=
    E.trans (E.trans (locIsoOnBase_pb_pb_comp _ _ _ _) (ha' ▸ M'.pol)) (E.symm M.pol)
  have hL : LocallyIsomorphicOnBase M.u.X (pb (Hom.m a) M'.u.L) M.u.L :=
    ((clRigid_of_bcEx bcEx_holds B.O c.Ω B.O.subtype _ M.u.X p.X M.gA _ _ M.bc (invertible_pullback _ M'.u.inv) M.u.inv).2.2
      inferInstance hinj).2 hLp
  have hbc := M.bcv.1
  have hbc' := M'.bcv.1
  obtain ⟨β, hβ⟩ := bcHom_holds B.O c.κ _ _ _ M.u.X M.v.X M.gv M'.u.X M'.v.X M'.gv hbc hbc'
  obtain ⟨β', hβ'⟩ := bcHom_holds B.O c.κ _ _ _ M'.u.X M'.v.X M'.gv M.u.X M.v.X M.gv hbc' hbc
  have t1 : Hom.m (β a) ≫ M'.gv = M.gv ≫ Hom.m a := (hβ a).1
  have t2 : Hom.m (β' b) ≫ M.gv = M'.gv ≫ Hom.m b := (hβ' b).1
  have i1 : Hom.m (β a) ≫ Hom.m (β' b) = 𝟙 _ := hbc.pb.hom_ext
    (by rw [Category.assoc, t2, ← Category.assoc, t1, Category.assoc, hab, Category.comp_id, Category.id_comp])
    (by rw [Category.assoc, Hom.over, Hom.over, Category.id_comp])
  have i2 : Hom.m (β' b) ≫ Hom.m (β a) = 𝟙 _ := hbc'.pb.hom_ext
    (by rw [Category.assoc, t1, ← Category.assoc, t2, Category.assoc, hba, Category.comp_id, Category.id_comp])
    (by rw [Category.assoc, Hom.over, Hom.over, Category.id_comp])
  refine ⟨β a, ⟨⟨Hom.m (β' b), i1, i2⟩, fun r => ?_, ?_⟩, fun y _ => ?_⟩
  · apply Hom.ext'
    rw [Hom.comp_m, Hom.comp_m]
    apply hbc'.pb.hom_ext
    · rw [Category.assoc, t1, ← Category.assoc, M.bcv.2.1 r, Category.assoc, hlin r, Category.assoc,
        M'.bcv.2.1 r, ← Category.assoc, ← Category.assoc, t1]
    · simp only [Category.assoc, Hom.over]
  · have F := Polarisation.LocIsoOnBase.equivalence M.v.X.f
    have h1 : LocallyIsomorphicOnBase M.v.X (pb (Hom.m (β a)) (pb M'.gv M'.u.L)) (pb (Hom.m (β a)) M'.v.L) :=
      Polarisation.LocIsoOnBase.pullback_of_comp_eq M.v.X.f (Hom.m (β a)) (𝟙 _)
        (by rw [Hom.over, Category.comp_id]) M'.bcv.2.2
    have h2 : LocallyIsomorphicOnBase M.v.X (pb (Hom.m (β a)) (pb M'.gv M'.u.L)) (pb (M.gv ≫ Hom.m a) M'.u.L) :=
      t1 ▸ locIsoOnBase_pb_pb_comp _ _ _ _
    have h3 : LocallyIsomorphicOnBase M.v.X (pb M.gv (pb (Hom.m a) M'.u.L)) (pb (M.gv ≫ Hom.m a) M'.u.L) :=
      locIsoOnBase_pb_pb_comp _ _ _ _
    have h4 : LocallyIsomorphicOnBase M.v.X (pb M.gv (pb (Hom.m a) M'.u.L)) (pb M.gv M.u.L) :=
      Polarisation.LocIsoOnBase.pullback_of_comp_eq M.v.X.f M.gv _ hbc.pb.w hL
    exact F.trans (F.symm h1) (F.trans h2 (F.trans (F.symm h3) (F.trans h4 M.bcv.2.2)))
  · obtain ⟨z, hz, hz1, hz2⟩ := M.specialisation_spec y
    obtain ⟨z', hz', hz1', hz2'⟩ := M'.specialisation_spec y
    have hzz : z ≫ Hom.m a = z' := by
      have := M'.u.X.bundle.proper
      have : IsSchemeTheoreticallyDominant (spm c.𝒪.subtype) :=
        AbelianSchemeRigidity.std_spec c.𝒪.subtype Subtype.val_injective
      refine AbelianSchemeRigidity.ext_of_std _ _ M'.u.X.f (by rw [Category.assoc, Hom.over, hz, hz']) (spm c.𝒪.subtype) ?_
      rw [← Category.assoc, hz1, Category.assoc, ha', hz1']
    apply Subtype.ext
    apply hbc'.pb.hom_ext
    · show ((M.sp y).1 ≫ Hom.m (β a)) ≫ M'.gv = _
      rw [Category.assoc, t1, ← Category.assoc, ← hz2, Category.assoc, hzz, hz2']
    · exact (Hom.app (β a) _ (M.sp y)).2.trans (M'.sp y).2.symm

end UnitaryShimuraModels.GaloisDescentOfHomomorphisms

namespace UnitaryShimuraModels
open AbS GaloisDescentOfHomomorphisms

theorem modelUniquenessDescent_holds : ModelUniquenessDescent := by
  intro c
  refine ⟨fun B B' F => part1 c B B' F, ?_, ?_, ?_⟩
  · intro B B' p M h
    obtain ⟨u', g, hb, hlin, hL⟩ := exists_pobj_isBaseChange c (Subring.inclusion h) c.t M.u
    refine ⟨upMk c h M u' g hb hlin hL, Hom.id M.v.X, ⟨inferInstanceAs (IsIso (𝟙 _)), fun r => ?_, ?_⟩, fun y _ => ?_⟩
    · exact Hom.ext' ((Category.comp_id _).trans (Category.id_comp _).symm)
    · exact Cl.locIso_of_iso _ ⟨(Scheme.Modules.pullbackId _).app _⟩
    · exact Subtype.ext (Category.comp_id _)
  · intro B B' p M M'
    obtain ⟨B₂, hSH, h1, h2, -⟩ := part1 c B B' ∅
    obtain ⟨u₁, g₁, hb₁, hlin₁, hL₁⟩ := exists_pobj_isBaseChange c (Subring.inclusion h1) c.t M.u
    obtain ⟨u₂, g₂, hb₂, hlin₂, hL₂⟩ := exists_pobj_isBaseChange c (Subring.inclusion h2) c.t M'.u
    obtain ⟨θ, hθ⟩ := core c B₂ hSH p (upMk c h1 M u₁ g₁ hb₁ hlin₁ hL₁) (upMk c h2 M' u₂ g₂ hb₂ hlin₂ hL₂)
    exact ⟨θ, hθ⟩
  · intro B g g' X Y X' Y' gX gY φ hSH hX hY
    exact part4 c B g g' X Y X' Y' gX gY φ hSH hX hY

end UnitaryShimuraModels
end
end
