import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialGoodReduction.EtaleIsogeny
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.CentralDegrees
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.GoodReduction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianDivisibilityOfPoints
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace Crystallinity
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.SpecialisationDegrees UnitaryShimuraModels.GoodReductionCriterion₂
namespace AbelianQuotientTangent

theorem isTangentSurjective_id {R κ : Type} [CommRing R] [Field κ] {G : SmallScheme₄} {f : G ⟶ Sp R} (L : RelativeGroupLaw R f)
    (ρ : R →+* κ) : IsTangentSurjective L L ρ (𝟙 G) := fun x hx => ⟨x, hx, Category.comp_id _⟩

theorem isTangentSurjective_comp {R κ : Type} [CommRing R] [Field κ] {G : SmallScheme₄} {f : G ⟶ Sp R} {L : RelativeGroupLaw R f}
    {ρ : R →+* κ} {a b : G ⟶ G} (ha : IsTangentSurjective L L ρ a) (hb : IsTangentSurjective L L ρ b) : IsTangentSurjective L L ρ (a ≫ b) := fun x hx => by
  obtain ⟨y, hy, e⟩ := hb x hx
  obtain ⟨z, hz, e'⟩ := ha y hy
  exact ⟨z, hz, by rw [← Category.assoc, e', e]⟩

theorem isTangentSurjective_pow {R κ : Type} [CommRing R] [Field κ] {g : ℕ} {X : AbS R g} {ρ : R →+* κ} {β : End X}
    (h : IsTangentSurjective X.L X.L ρ (Hom.m (End.h β))) (n : ℕ) : IsTangentSurjective X.L X.L ρ (Hom.m (End.h (β ^ n))) := by
  induction n with
  | zero => exact isTangentSurjective_id X.L ρ
  | succ n ih =>
    rw [pow_succ]
    exact isTangentSurjective_comp h ih

theorem isTangentSurjective_descend {κ : Type} [Field κ] {G A : SmallScheme₄} {f : G ⟶ Sp κ} {fA : A ⟶ Sp κ}
    {L : RelativeGroupLaw κ f} {LA : RelativeGroupLaw κ fA} (q : SchemeHomOver f fA)
    (hq : ∀ {T : SmallScheme₄} (t : T ⟶ Sp κ) (x y : SchemeHomOver t f), NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
      LA.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
    {a : G ⟶ G} {b : A ⟶ A} (h1 : IsTangentSurjective L LA (RingHom.id κ) q.1) (h2 : IsTangentSurjective L L (RingHom.id κ) a)
    (e : q.1 ≫ b = a ≫ q.1) : IsTangentSurjective LA LA (RingHom.id κ) b := fun x hx => by
  obtain ⟨y, hy, ey⟩ := h1 x hx
  obtain ⟨z, hz, ez⟩ := h2 y hy
  have hone : ∀ {T : SmallScheme₄} (t : T ⟶ Sp κ), NeronModelInfra.schemeHomOverComp (L.one t) q = LA.one t := fun t =>
    idem (by rw [← hq, L.one_mul])
  refine ⟨z ≫ q.1, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, q.2]; exact hz.1
  · rw [← Category.assoc, hz.2]
    exact congrArg Subtype.val (hone _)
  · rw [Category.assoc, e, ← Category.assoc, ez, ey]

section
variable {κ : Type} [Field κ] [IsAlgClosed κ] {a : ℕ} (Y : AbS κ a)

theorem app_nat (n : ℕ) (x : Y.Pt (𝟙 (Sp κ))) : Hom.app (End.h (n : End Y)) _ x = n • x := by
  have h : (appHom Y (𝟙 (Sp κ)) (n : End Y)) x = n • x := by
    rw [map_natCast, AddMonoid.End.natCast_apply]
  exact h

theorem nsmulPt_eq (n : ℕ) (x : SchemeHomOver (𝟙 (Sp κ)) Y.f) :
    CerednikDrinfeld.QM.nsmulPt Y.L (𝟙 (Sp κ)) n x = Y.L.nsmul _ n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Y.L.nsmul_succ, ← ih]; rfl

theorem exists_div {n : ℕ} (hn : n ≠ 0) (x : Y.Pt (𝟙 (Sp κ))) : ∃ y : Y.Pt (𝟙 (Sp κ)), n • y = x := by
  obtain ⟨P, hP⟩ := AbelianSchemePropertyBundle.exists_nsmulPt_eq_of_isAlgClosed_of_isCommutative κ Y.L Y.comm
    Y.bundle n hn x
  exact ⟨P, (nsmulPt_eq Y n P).symm.trans hP⟩

theorem torsion_eq_zero_of_dim_zero (ha : a = 0) {m : ℕ} (hm : (m : κ) ≠ 0) (x : Y.Pt (𝟙 (Sp κ))) (hx : m • x = 0) : x = 0 := by
  subst ha
  have h1 : (1 : End Y) * (m : End Y) = (m : End Y) := one_mul _
  obtain ⟨hfin, hcard⟩ := card_ker Y hm h1
  have hd := degCen_holds ℤ κ 0 Y (Int.castRingHom _) (m : ℤ)
  have e : (Int.castRingHom (End Y)) (m : ℤ) = (m : End Y) := by simp
  rw [e] at hd
  simp only [Module.finrank_self, pow_one, mul_zero, pow_zero] at hd
  rw [hd] at hcard
  haveI := (Nat.card_eq_one_iff_unique.1 hcard).1
  have hx' : Hom.app (End.h (m : End Y)) _ x = 0 := by rw [app_nat, hx]
  have hz : Hom.app (End.h (m : End Y)) _ (0 : Y.Pt (𝟙 (Sp κ))) = 0 := map_zero _
  let u : {x : SchemeHomOver (𝟙 (Sp κ)) Y.f // NeronModelInfra.schemeHomOverComp x (End.h (m : End Y)).1 = Y.L.one (𝟙 (Sp κ))} := ⟨x, hx'⟩
  let v : {x : SchemeHomOver (𝟙 (Sp κ)) Y.f // NeronModelInfra.schemeHomOverComp x (End.h (m : End Y)).1 = Y.L.one (𝟙 (Sp κ))} := ⟨(0 : Y.Pt (𝟙 (Sp κ))), hz⟩
  have e2 : u = v := Subsingleton.elim u v
  exact congrArg Subtype.val e2
end

section
variable {k : Type} [Field k] [NumberField k] (D : Dat k) {κ : Type} [Field κ] [IsAlgClosed κ] {a : ℕ}
  {Y : AbS κ a} (ιO : D.O →+* End Y)

theorem smul_eq (b : D.O) (x : Y.Pt (𝟙 (Sp κ))) :
    letI := modPt ιO (𝟙 (Sp κ))
    b • x = Hom.app (End.h (ιO b)) _ x := rfl

theorem count (h1 : EtKer) (c : D.Z) (hT : IsTangentSurjective Y.L Y.L (RingHom.id κ) (Hom.m (End.h (ιO c)))) (n : ℕ) :
    letI := modPt ιO (𝟙 (Sp κ))
    Finite {x : Y.Pt (𝟙 (Sp κ)) // (c : D.O) ^ n • x = 0} ∧
    Nat.card {x : Y.Pt (𝟙 (Sp κ)) // (c : D.O) ^ n • x = 0} ^ Module.finrank ℤ D.Z =
      (Algebra.norm ℤ (c ^ n)).natAbs ^ (2 * a) := by
  letI := modPt ιO (𝟙 (Sp κ))
  haveI := center_finite D
  haveI := center_free D
  have hp : ιO ((c : D.O) ^ n) = ιO c ^ n := map_pow _ _ _
  obtain ⟨hf, hc⟩ := h1 κ a Y (ιO ((c : D.O) ^ n)) (by rw [hp]; exact isTangentSurjective_pow hT n)
  have hd := degCen_holds D.Z κ a Y (ιO.comp (Subring.subtype _)) (c ^ n)
  have e : (ιO.comp (Subring.subtype _)) (c ^ n) = ιO ((c : D.O) ^ n) := by simp
  rw [e, ← hc] at hd
  exact ⟨hf, hd⟩

theorem div_c {c : D.Z} (hc : c ≠ 0) (x : Y.Pt (𝟙 (Sp κ))) :
    letI := modPt ιO (𝟙 (Sp κ))
    ∃ y : Y.Pt (𝟙 (Sp κ)), (c : D.O) • y = x := by
  letI := modPt ιO (𝟙 (Sp κ))
  haveI := center_finite D
  obtain ⟨w, M, hM, h⟩ := exists_mul_eq_nat hc
  obtain ⟨y, hy⟩ := exists_div Y hM.ne' x
  refine ⟨(w : D.O) • y, ?_⟩
  have e : (c : D.O) * (w : D.O) = (M : D.O) := by
    have := congrArg (Subring.subtype _) h
    simpa using this
  rw [smul_smul, e, Nat.cast_smul_eq_nsmul, hy]
end
end AbelianQuotientTangent
end Crystallinity
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace Crystallinity
open UnitaryShimuraModels UnitaryShimuraModels.AbS RelativeGroupLaw UnitaryShimuraModels.SpecialisationDegrees

theorem sPp (h1 : EtKer) (h2 : TanLift) (h3 : Cnt) : SPp := by
  intro k _ _ D p c κ _ _ G f _ _ _ _ L hc act m x hp dv hac htan hm hx0 hmx
  by_contra hG
  obtain ⟨N, i, LN, h, A, fA, LA, a, q, hci, hNa, hNc, hNs, hNcomm, hi, hAb, hAs, hAc, hq, hqsurj, hqf, hqqc, hker,
    hg, hh⟩ := chevalley_structure κ f L hc D.g hG
  have hhom : ∀ (b : D.O) {T : SmallScheme₄} (t : T ⟶ Sp κ) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) (act b) = L.mul t (NeronModelInfra.schemeHomOverComp x (act b)) (NeronModelInfra.schemeHomOverComp y (act b)) :=
    fun b T t x y => Subtype.ext (hac.hm b t x y _ _ rfl rfl)
  have hone := hac.one
  have hmulact := hac.mul
  have haddact := hac.add
  have htriv : ∀ b, NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) (act b)) q = LA.one (i ≫ f) := fun b =>
    affTriv_holds κ N (i ≫ f) LN hNcomm h A fA LA hAc a hAb _ (fun t x y => psi_hom hhom hi hq b t x y)
  obtain ⟨α, hαi, hαh, hα1, hαm, hαa⟩ := exists_lift_action_to_subgroup hhom hone hmulact haddact hi hker htriv
  obtain ⟨β, hβq, hβh, hβ1, hβm, hβa⟩ := exists_descend_action_to_quotient hhom hone hmulact haddact hq hker htriv
  have hgpos := D.g_pos
  have hrk := D.rk
  have hnt := fun (m : ℕ) (hm : (m : κ) ≠ 0) => no_tors (O := D.O) (i ≫ f) LN hNcomm h α hαh hα1 hαm hαa
    (by omega) m hm
  let Y : AbS κ a := abelianSchemeOfGroupLaw hAc hAb
  obtain ⟨ιO, hιO⟩ := exists_ring (Y := Y) β hβh hβ1 hβm hβa
  have ht := h2 κ G N A f i fA L LN LA q D.g h a hc hAb hg (fun t x y => hq t x y) (fun t x => hker t x)
  have hT : IsTangentSurjective Y.L Y.L (RingHom.id κ) (Hom.m (End.h (ιO (c : D.O)))) := by
    have e : Hom.m (End.h (ιO (c : D.O))) = (β c).1 := congrArg Subtype.val (hιO _)
    rw [e]
    exact AbelianQuotientTangent.isTangentSurjective_descend q hq ht htan (hβq c)
  let i' : SchemeHomOver (i ≫ f) f := ⟨i, rfl⟩
  have hone_i : NeronModelInfra.schemeHomOverComp (LN.one (𝟙 (Sp κ))) i' = L.one _ := idem (by
    rw [← hi, LN.one_mul])
  have hinc : ∀ (n : ℕ) (y : SchemeHomOver (𝟙 (Sp κ)) (i ≫ f)), NeronModelInfra.schemeHomOverComp (LN.nsmul _ n y) i' = L.nsmul _ n (NeronModelInfra.schemeHomOverComp y i') :=
    fun n y => by
    induction n with
    | zero => exact hone_i
    | succ n ih => rw [LN.nsmul_succ, hi, ih, L.nsmul_succ]
  let θ₀ : GoodReductionCriterion₂.AdditivePoints L hc (𝟙 (Sp κ)) →+ Y.Pt (𝟙 (Sp κ)) :=
    AddMonoidHom.mk' (fun x => NeronModelInfra.schemeHomOverComp x q) (fun x y => hq _ x y)
  have hθ : θ₀ x ≠ 0 := fun h0 => by
    obtain ⟨y, hy⟩ := (hker _ x).1 h0
    have t1 : LN.IsTorsionPoint _ m y := by
      rw [LN.isTorsionPoint_def]
      apply eq_of_incl i
      refine (hinc _ y).trans ?_
      rw [show NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x from hy]
      exact hmx.trans hone_i.symm
    have y1 := hnt m hm y t1
    apply hx0
    refine hy.symm.trans ?_
    rw [y1]
    exact hone_i
  have hmθ : m • θ₀ x = 0 := by rw [← map_nsmul, hmx, map_zero]
  have ha : 0 < a := Nat.pos_of_ne_zero fun e => hθ (AbelianQuotientTangent.torsion_eq_zero_of_dim_zero Y e hm _ hmθ)
  letI := GoodReductionCriterion₂.modPt ιO (𝟙 (Sp κ))
  have := h3 k D p c (Y.Pt (𝟙 (Sp κ))) a hp dv ha (AbelianQuotientTangent.div_c D ιO dv.ne) (AbelianQuotientTangent.count D ιO h1 c hT)
  omega
end Crystallinity
end
end
