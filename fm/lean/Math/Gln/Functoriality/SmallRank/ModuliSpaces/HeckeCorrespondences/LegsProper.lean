import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.PositiveMultiplierIsogeny
import Gln.Functoriality.SmallRank.Schemes.ProjectiveSpace.ProjectiveLineGluing
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.KottwitzConditionDescent
set_option linter.style.haveILetI false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG
namespace HeckeCorrValuativeLift

theorem spec_map_comp_eq {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (φ : A →+* B) (ψ : B →+* C) :
    spm (ψ.comp φ) = spm ψ ≫ spm φ := by simp [spm]

theorem lift_closed {O K : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    {X M : SmallScheme₄} (i : X ⟶ M) [IsClosedImmersion i] (y : Sp O ⟶ M) (g : Sp K ⟶ X)
    (h : g ≫ i = spm (algebraMap O K) ≫ y) : ∃ x : Sp O ⟶ X, x ≫ i = y ∧ spm (algebraMap O K) ≫ x = g := by
  have hE : (ValuativeCriterion.Existence ⊓ @QuasiCompact) i := by
    rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
  let S : ValuativeCommSq i := ⟨O, K, g, y, ⟨h⟩⟩
  obtain ⟨l⟩ := (hE.1 S).exists_lift
  exact ⟨l.l, l.fac_right, l.fac_left⟩

theorem core_hens (hG : GoodIso) (hO : ObjAt) (c : Cx) {C : SmallScheme₄} (a b : C ⟶ c.S.X) (hab : a ≫ c.S.f = b ≫ c.S.f)
    (hq : ∀ (K : Type) [Field K] (s : c.O₀ →+* K) (z : Sp K ⟶ C) (u v : NaiveModuliObject₃ c.i K), c.At s (z ≫ a) u → c.At s (z ≫ b) v →
      ∃ (φ : Hom u.X v.X) (ψ : Hom v.X u.X) (m : ℕ), 0 < m ∧ Hom.comp ψ φ = m • Hom.id _)
    (T L : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [CharZero T] [HenselianLocalRing T] [Field L]
    [Algebra T L] [IsFractionRing T L] (x : Sp T ⟶ c.S.X) (z : Sp L ⟶ C) (s : c.O₀ →+* T) (hx : x ≫ c.S.f = spm s)
    (hz : z ≫ a = spm (algebraMap T L) ≫ x) :
    ∃ (T' L' : Type) (_ : CommRing T') (_ : IsDomain T') (_ : IsDiscreteValuationRing T') (_ : Field L') (_ : Algebra T' L')
      (_ : IsFractionRing T' L') (φ : T →+* T') (_ : IsLocalHom φ) (χ : L →+* L') (x' : Sp T' ⟶ c.S.X),
      χ.comp (algebraMap T L) = (algebraMap T' L').comp φ ∧ spm (algebraMap T' L') ≫ x' = spm χ ≫ z ≫ b := by
  obtain ⟨u, hu⟩ := (hO c).1 T s x hx
  obtain ⟨uK, gu, hB⟩ := (Done.object_baseChange_holds₂ c.k c.D T L (algebraMap T L)).1 c.i u
  have huK : c.At ((algebraMap T L).comp s) (z ≫ a) uK := by
    have hu' : x ≫ c.S.c = c.S.pt s u := hu
    show (z ≫ a) ≫ c.S.c = _
    rw [c.S.pt_bc s _ u uK gu hB, hz, Category.assoc, hu']
  have hzb : (z ≫ b) ≫ c.S.f = spm ((algebraMap T L).comp s) := by
    rw [Category.assoc, ← hab, ← Category.assoc, hz, Category.assoc, hx, spec_map_comp_eq]
  obtain ⟨v, hv⟩ := (hO c).1 _ _ _ hzb
  obtain ⟨φ, ψ, m, hm, hc⟩ := hq _ _ _ uK v huK hv
  have hk := ((hO c).2.2.2.1 _ _ _ v hv).2.1
  have un : ∀ n : ℕ, IsUnit (n : c.O₀) → IsUnit (n : T) := fun n h => by simpa using h.map s
  obtain ⟨O', K', _, _, _, _, _, _, φO, hlO, χ, v', vK, g₁, g₂, hcomm, hb₁, hb₂⟩ :=
    hG c.k c.D c.i c.i T L u uK gu v φ ψ m hB hm hc (un _ c.ok.1) (un _ c.ok.2.1) hk
  have e1 := c.S.pt_bc (φO.comp s) _ v' vK g₂ hb₂
  have e2 := c.S.pt_bc ((algebraMap T L).comp s) χ v vK g₁ hb₁
  have e3 : (algebraMap O' K').comp (φO.comp s) = χ.comp ((algebraMap T L).comp s) := by
    rw [← RingHom.comp_assoc, ← hcomm, RingHom.comp_assoc]
  have hv' : (z ≫ b) ≫ c.S.c = _ := hv
  have hgen : (spm χ ≫ z ≫ b) ≫ c.S.c = spm (algebraMap O' K') ≫ c.S.pt (φO.comp s) v' := by
    rw [← e1, e3, e2, ← hv', Category.assoc]
  have := c.S.cl
  obtain ⟨x', -, hx'⟩ := lift_closed c.S.c _ _ hgen
  exact ⟨O', K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, φO, hlO, χ, x',
    hcomm, hx'⟩

theorem exists_frac (T : Type) [CommRing T] [IsDomain T] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra T L), IsFractionRing T L :=
  ⟨FractionRing T, inferInstance, inferInstance, inferInstance⟩

theorem lift_frac {T L T₁ L₁ : Type} [CommRing T] [IsDomain T] [Field L] [Algebra T L] [IsFractionRing T L] [CommRing T₁]
    [IsDomain T₁] [Field L₁] [Algebra T₁ L₁] [IsFractionRing T₁ L₁] (φ₁ : T →+* T₁) (hi : Function.Injective φ₁) :
    ∃ χ₁ : L →+* L₁, χ₁.comp (algebraMap T L) = (algebraMap T₁ L₁).comp φ₁ := by
  have hinj : Function.Injective ((algebraMap T₁ L₁).comp φ₁) := (IsFractionRing.injective T₁ L₁).comp hi
  exact ⟨IsFractionRing.lift hinj, RingHom.ext fun t => IsFractionRing.lift_algebraMap hinj t⟩

theorem core (hG : GoodIso) (hO : ObjAt) (c : Cx) {C : SmallScheme₄} (a b : C ⟶ c.S.X) (hab : a ≫ c.S.f = b ≫ c.S.f)
    (hq : ∀ (K : Type) [Field K] (s : c.O₀ →+* K) (z : Sp K ⟶ C) (u v : NaiveModuliObject₃ c.i K), c.At s (z ≫ a) u → c.At s (z ≫ b) v →
      ∃ (φ : Hom u.X v.X) (ψ : Hom v.X u.X) (m : ℕ), 0 < m ∧ Hom.comp ψ φ = m • Hom.id _)
    (T L : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field L] [CharZero L] [Algebra T L]
    [IsFractionRing T L] (x : Sp T ⟶ c.S.X) (z : Sp L ⟶ C) (s : c.O₀ →+* T) (hx : x ≫ c.S.f = spm s)
    (hz : z ≫ a = spm (algebraMap T L) ≫ x) :
    ∃ (T' L' : Type) (_ : CommRing T') (_ : IsDomain T') (_ : IsLocalRing T') (_ : Field L') (_ : Algebra T' L')
      (_ : IsFractionRing T' L') (φ : T →+* T') (_ : IsLocalHom φ) (χ : L →+* L') (x' : Sp T' ⟶ c.S.X),
      χ.comp (algebraMap T L) = (algebraMap T' L').comp φ ∧ spm (algebraMap T' L') ≫ x' = spm χ ≫ z ≫ b := by
  obtain ⟨T₁, _, _, _, _, φ₁, hl₁, hi₁⟩ := hensExt T
  have : CharZero T := ((algebraMap T L).charZero_iff (IsFractionRing.injective T L)).2 inferInstance
  have : CharZero T₁ := (φ₁.charZero_iff hi₁).1 inferInstance
  obtain ⟨L₁, _, _, _⟩ := exists_frac T₁
  obtain ⟨χ₁, hχ⟩ := lift_frac (T := T) (L := L) (L₁ := L₁) φ₁ hi₁
  have hx₁ : (spm φ₁ ≫ x) ≫ c.S.f = spm (φ₁.comp s) := by rw [Category.assoc, hx, spec_map_comp_eq]
  have hza : (spm χ₁ ≫ z) ≫ a = spm (algebraMap T₁ L₁) ≫ spm φ₁ ≫ x := by
    rw [Category.assoc, hz, ← Category.assoc, ← spec_map_comp_eq, hχ, spec_map_comp_eq, Category.assoc]
  obtain ⟨O', K', _, _, _, _, _, _, φO, hlO, χ, x', hcomm, hx'⟩ :=
    core_hens hG hO c a b hab hq T₁ L₁ _ _ _ hx₁ hza
  have := hl₁
  refine ⟨O', K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, φO.comp φ₁,
    inferInstance, χ.comp χ₁, x', ?_, ?_⟩
  · rw [RingHom.comp_assoc, hχ, ← RingHom.comp_assoc, hcomm, RingHom.comp_assoc]
  · rw [hx', spec_map_comp_eq]; simp only [Category.assoc]
end HeckeCorrValuativeLift

theorem heckeCorrLegsProper_of_goodIso₂ (hG : GoodIso) (hO : ObjAt) : HeckeCorrLegsProper := by
  intro c w j J
  haveI := c.S.cl
  haveI := _root_.UnitaryShimuraModels.ShimuraModelExistence.of_qproj c.S.π c.S.qp
  haveI := _root_.UnitaryShimuraModels.ShimuraModelExistence.locallyOfFiniteType_of_qProj c.S.π c.S.qp
  haveI : IsProper c.fb := EtaleCohomologyTheory.IsProj.isProper c.proj
  haveI : IsSeparated c.S.f := c.jf ▸ inferInstance
  haveI : LocallyOfFiniteType c.S.f := inferInstanceAs (LocallyOfFiniteType (c.S.c ≫ c.S.π))
  haveI : QuasiCompact c.S.f := inferInstanceAs (QuasiCompact (c.S.c ≫ c.S.π))
  have hl : 0 < c.L.l ^ (2 * 1) := pow_pos c.L.prime.pos _
  have hf : IsFinite (pullback.lift J.c₂ J.c₁ J.ov.symm) := by
    have e : pullback.lift J.c₂ J.c₁ J.ov.symm = pullback.lift J.c₁ J.c₂ J.ov ≫ (pullbackSymmetry c.S.f c.S.f).hom := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
        exact (pullback.lift_fst _ _ _).trans (pullback.lift_snd _ _ _).symm
      · rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
        exact (pullback.lift_snd _ _ _).trans (pullback.lift_fst _ _ _).symm
    rw [e]
    haveI := J.fin
    infer_instance
  constructor
  · refine propCrit c.O₀ c.S.X c.S.X c.Xb J.C c.S.f c.S.f c.fb c.j J.c₁ J.c₂ J.ov.symm c.jf hf (J.ov ▸ J.flat) ?_
    intro T L _ _ _ _ _ _ _ x z s hx _ hz
    refine HeckeCorrValuativeLift.core hG hO c J.c₁ J.c₂ J.ov (fun K _ s z u v hu hv => ?_) T L x z s hx hz
    obtain ⟨φ, hR⟩ := J.ex s z v u hv hu
    obtain ⟨f', hf'⟩ := (J.atPlace₃ hR).1.qi
    exact ⟨f', φ, _, hl, (_root_.UnitaryShimuraModels.isogOf_holds K _ v.X u.X φ f' _ hl hf').2⟩
  · refine propCrit c.O₀ c.S.X c.S.X c.Xb J.C c.S.f c.S.f c.fb c.j J.c₂ J.c₁ J.ov c.jf J.fin J.flat ?_
    intro T L _ _ _ _ _ _ _ x z s hx _ hz
    refine HeckeCorrValuativeLift.core hG hO c J.c₂ J.c₁ J.ov.symm (fun K _ s z u v hu hv => ?_) T L x z s hx hz
    obtain ⟨φ, hR⟩ := J.ex s z u v hu hv
    obtain ⟨f', hf'⟩ := (J.atPlace₃ hR).1.qi
    exact ⟨φ, f', _, hl, hf'⟩
end MiddleDegreeVanishing.HeckeCorrespondence
