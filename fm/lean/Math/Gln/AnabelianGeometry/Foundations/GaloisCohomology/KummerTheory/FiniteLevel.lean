import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.KummerFieldData

noncomputable section

namespace PadicSections
namespace G
namespace KummerConstantField

open HE LFunctionModPrime KummerReductionSourceData
open Classical

variable {K : Type} [Field K] {p : ℕ}

section Lev
variable {kk : Type} [Field kk] [Fact p.Prime] [CharP (Cl K) p]

theorem level_cl {ep : Cl K → AlgebraicClosure kk} (hE : IsConstantsRingBijection p kk (Cl K) ep)
    {Q : ℕ} {b : K} {y : Cl K} (hY : IsKummerRootData p Q b y) (ga : GK K)
    (hga : ∀ x ∈ kSet (K := K) p, ga x = x ^ Q)
    (σga : B.ConstantPreservingAut₃ (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y)) (hσga : ∀ x : ConstantsAndKummerRootField p y, ((σga.σ x : ConstantsAndKummerRootField p y) : Cl K) = ga x)
    {l : ℕ} [Fact l.Prime] (hd : B.PlaceDegreeAutInvariant.{0}) (om : TeichmullerMapData kk p)
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) {ze : Cl K} (hze : IsPrimitiveRoot ze l)
    {Φ : (GK K → Cl K) → B.PicardZero (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y)} (hΦ : KummerTorsionEquivalence l y Φ) :
    letI := kummerFieldConstantsAlgebra hE y
    ∃ (M0 : Submodule (ZMod l) (GK K → ZMod l)) (h0 : ∀ x ∈ M0, TwistedConjugationOperator om io ep y ga x ∈ M0),
      (M0 : Set (GK K → ZMod l)) = ContinuousModLCharacterSet om io ep y ∅ ∧
      ∃ e : M0 →+ B.Pic0Tors (AlgebraicClosure kk) (ConstantsAndKummerRootField p y) l, Function.Injective e ∧
        Set.range e = Jch hd om io (ιL p y) (⟨y, y_mem p y⟩ : ConstantsAndKummerRootField p y) ∧
        ∀ x, e ((TwistedConjugationOperator om io ep y ga).restrict h0 x) =
          PhJ hd om io (⟨y, y_mem p y⟩ : ConstantsAndKummerRootField p y) (ConstantFieldTransport.kautTransport (epR Fact.out hE) (hψA hE y) σga) (e x) := by
  letI := kummerFieldConstantsAlgebra hE y
  haveI : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  have hl1 : 1 ≤ l := (Fact.out : l.Prime).one_lt.le
  set ψ := epR Fact.out hE with hψdef
  have hψ := hψA hE y
  set M0 := KummerCharacterSubmodule (l := l) om io ep y ∅ with hM0
  have h0 : ∀ x ∈ M0, TwistedConjugationOperator om io ep y ga x ∈ M0 := fun x hx => twistedConjugation_mem om io ep hY ga hga x hx
  have hmem : ∀ ka : M0, (ka : GK K → ZMod l) ∈ ContinuousModLCharacterSet om io ep y ∅ := fun ka => ka.2
  have hur : ∀ ka : M0, IsUnramifiedGeometricCharacter l (ConstantsAndKummerRootField p y) (chK ze (ka : GK K → ZMod l)) := fun ka =>
    isUnramifiedGeometricCharacter_chK om io ep y ze hze.pow_eq_one ka (hmem ka)
  have htor : ∀ ka : M0, l • ConstantFieldTransport.picardTransportEquiv ψ hψ (Φ (chK ze (ka : GK K → ZMod l))) = 0 := fun ka =>
    (ConstantFieldTransport.torsion_nsmul_picardTransportEquiv_eq_zero_iff ψ hψ l _).2 (hΦ.tor _ (hur ka))
  let eF : M0 → B.Pic0Tors (AlgebraicClosure kk) (ConstantsAndKummerRootField p y) l := fun ka => ⟨_, htor ka⟩
  have hchK_add : ∀ a b : GK K → ZMod l, chK ze (a + b) = fun g => chK ze a g * chK ze b g :=
    fun a b => funext fun g => pow_val_add hze.pow_eq_one _ _
  let e : M0 →+ B.Pic0Tors (AlgebraicClosure kk) (ConstantsAndKummerRootField p y) l := AddMonoidHom.mk' eF (fun a b => by
    apply Subtype.ext
    show ConstantFieldTransport.picardTransportEquiv ψ hψ (Φ (chK ze ((a : GK K → ZMod l) + (b : GK K → ZMod l)))) = _
    rw [hchK_add, hΦ.add _ _ (hur a) (hur b), map_add]
    rfl)
  have he : ∀ ka : M0, ((e ka : B.Pic0Tors (AlgebraicClosure kk) (ConstantsAndKummerRootField p y) l) :
      B.PicardZero (AlgebraicClosure kk) (ConstantsAndKummerRootField p y)) = ConstantFieldTransport.picardTransportEquiv ψ hψ (Φ (chK ze (ka : GK K → ZMod l))) :=
    fun _ => rfl
  have hinj : Function.Injective e := by
    intro a b hab
    have h1 : ConstantFieldTransport.picardTransportEquiv ψ hψ (Φ (chK ze (a : GK K → ZMod l))) =
        ConstantFieldTransport.picardTransportEquiv ψ hψ (Φ (chK ze (b : GK K → ZMod l))) := by
      rw [← he, ← he, hab]
    have h2 := (hΦ.inj _ _ (hur a) (hur b)).1 ((ConstantFieldTransport.picardTransportEquiv ψ hψ).injective h1)
    apply Subtype.ext
    funext g
    by_cases hg : g ∈ GeometricGroupOfSubfield (ConstantsAndKummerRootField p y)
    · have h3 := h2 g hg
      unfold chK at h3
      rw [← discreteLogRootOfUnity_pow hze ((a : GK K → ZMod l) g), ← discreteLogRootOfUnity_pow hze ((b : GK K → ZMod l) g), h3]
    · rw [(hmem a).1 g (fun h => hg ((fixes_iff_mem_geometricGroupOfSubfield y g).1 h)), (hmem b).1 g (fun h => hg ((fixes_iff_mem_geometricGroupOfSubfield y g).1 h))]
  have hrange : Set.range e = Jch hd om io (ιL p y) (⟨y, y_mem p y⟩ : ConstantsAndKummerRootField p y) := by
    ext x
    constructor
    · rintro ⟨ka, rfl⟩ g hg
      obtain ⟨s, hs, hs1⟩ := ext_geo hE y g hg
      have hsK := keeps_of hY s
      have hgeq : g = ConstantFieldTransport.kautTransport ψ hψ (σOf hΦ s hsK) :=
        KAut_ext_of_apply_eq _ _ (fun z => Subtype.ext (by
          rw [← hs z]
          exact (σOf_val hΦ s hsK z).symm))
      have hc := chL_eq hE hY g s (fun z => (hs z).symm)
      have h1 := E1 om io hE hY hl1 hze hΦ ka (hmem ka) s hs1 hsK
      apply Subtype.ext
      show B.PicardZero.push hd g (ConstantFieldTransport.picardTransportEquiv ψ hψ (Φ (chK ze (ka : GK K → ZMod l)))) =
        (ioT io (om.om (chL (kk := kk) (⟨y, y_mem p y⟩ : ConstantsAndKummerRootField p y) g))).val •
          ConstantFieldTransport.picardTransportEquiv ψ hψ (Φ (chK ze (ka : GK K → ZMod l)))
      rw [hc]
      subst hgeq
      rw [← ConstantFieldTransport.picardTransportEquiv_push]
      erw [h1, map_nsmul]
      rfl
    · intro hx
      set X := (ConstantFieldTransport.picardTransportEquiv ψ hψ).symm (x : B.PicardZero (AlgebraicClosure kk) (ConstantsAndKummerRootField p y)) with hXdef
      have hX : l • X = 0 := by
        refine (ConstantFieldTransport.torsion_nsmul_picardTransportEquiv_eq_zero_iff ψ hψ l X).1 ?_
        rw [hXdef, AddEquiv.apply_symm_apply]
        exact x.2
      obtain ⟨χ, hχ, hΦχ⟩ := hΦ.surj X hX
      have hJ : ∀ s : GK K, (∀ z ∈ kSet (K := K) p, s z = z) →
          ∀ hs : (∀ z : Cl K, s z ∈ ConstantsAndKummerRootField p y ↔ z ∈ ConstantsAndKummerRootField p y),
          B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} (σOf hΦ s hs) (Φ χ) =
            (chi om io ep y s).val • Φ χ := by
        intro s hs1 hs
        set g := ConstantFieldTransport.kautTransport ψ hψ (σOf hΦ s hs) with hgdef
        have hgv : ∀ z : ConstantsAndKummerRootField p y, ((g.σ z : ConstantsAndKummerRootField p y) : Cl K) = s z := σOf_val hΦ s hs
        have hgeo : IsGeometricAut (kk := kk) (ιL p y) g := ⟨fun r => Subtype.ext (by
            rw [hgv, ιL_coe, AlgEquiv.commutes]), fun a => Subtype.ext (by
            rw [hgv, kummerFieldConstantsAlgebra_algebraMap]
            exact hs1 _ ((mem_closureConstantField_iff Fact.out _).1 (ψ.symm a).2))⟩
        have h1 := congrArg Subtype.val (hx g hgeo)
        have hc := chL_eq hE hY g s hgv
        change B.PicardZero.push hd g (x : B.PicardZero (AlgebraicClosure kk) (ConstantsAndKummerRootField p y)) =
          (ioT io (om.om (chL (kk := kk) (⟨y, y_mem p y⟩ : ConstantsAndKummerRootField p y) g))).val •
            (x : B.PicardZero (AlgebraicClosure kk) (ConstantsAndKummerRootField p y)) at h1
        rw [hc] at h1
        apply (ConstantFieldTransport.picardTransportEquiv ψ hψ).injective
        rw [ConstantFieldTransport.picardTransportEquiv_push ψ hψ B.placeDegreeAutInvariant_holds.{0}, map_nsmul, hΦχ, hXdef,
          AddEquiv.apply_symm_apply]
        exact h1
      have hka := characterDiscreteLog_mem om io ep y ze hze χ hχ (E2 om io hE hY hl1 hze hΦ χ hχ hJ)
      refine ⟨⟨characterDiscreteLog p y ze χ, hka⟩, Subtype.ext ?_⟩
      show ConstantFieldTransport.picardTransportEquiv ψ hψ (Φ (chK ze (characterDiscreteLog p y ze χ))) = x
      rw [(hΦ.inj _ _ (isUnramifiedGeometricCharacter_chK om io ep y ze hze.pow_eq_one _ hka) hχ).2
        (fun g hg => chK_characterDiscreteLog hze χ hχ.2.1 g hg), hΦχ, hXdef, AddEquiv.apply_symm_apply]
  have hsinv : (ConstantFieldTransport.kautTransport ψ hψ σga).inv =
      ConstantFieldTransport.kautTransport ψ hψ (σOf hΦ ga⁻¹ (keeps_of hY ga⁻¹)) := by
    apply KAut_ext_of_apply_eq
    intro z
    show (ConstantFieldTransport.kautTransport ψ hψ σga).σ.symm z = (σOf hΦ ga⁻¹ (keeps_of hY ga⁻¹)).σ z
    rw [RingEquiv.symm_apply_eq]
    apply Subtype.ext
    show (z : Cl K) = ((σga.σ ((σOf hΦ ga⁻¹ (keeps_of hY ga⁻¹)).σ z) : ConstantsAndKummerRootField p y) : Cl K)
    rw [hσga, σOf_val, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hc1 := chL_eq hE hY (ConstantFieldTransport.kautTransport ψ hψ σga) ga hσga
  refine ⟨M0, h0, rfl, e, hinj, hrange, fun x => ?_⟩
  have hx3 := E3 om io hY hl1 hze hΦ x (hmem x) ga hga (keeps_of hY ga⁻¹)
  have htor2 : l • B.PicardZero.push hd (ConstantFieldTransport.kautTransport ψ hψ σga).inv
      (ConstantFieldTransport.picardTransportEquiv ψ hψ (Φ (chK ze (x : GK K → ZMod l)))) = 0 := by
    rw [← map_nsmul, htor x, map_zero]
  apply Subtype.ext
  show ConstantFieldTransport.picardTransportEquiv ψ hψ (Φ (chK ze (TwistedConjugationOperator om io ep y ga x))) =
    (((Q : ℕ) : ZMod l) * ioT io (om.om (chL (kk := kk) (⟨y, y_mem p y⟩ : ConstantsAndKummerRootField p y)
      (ConstantFieldTransport.kautTransport ψ hψ σga)))).val •
      B.PicardZero.push hd (ConstantFieldTransport.kautTransport ψ hψ σga).inv (ConstantFieldTransport.picardTransportEquiv ψ hψ (Φ (chK ze (x : GK K → ZMod l))))
  rw [zmod_nsmul htor2, hx3, map_nsmul, map_nsmul, hc1, hsinv, ← ConstantFieldTransport.picardTransportEquiv_push]
  rfl

end Lev

end KummerConstantField
end G
end PadicSections
