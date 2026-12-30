import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.GenericCurveStatement
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.ActionOfPowers
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Main

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

section PicTorsionAction

variable {K Y : Type} [Field K] [Field Y] [Algebra K Y]

theorem semilinearAut_ext_sigma {s t : ConstantPreservingAut₃ K Y} (h : s.σ = t.σ) : s = t := by
  cases s; cases t; cases h; rfl

def PicZeroPrimaryTorsion (K Y : Type) [Field K] [Field Y] [Algebra K Y] (l : ℕ) : AddSubgroup (PicardZero K Y) where
  carrier := {x | ∃ c : ℕ, l ^ c • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c + d, ?_⟩
    rw [smul_add, pow_add, mul_comm, mul_smul, hc, smul_zero, zero_add, mul_comm, mul_smul, hd, smul_zero]
  neg_mem' := by
    rintro a ⟨c, hc⟩
    exact ⟨c, by rw [smul_neg, hc, neg_zero]⟩

def PrimaryTorsionPush (l : ℕ) (s : ConstantPreservingAut₃ K Y) : AddMonoid.End (PicZeroPrimaryTorsion K Y l) :=
  ((PicardZero.push placeDegreeAutInvariant_holds.{0} s).comp (PicZeroPrimaryTorsion K Y l).subtype).codRestrict _ (by
    rintro ⟨x, c, hc⟩
    exact ⟨c, by rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, ← map_nsmul, hc, map_zero]⟩)

theorem primaryTorsionPush_apply (l : ℕ) (s : ConstantPreservingAut₃ K Y) (x : PicZeroPrimaryTorsion K Y l) :
    ((PrimaryTorsionPush l s x : PicZeroPrimaryTorsion K Y l) : PicardZero K Y) = PicardZero.push placeDegreeAutInvariant_holds.{0} s x := rfl

theorem primaryTorsionPush_mul (l : ℕ) (s t : ConstantPreservingAut₃ K Y) :
    PrimaryTorsionPush l (ConstantPreservingAutPowers.mul s t) = PrimaryTorsionPush l s * PrimaryTorsionPush l t := by
  refine AddMonoidHom.ext fun x => Subtype.ext ?_
  exact pic0_push_mul_apply placeDegreeAutInvariant_holds.{0} s t (x : PicardZero K Y)

theorem primaryTorsionPush_one (l : ℕ) : PrimaryTorsionPush l (ConstantPreservingAutPowers.one (k := K) (F := Y)) = 1 := by
  refine AddMonoidHom.ext fun x => Subtype.ext ?_
  exact pic0_push_one placeDegreeAutInvariant_holds.{0} (x : PicardZero K Y)

end PicTorsionAction

end G
end PadicSections

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

section PicTorsionRepresentations

variable {F : Type} [Field F] {Y : Type} [Field Y] [Algebra (RatFuncClosure F) Y]

theorem genericCurveGaloisAut_one (σ : HE.GK (RatFunc F) →* RingAut Y)
    (hσ : ∀ g c, σ g (algebraMap (RatFuncClosure F) Y c) = algebraMap (RatFuncClosure F) Y (g c)) :
    GenericCurveGaloisAut σ hσ 1 = ConstantPreservingAutPowers.one := by
  apply semilinearAut_ext_sigma
  change σ 1 = RingEquiv.refl Y
  rw [map_one]; rfl

theorem genericCurveGaloisAut_mul (σ : HE.GK (RatFunc F) →* RingAut Y)
    (hσ : ∀ g c, σ g (algebraMap (RatFuncClosure F) Y c) = algebraMap (RatFuncClosure F) Y (g c)) (g h) :
    GenericCurveGaloisAut σ hσ (g * h) = ConstantPreservingAutPowers.mul (GenericCurveGaloisAut σ hσ g) (GenericCurveGaloisAut σ hσ h) := by
  apply semilinearAut_ext_sigma
  change σ (g * h) = (σ h).trans (σ g)
  rw [map_mul]; rfl

theorem constAutOfAlgEquiv_mul {k Z : Type} [Field k] [Field Z] [Algebra k Z] (a b : Z ≃ₐ[k] Z) :
    ConstAutOfAlgEquiv (a * b) = ConstantPreservingAutPowers.mul (ConstAutOfAlgEquiv a) (ConstAutOfAlgEquiv b) := by
  apply semilinearAut_ext_sigma; rfl

theorem constAutOfAlgEquiv_one {k Z : Type} [Field k] [Field Z] [Algebra k Z] :
    ConstAutOfAlgEquiv (1 : Z ≃ₐ[k] Z) = ConstantPreservingAutPowers.one := by
  apply semilinearAut_ext_sigma; rfl

def PrimaryTorsionGaloisRep (l : ℕ) (σ : HE.GK (RatFunc F) →* RingAut Y)
    (hσ : ∀ g c, σ g (algebraMap (RatFuncClosure F) Y c) = algebraMap (RatFuncClosure F) Y (g c)) :
    HE.GK (RatFunc F) →* (AddMonoid.End (PicZeroPrimaryTorsion (RatFuncClosure F) Y l))ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun g => PrimaryTorsionPush l (GenericCurveGaloisAut σ hσ g)
      map_one' := by rw [genericCurveGaloisAut_one, primaryTorsionPush_one]
      map_mul' := fun g h => by rw [genericCurveGaloisAut_mul, primaryTorsionPush_mul] }

def PrimaryTorsionDeckRep (p l : ℕ) (κ : ShiftScaleGroup p F →* (Y ≃ₐ[RatFuncClosure F] Y)) :
    ShiftScaleGroup p F →* (AddMonoid.End (PicZeroPrimaryTorsion (RatFuncClosure F) Y l))ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun h => PrimaryTorsionPush l (ConstAutOfAlgEquiv (κ h⁻¹))
      map_one' := by rw [inv_one, map_one, constAutOfAlgEquiv_one, primaryTorsionPush_one]
      map_mul' := fun g h => by
        rw [mul_inv, map_mul, constAutOfAlgEquiv_mul, primaryTorsionPush_mul] }

theorem coe_primaryTorsion_eq_push_genericCurveGaloisAut (l : ℕ) (σ : HE.GK (RatFunc F) →* RingAut Y) (hσ) (g)
    (x : PicZeroPrimaryTorsion (RatFuncClosure F) Y l) :
    (((PrimaryTorsionGaloisRep l σ hσ g : (AddMonoid.End (PicZeroPrimaryTorsion (RatFuncClosure F) Y l))ˣ) :
      AddMonoid.End (PicZeroPrimaryTorsion (RatFuncClosure F) Y l)) x : PicardZero (RatFuncClosure F) Y) =
      PicardZero.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σ hσ g) x := rfl

theorem coe_primaryTorsion_eq_push_constAutOfAlgEquiv (p l : ℕ) (κ : ShiftScaleGroup p F →* (Y ≃ₐ[RatFuncClosure F] Y)) (h)
    (x : PicZeroPrimaryTorsion (RatFuncClosure F) Y l) :
    (((PrimaryTorsionDeckRep p l κ h : (AddMonoid.End (PicZeroPrimaryTorsion (RatFuncClosure F) Y l))ˣ) :
      AddMonoid.End (PicZeroPrimaryTorsion (RatFuncClosure F) Y l)) x : PicardZero (RatFuncClosure F) Y) =
      PicardZero.push placeDegreeAutInvariant_holds.{0} (ConstAutOfAlgEquiv (κ h⁻¹)) x := rfl

end PicTorsionRepresentations

end G
end PadicSections

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

section PicTorsionFrobenius

theorem pic0Tors_push_constantPreservingAut_mul {K Y : Type} [Field K] [Field Y] [Algebra K Y] (s t : ConstantPreservingAut₃ K Y) (n : ℕ)
    (x : Pic0Tors K Y n) :
    Pic0Tors.push placeDegreeAutInvariant_holds.{0} (ConstantPreservingAutPowers.mul s t) n x =
      Pic0Tors.push placeDegreeAutInvariant_holds.{0} s n (Pic0Tors.push placeDegreeAutInvariant_holds.{0} t n x) :=
  Subtype.ext (pic0_push_mul_apply placeDegreeAutInvariant_holds.{0} s t (x : PicardZero K Y))

theorem pic0Tors_push_one {K Y : Type} [Field K] [Field Y] [Algebra K Y] (n : ℕ) (x : Pic0Tors K Y n) :
    Pic0Tors.push placeDegreeAutInvariant_holds.{0} (ConstantPreservingAutPowers.one (k := K) (F := Y)) n x = x :=
  Subtype.ext (pic0_push_one placeDegreeAutInvariant_holds.{0} (x : PicardZero K Y))

theorem pic0Tors_push_pow {K Y : Type} [Field K] [Field Y] [Algebra K Y] (s : ConstantPreservingAut₃ K Y) (n : ℕ) :
    ∀ (m : ℕ) (x : Pic0Tors K Y n), Pic0Tors.push placeDegreeAutInvariant_holds.{0} (ConstantPreservingAutPowers.pow s m) n x =
      (Pic0Tors.push placeDegreeAutInvariant_holds.{0} s n)^[m] x
  | 0, x => pic0Tors_push_one n x
  | m + 1, x => by
    change Pic0Tors.push _ (ConstantPreservingAutPowers.mul s (ConstantPreservingAutPowers.pow s m)) n x = _
    rw [pic0Tors_push_constantPreservingAut_mul, pic0Tors_push_pow s n m x, Function.iterate_succ_apply']

theorem genericCurveGaloisAut_pow {F : Type} [Field F] {Y : Type} [Field Y] [Algebra (RatFuncClosure F) Y]
    (σ : HE.GK (RatFunc F) →* RingAut Y)
    (hσ : ∀ g c, σ g (algebraMap (RatFuncClosure F) Y c) = algebraMap (RatFuncClosure F) Y (g c)) (g) :
    ∀ m : ℕ, GenericCurveGaloisAut σ hσ (g ^ m) = ConstantPreservingAutPowers.pow (GenericCurveGaloisAut σ hσ g) m
  | 0 => by rw [pow_zero]; exact genericCurveGaloisAut_one σ hσ
  | m + 1 => by
    rw [pow_succ', genericCurveGaloisAut_mul, genericCurveGaloisAut_pow σ hσ g m]; rfl

theorem map_iterate_eq_iterate_map_of_semiconj {A B : Type} (φ : A → B) (f : A → A) (f' : B → B)
    (h : ∀ x, φ (f x) = f' (φ x)) : ∀ (m : ℕ) (x : A), φ (f^[m] x) = f'^[m] (φ x)
  | 0, _ => rfl
  | m + 1, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, map_iterate_eq_iterate_map_of_semiconj φ f f' h m x]

def PrimaryTorsionLevelEquiv (K Y : Type) [Field K] [Field Y] [Algebra K Y] (l c : ℕ) :
    NsmulTorsion (PicZeroPrimaryTorsion K Y l) (l ^ c) ≃+ Pic0Tors K Y (l ^ c) where
  toFun x := ⟨((x : PicZeroPrimaryTorsion K Y l) : PicardZero K Y), by
    have h : (l ^ c) • (x : PicZeroPrimaryTorsion K Y l) = 0 := x.2
    change (l ^ c) • ((x : PicZeroPrimaryTorsion K Y l) : PicardZero K Y) = 0
    rw [← AddSubgroup.coe_nsmul, h]; rfl⟩
  invFun y := ⟨⟨(y : PicardZero K Y), c, y.2⟩, by
    change (l ^ c) • (⟨(y : PicardZero K Y), c, y.2⟩ : PicZeroPrimaryTorsion K Y l) = 0
    exact Subtype.ext y.2⟩
  left_inv x := rfl
  right_inv y := rfl
  map_add' x y := rfl

end PicTorsionFrobenius

end G
end PadicSections

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem algebraicClosure_isAlgebraicOverFiniteField (F : Type) [Field F] [Finite F] : PadicSections.V.IsAlgebraicOverFiniteField (AlgebraicClosure F) := by
  intro x
  have : Algebra.IsIntegral ℤ F := Algebra.IsIntegral.of_finite ℤ F
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  exact isIntegral_trans x hx

theorem semilinearAut_pow_apply_const {F : Type} [Field F] [Fintype F] {Y : Type} [Field Y]
    [Algebra (AlgebraicClosure F) Y] (s : ConstantPreservingAut₃ (AlgebraicClosure F) Y)
    (hs : ∀ a : AlgebraicClosure F, s.σ (algebraMap _ Y a) = algebraMap _ Y (a ^ Fintype.card F)) :
    ∀ (m : ℕ) (a : AlgebraicClosure F),
      (ConstantPreservingAutPowers.pow s m).σ (algebraMap _ Y a) = algebraMap _ Y (a ^ (Fintype.card F ^ m))
  | 0, a => by simp [ConstantPreservingAutPowers.pow, ConstantPreservingAutPowers.one]
  | m + 1, a => by
    rw [ConstantPreservingAutPowers.pow_succ_apply, semilinearAut_pow_apply_const s hs m a, hs, ← pow_mul, ← pow_succ]

theorem natCast_prime_ne_zero_of_ne_char (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hlp : l ≠ p) (k : Type) [Field k]
    [CharP k p] : (l : k) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff k p] at h
  exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h).symm

end G
end PadicSections

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem jacobianTorsionActionsExist_of_unramified_of_open (hTF : FrobeniusTraceFormula.TraceFormulaModPrimePower) (hDiv : TorsionDivisibleOfCard) (hGen : GenericArtinSchreierCurveExists)
    (hRed : PicTorsionGoodReduction) (hUnr : PicTorsionUnramifiedOffInfinity) (hOp : PicTorsionOpenStabilizer) (hFix : OddCharTwistedFrobeniusFixedPlaces) :
    JacobianTorsionActionsExist := by
  intro l p _ hp hp2 hlp F _ _ _ hF
  have hl : l.Prime := Fact.out
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  obtain ⟨Y, _, _, z, y, σ, κ, hG⟩ := hGen p hp hp2 F hF
  have hcnt : ∃ r : ℕ, ∀ c : ℕ, Finite (Pic0Tors (RatFuncClosure F) Y (l ^ c)) ∧
      Nat.card (Pic0Tors (RatFuncClosure F) Y (l ^ c)) = l ^ (r * c) := by
    obtain ⟨Y₀, _, _, z₀, y₀, κ₀, hFib, ⟨w, hw, hv⟩, hW⟩ :=
      hRed l p hp hp2 hlp F hF Y z y σ κ hG 0
    obtain ⟨g₀, hg₀⟩ := hFib.2.1
    refine ⟨2 * g₀, fun c => ?_⟩
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · have hs : Subsingleton (Pic0Tors (RatFuncClosure F) Y (l ^ 0)) :=
        ⟨fun a b => Subtype.ext (by
          have key : ∀ v : PicardZero (RatFuncClosure F) Y, (l ^ 0) • v = 0 → v = 0 := fun v hv => by
            rwa [pow_zero, one_smul] at hv
          rw [key _ a.2, key _ b.2])⟩
      refine ⟨inferInstance, ?_⟩
      rw [Nat.card_eq_one_iff_unique.mpr ⟨hs, ⟨0⟩⟩]; simp
    · obtain ⟨φ, -, -⟩ := hW w hw hv c hc
      have hN : ((l ^ c : ℕ) : AlgebraicClosure F) ≠ 0 := by
        rw [Nat.cast_pow]; exact pow_ne_zero _ (natCast_prime_ne_zero_of_ne_char p l hp hl hlp _)
      obtain ⟨hfin, hcard⟩ := PadicSections.K.picZero_torsion_card_finiteField_closure (AlgebraicClosure F) Y₀ (algebraicClosure_isAlgebraicOverFiniteField F)
        hFib.1 g₀ hg₀ (l ^ c) (Nat.one_le_pow _ _ hl.pos) hN
      refine ⟨Finite.of_equiv _ φ.symm.toEquiv, ?_⟩
      rw [Nat.card_congr φ.toEquiv, hcard, ← pow_mul, mul_comm]
  obtain ⟨r, hr⟩ := hcnt
  refine ⟨PicZeroPrimaryTorsion (RatFuncClosure F) Y l, inferInstance, PrimaryTorsionGaloisRep l σ hG.2.2.2.2.1,
    PrimaryTorsionDeckRep p l κ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, c, hc⟩
    exact ⟨c, Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact hc)⟩
  · rintro ⟨x, c, hc⟩
    obtain ⟨y', hy1, hy2⟩ := hDiv (PicardZero (RatFuncClosure F) Y) l r hl (fun c => by
      have := (hr c).1
      exact ⟨Finite.of_equiv (Pic0Tors (RatFuncClosure F) Y (l ^ c)) (Equiv.subtypeEquivRight (fun _ => Iff.rfl)),
       by rw [← (hr c).2]; exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl))⟩) c x hc
    exact ⟨⟨y', c + 1, hy2⟩, Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact hy1)⟩
  · have h1 := (hr 1).1
    refine Finite.of_injective (fun x : {x : PicZeroPrimaryTorsion (RatFuncClosure F) Y l | l • x = 0} =>
      (⟨((x : PicZeroPrimaryTorsion (RatFuncClosure F) Y l) : PicardZero (RatFuncClosure F) Y), by
        change l ^ 1 • ((x : PicZeroPrimaryTorsion (RatFuncClosure F) Y l) : PicardZero (RatFuncClosure F) Y) = 0
        rw [pow_one, ← AddSubgroup.coe_nsmul, x.2]; rfl⟩ : Pic0Tors (RatFuncClosure F) Y (l ^ 1))) ?_
    intro a b hab
    apply Subtype.ext; apply Subtype.ext
    have h2 := congrArg Subtype.val hab
    exact h2
  · intro g h
    apply Units.ext
    refine AddMonoidHom.ext fun x => Subtype.ext ?_
    change PicardZero.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σ hG.2.2.2.2.1 g)
        (PicardZero.push placeDegreeAutInvariant_holds.{0} (ConstAutOfAlgEquiv (κ h⁻¹)) (x : PicardZero (RatFuncClosure F) Y)) =
      PicardZero.push placeDegreeAutInvariant_holds.{0} (ConstAutOfAlgEquiv (κ h⁻¹))
        (PicardZero.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σ hG.2.2.2.2.1 g) (x : PicardZero (RatFuncClosure F) Y))
    rw [← pic0_push_mul_apply, ← pic0_push_mul_apply]
    have e : ConstantPreservingAutPowers.mul (GenericCurveGaloisAut σ hG.2.2.2.2.1 g) (ConstAutOfAlgEquiv (κ h⁻¹)) =
        ConstantPreservingAutPowers.mul (ConstAutOfAlgEquiv (κ h⁻¹)) (GenericCurveGaloisAut σ hG.2.2.2.2.1 g) :=
      semilinearAut_ext_sigma (RingEquiv.ext fun u => hG.2.2.2.2.2.2.1 g h⁻¹ u)
    rw [e]
  · rintro ⟨x, c, hc⟩
    have := hOp l p hp hp2 hlp F hF Y z y σ κ hG c ⟨x, hc⟩
    convert this using 1
    ext g
    simp only [Set.mem_ofPred_eq]
    rw [Subtype.ext_iff, Subtype.ext_iff]
    rfl
  · intro w hw hv g hg
    apply Units.ext
    refine AddMonoidHom.ext fun x => Subtype.ext ?_
    obtain ⟨c, hc⟩ := x.2
    change PicardZero.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σ hG.2.2.2.2.1 g) (x : PicardZero (RatFuncClosure F) Y) =
      (x : PicardZero (RatFuncClosure F) Y)
    exact congrArg Subtype.val (hUnr l p hp hp2 hlp F hF Y z y σ κ hG c w hw hv g hg ⟨_, hc⟩)
  · intro t₀ w hw hv g hg m hm h c hc Mc _ _ e T hT
    obtain ⟨Y₀, _, _, z₀, y₀, κ₀, hFib, -, hW⟩ := hRed l p hp hp2 hlp F hF Y z y σ κ hG t₀
    obtain ⟨φ, hφκ, hφg⟩ := hW w hw hv c hc
    obtain ⟨s, hs, hφs⟩ := hφg g hg
    obtain ⟨horb, -, hcard⟩ := hFix p hp hp2 F hF t₀ Y₀ z₀ y₀ κ₀ hFib s hs m hm h
    have h1 : ∀ A : Pic0Tors (RatFuncClosure F) Y (l ^ c),
        Pic0Tors.push placeDegreeAutInvariant_holds.{0} (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹)))
          (l ^ c) (φ A) =
        φ (Pic0Tors.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σ hG.2.2.2.2.1 (g ^ m)) (l ^ c)
          (Pic0Tors.push placeDegreeAutInvariant_holds.{0} (ConstAutOfAlgEquiv (κ h⁻¹)) (l ^ c) A)) := by
      intro A
      rw [pic0Tors_push_constantPreservingAut_mul, ← hφκ, pic0Tors_push_pow, genericCurveGaloisAut_pow, pic0Tors_push_pow,
        map_iterate_eq_iterate_map_of_semiconj φ _ _ hφs]
    let e'' := e.trans ((PrimaryTorsionLevelEquiv (RatFuncClosure F) Y l c).trans φ)
    have key : ∀ x : Mc, T (e''.symm (Pic0Tors.push placeDegreeAutInvariant_holds.{0}
        (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹))) (l ^ c) (e'' x))) =
        (Fintype.card F ^ m) • x := by
      intro x
      apply hT x
      apply Subtype.ext
      rw [← map_pow]
      simp only [e'', AddEquiv.symm_trans_apply, AddEquiv.apply_symm_apply, AddEquiv.trans_apply]
      change ((φ.symm (Pic0Tors.push placeDegreeAutInvariant_holds.{0}
          (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹))) (l ^ c)
            (φ (PrimaryTorsionLevelEquiv (RatFuncClosure F) Y l c (e x))))) : PicardZero (RatFuncClosure F) Y) = _
      rw [h1, AddEquiv.symm_apply_apply]
      rfl
    have hconst : ∀ a : AlgebraicClosure F,
        (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹))).σ (algebraMap _ Y₀ a) =
          algebraMap _ Y₀ a ^ (Fintype.card F ^ m) := by
      intro a
      rw [ConstantPreservingAutPowers.mul_apply]
      change (ConstantPreservingAutPowers.pow s m).σ ((κ₀ h⁻¹) (algebraMap _ Y₀ a)) = _
      rw [AlgEquiv.commutes, semilinearAut_pow_apply_const s hs.1 m a, map_pow]
    have hQ : ∃ d : ℕ, 1 ≤ d ∧ Fintype.card F ^ m = ringChar (AlgebraicClosure F) ^ d :=
      ⟨2 * m, by omega, by rw [ringChar.eq (AlgebraicClosure F) p, hF, ← pow_mul]⟩
    obtain ⟨-, hTFc⟩ := hTF (AlgebraicClosure F) Y₀ inferInstance hFib.1 placeDegreeAutInvariant_holds.{0}
      (Fintype.card F ^ m) (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹))) hQ hconst horb l c hl hc
      (natCast_prime_ne_zero_of_ne_char p l hp hl hlp _) Mc e'' T key
    rw [hcard] at hTFc
    exact hTFc

end G
end PadicSections
