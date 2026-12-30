import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesCM.FrobeniusDensityDiscreteLogarithms
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.FrobeniusDensity
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.GaloisFromLocalComponents
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.FieldIsomorphismTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical Pointwise commutatorElement
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace DerivedPatching.AbelianFunctionsCommutators
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F]

theorem hom_comm {A : Type} [CommGroup A] {H : Subgroup G} {f : G → A} (hf : IsHom H f) {h : G} (hh : h ∈ ⁅H, H⁆) :
    f h = 1 := by
  let m : H →* A := MonoidHom.mk' (fun g => f g) fun a b => hf a a.2 b b.2
  have le : ⁅H, H⁆ ≤ m.ker.map H.subtype := Subgroup.commutator_le.2 fun a ha b hb => by
    refine ⟨⟨⁅a, b⁆, ?_⟩, ?_, rfl⟩
    · rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
    · have e : (⟨⁅a, b⁆, by
          rw [commutatorElement_def]
          exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)⟩ : H) = ⁅(⟨a, ha⟩ : H), (⟨b, hb⟩ : H)⁆ := rfl
      show _ ∈ m.ker
      rw [e, MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute.2 (Commute.all _ _)]
  obtain ⟨x, hx, e⟩ := le hh
  rw [← e]
  exact hx

theorem comm_le {H : Subgroup G} : ⁅H, H⁆ ≤ H := Subgroup.commutator_le.2 fun a ha b hb => by
  rw [commutatorElement_def]
  exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)

theorem lc_eq {H : Subgroup G} {A : Type} {f : G → A} {N : Fld} (h : ∀ g ∈ H, ∀ u ∈ H, u ∈ Gal N → f (g * u) = f g)
    {x y : G} (hx : x ∈ H) (hy : y ∈ H) (hu : x⁻¹ * y ∈ Gal N) : f y = f x := by
  have := h x hx _ (mul_mem (inv_mem hx) hy) hu
  rwa [mul_inv_cancel_left] at this

theorem near (hcm : PolarisedDeformation.CM (PolarisedDeformation.kp F) F) (S : Finset (Pl F)) {K : Subgroup G} (hK : IsOpen (K : Set G)) {h : G}
    (hh : h ∈ Gal F) (s : G) : ∃ (w : Pl F) (P : Ideal Zb) (φ : G), w ∉ S ∧ cP (E := F) w ≠ w ∧ TameTaylorWilesSystems.Ov w P ∧
      IsFrob F P φ ∧ h⁻¹ * φ⁻¹ ∈ K ∧ (s * h * s⁻¹)⁻¹ * (s * φ⁻¹ * s⁻¹) ∈ K := by
  have c1 : Continuous fun x : G => h⁻¹ * x := by fun_prop
  have c2 : Continuous fun x : G => (s * h * s⁻¹)⁻¹ * (s * x * s⁻¹) := by fun_prop
  have o : IsOpen ({x | h⁻¹ * x ∈ K ∧ (s * h * s⁻¹)⁻¹ * (s * x * s⁻¹) ∈ K} : Set G) :=
    (hK.preimage c1).inter (hK.preimage c2)
  obtain ⟨_, ⟨a, b⟩, w, P, φ, hw, hc, hO, hφ, rfl⟩ := mem_closure_iff.1 (LocalGlobalTorsion.T.GeometricFrobeniusDensity.dens hcm S hh) _ o
    ⟨by rw [inv_mul_cancel]; exact one_mem K, by rw [inv_mul_cancel]; exact one_mem K⟩
  exact ⟨w, P, φ, hw, hc, hO, hφ, a, b⟩

theorem act_comm {n : ℕ} (hn : 0 < n) {z : Qb} (hz : IsPrimitiveRoot z n) (a b : G) : (a * b) z = (b * a) z := by
  have : NeZero n := ⟨hn.ne'⟩
  have key : ∀ g : G, ∃ k : ℕ, g z = z ^ k := fun g => by
    have : (g z) ^ n = 1 := by rw [← map_pow, hz.pow_eq_one, map_one]
    obtain ⟨k, -, hk⟩ := hz.eq_pow_of_pow_eq_one this
    exact ⟨k, hk.symm⟩
  obtain ⟨i, ea⟩ := key a
  obtain ⟨j, eb⟩ := key b
  show a (b z) = b (a z)
  rw [eb, ea, map_pow, map_pow, ea, eb, ← pow_mul, ← pow_mul, mul_comm]

theorem fix_comm {n : ℕ} (hn : 0 < n) {z : Qb} (hz : IsPrimitiveRoot z n) {H : Subgroup G} {h : G} (hh : h ∈ ⁅H, H⁆) :
    h z = z := by
  have le : ⁅H, H⁆ ≤ MulAction.stabilizer G z := Subgroup.commutator_le.2 fun a _ b _ => by
    have hz' : IsPrimitiveRoot ((b * a)⁻¹ z) n := hz.map_of_injective ((b * a)⁻¹ : G).injective
    have e := act_comm hn hz' a b
    have e2 : (b * a) ((b * a)⁻¹ z) = z := by
      rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
    rw [e2] at e
    have e3 : a * b * a⁻¹ * b⁻¹ = (a * b) * (b * a)⁻¹ := by group
    rw [MulAction.mem_stabilizer_iff, commutatorElement_def, AlgEquiv.smul_def, e3, AlgEquiv.mul_apply]
    exact e
  exact le hh

theorem ex_root (hn : 0 < l) : ∃ z : Qb, IsPrimitiveRoot z l := by
  have : NeZero (l : Qb) := ⟨by exact_mod_cast hn.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic l Qb) (Polynomial.degree_cyclotomic_pos _ Qb hn).ne.symm
  exact ⟨z, (Polynomial.isRoot_cyclotomic_iff).1 hz⟩

theorem ex_s (hcm : PolarisedDeformation.CM (PolarisedDeformation.kp F) F) : ∃ s, s ∈ Gal (PolarisedDeformation.kp F) ∧ s ∉ Gal F := by
  obtain ⟨c, hc⟩ := PolarisedDeformation.mh1.exists_conj
  exact ⟨c, PolarisedDeformation.kb.conj_mem hc, hcm.cx c hc⟩

theorem hom_conj {M : Type} [Monoid M] {H : Subgroup G} {f : G → M} (hf : IsHom H f) {s : G}
    (hs : ∀ g, g ∈ H ↔ s * g * s⁻¹ ∈ H) : IsHom H fun g => f (s * g * s⁻¹) := fun a ha b hb => by
  rw [← hf _ ((hs a).1 ha) _ ((hs b).1 hb)]
  group

theorem q_one {w : Pl F} {P : Ideal Zb} {φ : G} (hO : TameTaylorWilesSystems.Ov w P) (hl : (l : Zb) ∉ P) (hφ : IsFrob F P φ)
    {z : Qb} (hz' : IsPrimitiveRoot z l) (h2 : φ z = z) : Ideal.absNorm w.asIdeal ≡ 1 [MOD l] := by
  have := hO.1
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  have hn : 0 < l := (Fact.out : l.Prime).pos
  have h1 : φ z = z ^ TameTaylorWilesSystems.residueFieldCard₃ F P := LocalLiftingRing.B.pow_fix hO.1 hp hpP (LocalLiftingRing.B.cop_l hl hp hpP) hz'.pow_eq_one hφ.2
  have hz0 : z ≠ 0 := hz'.ne_zero hn.ne'
  have e := TameTaylorWilesSystems.HeckeEigensystems.residueCard_eq_absNorm₆ hO
  have hq : 1 ≤ TameTaylorWilesSystems.residueFieldCard₃ F P := by
    rw [e]; exact Nat.pos_of_ne_zero fun e0 => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e0)
  have h3 : z ^ (TameTaylorWilesSystems.residueFieldCard₃ F P - 1) = 1 := by
    have e' : z ^ (TameTaylorWilesSystems.residueFieldCard₃ F P - 1) * z = 1 * z := by
      rw [← pow_succ, Nat.sub_add_cancel hq, ← h1, h2, one_mul]
    exact mul_right_cancel₀ hz0 e'
  rw [← e]
  exact ((Nat.modEq_iff_dvd' hq).2 (hz'.dvd_of_pow_eq_one _ h3)).symm

end DerivedPatching.AbelianFunctionsCommutators
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion

noncomputable section
namespace DerivedPatching.AbelianFunctionsCommutators
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} [NumberField F]

def rsS (T : CompleteNoetherianLocalAlgebra E) : Subring (T.R × kl l) where
  carrier := {p | Rsd T p.1 p.2}
  mul_mem' := by
    rintro ⟨a, x⟩ ⟨b, y⟩ ⟨o, h, e⟩ ⟨o', h', e'⟩
    refine ⟨o * o', ?_, by show rs E (o * o') = x * y; rw [map_mul]; exact congrArg₂ _ e e'⟩
    have : a * b - algebraMap _ T.R (o * o') = a * (b - algebraMap _ T.R o') + (a - algebraMap _ T.R o) * algebraMap _ T.R o' := by
      rw [map_mul]; ring
    show a * b - algebraMap _ T.R (o * o') ∈ maximalIdeal T.R
    rw [this]
    exact add_mem (Ideal.mul_mem_left _ _ h') (Ideal.mul_mem_right _ _ h)
  one_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro ⟨a, x⟩ ⟨b, y⟩ ⟨o, h, e⟩ ⟨o', h', e'⟩
    refine ⟨o + o', ?_, by show rs E (o + o') = x + y; rw [map_add]; exact congrArg₂ _ e e'⟩
    have : a + b - algebraMap _ T.R (o + o') = (a - algebraMap _ T.R o) + (b - algebraMap _ T.R o') := by
      rw [map_add]; ring
    show a + b - algebraMap _ T.R (o + o') ∈ maximalIdeal T.R
    rw [this]
    exact add_mem h h'
  zero_mem' := ⟨0, by simp, by simp⟩
  neg_mem' := by
    rintro ⟨a, x⟩ ⟨o, h, e⟩
    refine ⟨-o, ?_, by show rs E (-o) = -x; rw [map_neg]; exact congrArg _ e⟩
    have : -a - algebraMap _ T.R (-o) = -(a - algebraMap _ T.R o) := by
      rw [map_neg]; ring
    show -a - algebraMap _ T.R (-o) ∈ maximalIdeal T.R
    rw [this]
    exact neg_mem h

theorem hasResidue_mul₂ {T : CompleteNoetherianLocalAlgebra E} {a b : T.R} {x y : kl l} (h : Rsd T a x) (h' : Rsd T b y) : Rsd T (a * b) (x * y) :=
  (rsS T).mul_mem (x := (a, x)) (y := (b, y)) h h'

theorem rsd_coeff_mul_quadratics {T : CompleteNoetherianLocalAlgebra E} {u₁ u₂ u₃ u₄ : T.R} {v₁ v₂ v₃ v₄ : kl l} (h₁ : Rsd T u₁ v₁) (h₂ : Rsd T u₂ v₂)
    (h₃ : Rsd T u₃ v₃) (h₄ : Rsd T u₄ v₄) (i : ℕ) :
    Rsd T (((X ^ 2 - C u₁ * X + C u₂) * (X ^ 2 - C u₃ * X + C u₄) : T.R[X]).coeff i)
      (((X ^ 2 - C v₁ * X + C v₂) * (X ^ 2 - C v₃ * X + C v₄) : (kl l)[X]).coeff i) := by
  let f₁ : rsS T →+* T.R := (RingHom.fst _ _).comp (rsS T).subtype
  let f₂ : rsS T →+* kl l := (RingHom.snd _ _).comp (rsS T).subtype
  let e : ∀ {a : T.R} {x : kl l}, Rsd T a x → rsS T := fun {a x} h => ⟨(a, x), h⟩
  let Q : (rsS T)[X] := (X ^ 2 - C (e h₁) * X + C (e h₂)) * (X ^ 2 - C (e h₃) * X + C (e h₄))
  have a₁ : Q.map f₁ = (X ^ 2 - C u₁ * X + C u₂) * (X ^ 2 - C u₃ * X + C u₄) := by
    simp [Q, f₁, e, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub]
  have a₂ : Q.map f₂ = (X ^ 2 - C v₁ * X + C v₂) * (X ^ 2 - C v₃ * X + C v₄) := by
    simp [Q, f₂, e, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub]
  rw [← a₁, ← a₂, coeff_map, coeff_map]
  exact (Q.coeff i).2

theorem rsd_natCast_one_of_modEq_one {T : CompleteNoetherianLocalAlgebra E} {q : ℕ} (h : q ≡ 1 [MOD l]) : Rsd T (q : T.R) 1 := by
  have : CharP (kl l) l := PolarisedDeformation.hf.char_kl
  refine ⟨(q : OE E), by simp, ?_⟩
  rw [map_natCast]
  simpa using (CharP.natCast_eq_natCast (kl l) l).2 h

variable (F) in
def rationalTimesSubgroup (U : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ := U ⊔ ((MonoidHom.snd _ _).comp (AutomorphicRepresentationsGL.principalIdele₂ F)).range

theorem yG_finiteIndex_of_isOpen {U : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ} (hU : IsOpen (U : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ)) : (rationalTimesSubgroup F U).FiniteIndex := by
  let W : Subgroup (AutomorphicRepresentationsGL.IdeleGroup₃ F) := U.comap (MonoidHom.snd _ _)
  let Z : Subgroup (AutomorphicRepresentationsGL.IdeleGroup₃ F) := (WeilDeligneTheory.principalIdele₄ F).range ⊔ W
  have hW : IsOpen (W : Set (AutomorphicRepresentationsGL.IdeleGroup₃ F)) := hU.preimage continuous_snd
  have hZ : IsOpen (Z : Set (AutomorphicRepresentationsGL.IdeleGroup₃ F)) := Subgroup.isOpen_mono (le_sup_right : W ≤ Z) hW
  have hf : Z.FiniteIndex := (ClassFieldsTheory.openSub F Z hZ).2.2.1 le_sup_left
  let i : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* AutomorphicRepresentationsGL.IdeleGroup₃ F := MonoidHom.inr _ _
  have h := Subgroup.relIndex_comap_ne_zero i (J := Z) (K := ⊤)
    (by rw [Subgroup.relIndex_top_right]; exact hf.index_ne_zero)
  rw [Subgroup.comap_top, Subgroup.relIndex_top_right] at h
  have : (Z.comap i).FiniteIndex := ⟨h⟩
  refine Subgroup.finiteIndex_of_le (H := Z.comap i) fun y hy => ?_
  obtain ⟨a, ⟨ξ, rfl⟩, b, hb, hab⟩ := Subgroup.mem_sup.1 hy
  have h2 : (AutomorphicRepresentationsGL.principalIdele₂ F ξ).2 * b.2 = y := congrArg Prod.snd hab
  rw [← h2, mul_comm]
  exact mul_mem (Subgroup.mem_sup_left hb) (Subgroup.mem_sup_right ⟨ξ, rfl⟩)

variable (F) in
abbrev rayClassGroupRing (U : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) : Type := MonoidAlgebra (ZMod 2) ((AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ ⧸ rationalTimesSubgroup F U)

def tautologicalRayClassChar (U : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* (rayClassGroupRing F U)ˣ :=
  (Units.map (MonoidAlgebra.of (ZMod 2) _)).comp (toUnits.toMonoidHom.comp (QuotientGroup.mk' (rationalTimesSubgroup F U)))

theorem tautologicalRayClassChar_eq_one_iff {U : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ} {a : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ} : tautologicalRayClassChar U a = 1 ↔ a ∈ rationalTimesSubgroup F U := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e : MonoidAlgebra.of (ZMod 2) _ (QuotientGroup.mk' (rationalTimesSubgroup F U) a) = MonoidAlgebra.of (ZMod 2) _ 1 := by
      rw [map_one]
      exact congrArg Units.val h
    exact (QuotientGroup.eq_one_iff a).1 (MonoidAlgebra.of_injective e)
  · have e : QuotientGroup.mk' (rationalTimesSubgroup F U) a = 1 := (QuotientGroup.eq_one_iff a).2 h
    refine Units.ext ?_
    show MonoidAlgebra.of (ZMod 2) _ (QuotientGroup.mk' (rationalTimesSubgroup F U) a) = 1
    rw [e, map_one]

def ray {U : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ} (hU : IsOpen (U : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ)) : RC F (rayClassGroupRing F U) where
  η := tautologicalRayClassChar U
  op := Subgroup.isOpen_mono (H₁ := U) (fun a ha => MonoidHom.mem_ker.2 (tautologicalRayClassChar_eq_one_iff.2 (Subgroup.mem_sup_left ha))) hU
  triv a := tautologicalRayClassChar_eq_one_iff.2 (Subgroup.mem_sup_right ⟨a, rfl⟩)

theorem ray_fin {U : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ} (hU : IsOpen (U : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ)) : Finite (rayClassGroupRing F U) := by
  have := yG_finiteIndex_of_isOpen hU
  have : Finite ((AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ ⧸ rationalTimesSubgroup F U) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite ((AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ ⧸ rationalTimesSubgroup F U →₀ ZMod 2) := Finite.of_injective (fun f => (f : _ → ZMod 2)) DFunLike.coe_injective
  exact Finite.of_equiv _ (MonoidAlgebra.coeffLinearEquiv (ZMod 2)).symm.toEquiv

theorem ray_ex {U : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ} {y : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ} (h : tautologicalRayClassChar U y = 1) : ∃ a : Fˣ, ((AutomorphicRepresentationsGL.principalIdele₂ F a).2)⁻¹ * y ∈ U := by
  obtain ⟨u, hu, _, ⟨a, rfl⟩, e⟩ := Subgroup.mem_sup.1 (tautologicalRayClassChar_eq_one_iff.1 h)
  refine ⟨a, ?_⟩
  have e' : u * (AutomorphicRepresentationsGL.principalIdele₂ F a).2 = y := e
  rw [← e', mul_comm u, inv_mul_cancel_left]
  exact hu

theorem unr_fin {A : Type} [CommRing A] (η : RC F A) : ∃ B : Finset (Pl F), ∀ w ∉ B, η.Unr w := by
  have hS := Filter.eventually_cofinite.1
    (ClassFieldsTheory.A.unr_ae ClassFieldsTheory.openSub (ω := LocalGlobalTorsion.T.RayClassIdeleCharacter.mu η) ⟨LocalGlobalTorsion.T.RayClassIdeleCharacter.mu_open η, LocalGlobalTorsion.T.RayClassIdeleCharacter.mu_principal_idele η⟩)
  refine ⟨hS.toFinset, fun w hw y hy => ?_⟩
  have hv : ClassFieldsTheory.UnrAt (LocalGlobalTorsion.T.RayClassIdeleCharacter.mu η) w := by
    by_contra hn
    exact hw (hS.mem_toFinset.2 hn)
  have y0 : y ≠ 0 := fun e => by simp [e] at hy
  have e := hv (Units.mk0 y y0) (WeilDeligneTheory.F.completion_ord_eq_iff.2 (by simpa using hy))
  rw [WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_unique (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele w _) (AutomorphicRepresentationsGL.isConcentratedAt_localIdeleInclusion w _)] at e
  simp only [RC.loc, y0, dite_false]
  exact e

theorem loc_mul {A : Type} [CommRing A] (η : RC F A) (w : Pl F) {a b : Fv w} (ha : a ≠ 0) (hb : b ≠ 0) :
    η.loc w (a * b) = η.loc w a * η.loc w b := by
  have e : Units.mk0 (a * b) (mul_ne_zero ha hb) = Units.mk0 a ha * Units.mk0 b hb := Units.ext rfl
  simp only [RC.loc, ha, hb, mul_ne_zero ha hb, dite_false, e, AutomorphicRepresentationsGL.localIdeleInclusion_mul, Prod.snd_mul, map_mul]

theorem unif_one {A : Type} [CommRing A] (η : RC F A) {Θ : G → Aˣ} (fd : FiniteDimensional ℚ F)
    (t : ∀ w P g, TameTaylorWilesSystems.Ov w P → g ∈ loc F P → TameTaylorWilesSystems.rc w P g ≠ 0 → Θ g = η.loc w (TameTaylorWilesSystems.rc w P g)) {w : Pl F} {P : Ideal Zb} {φ : G}
    (o : TameTaylorWilesSystems.Ov w P) (hφ : IsFrob F P φ) (e : Θ φ⁻¹ = 1) (hu : η.Unr w) (ϖ : (Fv w)ˣ) (hϖ : TameTaylorWilesSystems.Unif ϖ) :
    η.loc w ϖ = 1 := by
  have v1 := (TameTaylorWilesSystems.T.rc F w P o).2.2.2 φ hφ
  have n1 : TameTaylorWilesSystems.rc w P φ⁻¹ ≠ 0 := fun e => by rw [e, map_zero] at v1; exact WithZero.exp_ne_zero v1.symm
  have e1 := t w P _ o (inv_mem (LocalLiftingRing.B.frob_loc fd o.1 hφ)) n1
  rw [e] at e1
  have e2 : (ϖ : Fv w) = TameTaylorWilesSystems.rc w P φ⁻¹ * (TameTaylorWilesSystems.rc w P φ⁻¹)⁻¹ * ϖ := by rw [mul_inv_cancel₀ n1, one_mul]
  have n2 : (TameTaylorWilesSystems.rc w P φ⁻¹)⁻¹ * (ϖ : Fv w) ≠ 0 := mul_ne_zero (inv_ne_zero n1) ϖ.ne_zero
  have v2 : Valued.v ((TameTaylorWilesSystems.rc w P φ⁻¹)⁻¹ * (ϖ : Fv w)) = 1 := by
    rw [map_mul, map_inv₀, v1, show Valued.v (ϖ : Fv w) = _ from hϖ]
    exact inv_mul_cancel₀ WithZero.exp_ne_zero
  rw [e2, mul_assoc, loc_mul η w n1 n2, ← e1, hu _ v2, one_mul]
end DerivedPatching.AbelianFunctionsCommutators
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion

noncomputable section
namespace DerivedPatching.AbelianFunctionsCommutators
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}

def productRayClassChar (c : Pc D E') (θ : RC F (OE E')) : RC F c.T.R where
  η := c.ψ.η * (Units.map (algebraMap (OE E') c.T.R).toMonoidHom).comp θ.η
  op := Subgroup.isOpen_mono (H₁ := c.ψ.η.ker ⊓ θ.η.ker) (fun a ha => by
    have h1 : c.ψ.η a = 1 := ha.1
    have h2 : θ.η a = 1 := ha.2
    simp [MonoidHom.mem_ker, h1, h2]) (c.ψ.op.inter θ.op)
  triv a := by simp [c.ψ.triv, θ.triv]

theorem productRayClassChar_loc (c : Pc D E') (θ : RC F (OE E')) (w : Pl F) (y : Fv w) : (productRayClassChar c θ).loc w y = c.eta θ w y := by
  by_cases h : y = 0
  · simp [Pc.eta, RC.loc, h]
  · simp [Pc.eta, RC.loc, h, productRayClassChar]

theorem productRayClassChar_unramified {c : Pc D E'} {θ : RC F (OE E')} {w : Pl F} (h₁ : c.ψ.Unr w) (h₂ : θ.Unr w) : (productRayClassChar c θ).Unr w :=
  fun y hy => by rw [productRayClassChar_loc, Pc.eta, h₁ y hy, h₂ y hy]; simp

theorem two_sub {k : Type} [Field k] (M : GL (Fin 2) k) (hd : M.val.det = 1) (h : (M.val - 1).det ≠ 0) :
    1 - M.val.trace + 1 ≠ 0 := fun e => h (by
  rw [Matrix.det_fin_two] at hd ⊢
  rw [Matrix.trace_fin_two] at e
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  linear_combination hd + e)

theorem p4_eq (c : Pc D E') (θ : RC F (OE E')) (w : Pl F) (e : c.eta θ w (D.ϖ w) = 1)
    (e' : c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)) = 1) :
    c.P4 θ w = (X ^ 2 - C (c.ev (D.t w)) * X + C (qw w : c.T.R)) *
      (X ^ 2 - C ((qw w : c.T.R) ^ 2 * c.ev (D.t (cP (E := F) w))) * X + C ((qw w : c.T.R) ^ 5)) := by
  simp [Pc.P4, LocalGlobalTorsion.P4, e, e']

theorem hom_units {A : Type} [CommRing A] {H : Subgroup G} {f : G → Aˣ} (hf : IsHom H f) {h : G} (hh : h ∈ ⁅H, H⁆) :
    f h = 1 := hom_comm hf hh

theorem residue_pow₂ {T : CompleteNoetherianLocalAlgebra E} {a : T.R} (h : Rsd T a 1) (n : ℕ) : Rsd T (a ^ n) 1 := by
  induction n with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ n ih => simpa [pow_succ] using hasResidue_mul₂ ih h

theorem p4_res (c : Pc D E') (θ : RC F (OE E')) (w : Pl F) (e : c.eta θ w (D.ϖ w) = 1)
    (e' : c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)) = 1) (hq : qw w ≡ 1 [MOD l]) {a a' : kl l}
    (r : Rsd c.T (c.ev (D.t w)) a) (r' : Rsd c.T (c.ev (D.t (cP (E := F) w))) a') :
    ∃ H : (kl l)[X], (∀ i, Rsd c.T ((c.P4 θ w).coeff i) (H.coeff i)) ∧ H.eval 1 = (1 - a + 1) * (1 - a' + 1) := by
  have rq : Rsd c.T (qw w : c.T.R) 1 := rsd_natCast_one_of_modEq_one hq
  have r2 : Rsd c.T ((qw w : c.T.R) ^ 2 * c.ev (D.t (cP (E := F) w))) a' := by
    simpa using hasResidue_mul₂ (residue_pow₂ rq 2) r'
  refine ⟨(X ^ 2 - C a * X + C 1) * (X ^ 2 - C a' * X + C 1), fun i => ?_, by simp⟩
  rw [p4_eq c θ w e e']
  exact rsd_coeff_mul_quadratics r rq r2 (residue_pow₂ rq 5) i

theorem det_one {ρb : Rep 2 (kl l)} {H : Subgroup G} (hom : IsHom H ρb) {h : G} (hh : h ∈ ⁅H, H⁆) :
    (ρb h).val.det = 1 := by
  have := hom_comm (f := fun g => Matrix.GeneralLinearGroup.det (ρb g)) (fun a ha b hb => by
    simp only [hom a ha b hb, map_mul]) hh
  exact congrArg Units.val this
end DerivedPatching.AbelianFunctionsCommutators

namespace LocalGlobalTorsion.AdmissibleCharacterExistence
open DerivedPatching.AbelianFunctionsCommutators
theorem noncongruenceExists_holds : NoncongruenceExists := by
  intro l _ ι E E' F _ _ D ρb c w₀ X θ R hP hb U Z hU
  have hcm := hP.res.bs.2.2
  have fd : FiniteDimensional ℚ F := hcm.fd
  obtain ⟨s, hs, hs'⟩ := ex_s hcm
  have hcj : ∀ g, g ∈ Gal F ↔ s * g * s⁻¹ ∈ Gal F := RankTwoModularityLifting.FiniteOrderCharacterChoice.conj_iff hcm hs hs'
  obtain ⟨h, hc, d1, d2⟩ := hP.res.big s hs hs'
  have hF := comm_le hc
  obtain ⟨Θ₁, a1, ⟨N₁, f1, l1⟩, t1⟩ := LocalGlobalTorsion.T.cft_holds F c.T.R (productRayClassChar c θ) hP.pc.fin
  obtain ⟨Θ₂, a2, ⟨N₂, f2, l2⟩, t2⟩ := LocalGlobalTorsion.T.cft_holds F _ (ray hU) (ray_fin hU)
  obtain ⟨hom, ⟨N₃, f3, l3⟩, -⟩ := hP.res.ovr
  obtain ⟨z, hz⟩ := ex_root (l := l) (Fact.out : l.Prime).pos
  obtain ⟨Bd, hBd⟩ := unr_fin (ray hU)
  have hzi : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  let N₄ : Fld := IntermediateField.adjoin ℚ {z}
  have f4 : FiniteDimensional ℚ N₄ := IntermediateField.adjoin.finiteDimensional hzi
  let K : Subgroup G := Gal N₁ ⊓ Gal N₂ ⊓ Gal N₃ ⊓ Gal N₄
  have hK : IsOpen (K : Set G) :=
    (((isOpen_Gal N₁).inter (isOpen_Gal N₂)).inter (isOpen_Gal N₃)).inter (isOpen_Gal N₄)
  obtain ⟨w, P, φ, hw, hne, o, hφ, k1, k2⟩ := near hcm (D.B ∪ X ∪ R ∪ Z ∪ Bd) hK hF s
  simp only [Finset.mem_union, not_or] at hw
  obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := hw
  have hx : φ⁻¹ ∈ Gal F := inv_mem hφ.1
  have hx' := (hcj _).1 hx
  have hh' := (hcj _).1 hF
  have cpp : cP (E := F) (cP (E := F) w) = w := AutomorphyLiftingStatement.cPl_cPl w
  have cB : cP (E := F) w ∉ D.B := fun e => b1 (cpp ▸ hP.ok.cj.1 _ e)
  have cX : cP (E := F) w ∉ X := fun e => b2 (cpp ▸ hP.xc _ e)
  have cR : cP (E := F) w ∉ R := fun e => b3 (cpp ▸ (hb.cj _ e).1)
  have sub := hP.ok.sub.2.2
  have o' : TameTaylorWilesSystems.Ov (cP (E := F) w) (s • P) := by
    have := TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_conjPlace_smul o hs hs'
    rwa [UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply] at this
  have f' : IsFrob F (s • P) (s * φ * s⁻¹) := AutomorphicRepresentationsGL.frob_conj AutomorphicRepresentationsGL.GaloisRepresentationBasics.satRes' fd hcj o.1 hφ
  have ei : (s * φ * s⁻¹)⁻¹ = s * φ⁻¹ * s⁻¹ := by group
  have e1 : c.eta θ w (D.ϖ w) = 1 := by
    rw [← productRayClassChar_loc]
    exact unif_one _ fd t1 o hφ ((lc_eq l1 hF hx k1.1.1.1).trans (hom_comm a1 hc))
      (productRayClassChar_unramified (hP.pc.unr w b2 fun e => b1 (sub e)) (hb.unr w b3)) _ (hP.ok.unif w)
  have e1' : c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)) = 1 := by
    rw [← productRayClassChar_loc]
    refine unif_one _ fd t1 o' f' ?_
      (productRayClassChar_unramified (hP.pc.unr _ cX fun e => cB (sub e)) (hb.unr _ cR)) _ (hP.ok.unif _)
    rw [ei]
    exact (lc_eq l1 hh' hx' k2.1.1.1).trans (hom_comm (hom_conj a1 hcj) hc)
  have e2 := unif_one _ fd t2 o hφ ((lc_eq l2 hF hx k1.1.1.2).trans (hom_units a2 hc)) (hBd w b5) _ (hP.ok.unif w)
  have hl : (l : Zb) ∉ P := fun e => b1 (sub (show (l : 𝓞 F) ∈ w.asIdeal by
    rw [← o.2]
    exact Ideal.mem_comap.2 (by simpa using e)))
  have fz : φ z = z := by
    have u : (h⁻¹ * φ⁻¹) z = z := (IntermediateField.mem_fixingSubgroup_iff _ _).1 k1.2 z
      (IntermediateField.subset_adjoin _ _ rfl)
    have hfix := fix_comm (Fact.out : l.Prime).pos hz hc
    have : φ⁻¹ z = z := by
      have e : φ⁻¹ = h * (h⁻¹ * φ⁻¹) := by group
      rw [e, AlgEquiv.mul_apply, u, hfix]
    calc φ z = φ (φ⁻¹ z) := by rw [this]
      _ = z := by rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  have l3' : ∀ g ∈ Gal F, ∀ u ∈ Gal F, u ∈ Gal N₃ → ρb (g * u) = ρb g := fun g hg u hu hN => by
    rw [hom g hg u hu, l3 u hu hN, mul_one]
  have m1 : ρb φ⁻¹ = ρb h := lc_eq l3' hF hx k1.1.2
  have m2 : ρb (s * φ⁻¹ * s⁻¹) = ρb (s * h * s⁻¹) := lc_eq l3' hh' hx' k2.1.2
  have r1 := hP.pc.res w b1 hne P φ o hφ
  have r2 := hP.pc.res _ cB (by rw [cpp]; exact hne.symm) _ _ o' f'
  rw [m1] at r1
  rw [ei, m2] at r2
  obtain ⟨H, H1, H2⟩ := p4_res c θ w e1 e1' (q_one o hl hφ hz fz) r1 r2
  refine ⟨w, ?_, hne, ray_ex (y := (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (D.ϖ w)).2) ?_, q_one o hl hφ hz fz, H, H1, ?_⟩
  · simp only [Finset.mem_union, not_or]
    exact ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩
  · simpa [RC.loc, ray] using e2
  · rw [H2]
    exact mul_ne_zero (two_sub _ (det_one hom hc) d1)
      (two_sub _ (det_one (ρb := fun g => ρb (s * g * s⁻¹)) (hom_conj hom hcj) hc) d2)
end LocalGlobalTorsion.AdmissibleCharacterExistence
end
end
