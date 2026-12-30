import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.LanglandsGroup
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.LocalParameters

open NumberField Filter RamanujanSelberg Matrix
open GeneralLinearForms.Local (CompletionLanglandsSubgroup PlaceOf)
open Automorphic (IsChar isChar_iff)
open Automorphic.Curve (extend)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.MainStatements₂.GoodField₂
namespace Group

open MainStatements₂.Group (schur extend_conj)
variable {S : Scene} {F : Type} [Field F] [NumberField F] {ε : F →+* Qbar} {x y : S.M.Z}

theorem ex (S : Scene) (ε : F →+* Qbar) : ∃ x, S.Carries x ε := by
  obtain ⟨s, hs⟩ := GeneralLinearForms.Langlands.exists_conj (S.M.ε F) ε
  obtain ⟨x, rfl⟩ := S.M.onto s
  exact ⟨x, hs⟩

theorem mem (h : S.Carries x ε) (z) : z ∈ S.L.sub ε ↔ x⁻¹ * z * x ∈ S.M.H F := by
  rw [S.M.mem, Langlands.sub, Subgroup.mem_comap, Subgroup.mem_iInf]
  exact forall_congr' fun a => by
    rw [map_mul, map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.coe_inv, AlgEquiv.symm_apply_eq, h a]
    rfl

theorem diff (h : S.Carries x ε) (k : S.Carries y ε) : x⁻¹ * y ∈ S.M.H F := (S.M.mem F _).2 fun a => by
  rw [map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.coe_inv, AlgEquiv.symm_apply_eq, h a, k a]

theorem eq (D : GoodFieldCharacterCorrespondence F S.M) {P : Isobaric F} {φ} (h : S.Carries x ε) (t : S.M.Tr φ P.roots) (z) : S.chi ε P z = extend φ (x⁻¹ * z * x) := by
  have e : (∃ x, S.Carries x ε) ∧ ∃ φ, S.M.Tr φ P.roots := ⟨⟨x, h⟩, φ, t⟩
  obtain ⟨d, c⟩ := t.1
  rw [Scene.chi, dite_eq_left e, (D.eq _ _ _ _ e.2.choose_spec t).1.2 .rfl, ← extend_conj c (diff e.1.choose_spec h)]
  congr 1
  group

def iso (h : S.Carries x ε) : S.L.sub ε ≃ₜ* S.M.H F where
  toFun z := ⟨x⁻¹ * z.1 * x, (mem h _).1 z.2⟩
  invFun u := ⟨x * u.1 * x⁻¹, (mem h _).2 (by simp [mul_assoc])⟩
  left_inv z := Subtype.ext (by simp [mul_assoc])
  right_inv u := Subtype.ext (by simp [mul_assoc])
  map_mul' z w := Subtype.ext (by simp [mul_assoc])
  continuous_toFun := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  continuous_invFun := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

def back (h : S.Carries x ε) {d} (ρ : UnitaryRep (S.L.sub ε) d) : UnitaryRep (S.M.H F) d := ρ.comp (iso h).symm

theorem param (D : GoodFieldCharacterCorrespondence F S.M) {P : Isobaric F} {φ} (h : S.Carries x ε) (t : S.M.Tr φ P.roots) {d} (ρ : UnitaryRep (S.L.sub ε) d) :
    S.L.IsParameter ε P ρ ↔ ⇑φ = Cuspidal.trc (back h ρ) := by
  rw [funext_iff, (iso h).surjective.forall]
  refine forall_congr' fun z => ?_
  rw [show S.L.χ ε P z = φ (iso h z) from (eq D h t z).trans (dite_eq_left ((mem h _).1 z.2)), show Cuspidal.trc (back h ρ) (iso h z) = (ρ z).val.trace from
    congrArg (fun w => (ρ w).val.trace) ((iso h).symm_apply_apply z)]

variable (gd : Good F) (s : IsobaricSumProperties F) (D : GoodFieldCharacterCorrespondence F S.M)
include gd s
theorem tr (S : Scene) (P : Isobaric F) : ∃ φ, S.M.Tr φ P.roots := (S.M.aut F _).1 ⟨(s.has P).2.1, .inl gd⟩

include D
theorem bijection (ε : F →+* Qbar) : S.L.Bijection ε := by
  obtain ⟨x, h⟩ := ex S ε
  have R := (S.liftingCondition.rules F).2.2.1
  refine ⟨fun P => ?_, fun d ρ => ?_, fun P d ρ p => ?_, fun P z n => ?_, fun P y z => ?_⟩
  · obtain ⟨φ, t⟩ := tr gd s S P
    obtain ⟨ρ, c, e⟩ := isChar_iff.1 ((s.max P _ _ (s.has P).1 .rfl).2.1 ▸ (R.dim φ _ _ t (s.has P).1).1)
    refine ⟨ContinuousMonoidHom.comp ⟨ρ, c⟩ (iso h), (param D h t _).2 (funext fun u => (e u).symm.trans ?_)⟩
    exact congrArg (fun w => (ρ w).val.trace) ((iso h).apply_symm_apply u).symm
  · have c : IsChar d (Cuspidal.trc (back h ρ)) := isChar_iff.2 ⟨(back h ρ).toMonoidHom, (back h ρ).continuous_toFun, fun _ => rfl⟩
    obtain ⟨γ, t⟩ := S.M.sys F ⟨_, c.continuous⟩ d c (.inl gd)
    have t' := (R.congr _ _ _ t).2 (s.ex γ ((S.M.aut F γ).2 ⟨_, t⟩).1).symm
    refine ⟨ofRoots γ, (param D h t' ρ).2 rfl, fun Q k => ?_⟩
    obtain ⟨ψ, u⟩ := tr gd s S Q
    exact s.foundations.unique _ _ ((D.eq _ _ _ _ u t').1.1 (DFunLike.coe_injective ((param D h u ρ).1 k)))
  · obtain ⟨φ, t⟩ := tr gd s S P
    have C := (Cuspidal.s_char _).schur d (back h ρ)
    rw [← (s.cu P _ .rfl).1, D.cu φ _ t, (param D h t ρ).1 p, C.1]
    refine .trans ⟨C.2, schur⟩ (and_congr_right' (forall_congr' fun V => imp_congr_left ?_))
    exact ((iso h).symm.surjective.forall (p := fun z => ∀ u ∈ V, (ρ z).val *ᵥ u ∈ V)).symm
  · obtain ⟨φ, t⟩ := tr gd s S P
    exact (eq D h t z).trans (dite_eq_right ((mem h z).not.1 n))
  · obtain ⟨φ, t⟩ := tr gd s S P
    have k : S.Carries (y * x) ((S.L.gal y : Qbar →+* Qbar).comp ε) := fun a => by rw [map_mul, AlgEquiv.mul_apply, h a]; rfl
    refine (eq D k t _).trans (.trans ?_ (eq D h t z).symm)
    congr 1
    group

theorem core : S.GroupProperties F where
  ex := ex S
  mem _ _ z h := mem h z
  eq _ _ _ _ z h t := eq D h t z
  fin ε p g := by
    obtain ⟨x, h⟩ := ex S ε
    have a : S.M.GivesPadicEmbedding x ((S.M.e p).comp ε) := fun a => congrArg (S.M.e p) (h a)
    have R := ((S.liftingCondition.rules F).2.2.2 p).1
    refine ⟨(mem h _).trans (R.mem x _ g a), fun P => ?_⟩
    obtain ⟨φ, t⟩ := tr gd s S P
    rw [eq D h t, S.liftingCondition.well F φ _ t, R.eq x _ φ g a t.1.choose_spec.map_conj]
  inf ε P w := by
    obtain ⟨x, h⟩ := ex S ε
    obtain ⟨φ, t⟩ := tr gd s S P
    rw [eq D h t, ← S.gives F φ _ t, show S.P.b F x = S.c.comp ε from RingHom.ext fun a => (S.names F x a).trans (congrArg S.c (h a))]
  sph P p t v a pl := by
    refine ⟨fun h => S.liftingCondition.good F _ _ (s.has P).1 (.inl gd) p t v a pl ((s.sat P v a).2 h), fun h => ?_⟩
    obtain ⟨Y, y, e⟩ := S.liftingCondition.sph F gd _ (s.has P).2.1
    exact (s.max P Y _ y .rfl).2.2.2 v a ((e p t v pl a).2 h)
  bijection := bijection gd s D

end Group

theorem s_group : St_group := fun S F _ _ g => Group.core g (S.allGoodFieldProperties F g).sum (S.dict F g)

open Places in
theorem s_places : St_places := fun S g F _ _ gd P => by
  have s := (S.allGoodFieldProperties F gd).sum
  have l := S.loc F gd
  have g := g F gd
  obtain ⟨has, wa, hl⟩ := s.has P
  have := Main.Top.s_Ra_adelesLocallyCompact F
  obtain ⟨-, rk, lr, -⟩ := s.max P _ _ has .rfl
  obtain ⟨φ, tr⟩ := Group.tr gd s S P
  obtain ⟨_, -, int, -⟩ := l.conductor _ l.parameters.1 _ _ has
  have fin (ε : F →+* Qbar) (p : Nat.Primes) (v) (h : PlaceOf ((S.M.e p).comp ε) v) : S.L.AtPrime ε p v P := by
    have lc := ((S.liftingCondition.rules F).2.2.2 p).1
    have eq := (l.constants.2.2.2 _ l.parameters.1 _ _ has p _ v h).2
    have fac := l.parameters.1.factor p _ v _ wa h
    have one := (l.parameters.1.char p ((S.M.e p).comp ε) _ _ has).map_one
    have c := lc.cont ((S.M.e p).comp ε) φ
    rw [(s.eps P v).1, lr, Int.cast_natCast] at eq
    rw [lr] at fac
    rw [rk] at one
    rw [← S.liftingCondition.well F φ _ tr] at c
    exact atPrime S.L ε P h (fun x => (g.fin ε p x).1) (fun x => (g.fin ε p x).2 P) (lc.isOpen _).1 c one (fun a => g.sph P p _ v a h) fac (int p _ v h).1 eq
  exact ⟨atInfinity S.L P l.parameters.2.2.2 (fun ε => g.inf ε P) wa hl (S.allGoodFieldProperties F gd).completed, fun ε p _ => fin ε ⟨p, Fact.out⟩⟩

end GeneralLinearForms.MainStatements₂.GoodField₂
