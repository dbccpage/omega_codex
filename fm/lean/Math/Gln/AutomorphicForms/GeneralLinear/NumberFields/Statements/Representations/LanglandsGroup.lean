import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Steps

open NumberField Filter RamanujanSelberg Matrix
open GeneralLinearForms.Local (CompletionLanglandsSubgroup PlaceOf)
open GeneralLinearForms.Twisted (liftingCondition)
open Automorphic (IsChar isChar_iff)
open Automorphic.Curve (extend)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.MainStatements₂
namespace Group

theorem schur {Γ : Type} [Group Γ] [TopologicalSpace Γ] {d : ℕ} {r : UnitaryRep Γ d} (h : Simple fun g => (r g).val) : LanglandsGroupStatements.Schur r := by
  refine ⟨h.1, fun M c => ?_⟩
  have : Nonempty (Fin d) := ⟨⟨0, h.1⟩⟩
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (toLin' M)
  have := (h.2 (Module.End.eigenspace (toLin' M) z) fun g x m => ?_).resolve_left hz
  · refine ⟨z, toLin'.injective (LinearMap.ext fun x => ?_)⟩
    simpa using Module.End.mem_eigenspace_iff.1 (this ▸ Submodule.mem_top : x ∈ Module.End.eigenspace (toLin' M) z)
  · rw [Module.End.mem_eigenspace_iff, toLin'_apply] at m ⊢
    rw [mulVec_mulVec, (c g).eq, ← mulVec_mulVec, m, mulVec_smul]

theorem extend_conj {Z : GaussianFoundations.Flow} {H : Subgroup Z} {φ : H → ℂ} {d} (c : IsChar d φ) {h : Z} (m : h ∈ H) (z : Z) : extend φ (h⁻¹ * z * h) = extend φ z := by
  unfold extend
  by_cases k : z ∈ H
  · rw [dite_eq_left k, dite_eq_left (H.mul_mem (H.mul_mem (H.inv_mem m) k) m), ← c.map_conj ⟨z, k⟩ ⟨h, m⟩⁻¹, inv_inv]
    rfl
  · rw [dite_eq_right k, dite_eq_right (by rwa [H.mul_mem_cancel_right m, H.mul_mem_cancel_left (H.inv_mem m)])]

variable {S : Scene} {F : Type} [Field F] [NumberField F] {ε : F →+* Qbar} {x y : S.M.Z}

theorem ex (S : Scene) (ε : F →+* Qbar) : ∃ x, S.Carries x ε := Local.LLifts.ex S.M ε

theorem mem (h : S.Carries x ε) (z) : z ∈ S.L.sub ε ↔ x⁻¹ * z * x ∈ S.M.H F := by
  rw [S.M.mem, Langlands.sub, Subgroup.mem_comap, Subgroup.mem_iInf]
  exact forall_congr' fun a => by
    rw [map_mul, map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.coe_inv, AlgEquiv.symm_apply_eq, h a]
    rfl

theorem diff (h : S.Carries x ε) (k : S.Carries y ε) : x⁻¹ * y ∈ S.M.H F := (S.M.mem F _).2 fun a => by
  rw [map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.coe_inv, AlgEquiv.symm_apply_eq, h a, k a]

theorem eq (D : Cuspidal.CharacterSystemCorrespondence F S.M) {P : Isobaric F} {φ} (h : S.Carries x ε) (t : S.M.Tr φ P.roots) (z) : S.chi ε P z = extend φ (x⁻¹ * z * x) := by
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

theorem param (D : Cuspidal.CharacterSystemCorrespondence F S.M) {P : Isobaric F} {φ} (h : S.Carries x ε) (t : S.M.Tr φ P.roots) {d} (ρ : UnitaryRep (S.L.sub ε) d) :
    S.L.IsParameter ε P ρ ↔ ⇑φ = Cuspidal.trc (back h ρ) := by
  rw [funext_iff, (iso h).surjective.forall]
  refine forall_congr' fun z => ?_
  rw [show S.L.χ ε P z = φ (iso h z) from (eq D h t z).trans (dite_eq_left ((mem h _).1 z.2)), show Cuspidal.trc (back h ρ) (iso h z) = (ρ z).val.trace from
    congrArg (fun w => (ρ w).val.trace) ((iso h).symm_apply_apply z)]

variable (s : IsobaricSumProperties F) (D : Cuspidal.CharacterSystemCorrespondence F S.M)
include s
theorem tr (S : Scene) (P : Isobaric F) : ∃ φ, S.M.Tr φ P.roots := (S.M.aut F _).1 (s.has P).2.1

include D
theorem bijection (ε : F →+* Qbar) : S.L.Bijection ε := by
  obtain ⟨x, h⟩ := ex S ε
  have R := ((liftingCondition S.M).rules F).2.2.1
  refine ⟨fun P => ?_, fun d ρ => ?_, fun P d ρ p => ?_, fun P z n => ?_, fun P y z => ?_⟩
  · obtain ⟨φ, t⟩ := tr s S P
    obtain ⟨ρ, c, e⟩ := isChar_iff.1 ((s.max P _ _ (s.has P).1 .rfl).2.1 ▸ (R.dim φ _ _ t (s.has P).1).1)
    refine ⟨ContinuousMonoidHom.comp ⟨ρ, c⟩ (iso h), (param D h t _).2 (funext fun u => (e u).symm.trans ?_)⟩
    exact congrArg (fun w => (ρ w).val.trace) ((iso h).apply_symm_apply u).symm
  · have c : IsChar d (Cuspidal.trc (back h ρ)) := isChar_iff.2 ⟨(back h ρ).toMonoidHom, (back h ρ).continuous_toFun, fun _ => rfl⟩
    obtain ⟨γ, t⟩ := S.M.sys F ⟨_, c.continuous⟩ d c
    have t' := (R.congr _ _ _ t).2 (s.ex γ ((S.M.aut F γ).2 ⟨_, t⟩)).symm
    refine ⟨ofRoots γ, (param D h t' ρ).2 rfl, fun Q k => ?_⟩
    obtain ⟨ψ, u⟩ := tr s S Q
    exact s.foundations.unique _ _ ((D.eq _ _ _ _ u t').1.1 (DFunLike.coe_injective ((param D h u ρ).1 k)))
  · obtain ⟨φ, t⟩ := tr s S P
    have C := (Cuspidal.s_char _).schur d (back h ρ)
    rw [← (s.cu P _ .rfl).1, D.cu φ _ t, (param D h t ρ).1 p, C.1]
    refine .trans ⟨C.2, schur⟩ (and_congr_right' (forall_congr' fun V => imp_congr_left ?_))
    exact ((iso h).symm.surjective.forall (p := fun z => ∀ u ∈ V, (ρ z).val *ᵥ u ∈ V)).symm
  · obtain ⟨φ, t⟩ := tr s S P
    exact (eq D h t z).trans (dite_eq_right ((mem h z).not.1 n))
  · obtain ⟨φ, t⟩ := tr s S P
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
    have a : S.M.DefinesPadicEmbedding x ((S.M.e p).comp ε) := fun a => congrArg (S.M.e p) (h a)
    have R := (((liftingCondition S.M).rules F).2.2.2 p).1
    refine ⟨(mem h _).trans (R.mem x _ g a), fun P => ?_⟩
    obtain ⟨φ, t⟩ := tr s S P
    rw [eq D h t, (liftingCondition S.M).well F φ _ t, R.eq x _ φ g a t.1.choose_spec.map_conj]
  inf ε P w := by
    obtain ⟨x, h⟩ := ex S ε
    obtain ⟨φ, t⟩ := tr s S P
    rw [eq D h t, ← S.gives F φ _ t, show S.P.b F x = S.c.comp ε from RingHom.ext fun a => (S.names F x a).trans (congrArg S.c (h a))]
  sph P p t v a pl := by
    refine ⟨fun h => (liftingCondition S.M).good F _ _ (s.has P).1 p t v a pl ((s.sat P v a).2 h), fun h => ?_⟩
    obtain ⟨Y, y, e⟩ := (liftingCondition S.M).sph F _ (s.has P).2.1
    exact (s.max P Y _ y .rfl).2.2.2 v a ((e p t v pl a).2 h)
  bijection := bijection s D

end Group

theorem s_group : St_group := fun S F _ _ => Group.core (S.sum F) (S.dict F)

end GeneralLinearForms.MainStatements₂
