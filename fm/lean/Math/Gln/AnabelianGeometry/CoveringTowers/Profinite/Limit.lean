import Gln.AnabelianGeometry.CoveringTowers.Profinite.InverseLimit
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Level

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Function

namespace Chain

open Tower.Profinite

variable {p g : ℕ} {G : ProfiniteGrp.{0}} (C : Chain p g G)

abbrev sequences : ProfiniteGrp.{0} := inverseLimit (Y := fun k => (C.level k).group) fun k => (C.down k).hom

def eval (k : ℕ) : C.sequences →ₜ* (C.level k).group := inverseLimit.eval (Y := fun k => (C.level k).group) _ k

theorem down_eval (k : ℕ) (y : C.sequences) : (C.down k).hom (C.eval (k + 1) y) = C.eval k y := y.2 k

theorem eval_surjective (k : ℕ) : Surjective (C.eval k) :=
  inverseLimit.eval_surjective (Y := fun k => (C.level k).group) (fun k => (C.down k).surjective) k

def proj : C.sequences →ₜ* G := (C.level 0).proj.comp (C.eval 0)

theorem proj_eval (k : ℕ) (y : C.sequences) : (C.level k).proj (C.eval k y) = C.proj y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← (C.down k).proj_hom, down_eval, ih]

def kernel : Subgroup C.sequences := C.proj.toMonoidHom.ker

theorem map_kernel (k : ℕ) : C.kernel.map (C.eval k).toMonoidHom = (C.level k).kernel := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 fun y hy => (C.proj_eval k y).trans hy) fun x hx => ?_
  obtain ⟨y, rfl⟩ := C.eval_surjective k x
  exact ⟨y, (C.proj_eval k y).symm.trans hx, rfl⟩

variable [Fact p.Prime]

theorem nonempty_equiv : Nonempty (C.kernel ≃ₜ* SurfaceGroup p g) := by
  obtain ⟨φ, hφ⟩ := inverseLimit.exists_range_eq (K := C.kernel) (isClosed_ker _) fun k =>
    ⟨(C.level k).marking, (C.level k).range_marking.trans (C.map_kernel k).symm⟩
  let f := ontoRange φ hφ
  refine ⟨(equivOfBijective f ⟨(injective_iff_map_eq_one f).2 fun q hq => ?_,
    ontoRange_surjective φ hφ⟩).symm⟩
  refine (IsProP.iInf_derived p (P := ⊤) isClosed_univ).le (Subgroup.mem_iInf.2 fun k => ?_)
  refine derived_antitone isClosed_univ k.le_succ <|
    ((C.level k).ker_eq_derived ((C.eval k).comp φ) ?_).le (congrArg (fun y : C.kernel => C.eval k y) hq)
  rw [← C.map_kernel, ← hφ, MonoidHom.map_range]
  rfl

def limit : Extension (SurfaceGroup p g) G where
  group := C.sequences
  proj := C.proj
  proj_surjective := (C.level 0).proj_surjective.comp (C.eval_surjective 0)
  nonempty_equiv := C.nonempty_equiv

def limitCone : C.Cone C.limit where
  toLevel k := ⟨C.eval k, C.eval_surjective k, C.proj_eval k⟩
  compatible := C.down_eval

variable {C} in
theorem Cone.exists_equiv {Φ : Extension (SurfaceGroup p g) G} (c : C.Cone Φ) :
    ∃ f : C.limit.group ≃ₜ* Φ.group, ∀ k y, (c.toLevel k).hom (f y) = (C.limitCone.toLevel k).hom y := by
  let f : Φ.group →ₜ* C.sequences :=
    ⟨.mk' (fun y => ⟨fun k => (c.toLevel k).hom y, fun k => c.compatible k y⟩)
      fun x y => inverseLimit.ext fun k => map_mul (c.toLevel k).hom x y,
      (continuous_pi fun k => (c.toLevel k).hom.continuous).subtype_mk _⟩
  obtain ⟨i⟩ := Φ.nonempty_equiv
  have : IsProP p Φ.kernel := .of_equiv p i.symm
  have hf : Injective f := (injective_iff_map_eq_one f).2 fun y hy =>
    (IsProP.iInf_derived p Φ.isClosed_kernel).le <| Subgroup.mem_iInf.2 fun k =>
      derived_antitone Φ.isClosed_kernel k.le_succ <|
        (c.toLevel k).ker_eq_derived_of_surface.le (congrArg (C.eval k) hy)
  let e := equivOfBijective f
    ⟨hf, fun y => inverseLimit.exists_apply_eq f.continuous fun k => (c.toLevel k).surjective _⟩
  exact ⟨e.symm, fun k y => congrArg (C.eval k) (e.apply_symm_apply y)⟩

end Chain

theorem Extension.exists_chain {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}}
    (Φ : Extension (SurfaceGroup p g) G) : ∃ C : Chain p g G, Nonempty (C.Cone Φ) := by
  choose X f using fun k => Φ.exists_level (k + 1)
  choose d hd using fun k => (f (k + 1)).some.exists_factor (f k).some <| by
    rw [Surjection.ker_eq_derived_of_surface, Surjection.ker_eq_derived_of_surface]
    exact derived_antitone Φ.isClosed_kernel (Nat.le_succ _)
  exact ⟨⟨X, d⟩, ⟨fun k => (f k).some, hd⟩⟩

end MainClauses.AnabelianReciprocity.Tower
