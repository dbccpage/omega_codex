import Gln.GaussianModel.Cohomology.Rank.Main
import Gln.GaussianModel.Ramanujan.Pairing.LocallyNull
import Mathlib.CategoryTheory.Abelian.SerreClass.MorphismProperty

noncomputable section
namespace GaussianCohomology.Cut
open CategoryTheory Function RamanujanBound Submodule
open RamanujanBound.Pairing (moduleLength_quotient_le_of_ker)

variable {R : Type} [Ring R] [Norm R] [Neumann R]

variable (R) in
def IsNull {T : Type*} [AddCommGroup T] [Module R T] (x : T) : Prop := moduleLength R (R ⧸ (LinearMap.toSpanSingleton R T x).ker) = 0

section
variable {T U : Type*} [AddCommGroup T] [Module R T] [AddCommGroup U] [Module R U] {x : T} {y : U}

theorem IsNull.mono (h : IsNull R x) (l : ∀ r : R, r • x = 0 → r • y = 0) : IsNull R y :=
  nonpos_iff_eq_zero.1 ((moduleLength_le_of_surjective _ (factor_surjective (p := (LinearMap.toSpanSingleton R T x).ker) (p' := (LinearMap.toSpanSingleton R U y).ker) l)).trans h.le)

theorem IsNull.map (h : IsNull R x) (f : T →ₗ[R] U) : IsNull R (f x) := h.mono fun r e => by rw [← map_smul, e, map_zero]

theorem isNull_zero : IsNull R (0 : T) := by rw [IsNull, LinearMap.toSpanSingleton_zero, LinearMap.ker_zero, moduleLength_of_subsingleton]

end

variable {L M N : Type} [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {x : M} {f : M →ₗ[R] N} {g : L →ₗ[R] M}

theorem isNull_iff : IsNull R x ↔ moduleLength R (R ∙ x) = 0 := by
  rw [IsNull, moduleLength_congr (LinearMap.quotKerEquivRange _), LinearMap.range_toSpanSingleton]

theorem null_sub {A : Submodule R M} : moduleLength R A = 0 ↔ ∀ x ∈ A, IsNull R x := by
  simp only [isNull_iff, ← nonpos_iff_eq_zero (α := ENNReal)]
  exact ⟨fun h x m => (moduleLength_mono (by simpa)).trans h, fun h => (moduleLength_mono (B := ⨆ x : A, R ∙ x.1) fun x m =>
    mem_iSup_of_mem ⟨x, m⟩ (mem_span_singleton_self x)).trans ((moduleLength_iSup_le _).trans (by simpa using h))⟩

theorem null_iff : moduleLength R M = 0 ↔ ∀ x : M, IsNull R x := by rw [← moduleLength_top, null_sub]; simp

theorem IsNull.of_map (h : IsNull R (f x)) (k : moduleLength R f.ker = 0) : IsNull R x := by
  let g := f.domRestrict (R ∙ x)
  rw [isNull_iff, moduleLength_eq_ker_add_range g, add_eq_zero, null_sub, LinearMap.range_domRestrict, map_span, Set.image_singleton]
  exact ⟨fun y z => (null_sub.1 k y z).mono fun _ e => Subtype.ext e, isNull_iff.1 h⟩

structure NullIso (f : M →ₗ[R] N) : Prop where
  ker : moduleLength R f.ker = 0
  coker : moduleLength R (N ⧸ f.range) = 0

theorem nullIso_iff {M N : ModuleCat.{0} R} (f : M ⟶ N) : NullIso f.hom ↔ (BigLength.null R).isoModSerre f :=
  have a := objectLength_congr (ModuleCat.kernelIsoKer f)
  have b := objectLength_congr (ModuleCat.cokernelIsoRangeQuotient f)
  ⟨fun h => ⟨a.trans h.1, b.trans h.2⟩, fun h => ⟨a.symm.trans h.1, b.symm.trans h.2⟩⟩

namespace NullIso
open ModuleCat (ofHom)

theorem of_bijective (h : Bijective f) : NullIso f :=
  (nullIso_iff (ofHom f)).2 (ObjectProperty.isomorphisms_le_isoModSerre _ _ ((ConcreteCategory.isIso_iff_bijective _).2 h))

theorem comp (h : NullIso f) (h' : NullIso g) : NullIso (f ∘ₗ g) :=
  (nullIso_iff (ofHom g ≫ ofHom f)).2 (MorphismProperty.comp_mem _ _ _ ((nullIso_iff _).1 h') ((nullIso_iff _).1 h))

theorem moduleLength_eq_of_nullIso (h : NullIso f) : moduleLength R M = moduleLength R N := by rw [moduleLength_eq_ker_add_range f, moduleLength_eq_add_quotient f.range, h.1, h.2, add_comm]

theorem isNull (h : NullIso f) (y : N) : IsNull R (f.range.mkQ y) := null_iff.1 h.2 _

theorem moduleLength_map_of_nullIso (h : NullIso f) (A : Submodule R M) : moduleLength R (A.map f) = moduleLength R A := by
  rw [moduleLength_eq_ker_add_range (f.domRestrict A), LinearMap.range_domRestrict,
    (null_sub (A := (f.domRestrict A).ker)).2 fun y z => (null_sub.1 h.1 y z).mono fun _ e => Subtype.ext e, zero_add]

theorem moduleLength_range_comp_of_nullIso (h : NullIso g) (f : M →ₗ[R] N) : moduleLength R (f ∘ₗ g).range = moduleLength R f.range := by
  refine moduleLength_eq_of_nullIso (f := inclusion (g.range_comp_le_range f)) ⟨by rw [ker_inclusion, moduleLength_of_subsingleton], null_iff.2 <| (mkQ_surjective _).forall.2 ?_⟩
  rintro ⟨_, y, rfl⟩
  refine (h.isNull y).mono fun r e => ?_
  obtain ⟨x, e⟩ := (Quotient.mk_eq_zero g.range).1 e
  exact (Quotient.mk_eq_zero _).2 ⟨⟨_, x, rfl⟩, Subtype.ext (by simp [e])⟩

theorem bijective [Module.Finite R M] [Module.Projective R M] (h : NullIso f) (n : ∀ y : N, IsNull R y → y = 0) : Bijective f := by
  obtain ⟨p, e⟩ := exists_extend f h.1 (.id : M →ₗ[R] M)
  replace e x : p (f x) = x := congr($e x)
  refine ⟨LeftInverse.injective e, fun y => ⟨p y, sub_eq_zero.1 (n _ ((h.isNull y).mono fun r z => ?_))⟩⟩
  obtain ⟨x, z : _ = r • y⟩ := (Quotient.mk_eq_zero f.range).1 z
  rw [smul_sub, ← map_smul, ← map_smul, ← z, e, sub_self]

end NullIso

theorem exists_nullIso [Module.Finite R N] [Module.Projective R N] (f : M →ₗ[R] N) (h : moduleLength R (N ⧸ f.range) = 0) :
    ∃ A : Submodule R M, NullIso (f ∘ₗ A.subtype) := by
  obtain ⟨A, -, m⟩ := zorn_le_nonempty₀ {A : Submodule R M | ∀ x ∈ A, f x = 0 → x = 0} (fun c s t A a => ⟨sSup c, fun x h =>
    have ⟨B, b, h⟩ := (mem_sSup_of_directed ⟨A, a⟩ t.directedOn).1 h; s b x h, fun _ => le_sSup⟩) ⊥ (by simp)
  refine ⟨A, null_sub.2 fun x z => (show x = 0 from Subtype.ext (m.1 x x.2 z)) ▸ isNull_zero, ?_⟩
  rw [LinearMap.range_comp, range_subtype]
  obtain ⟨B, l, _, e⟩ := exists_closure (A.map f)
  obtain ⟨C, c⟩ := exists_complement B
  have key y (hy : f y ∈ C) : f y = 0 := by
    obtain ⟨φ, p⟩ := exists_functional (R := R) (f y)
    have : A ⊔ R ∙ φ (f y) • y ≤ A := m.2 (fun x h z => by
      obtain ⟨a, ha, _, hb, rfl⟩ := mem_sup.1 h
      obtain ⟨r, rfl⟩ := mem_span_singleton.1 hb
      rw [map_add, map_smul, map_smul, p] at z
      obtain rfl := m.1 a ha (disjoint_def.1 c.disjoint _ (l ⟨a, ha, rfl⟩) (eq_neg_of_add_eq_zero_left z ▸ neg_mem (C.smul_mem r hy)))
      rw [map_zero, zero_add] at z
      rw [smul_smul, ← smul_eq_mul, ← map_smul, z]; simp) le_sup_left
    exact disjoint_def.1 c.disjoint _ (l ⟨_, this (mem_sup_right (mem_span_singleton_self _)), by rw [map_smul, p]⟩) hy
  obtain rfl : C = ⊥ := eq_bot_of_null <| null_sub.2 fun y hy => (null_iff.1 h (mkQ _ y)).mono fun r z => by
    obtain ⟨x, z⟩ := (Quotient.mk_eq_zero f.range).1 z
    exact z.symm.trans (key x (z ▸ C.smul_mem r hy))
  obtain rfl := eq_top_of_isCompl_bot c
  have := realDim_add_of_exact (LinearMap.exact_subtype_mkQ (A.map f)) (injective_subtype _) (mkQ_surjective _)
  rw [← e, realModuleDim_congr topEquiv] at this
  rw [moduleDim_eq_realDim, ENNReal.ofReal_eq_zero]; linarith

end GaussianCohomology.Cut
