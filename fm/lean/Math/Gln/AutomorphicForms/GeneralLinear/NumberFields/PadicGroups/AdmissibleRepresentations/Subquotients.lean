import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.Levels
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.Density

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ}

namespace Adm
variable (π : Adm v n) {σ τ : Adm v n} (S : Subrepresentation π.ρ)
abbrev sub : Adm v n := ⟨S.toSubmodule, S.toRepresentation, admissible_of_injective π.adm S.toSubmodule.subtype (fun _ _ => rfl) Subtype.val_injective⟩
@[simp] theorem coe_sub_ρ (g : GLv v n) (x : S.toSubmodule) : ((π.sub S).ρ g x : π.V) = π.ρ g x := rfl
def incl : (π.sub S).ρ.IntertwiningMap π.ρ := ⟨S.toSubmodule.subtype, fun _ => rfl⟩
@[simp] theorem incl_apply (x : S.toSubmodule) : π.incl S x = x := rfl
theorem incl_injective : Function.Injective (π.incl S) := Subtype.val_injective
theorem fixed_sub {C : Set (GLv v n)} {x : S.toSubmodule} : Fixed (π.sub S).ρ C x ↔ Fixed π.ρ C x := forall₂_congr fun _ _ => Subtype.ext_iff
abbrev quot : Adm v n := ⟨π.V ⧸ S.toSubmodule, quotRep S,
  admissible_of_surjective π.adm S.toSubmodule.mkQ (fun _ _ => rfl) S.toSubmodule.mkQ_surjective⟩
def proj : π.ρ.IntertwiningMap (π.quot S).ρ := ⟨S.toSubmodule.mkQ, fun _ => LinearMap.ext fun _ => rfl⟩
theorem proj_apply (x : π.V) : π.proj S x = S.toSubmodule.mkQ x := rfl
theorem proj_surjective : Function.Surjective (π.proj S) := S.toSubmodule.mkQ_surjective
@[simp] theorem proj_eq_zero {x : π.V} : π.proj S x = 0 ↔ x ∈ S.toSubmodule := Submodule.Quotient.mk_eq_zero _
theorem quot_ρ_mkQ (g : GLv v n) (x : π.V) : (π.quot S).ρ g (S.toSubmodule.mkQ x) = S.toSubmodule.mkQ (π.ρ g x) := rfl
theorem nontrivial_sub (h : S ≠ ⊥) : Nontrivial (π.sub S).V := Submodule.nontrivial_iff_ne_bot.2 fun c => h (Subrepresentation.toSubmodule_injective c)
theorem nontrivial_quot (h : S ≠ ⊤) : Nontrivial (π.quot S).V := Submodule.Quotient.nontrivial_iff.2 fun c => h (Subrepresentation.toSubmodule_injective c)
variable {π}
def mapSub (f : π.ρ.IntertwiningMap σ.ρ) (S : Subrepresentation π.ρ) : Subrepresentation σ.ρ :=
  ⟨S.toSubmodule.map f.toLinearMap, fun g _ ⟨x, a, e⟩ => ⟨_, S.apply_mem_toSubmodule g a, e ▸ f.isIntertwining _ _ g x⟩⟩
def comapSub (f : π.ρ.IntertwiningMap σ.ρ) (S : Subrepresentation σ.ρ) : Subrepresentation π.ρ :=
  ⟨S.toSubmodule.comap f.toLinearMap, fun g x h => show f (π.ρ g x) ∈ S.toSubmodule from f.isIntertwining _ _ g x ▸ S.apply_mem_toSubmodule g h⟩
@[simp] theorem mem_mapSub {f : π.ρ.IntertwiningMap σ.ρ} {S : Subrepresentation π.ρ} {y} : y ∈ (mapSub f S).toSubmodule ↔ ∃ x ∈ S.toSubmodule, f x = y := Iff.rfl
@[simp] theorem mem_comapSub {f : π.ρ.IntertwiningMap σ.ρ} {S : Subrepresentation σ.ρ} {x} : x ∈ (comapSub f S).toSubmodule ↔ f x ∈ S.toSubmodule := Iff.rfl
theorem subquotient_iff : π.Subquotient σ ↔ ∃ (τ : Adm v n) (i : τ.ρ.IntertwiningMap π.ρ) (f : τ.ρ.IntertwiningMap σ.ρ), Function.Injective i ∧ Function.Surjective f := by
  refine ⟨fun ⟨S, f, h⟩ => ⟨π.sub S, π.incl S, f, π.incl_injective S, h⟩, fun ⟨τ, i, f, a, b⟩ => ?_⟩
  let j : τ.ρ.Equiv i.range.toRepresentation := .mk (LinearEquiv.ofInjective i.toLinearMap a) fun g => LinearMap.ext fun x => Subtype.ext (i.isIntertwining _ _ g x)
  exact ⟨i.range, f.comp j.symm.toIntertwiningMap, b.comp j.symm.toLinearEquiv.surjective⟩
theorem Subquotient.of_injective (i : σ.ρ.IntertwiningMap π.ρ) (h : Function.Injective i) : π.Subquotient σ := subquotient_iff.2 ⟨σ, i, .id _, h, Function.surjective_id⟩
theorem Subquotient.of_surjective (f : π.ρ.IntertwiningMap σ.ρ) (h : Function.Surjective f) : π.Subquotient σ := subquotient_iff.2 ⟨π, .id _, f, Function.injective_id, h⟩
theorem Subquotient.refl (π : Adm v n) : π.Subquotient π := .of_injective (.id _) Function.injective_id
theorem Subquotient.trans (h : π.Subquotient σ) (h' : σ.Subquotient τ) : π.Subquotient τ := by
  obtain ⟨ρ, i, f, a, b⟩ := subquotient_iff.1 h
  obtain ⟨S, f', c⟩ := h'
  let j : (ρ.sub (comapSub f S)).ρ.IntertwiningMap S.toRepresentation := ⟨f.toLinearMap.restrict fun _ h => h, fun g => LinearMap.ext fun x => Subtype.ext (f.isIntertwining _ _ g x)⟩
  refine subquotient_iff.2 ⟨_, i.comp (ρ.incl _), f'.comp j, a.comp (ρ.incl_injective _), c.comp fun y => ?_⟩
  obtain ⟨x, e⟩ := b y.1
  exact ⟨⟨x, show f x ∈ _ from e ▸ y.2⟩, Subtype.ext e⟩
variable (π)
theorem subquotient_sub : π.Subquotient (π.sub S) := .of_injective _ (π.incl_injective S)
theorem subquotient_quot : π.Subquotient (π.quot S) := .of_surjective _ (π.proj_surjective S)
abbrev toIrr (pos : 0 < n) (h : π.ρ.IsIrreducible) : Irr v n := ⟨π, pos, h⟩
end Adm

namespace Irr
variable (π : Irr v n) {π' π'' : Irr v n} {x : π.V} {J : Type} [AddCommGroup J] [Module ℂ J]
instance nontrivial : Nontrivial π.V := (isIrreducible_iff.1 π.irr).1
theorem eq_top {S : Subrepresentation π.ρ} (h : S ≠ ⊥) : S = ⊤ := (isIrreducible_iff.1 π.irr).2 S h
theorem exists_comb (hx : x ≠ 0) (y : π.V) : ∃ ν, comb π.ρ ν x = y := (isIrreducible_iff_comb.1 π.irr).2 x hx y
theorem submodule_eq_top {S : Submodule ℂ π.V} (hx : x ≠ 0) (h : ∀ g, π.ρ g x ∈ S) : S = ⊤ := Submodule.eq_top_iff'.2 fun y => have ⟨_, e⟩ := π.exists_comb hx y; e ▸ comb_mem fun g _ => h g
theorem exists_apply_ne {ℓ : π.V →ₗ[ℂ] J} (h : ℓ ≠ 0) (hx : x ≠ 0) : ∃ g, ℓ (π.ρ g x) ≠ 0 := not_forall.1 fun c => h (LinearMap.ker_eq_top.1 (π.submodule_eq_top hx c))
theorem coef_injective {l : Module.Dual ℂ π.V} (h : l ≠ 0) : Function.Injective (π.coef l) :=
  (injective_iff_map_eq_zero (π.matrixCoefficientLinearMap l)).2 fun _ e => by_contra fun c => have ⟨g, a⟩ := π.exists_apply_ne h c; a (congrFun e g)
theorem exists_fixed : ∃ (e : Level v) (x : π.V), x ≠ 0 ∧ Fixed π.ρ (e.grp n) x := have ⟨x, a⟩ := exists_ne (0 : π.V); have ⟨e, b⟩ := π.exists_level x; ⟨e, x, a, b⟩
theorem injective {σ : Representation ℂ (GLv v n) J} {f : π.V →ₗ[ℂ] J} (hf : ∀ g x, f (π.ρ g x) = σ g (f x)) (h : f ≠ 0) : Function.Injective f :=
  (injective_iff_map_eq_zero f).2 fun _ e => by_contra fun c => have ⟨g, a⟩ := π.exists_apply_ne h c; a (by rw [hf, e, map_zero])
theorem surjective {σ : Representation ℂ (GLv v n) J} {f : J →ₗ[ℂ] π.V} (hf : ∀ g x, f (σ g x) = π.ρ g (f x)) (h : f ≠ 0) : Function.Surjective f :=
  have ⟨x, a⟩ := DFunLike.ne_iff.1 h; LinearMap.range_eq_top.1 (π.submodule_eq_top a fun g => ⟨_, hf g x⟩)
theorem schur {f : Module.End ℂ π.V} (hf : ∀ g x, f (π.ρ g x) = π.ρ g (f x)) : ∃ c : ℂ, ∀ x, f x = c • x := by
  obtain ⟨e, x, a, b⟩ := π.exists_fixed
  have : Nontrivial (π.fixed e) := nontrivial_of_ne ⟨x, b⟩ 0 fun c => a (congrArg Subtype.val c)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (f.restrict (p := π.fixed e) (q := π.fixed e) fun _ h => Fixed.map h f hf)
  obtain ⟨y, hy⟩ := hc.exists_hasEigenvector
  have h : f y = c • y.1 := congrArg Subtype.val hy.apply_eq_smul
  refine ⟨c, fun z => ?_⟩
  obtain ⟨ν, rfl⟩ := π.exists_comb (x := y) (fun c => hy.2 (Subtype.ext c)) z
  rw [map_comb f hf, h, map_smul]
theorem density (f : Module.End ℂ π.V) (S : Finset π.V) : ∃ ν, ∀ x ∈ S, comb π.ρ ν x = f x := density_of_schur π.irr (fun _ => π.schur) f S
theorem exists_central (z : (kv v)ˣ) : ∃ c : ℂ, ∀ x, π.ρ (blockScalarDiagonal n z) x = c • x := π.schur fun g x => by rw [← rep_mul, Pairs.scalarUnit_commute, rep_mul]
theorem scalar_unique {c c' : ℂ} (h : ∀ x : π.V, c • x = c' • x) : c = c' := have ⟨x, a⟩ := exists_ne (0 : π.V); smul_left_injective ℂ a (h x)
def central : (kv v)ˣ →* ℂ where
  toFun z := (π.exists_central z).choose
  map_one' := π.scalar_unique fun x => by rw [← (π.exists_central 1).choose_spec, show (blockScalarDiagonal n 1 : GLv v n) = 1 by ext i k; simp [blockScalarDiagonal, one_apply, diagonal_apply]]; simp
  map_mul' a b := π.scalar_unique fun x => by
    rw [mul_smul, ← (π.exists_central _).choose_spec, ← (π.exists_central _).choose_spec, ← (π.exists_central _).choose_spec, ← rep_mul]
    simp only [Pairs.scalarUnit_eq_diagonal_const, Pairs.diag_mul_diag₂]; rfl
theorem scalarMatrix_action_eq_central_smul (z : (kv v)ˣ) (x : π.V) : π.ρ (blockScalarDiagonal n z) x = π.central z • x := (π.exists_central z).choose_spec x
theorem central_ne_zero (z : (kv v)ˣ) : π.central z ≠ 0 := ((Group.isUnit z).map π.central).ne_zero

variable {π}
theorem iso_iff : π.Iso π' ↔ ∃ f : π.V ≃ₗ[ℂ] π'.V, ∀ g x, f (π.ρ g x) = π'.ρ g (f x) :=
  ⟨fun ⟨f⟩ => ⟨f.toLinearEquiv, f.toIntertwiningMap.isIntertwining _ _⟩, fun ⟨f, h⟩ => ⟨.mk f fun g => LinearMap.ext (h g)⟩⟩
theorem iso_of_ne_zero {f : π.V →ₗ[ℂ] π'.V} (hf : ∀ g x, f (π.ρ g x) = π'.ρ g (f x)) (h : f ≠ 0) : π.Iso π' := iso_iff.2 ⟨.ofBijective f ⟨π.injective hf h, π'.surjective hf h⟩, hf⟩
theorem Iso.refl (π : Irr v n) : π.Iso π := ⟨.refl _⟩
namespace Iso
variable (h : π.Iso π') {L : Place v}
include h
theorem symm : π'.Iso π := h.elim fun f => ⟨f.symm⟩
theorem trans (h' : π'.Iso π'') : π.Iso π'' := h.elim fun f => h'.elim fun g => ⟨f.trans g⟩
theorem exists_coef (l : Module.Dual ℂ π'.V) : ∃ (f : π.V ≃ₗ[ℂ] π'.V), ∀ x, π.coef (l ∘ₗ f.toLinearMap) x = π'.coef l (f x) := (iso_iff.1 h).imp fun _ a x => funext fun g => congrArg l (a g x)
theorem coeffs_subset : coeffs π'.ρ ⊆ coeffs π.ρ := fun _ ⟨x, l, a, b⟩ => have ⟨f, hf⟩ := iso_iff.1 h
  ⟨f.symm x, l ∘ₗ f.toLinearMap, smooth_dual_iff.2 ((smooth_dual_iff.1 a).imp fun _ c κ d y => (congrArg l (hf κ y)).trans (c κ d _)), b.trans (funext fun g => by simp [hf])⟩
theorem coeffs_eq : coeffs π.ρ = coeffs π'.ρ := h.symm.coeffs_subset.antisymm h.coeffs_subset
theorem tempered : π.Tempered ↔ π'.Tempered := by simp only [Tempered, h.coeffs_eq]
theorem discrete : π.Discrete ↔ π'.Discrete := by simp only [Discrete, h.coeffs_eq, h.tempered]
theorem supercuspidal : π.Supercuspidal ↔ π'.Supercuspidal := by simp only [Supercuspidal, h.coeffs_eq]
theorem exponent {k c} : π.Exponent L k c ↔ π'.Exponent L k c :=
  have ⟨f, a⟩ := iso_iff.1 h; have ⟨f', b⟩ := iso_iff.1 h.symm; ⟨fun c => c.of_injective f.toLinearMap a f.injective, fun c => c.of_injective f'.toLinearMap b f'.injective⟩
theorem pure {x} : π.Pure L x ↔ π'.Pure L x := by simp only [Adm.Pure, h.exponent]
theorem above {x} : π.Above L x ↔ π'.Above L x := by simp only [Adm.Above, h.exponent]
theorem central : π.central = π'.central := MonoidHom.ext fun z => π.scalar_unique fun x => have ⟨f, a⟩ := iso_iff.1 h; f.injective (by rw [← scalarMatrix_action_eq_central_smul, a, scalarMatrix_action_eq_central_smul, map_smul])
theorem subquotient : π.Subquotient π'.toAdm := h.elim fun f => .of_surjective f.toIntertwiningMap f.toLinearEquiv.surjective
theorem global {γ} (a : π.Global γ) : π'.Global γ := have ⟨f, b⟩ := iso_iff.1 h.symm; have ⟨φ, hφ, i, c, d⟩ := a
  ⟨φ, hφ, i ∘ₗ f.toLinearMap, ⟨π'.irr, fun y x g => (congrArg (i · g) (b y x)).trans (c.comm y _ g), fun x hx => c.cl _ (f.map_ne_zero_iff.2 hx)⟩, d⟩
theorem whittakerModel_subset (ψ : AddChar (kv v) ℂ) : Pairs.whittakerModel π'.ρ ψ ⊆ Pairs.whittakerModel π.ρ ψ := fun _ ⟨l, x, a, b⟩ => have ⟨f, hf⟩ := iso_iff.1 h
  ⟨l ∘ₗ f.toLinearMap, f.symm x, fun u y c => (congrArg l (hf u y)).trans (a u _ c), b.trans (funext fun g => congrArg l ((hf g _).trans (congrArg _ (f.apply_symm_apply x))).symm)⟩
theorem whittakerModel (ψ : AddChar (kv v) ℂ) : Pairs.whittakerModel π.ρ ψ = Pairs.whittakerModel π'.ρ ψ := (h.symm.whittakerModel_subset ψ).antisymm (h.whittakerModel_subset ψ)
end Iso
end Irr

end GeneralLinearForms.LocalBijection
