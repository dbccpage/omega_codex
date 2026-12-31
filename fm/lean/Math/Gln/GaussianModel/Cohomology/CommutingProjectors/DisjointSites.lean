import Gln.GaussianModel.Cohomology.Window.Main
import Gln.GaussianModel.Cohomology.Motive.FieldExtension
noncomputable section
namespace GaussianCohomology.Spin
open RamanujanBound Variety GaussianFoundations GaussianFoundations.Laurent ClassSpace CorrespondenceSpace TensorProduct Function
open Algebra.TensorProduct (includeLeft includeRight)
variable {k R S B B' : Type} [Field k] [OpField R] [Algebra k R] [OpField S] [Algebra k S] [Ring B] [Algebra k B] [Ring B'] [Algebra k B']
  {α : Type} [MulAction Laurent.Sym α] {z : α} {ρ ρ' : B →ₐ[k] R} {σ σ' : B' →ₐ[k] R} {T : R ⊗[k] B} {v v' y : R} (g : Laurent.Sym)

scoped instance instSMulCommClassSym : SMulCommClass Laurent.Sym k R := ⟨by simp [Algebra.smul_def]⟩
scoped instance instSMulCommClassSym_gaussianModel : SMulCommClass k Laurent.Sym R := .symm ..

variable (k R) in
abbrev copyHom : R →ₐ[k] R := MulSemiringAction.toAlgHom k R g

scoped instance instMulActionSymAlgHom : MulAction Laurent.Sym (B →ₐ[k] R) where
  smul g := (copyHom k R g).comp
  one_smul _ := AlgHom.ext fun _ => one_smul ..
  mul_smul _ _ _ := AlgHom.ext fun _ => mul_smul ..

@[simp] theorem copy_apply (b) : (g • ρ) b = g • ρ b := rfl

scoped instance instNominalAlgHomOfFinite [Module.Finite k B] : Nominal (B →ₐ[k] R) := ⟨fun ρ => (Nominal.lies (ρ ∘ Module.finBasis k B)).of fun _ h =>
  AlgHom.toLinearMap_injective ((Module.finBasis k B).ext (congrFun h))⟩

scoped instance instNominalTensorProduct : Nominal (R ⊗[k] B) := ⟨fun T => by
  induction T with
  | tmul r b => exact (Nominal.lies r).of (by simp +contextual [smul_tmul'])
  | add _ _ a b => exact (lies_prod.2 ⟨a, b⟩).of (by simp +contextual)⟩

theorem exists_copies [Nominal α] (x : α) : ∃ f : Laurent.Frame →[Laurent.Sym] α, ∀ a, ∃ g : Laurent.Sym, g • x = f a := by
  obtain ⟨c, -, l⟩ := (Laurent.Frame.exists_fresh x).choose_spec.symm.exists_frame
  obtain ⟨f, rfl⟩ := c.exists_hom (x := x) fun _ h => l.fixed (by simpa [Laurent.Frame.smul_eq_iff] using h)
  exact ⟨f, fun a => (c.exists_smul_eq a).imp fun g e => by rw [← e, map_smul]⟩

theorem apply_apart {b} (h : ρ ⫫ z) : ρ b ⫫ z := h.of fun _ e => congr($e b)

def Com (ρ : B →ₐ[k] R) (σ : B' →ₐ[k] R) : Prop := ∀ a b, Commute (ρ a) (σ b)

theorem Com.symm (h : Com ρ σ) : Com σ ρ := fun _ _ => (h ..).symm
theorem Com.of_apart (h : ρ ⫫ σ) : Com ρ σ := fun _ _ => (apply_apart (apply_apart h.symm).symm).commute
theorem Com.map (h : Com ρ σ) (φ : R →ₐ[k] S) : Com (φ.comp ρ) (φ.comp σ) := fun _ _ => (h ..).map φ

open Classical in
@[irreducible] def both (ρ : B →ₐ[k] R) (σ : B' →ₐ[k] R) : B ⊗[k] B' →ₐ[k] R :=
  if h : Com ρ σ then Algebra.TensorProduct.lift ρ σ h else (Pairing.sites k R).rep ρ σ

theorem Com.tmul (h : Com ρ σ) (a b) : both ρ σ (a ⊗ₜ b) = ρ a * σ b := by simp only [both, h]; rfl
theorem Com.left (h : Com ρ σ) : (both ρ σ).comp includeLeft = ρ := by ext; simp [h.tmul]
theorem Com.right (h : Com ρ σ) : (both ρ σ).comp includeRight = σ := by ext; simp [h.tmul]
theorem Com.map_both (h : Com ρ σ) (φ : R →ₐ[k] S) : φ.comp (both ρ σ) = both (φ.comp ρ) (φ.comp σ) :=
  Algebra.TensorProduct.ext' (by simp [h.tmul, (h.map φ).tmul])
theorem Com.smul (h : Com ρ σ) (g : Laurent.Sym) : g • both ρ σ = both (g • ρ) (g • σ) := h.map_both _
theorem Com.apart (h : Com ρ σ) (a : ρ ⫫ z) (b : σ ⫫ z) : both ρ σ ⫫ z := a.of₂ b (by simp +contextual [h.smul])

theorem Com.commute (h : Com ρ σ) (a : ∀ b, Commute y (ρ b)) (b : ∀ b, Commute y (σ b)) (x) : Commute y (both ρ σ x) := by
  induction x <;> simp [h.tmul, *]

def ev (ρ : B →ₐ[k] R) : R ⊗[k] B →ₗ[k] R := TensorProduct.lift ((LinearMap.mul k R).compl₂ ρ.toLinearMap)

@[simp] theorem ev_tmul (r b) : ev ρ (r ⊗ₜ b) = r * ρ b := rfl
theorem smul_ev : g • ev ρ T = ev (g • ρ) (g • T) := by induction T <;> simp [smul_tmul', *]
theorem ev_apart (a : ρ ⫫ z) (b : T ⫫ z) : ev ρ T ⫫ z := a.of₂ b (by simp +contextual [smul_ev])

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible first | apply ev_apart | apply apply_apart | refine Com.apart (by assumption) ?_ ?_)

variable {X Y : Variety k} [X.Projective] [X.IsSmooth] [Y.Projective] [Y.IsSmooth] {W : Window X B} {W' : Window Y B'} {x : ClassSpace X R}

@[simp] theorem map_copyHom (x : ClassSpace X R) : ClassSpace.map (copyHom k R g) x = x := (map_of_copy (φ := .id k R) g (fun _ => rfl) x).trans (ClassSpace.map_id x)

theorem regular_smul (h : W.Regular ρ 1) : W.Regular (g • ρ) 1 ∧ W.cl (g • ρ) 1 = W.cl ρ 1 := by
  simpa using! And.intro ((Window.regular_map (copyHom k R g)).2 h) (h.cl_map (copyHom k R g))

theorem Com.regular (h : Com ρ σ) (a : W.Regular ρ v) (b : W'.Regular σ v) : (W.prod W').Regular (both ρ σ) v :=
  Window.regular_prod.2 ⟨by rwa [h.left], by rwa [h.right]⟩

theorem regular_both (a : W.Regular ρ 1) (b : W'.Regular σ 1) : (W.prod W').Regular (both ρ σ) 1 := by
  by_cases h : Com ρ σ; · exact h.regular a b
  simpa only [both, h, map_one, mul_one, dite_false] using (a.box b (.sites k R)).1

variable (W W') in
abbrev pairCl (ρ : B →ₐ[k] R) (σ : B' →ₐ[k] R) (v : R) : CorrespondenceSpace X Y R := (W.prod W').cl (both ρ σ) v

theorem Com.transpose (h : Com ρ σ) (a : W.Regular ρ v) (b : W'.Regular σ v) : pairCl W' W σ ρ v = (pairCl W W' ρ σ v)ᵀ :=
  ((h.regular a b).swap fun _ _ => by rw [h.tmul, h.symm.tmul, (h ..).eq]).2.trans (transpose_def _).symm

variable (W) in
def IsTrial (T : R ⊗[k] B) (x : ClassSpace X R) : Prop := ∃ (g : Laurent.Sym) (T₀ : _), W.Trial T₀ x ∧ g • T₀ = T

theorem exists_trials (h : W.Trial T x) : ∃ f : Laurent.Frame →[Laurent.Sym] R ⊗[k] B, ∀ a, IsTrial W (f a) x :=
  (exists_copies T).imp fun _ e a => (e a).imp fun _ e => ⟨T, h, e⟩

variable [Module.Finite k B] [Module.Finite k B']

theorem pairCl_apart (a : W.Regular ρ v) (b : W'.Regular σ v') (h : (ρ, v) ⫫ (σ, v')) :
    (W.prod W').Regular (both ρ σ) (v * v') ∧ pairCl W W' ρ σ (v * v') = W.cl ρ v ⊠ W'.cl σ v' := by
  simp only [prod_apart, apart_prod] at h; obtain ⟨⟨h, _⟩, _, _⟩ := h
  exact a.box_apart b (fun _ _ => by apart) (Com.of_apart h).tmul

variable (k R) in
def moved (γ : Laurent.Sym) : Pairing k R R R := ((Pairing.sites k R).comap (copyHom k R g) (.id k R)).map (copyHom k R γ)

@[simp] theorem cap_moved (γ) (f : Map Y X) [f.Linear] (y) : cap (moved k R g γ) f x y = pull f x * y := by
  simpa [moved, ← map_cap, ← cap_map] using act_eq_mul f x y

@[simp] theorem map_moved (γ) : ClassSpace.map (moved k R g γ).right x = x := by
  rw [moved, Pairing.map_right, Pairing.comap_right, ← ClassSpace.map_map, ← ClassSpace.map_map, map_copyHom, map_sites_right, ClassSpace.map_id]

theorem exists_moved {g : Laurent.Sym} (h : g • T ⫫ z) : ∃ γ, (∀ r, (moved k R g γ).left r ⫫ z) ∧
    (∀ r : R, (∀ δ : Laurent.Sym, δ • z = z → δ • r = r) → (moved k R g γ).right r = r) ∧
    ∀ ρ, (moved k R g γ).rep (.id k R) ρ T = ev ((moved k R g γ).right.comp ρ) (g • T) := by
  obtain ⟨A, a, l, m⟩ := h.exists_countable
  obtain ⟨A', s, a', l⟩ := l.exists_countable
  obtain ⟨p, e⟩ := Site.exists_extend a' GaussianFoundations.TestsBoundedBy.even.injective.injOn
  obtain ⟨q, o⟩ := Site.exists_extend a GaussianFoundations.TestsBoundedBy.odd.injective.injOn
  obtain ⟨γ, e', o'⟩ := Site.exists_glue₂ a' a p q (Set.subset_compl_iff_disjoint_right.1 s)
    (by rw [Set.image_congr e, Set.image_congr o]; exact disjoint_even_odd.mono (Set.image_subset_range ..) (Set.image_subset_range ..))
  replace e s m := (e' s m).trans (e s m)
  replace o s m := (o' s m).trans (o s m)
  refine ⟨γ⁻¹, fun r => (smul_apart_smul (g := γ)).1 ?_, fun r f => inv_smul_eq_iff.2 (copyAlong_eq (m.of f) o), fun ρ => ?_⟩
  · erw [smul_inv_smul]
    exact (lies_copyAlong ..).apart (m.image γ) (Set.image_congr o ▸ disjoint_even_odd.mono_right (Set.image_subset_range ..))
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_right (Module.finBasis k B) T
  have f i : (moved k R g γ⁻¹).left (c i) = g • c i := inv_smul_eq_iff.2 <| copyAlong_eq (l.of fun δ f => by
    simpa [Finsupp.sum_fintype, Finset.smul_sum, smul_tmul', Finsupp.single_apply] using
      congr(TensorProduct.rid k R (((Module.finBasis k B).coord i).lTensor R $f))) e
  simp [Finsupp.sum_fintype, Finset.smul_sum, smul_tmul', f]

theorem commute_ev (a : T ⫫ y) (c : ∀ b, Commute y (ρ b)) : Commute y (ev ρ T) := by
  obtain ⟨d, rfl⟩ := TensorProduct.eq_repr_basis_right (Module.finBasis k B) T
  rw [map_finsuppSum]
  refine .sum_right _ _ _ fun i _ => .mul_right (a.of fun δ f => ?_).commute.symm (c _)
  simpa [Finsupp.sum_fintype, Finset.smul_sum, smul_tmul', Finsupp.single_apply] using congr(TensorProduct.rid k R (((Module.finBasis k B).coord i).lTensor R $f))

namespace IsTrial

theorem norm (H : IsTrial W T x) (r : W.Regular ρ v) (a : T ⫫ (ρ, v)) : ‖v * ev ρ T‖ = ‖v‖ / 2 + x ⬝ W.cl ρ v := by
  rw [(commute_ev (apart_prod.1 a).2 r.commute).eq]
  obtain ⟨g, T, H, rfl⟩ := H
  obtain ⟨γ, -, f, e⟩ := exists_moved a
  have p : (moved k R g γ).right.comp ρ = ρ := AlgHom.ext fun b => f _ fun _ e => congr(($e).1 b)
  simpa [e, p, f v (by simp), dot_def] using H.norm (moved k R g γ) r

theorem apply (H : IsTrial W T x) (c : Com ρ σ) (r : W.Regular ρ v) (s : W'.Regular σ v) (a : T ⫫ (ρ, σ, v)) :
    W'.Regular σ (v * ev ρ T) ∧ W'.cl σ (v * ev ρ T) = (2⁻¹ : ℝ) • W'.cl σ v + app (pairCl W W' ρ σ v) x := by
  rw [(commute_ev (by simp_all) r.commute).eq]
  obtain ⟨g, T, H, rfl⟩ := H
  obtain ⟨γ, -, f, e⟩ := exists_moved a
  have p : (moved k R g γ).right.comp ρ = ρ := AlgHom.ext fun b => f _ fun _ e => congr(($e).1 b)
  have q : (moved k R g γ).right.comp σ = σ := AlgHom.ext fun b => f _ fun _ e => congr(($e).2.1 b)
  simpa only [c.left, c.right, e, p, q, f v (by simp), app_def, cap_moved, map_moved, mul_comm (pull _ x)] using H.apply (moved k R g γ) (c.regular r s)

end IsTrial

theorem pairCl_tensor (c : Com ρ ρ') (d : Com σ σ') (r : W.Regular ρ v) (r' : W.Regular ρ' v) (s : W'.Regular σ 1) (s' : W'.Regular σ' 1) (a : (ρ, ρ', v) ⫫ (σ, σ')) :
    pairCl (W.prod W') (W.prod W') (both ρ σ) (both ρ' σ') v = pairCl W W ρ ρ' v ⊛ pairCl W' W' σ σ' 1 := by
  simp only [prod_apart, apart_prod] at a; obtain ⟨⟨a, b, _⟩, a', b', _⟩ := a
  have p := Com.of_apart a; have q := Com.of_apart b'
  have f : Com (both ρ σ) (both ρ' σ') := fun x => q.commute (fun y => (p.commute (c.symm y) (Com.of_apart b y) x).symm) fun y => (p.commute (Com.of_apart a'.symm y) (d.symm y) x).symm
  obtain ⟨h, e⟩ := pairCl_apart (c.regular r r') (d.regular s s') (by apart)
  rw [mul_one] at h e
  refine (h.shuffle fun _ _ _ _ => ?_).2.trans ((congrArg _ e).trans ?_)
  · rw [f.tmul, p.tmul, q.tmul, Com.tmul (.of_apart (by apart)), c.tmul, d.tmul, (Com.of_apart b _ _).mul_mul_mul_comm]
  · rw [pull_pair_box, tensor_def]

end GaussianCohomology.Spin
