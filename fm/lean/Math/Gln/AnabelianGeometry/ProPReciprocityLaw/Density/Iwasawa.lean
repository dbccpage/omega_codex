import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Density
open Finsupp

variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P]
  {f f' : Character p P → PadicAlgCl p}

theorem isIwasawa_iff : IsIwasawa f ↔ ∀ U : OpenNormalSubgroup P, ∃ μ : P →₀ ℤ_[p],
    ∀ t : Character p P, U.toSubgroup ≤ t.ker →
      f t = linearCombination ℤ_[p] (fun y => (t y : PadicAlgCl p)) μ := by
  simp only [linearCombination_apply, Algebra.smul_def]
  rfl

theorem isIwasawa_apply (y : P) : IsIwasawa fun t : Character p P => t y :=
  isIwasawa_iff.2 fun _ => ⟨single y 1, by simp⟩

theorem isIwasawa_const (c : ℤ_[p]) :
    IsIwasawa fun _ : Character p P => algebraMap ℚ_[p] (PadicAlgCl p) c :=
  fun _ => ⟨single 1 c, by simp⟩

theorem isIwasawa_natCast (n : ℕ) : IsIwasawa fun _ : Character p P => n := by
  simpa using isIwasawa_const (P := P) (n : ℤ_[p])

theorem isIwasawa_zero : IsIwasawa fun _ : Character p P => 0 := by
  simpa using isIwasawa_natCast (p := p) (P := P) 0

theorem isIwasawa_one : IsIwasawa fun _ : Character p P => 1 := by
  simpa using isIwasawa_natCast (p := p) (P := P) 1

namespace IsIwasawa

theorem add (hf : IsIwasawa f) (hf' : IsIwasawa f') : IsIwasawa fun t => f t + f' t :=
  isIwasawa_iff.2 fun U =>
    let ⟨μ, h⟩ := isIwasawa_iff.1 hf U
    let ⟨ν, h'⟩ := isIwasawa_iff.1 hf' U
    ⟨μ + ν, fun t ht => by rw [map_add, h t ht, h' t ht]⟩

theorem neg (hf : IsIwasawa f) : IsIwasawa fun t => -f t :=
  isIwasawa_iff.2 fun U =>
    let ⟨μ, h⟩ := isIwasawa_iff.1 hf U
    ⟨-μ, fun t ht => by rw [map_neg, h t ht]⟩

theorem sub (hf : IsIwasawa f) (hf' : IsIwasawa f') : IsIwasawa fun t => f t - f' t := by
  simpa only [sub_eq_add_neg] using hf.add hf'.neg

theorem mul (hf : IsIwasawa f) (hf' : IsIwasawa f') : IsIwasawa fun t => f t * f' t := by
  refine isIwasawa_iff.2 fun U => ?_
  obtain ⟨μ, h⟩ := isIwasawa_iff.1 hf U
  obtain ⟨ν, h'⟩ := isIwasawa_iff.1 hf' U
  refine ⟨μ.sum fun x c => ν.sum fun y d => single (x * y) (c * d), fun t ht => ?_⟩
  rw [h t ht, h' t ht, linearCombination_apply, linearCombination_apply, Finsupp.sum_mul]
  simp only [Finsupp.mul_sum, map_finsuppSum, linearCombination_single, map_mul, Units.val_mul,
    smul_mul_smul_comm]

theorem comp (hf : IsIwasawa f) {α : MulAut P} (hα : Continuous α) :
    IsIwasawa fun t => f (t.comp α.toMonoidHom) := by
  refine isIwasawa_iff.2 fun U => ?_
  obtain ⟨μ, h⟩ := isIwasawa_iff.1 hf
    ⟨U.toOpenSubgroup.comap α.toMonoidHom hα, U.isNormal'.comap α.toMonoidHom⟩
  refine ⟨μ.mapDomain α, fun t ht => ?_⟩
  rw [linearCombination_mapDomain]
  exact h _ fun _ hy => ht hy

theorem congr [IsTopologicalGroup P] (hf : IsIwasawa f)
    (h : ∀ t : Character p P, IsOpen (t.ker : Set P) → f t = f' t) : IsIwasawa f' := fun U =>
  (hf U).imp fun _ hμ t ht => (h t (Subgroup.isOpen_mono ht U.isOpen')).symm.trans (hμ t ht)

end IsIwasawa

variable (p P) in
def iwasawaFunctions : Subring (Character p P → PadicAlgCl p) where
  carrier := {f | IsIwasawa f}
  zero_mem' := isIwasawa_zero
  one_mem' := isIwasawa_one
  add_mem' := IsIwasawa.add
  mul_mem' := IsIwasawa.mul
  neg_mem' := IsIwasawa.neg

@[simp] theorem mem_iwasawaFunctions : f ∈ iwasawaFunctions p P ↔ IsIwasawa f := Iff.rfl

namespace IsIwasawa
variable {ι : Type*} {s : Finset ι} {F : ι → Character p P → PadicAlgCl p}

theorem pow (hf : IsIwasawa f) (n : ℕ) : IsIwasawa fun t => f t ^ n :=
  (iwasawaFunctions p P).pow_mem hf n

theorem sum (h : ∀ i ∈ s, IsIwasawa (F i)) : IsIwasawa fun t => ∑ i ∈ s, F i t :=
  Finset.sum_fn s F ▸ (iwasawaFunctions p P).sum_mem h

theorem prod (h : ∀ i ∈ s, IsIwasawa (F i)) : IsIwasawa fun t => ∏ i ∈ s, F i t :=
  Finset.prod_fn s F ▸ (iwasawaFunctions p P).prod_mem h

theorem det [Fintype ι] [DecidableEq ι] {M : Character p P → Matrix ι ι (PadicAlgCl p)}
    (h : ∀ i j, IsIwasawa fun t => M t i j) : IsIwasawa fun t => (M t).det := by
  simp only [Matrix.det_apply']
  exact sum fun σ _ => mul (intCast_mem (iwasawaFunctions p P) _) (prod fun i _ => h _ _)

end IsIwasawa
end MainClauses.AnabelianReciprocity.ProP.Density
