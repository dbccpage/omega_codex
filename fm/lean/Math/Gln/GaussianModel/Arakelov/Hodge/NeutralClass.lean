import Gln.GaussianModel.Arakelov.Hodge.ProductsOfClasses

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Hodge
open CategoryTheory MonoidalCategory CartesianMonoidalCategory GaussianVarieties GaussianVarieties.Weil GaussianFoundations.Laurent RamanujanBound ComplexConjugate Super Module
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {γ : Germs F R} {U V W : Obj} [Algebra Qbar ℂ]

namespace Currents
variable (C : Currents γ)

variable (W) in
theorem exists_cls [W.HasMovingFactors] : ∃ s : Form W.S →ₗ[ℂ] (super γ).H W, (∀ a, (s a).par = s a) ∧ ∀ x, (x, H.chi ∘ₗ .mulLeft ℂ (toH γ x) ∘ₗ s) ∈ C.has W := by
  obtain ⟨T, h⟩ := ((LinearMap.fst ℝ _ _).domRestrict (C.has W)).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun x => (C.onto W x).elim fun _ h => ⟨⟨_, h⟩, rfl⟩)
  let B : LinearMap.BilinForm ℝ (Λ W.var γ) := (LinearMap.mul ℝ _).compr₂ Λ.chi.toLinearMap
  have : B.Nondegenerate := .ofSeparatingRight fun x z => toH_injective γ (ext_even (par_toH ..) (par_toH ..) fun a => by
    rw [← map_mul, chi_toH]; simpa using! z a)
  let b := finBasis ℝ (Λ W.var γ)
  refine ⟨∑ i, (T (b i)).1.2.smulRight (toH γ (B.dualBasis this b i)), by simp, fun x => ?_⟩
  refine Set.mem_of_eq_of_mem (Prod.ext (LinearMap.congr_fun h x).symm (LinearMap.ext fun a => ?_) : (x, _) = (T x).1) (T x).2
  have e (i) : Λ.chi (x * B.dualBasis this b i) = b.repr x i := by rw [mul_comm]; change B _ _ = _; simp [LinearMap.BilinForm.dualBasis]
  conv_rhs => rw [← b.sum_repr x]
  simp [Finset.mul_sum, ← map_mul (toH γ), -map_mul, e, -Basis.sum_repr, Prod.snd_sum, mul_comm]

def cls (W : Obj) [W.HasMovingFactors] : Form W.S →ₗ[ℂ] (super γ).H W := (C.exists_cls W).choose

variable [V.HasMovingFactors] [W.HasMovingFactors] {a : Form V.S} {b : Form W.S}

@[simp] theorem par_cls : (C.cls V a).par = C.cls V a := (C.exists_cls V).choose_spec.1 a

theorem has_cls (x) : (x, H.chi ∘ₗ .mulLeft ℂ (toH γ x) ∘ₗ C.cls V) ∈ C.has V := (C.exists_cls V).choose_spec.2 x

theorem cls_exact (h : a ∈ exact _) : C.cls V a = 0 := ext_even (by simp) (by simp) fun x => by simpa using (C.current (C.has_cls x)).closed a h

theorem cls_eq_zero_of_mem_cycles_ne_zero {m} (h : a ∈ cycles _ m) (n : m ≠ 0) : C.cls V a = 0 :=
  ext_even (by simp) (by simp) fun x => by simpa using C.neutral (C.has_cls x) m n a (closed_basic h.1) h.2

theorem value_pull (f : Arrow V W) {π} (m : IsBlock f.hom π) (i : π.Bijective) {x c} (h : (Λ.pull f.hom.map x, c) ∈ C.has V) (k : b ∈ cycles _ 0) : c (f.pull b) = (toH γ x * C.cls W b).chi :=
  cycles_induction k (by simp) (by simp +contextual [mul_add]) fun p q e b k t =>
    (C.natural f m i h (C.has_cls x) p b k (by obtain rfl : p = q := (by omega); exact t))

theorem value {x c} (h : (x, c) ∈ C.has V) (k : a ∈ cycles _ 0) : c a = (toH γ x * C.cls V a).chi := by
  simpa using C.value_pull (.id V) (Hodge.isBlock_id V) Function.bijective_id (x := x)
    (by rwa [show Λ.pull (Arrow.id V).hom.map x = x from toH_injective γ (by rw [← pull_toH]; simp)]) k

theorem cls_block (f : Arrow V W) [IsIso f.hom] (d : V.dim = W.dim) {π} (m : IsBlock f.hom π) (i : π.Bijective) (k : b ∈ cycles _ 0) : C.cls V (f.pull b) = H.pull f.hom (C.cls W b) :=
  ext_even (by simp) (by simp) fun x => by
    obtain ⟨x, rfl⟩ : ∃ y, Λ.pull f.hom.map y = x := ⟨Λ.pull (inv f.hom).map x, toH_injective γ (by rw [← pull_toH, ← pull_toH, H.pull_pull, IsIso.hom_inv_id, H.pull_id])⟩
    refine (C.value_pull f m i (C.has_cls _) k).trans ?_
    rw [← pull_toH, ← map_mul]; exact (chi_iso (asIso f.hom) d).symm

theorem cls_one : C.cls V 1 = 1 := ext_even (by simp) (by simp) fun x => by simpa using C.one (C.has_cls x)

theorem cls_fubini {X} : C.cls (obj X) (Hodge.fubini ()) = toH γ (ω γ X) := ext_even C.par_cls (par_toH ..) fun x => (C.degree (C.has_cls x)).trans (by rw [← map_mul, chi_toH])

theorem cls_bar (h : a ∈ basic _) : C.cls V a.bar = (C.cls V a).conj := ext_even (by simp) (by simp [H.par_conj]) fun x =>
  (C.real (C.has_cls x) a h).trans ((H.chi_conj (toH γ x * C.cls V a)).symm.trans (by simp [H.conj_mul]))

theorem cls_even (h : a ∈ cycles _ 0) (k : b ∈ cycles _ 0) {x : (super γ).H V} {y : (super γ).H W} (p : x.par = x) (q : y.par = y) :
    (H.pull (snd ..) y * H.pull (fst ..) x * C.cls (V ⊗ W) (times a b)).chi = (x * C.cls V a).chi * (y * C.cls W b).chi := by
  have key (x y) : (H.pull (snd ..) (toH γ y) * H.pull (fst ..) (toH γ x) * C.cls (V ⊗ W) (times a b)).chi = (toH γ x * C.cls V a).chi * (toH γ y * C.cls W b).chi := by
    obtain ⟨c, c', B, u, v, w, e⟩ := C.fubini V W x y
    rw [← C.value u h, ← C.value v k, ← toH_box x y, ← C.value (V := V ⊗ W) w (a := times a b) (add_zero (0 : ℤ) ▸ times_cycles h k)]
    exact e a (closed_basic h.1) b (closed_basic k.1) h.2 k.2
  obtain ⟨_, _, rfl⟩ := exists_parts p
  obtain ⟨_, _, rfl⟩ := exists_parts q
  simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, key]; module

end Currents
end Arakelov.Hodge
