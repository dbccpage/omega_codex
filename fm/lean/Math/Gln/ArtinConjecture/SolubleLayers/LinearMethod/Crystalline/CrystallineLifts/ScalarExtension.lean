import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.CrystallineLifts.Induction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.CrystallineLifts.Periods
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.BlockDefs
set_option linter.unusedSectionVars false
open TensorProduct Matrix
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineLifts
open PadicHodge (Qp)
variable {p : ℕ} [hp : Fact p.Prime] {C A A₀ B ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν} [CommRing A₀] [Algebra (Qp p) A₀] [Module.Finite (Qp p) A₀] {f : A₀ →ₐ[Qp p] A}
  (bc : IsBaseChange C f.toLinearMap)

include bc in
theorem exists_form (μ : A₀ →ₗ[Qp p] Qp p) : ∃ φ : A →ₗ[C] C, ∀ a, φ (f a) = algebraMap _ C (μ a) := ⟨_, bc.lift_eq (Algebra.linearMap _ C ∘ₗ μ)⟩

include bc in
theorem injective : Function.Injective f := (injective_iff_map_eq_zero f).2 fun a h => (Module.forall_dual_apply_eq_zero_iff (Qp p) a).1 fun μ =>
  (exists_form bc μ).elim fun φ e => by simpa [h] using (e a).symm

include bc in
theorem exists_aug : ∃ R : Aug (Qp p) A₀, ∀ a, IsJet.r (C := C) (f a) = algebraMap _ C (R.r a) := by
  let g := ((IsJet.r (C := C) (A := A)).restrictScalars (Qp p)).comp f
  let e := AlgEquiv.ofInjectiveField (Algebra.ofId (Qp p) C)
  obtain ⟨r, h⟩ : ∃ r : A₀ →ₐ[Qp p] Qp p, ∀ a, g a = algebraMap _ C (r a) := ⟨e.symm.toAlgHom.comp (g.codRestrict _ fun a => minpoly.mem_range_of_degree_eq_one _ _
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible ((IsIntegral.of_finite (Qp p) a).map g)))), fun a => (congrArg Subtype.val (e.apply_symm_apply ⟨g a, _⟩)).symm⟩
  exact ⟨⟨r, fun a z => (IsNilpotent.map_iff (injective bc)).1 (IsJet.nil (C := C) _ ((h a).trans (by rw [z, map_zero])))⟩, h⟩

variable [R : Aug (Qp p) A₀] (hr : ∀ a, IsJet.r (C := C) (f a) = algebraMap _ C (R.r a))

include bc hr in
theorem Cut.map {I J μ ϑ} (h : Cut (k := Qp p) (A := A₀) I J μ ϑ) {φ : A →ₗ[C] C} (e : ∀ a, φ (f a) = algebraMap _ C (μ a)) {x} (m : x ∈ I.map f) :
    (∀ a, φ (a * x) = IsJet.r (C := C) a * φ x) ∧ (φ x = 0 → x ∈ J.map f) := by
  suffices ∀ a, φ (a * x) = IsJet.r (C := C) a * φ x ∧ a * x - φ (a * x) • f ϑ ∈ J.map f from ⟨fun a => (this a).1, fun z => by simpa [z] using (this 1).2⟩
  have add {x y} (a : x - φ x • f ϑ ∈ J.map f) (b : y - φ y • f ϑ ∈ J.map f) : x + y - φ (x + y) • f ϑ ∈ J.map f := by
    rw [map_add, add_smul, add_sub_add_comm]; exact add_mem a b
  induction m using Submodule.span_induction with
  | zero => simp
  | add x y _ _ u v => exact fun a => ⟨by simp [mul_add, (u a).1, (v a).1], mul_add a x y ▸ add (u a).2 (v a).2⟩
  | smul b x _ u => intro a; rw [smul_eq_mul, (u b).1, ← mul_assoc, ← mul_assoc, ← map_mul]; exact u _
  | mem _ m =>
    obtain ⟨x, m, rfl⟩ := m
    intro a
    induction a using bc.inductionOn with
    | add a b u v => exact ⟨by simp [add_mul, u.1, v.1], add_mul a b _ ▸ add u.2 v.2⟩
    | smul c a u => exact ⟨by simp [u.1, mul_assoc], by simpa [smul_sub, mul_smul] using Submodule.smul_of_tower_mem _ c u.2⟩
    | tmul a =>
      rw [AlgHom.toLinearMap_apply, ← map_mul, e, e, hr, ← map_mul, algebraMap_smul, ← map_smul, ← map_sub]
      exact ⟨by rw [h.small x m], Ideal.mem_map_of_mem _ (h.ker _ (sub_mem (I.mul_mem_left a m) (I.smul_of_tower_mem _ h.mem)) (by simp [h.one]))⟩

variable (f) in
theorem Fund.Rep.algebraic {χ : ν → S.H S.v →ₜ* (Qp p)ˣ} {U : _ → Matrix ν ν A₀} (h : (fund χ).Rep U) : Algebraic p C {a | ∃ g i j, f (U g i j) = a} := by
  let _ := Algebra.compHom A₀ (algebraMap ℚ_[p] (Qp p))
  have : IsScalarTower ℚ_[p] (Qp p) A₀ := .of_algebraMap_eq' rfl
  obtain ⟨B, fg, m⟩ := h.finite
  let _ := ((algebraMap C A).comp ((algebraMap (Qp p) C).comp (algebraMap ℚ_[p] _))).toAlgebra
  let g : A₀ →ₐ[ℚ_[p]] A := ⟨f.toRingHom, fun _ => (f.commutes _).trans (IsScalarTower.algebraMap_apply _ C A _)⟩
  exact ⟨B.map g, Module.Finite.iff_fg.2 (fg.map g.toLinearMap), fun _ ⟨a, i, j, e⟩ => ⟨_, m a i j, e⟩⟩

variable [CommRing B] [Algebra (Qp p) B] {F : Fund (Qp p) B (S.H S.v) ν} (c : ∀ j, Column f F j (S.gap (S.v, j)))

def toLift (U : S.H S.v → Matrix ν ν A₀) (Y : Matrix ν ν (A₀ ⊗[Qp p] B)) : Lift p A ν :=
  ⟨ext1 fun g => f.mapMatrix (U g), fun j => (c j).l, of fun i j => (c j).Ψ (Y i j)⟩

theorem toLift_U (U Y) (g : S.H S.v) : (toLift c U Y).U g = f.mapMatrix (U g) := ext1_coe (fun g => f.mapMatrix (U g)) g

include hr in
theorem Fund.IsAdaptedLift.adapted {U Y ψ} (h : F.IsAdaptedLift S.up U Y ψ) (hU : F.Rep U) (hψ : ∀ g j, f (ψ g j) = S.ψ (S.v, j) g) (r : ∀ g j, R.r (ψ g j) = F.χ j g)
    (alg : Algebraic p C {a | ∃ g i j, f (U g i j) = a}) : (toLift c U Y).Adapted S where
  rep.mul g k := by rw [← Subgroup.coe_mul]; simp only [toLift_U, hU.mul, map_mul]
  rep.cont := continuous_matrix fun i j =>
    have e := Module.finBasis (Qp p) A₀
    .congr (f := fun g => ∑ l, e.repr (U g i j) l • f (e l)) (continuous_finset_sum _ fun l _ => (hU.cont (e.coord l) i j).smul continuous_const) fun g => by
      simp only [← map_smul, ← map_sum, e.sum_repr, toLift_U]; rfl
  rep.red_eq g i j := by rw [toLift_U, Site.ψ₀, ← hψ, hr, r]; by_cases e : i = j <;> simp [hr, hU.entry, e]
  algebraic := by simp only [toLift_U]; exact alg
  l_ne j := (c j).ne
  l_eq j := (c j).eq
  period w i j := by
    have e := congrArg (c j).Ψ (h.iso.entry (Blk.weilToGalois w) i j)
    have d : (S.δ (S.v, j) (Blk.recip w) : A) = algebraMap _ A (∏ σ : Emb p (S.K S.v), σ (Blk.recip w) ^ S.gap (S.v, j) σ) * f (ψ (Blk.weilToGalois w) j) := by
      let e : ((S.K S.v)ˣ →ₜ* Aˣ) →* A := ⟨⟨fun f => f (Blk.recip w), rfl⟩, fun _ _ => rfl⟩
      change e (_ * _) = _
      rw [hψ, ← Blk.onUnits_recip, map_mul, mul_comm]; simp only [map_prod, map_pow]; rfl
    simp only [map_sum, (c j).smul] at e
    rw [show (toLift c U Y).U (Blk.gal w.1) = _ from toLift_U c U Y (Blk.weilToGalois w)]
    simp only [toLift, of_apply, d, mul_smul, ← e, (c j).act h.iso hU (r · j), Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm ..
  red_eq i j := by
    have := induction_of_rd_eq_zero (x := (Y - 1) i j) (congrFun₂ (show rd.mapMatrix (Y - 1) = 0 by rw [map_sub, h.iso.red, map_one, sub_self]) i j)
      ((c j).Ψ · ∈ (RingHom.ker (IsJet.r (C := C) (A := A))).map (algebraMap A (Blk.Per p A))) (fun _ _ a b => by rw [map_add]; exact add_mem a b) fun a x z => by
        rw [(c j).smul, Algebra.smul_def]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (by simp [hr, z]))
    rwa [Matrix.sub_apply, map_sub, one_apply, apply_ite (c j).Ψ, (c j).one, map_zero] at this
  off i j m := by
    obtain ⟨a, b⟩ := h.off i j m
    simp only [toLift, ext1_coe, of_apply, a, AlgHom.mapMatrix_apply, map_apply, b]
    by_cases e : i = j <;> simp [e, (c j).one, hψ]

end ArtinSoluble.L.Crys.CrystallineLifts
