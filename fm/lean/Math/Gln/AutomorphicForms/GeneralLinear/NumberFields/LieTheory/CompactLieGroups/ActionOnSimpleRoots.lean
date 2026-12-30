import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.GantmacherDeSiebenthal
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.LinearIndependence

open Matrix Function Complex Module Topology
open ModelCorollaries.Statement (Rep)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.ChamberP
open GaussianFoundations.Lie ActP
attribute [local instance 100] LieRing.ofAssociativeRing

theorem char_one {K : Cpt} (p : Der K = ⊤) (χ : K →* ℂ) (c : Continuous χ) (g : K) : χ g = 1 := by
  have m : ∀ g, g ∈ χ.toHomUnits.ker ↔ χ g = 1 := fun g => by rw [MonoidHom.mem_ker, Units.ext_iff]; rfl
  refine (m g).1 (Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun a _ b _ => ?_) ?_ (p.ge (Subgroup.mem_top g)))
  · rw [MonoidHom.mem_ker, map_commutatorElement]; exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)
  · rw [show (χ.toHomUnits.ker : Set K) = {g | χ g = 1} from Set.ext m]; exact isClosed_eq c continuous_const

theorem det_one {K : Cpt} (p : Der K = ⊤) {d : ℕ} (ρ : Rep K d) (g : K) : (ρ g).1.det = 1 :=
  char_one p (detMonoidHom.comp (mats ρ)) (continuous_mats ρ).matrix_det g

variable {G : Cpt} [IsLie G] {r : ℕ} {j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G} {H : RealCoordinateSpace₂ r}

open scoped ComplexOrder in
theorem eq_zero (h22 : St_ext) (p : Der G = ⊤) {X : CompactLieAlgebra G} (h : ∀ g, Ad g X = X) : X = 0 := by
  by_contra n
  obtain ⟨m, π, i⟩ := exists_faithful G
  obtain ⟨d, ρ, c, v, ir, -, q⟩ := h22 G m π X X (lie_self X) fun e => n (Hm_injective_of_injective π i (by
    rw [hermitianGenerator_zero]; exact trace_conjTranspose_mul_self_eq_zero_iff.1 (by rw [(isHermitian_Hm π X).eq]; exact e)))
  obtain ⟨z, e⟩ := ir.2 (HermitianGenerator ρ X) fun g _ => by
    have := Hm_Ad_eq_conj ρ X g
    rw [h] at this
    show _ * _ = _ * _
    conv_lhs => rw [this, mul_assoc, ← val_mul, inv_mul_cancel, val_one, mul_one]
  have k (t : ℝ) : exp (t * (I * z * d)) = 1 := by
    have := det_one p ρ (Exp (t • X))
    rw [rep_Exp, hermitianGenerator_smul, e, ← Complex.coe_smul, smul_smul, smul_smul, smul_one_eq_diagonal, exp_diagonal, det_diagonal] at this
    simp only [Pi.exp_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_eq_exp_ℂ, ← Complex.exp_nat_mul] at this
    rw [← this]; congr 1; ring
  have D : HasDerivAt (fun t : ℝ => exp (t * (I * z * d))) (I * z * d) 0 := by
    simpa using (((hasDerivAt_id (((0 : ℝ)) : ℂ)).mul_const (I * z * d)).cexp).comp_ofReal
  have := D.unique (funext k ▸ hasDerivAt_const _ _)
  have z0 : z = 0 := by simpa [ir.1.ne'] using this
  simp [e, z0] at q

variable {f : CompactLieAlgebra G ≃ₗ⁅ℝ⁆ CompactLieAlgebra G} {β : RealCoordinateSpace₂ r ≃ₗ[ℝ] RealCoordinateSpace₂ r}
theorem exists_map (i : Injective j) (h : ∀ Z, f (j Z) ∈ Set.range j) : ∃ β : RealCoordinateSpace₂ r ≃ₗ[ℝ] RealCoordinateSpace₂ r, ∀ Z, f (j Z) = j (β Z) := by
  choose b e using h
  let u : RealCoordinateSpace₂ r →ₗ[ℝ] RealCoordinateSpace₂ r := ⟨⟨b, fun x y => i (by simp [e])⟩, fun t x => i (by simp [e])⟩
  exact ⟨.ofInjectiveEndo u fun x y q => i (f.injective ((e x).symm.trans ((congrArg j q).trans (e y)))), fun Z => (e Z).symm⟩
theorem map_symm (b : ∀ Z, f (j Z) = j (β Z)) (Z) : f.symm (j Z) = j (β.symm Z) := by
  rw [← f.symm_apply_apply (j (β.symm Z)), b, β.apply_symm_apply]
theorem root_map (b : ∀ Z, f (j Z) = j (β Z)) {c X Y} (h : Root j c X Y) : Root j (c ∘ₗ β.symm.toLinearMap) (f X) (f Y) := fun Z => by
  obtain ⟨Z, rfl⟩ := β.surjective Z
  simp [← b, ← LieEquiv.map_lie, h Z]
theorem roots_map (b : ∀ Z, f (j Z) = j (β Z)) {c} (h : c ∈ Roots j) : c ∘ₗ β.symm.toLinearMap ∈ Roots j := by
  obtain ⟨n, X, Y, x, q⟩ := h
  refine ⟨fun e => n (LinearMap.ext fun Z => ?_), _, _, fun e => x (f.injective (by simpa using e)), root_map b q⟩
  simpa using LinearMap.congr_fun e (β Z)

theorem perm (h16 : St_indep) (h19 : St_roots) (P : Pin j H) (m : ∀ W, inner ℝ (Ad (Exp W) (f (j H))) (j H) ≤ inner ℝ (f (j H)) (j H)) :
    ∃ (β : RealCoordinateSpace₂ r ≃ₗ[ℝ] RealCoordinateSpace₂ r) (σ : Equiv.Perm (Fin P.l)), (∀ Z, f (j Z) = j (β Z)) ∧ (∀ i Z, P.a (σ i) (β Z) = P.a i Z) ∧
      ∀ i k, P.a (σ k) (P.h (σ i)) = 0 ↔ P.a k (P.h i) = 0 := by
  have R := P.reg
  have cen := (((h19 G).2.2 r j R.1).2 H).1 R
  obtain ⟨c0, c2⟩ := HuntMaximumMethod.lie_eq_zero_of_inner_ad_max m
  obtain ⟨K, e⟩ := cen (f (j H)) (by rw [← lie_skew, c0, neg_zero])
  obtain ⟨γ, b'⟩ := exists_map (f := f.symm) R.1.1 fun Z => cen _ (by
    rw [← f.symm_apply_apply (j H), ← LieEquiv.map_lie, ← e, R.1.lie, map_zero])
  obtain ⟨β, rfl⟩ : ∃ β : RealCoordinateSpace₂ r ≃ₗ[ℝ] RealCoordinateSpace₂ r, β.symm = γ := ⟨γ.symm, rfl⟩
  have b : ∀ Z, f (j Z) = j (β Z) := map_symm b'
  have pos : ∀ c ∈ Roots j, 0 < c (β H) * c H := fun c hc => by
    refine lt_of_le_of_ne ?_ (mul_ne_zero (R.2 _ (roots_map b' hc)) (R.2 _ hc)).symm
    have p := R.2 _ hc
    obtain ⟨-, X, Y, x, q⟩ := hc
    have y : Y ≠ 0 := fun y => by simpa [y, x, p] using (q H).2
    have := c2 X
    rw [b, (q _).1, (q _).1, real_inner_smul_left, real_inner_smul_right, ← mul_assoc] at this
    exact nonneg_of_mul_nonneg_left this (real_inner_self_pos.2 y)
  obtain ⟨σ, a⟩ := h16.2 r _ _ (β.symm.dualMap ∘ P.a) P.a (P.indep.map' β.symm.dualMap.toLinearMap (LinearEquiv.ker _)) P.indep (le_antisymm
    (AddSubmonoid.closure_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact P.mem _ (roots_map b (a_mem P i)) ((pos_iff_pos_of_mul_pos (pos _ (roots_map b (a_mem P i)))).1 (by simpa using (P.pos i).1))))
    (AddSubmonoid.closure_le.2 (by
      rintro _ ⟨i, rfl⟩
      have := P.mem _ (roots_map b' (a_mem P i)) ((pos_iff_pos_of_mul_pos (pos _ (a_mem P i))).2 (P.pos i).1)
      have := AddSubmonoid.mem_map_of_mem β.symm.dualMap this
      rw [cone, AddMonoidHom.map_mclosure, ← Set.range_comp] at this
      rwa [show β.symm.dualMap (P.a i ∘ₗ β.symm.symm.toLinearMap) = P.a i from LinearMap.ext fun Z => by simp] at this)))
  have a' : ∀ i Z, P.a (σ i) (β Z) = P.a i Z := fun i Z => by simpa using LinearMap.congr_fun (congrFun a i) (β Z)
  refine ⟨β, σ, b, a', fun i k => ?_⟩
  obtain ⟨p, q, x, y⟩ := P.line (σ i) _ _ ((show P.a i ∘ₗ β.symm.toLinearMap = P.a (σ i) from (congrFun a i).symm) ▸ root_map b (P.root i))
  have hh (i) : j (P.h i) = ⁅P.X i, P.Y i⁆ - ⁅P.Y i, P.X i⁆ := by rw [(P.cross i i).2, ite_eq_left rfl]
  have E : β (P.h i) = (p ^ 2 + q ^ 2) • P.h (σ i) := R.1.1 (by
    rw [← b, map_smul, hh, hh, map_sub, LieEquiv.map_lie, LieEquiv.map_lie, x, y]
    simp only [add_lie, lie_add, sub_lie, lie_sub, smul_lie, lie_smul, lie_self, smul_zero]
    module)
  have F (k) : P.a k (P.h i) = (p ^ 2 + q ^ 2) * P.a (σ k) (P.h (σ i)) := by rw [← a', E, map_smul, smul_eq_mul]
  have n : p ^ 2 + q ^ 2 ≠ 0 := fun n => (P.pos i).2.ne' (by rw [F, n, zero_mul])
  rw [F k, mul_eq_zero, or_iff_right n]
end GeneralLinearForms.Unique.ChamberP

namespace GeneralLinearForms.Unique
open ChamberP GaussianFoundations.Lie
theorem s_chamber (h16 : St_indep) (h19 : St_roots) (h22 : St_ext) (h24 : St_inner) : St_chamber := by
  intro K _ r j H P ⟨cn, p⟩
  refine ⟨?_, fun b => ?_⟩
  · refine Submodule.span_eq_top_of_ne_zero fun Z n => ?_
    by_contra c
    push Not at c
    refine n (P.reg.1.1 ((eq_zero h22 p (Ad_eq_of_lie fun X => lie_eq_zero_iff.2 fun t => ?_)).trans j.map_zero.symm))
    rw [← map_smul, (h24.1 K r j H P).1 _ fun i => by simp [c _ ⟨i, rfl⟩]]; rfl
  obtain ⟨y, -, mx⟩ := isCompact_univ.exists_isMaxOn ⟨(1 : K), trivial⟩ (f := fun g : K => inner ℝ (Ad g (dmap (b : K →* K) b.continuous (j H))) (j H))
    ((continuous_Ad.clm_apply continuous_const).inner continuous_const).continuousOn
  let u : CompactLieAlgebra K →ₗ⁅ℝ⁆ CompactLieAlgebra K := LieHom.comp ⟨(Ad y).toLinearMap, Ad_lie y _ _⟩ (dmap (b : K →* K) b.continuous)
  have i : Injective u := (ActP.Ad_inj y).comp (differential_injective _ _ b.injective)
  obtain ⟨β, σ, e, h⟩ := perm (f := .ofBijective u ⟨i, LinearMap.injective_iff_surjective (f := u.toLinearMap).1 i⟩) h16 h19 P fun W => by
    have := mx (Set.mem_univ (Exp W * y))
    simp only [Set.mem_setOf_eq, Ad_mul] at this
    exact this
  refine ⟨y, β, σ, fun Z => ?_, h⟩
  rw [← e]
  show _ = Exp (Ad y (dmap (b : K →* K) b.continuous (j Z)))
  rw [Exp_Ad, Exp_differential (b : K →* K) b.continuous]; rfl
end GeneralLinearForms.Unique
