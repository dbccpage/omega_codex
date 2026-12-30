import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.WeightOneOccurs

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {F : Q → ℂ_[p]}
theorem continuous_padicInt_to_padicComplex₄ : Continuous (zC p) := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
theorem d1_mk (c : Continuous F) (m : ∀ x y, F (x * y) = F x + F y) : IsZeroExtendedHom ⊤ F := ⟨c, fun _ h => (h trivial).elim, fun x _ y _ => m x y⟩
section
variable (h : IsZeroExtendedHom ⊤ F)
include h
theorem d1_m (x y : Q) : F (x * y) = F x + F y := h.2.2 x trivial y trivial
def additiveMapAsHom : Q →* Multiplicative ℂ_[p] := .mk' (fun x => ofAdd (F x)) fun x y => congrArg ofAdd (d1_m h x y)
theorem d1_i (x : Q) : F x⁻¹ = -F x := map_inv (additiveMapAsHom h) x
theorem d1_c (t x : Q) : F (t * x * t⁻¹) = F x := by rw [d1_m h, d1_m h, d1_i h]; ring
theorem d1_z (c : Multiplicative ℤ_[p] →ₜ* Q) (u : ℤ_[p]) : F (c (ofAdd u)) = zC p u * F (c (ofAdd 1)) := by
  have z := continuous_padicInt_to_padicComplex₄ (p := p)
  have := MeasureValuedCocycles.continuous_hom_padicInt_ext_one ((additiveMapAsHom h).comp c.toMonoidHom) (.mk' (fun t => ofAdd (zC p t.toAdd * F (c (ofAdd 1)))) fun x y => by rw [toAdd_mul, map_add, add_mul, ofAdd_add])
    (continuous_ofAdd.comp (h.1.comp c.continuous)) (continuous_ofAdd.comp ((z.comp continuous_toAdd).mul continuous_const))
    (show ofAdd (F (c (ofAdd 1))) = ofAdd (zC p 1 * F (c (ofAdd 1))) by rw [map_one (zC p), one_mul])
  exact DFunLike.congr_fun this (ofAdd u)
end
variable (p Q) in
def d1H : Submodule ℂ_[p] (Q → ℂ_[p]) where
  carrier := {F | IsZeroExtendedHom ⊤ F}
  add_mem' a b := d1_mk (a.1.add b.1) fun x y => by simp only [Pi.add_apply, d1_m a, d1_m b]; ring
  zero_mem' := d1_mk continuous_const fun _ _ => by simp
  smul_mem' c _ a := d1_mk (a.1.const_smul c) fun x y => by simp only [Pi.smul_apply, d1_m a, smul_add]
theorem d1_l (l : Q →ₜ* Multiplicative ℤ_[p]) : IsZeroExtendedHom ⊤ fun x => zC p (l x).toAdd :=
  d1_mk (continuous_padicInt_to_padicComplex₄.comp (continuous_toAdd.comp l.continuous)) fun x y => by rw [map_mul, toAdd_mul, map_add]
variable {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g n Q)
def cuspKillingSubmodule : Submodule ℂ_[p] (Q → ℂ_[p]) where
  carrier := {F | IsZeroExtendedHom ⊤ F ∧ ∀ k, F (S.c k (ofAdd 1)) = 0}
  add_mem' a b := ⟨(d1H p Q).add_mem a.1 b.1, fun k => by simp [a.2 k, b.2 k]⟩
  zero_mem' := ⟨(d1H p Q).zero_mem, fun _ => rfl⟩
  smul_mem' c _ a := ⟨(d1H p Q).smul_mem c a.1, fun k => by simp [a.2 k]⟩
theorem d1_kill (h : F ∈ cuspKillingSubmodule S) : ∀ x ∈ ⋃₀ CuspGroups₄ S, F x = 0 := by
  rintro x ⟨_, rfl | ⟨i, q, rfl⟩, m⟩
  · obtain rfl : x = 1 := m
    exact map_one (additiveMapAsHom h.1)
  · obtain ⟨t, rfl⟩ := m
    exact (d1_c h.1 _ _).trans ((d1_z h.1 _ t.toAdd).trans (by rw [h.2, mul_zero]))
theorem d1_mem (k : Fin n) : S.c k (ofAdd 1) ∈ ⋃₀ CuspGroups₄ S := ⟨_, .inr ⟨k, 1, rfl⟩, ofAdd 1, by simp⟩
theorem d1_sum (h : IsZeroExtendedHom ⊤ F) : ∑ k, F (S.c k (ofAdd 1)) = 0 := by
  have := congrArg (additiveMapAsHom h) S.one
  simp only [CuspidalExtension.rel, map_mul, map_list_prod, List.map_ofFn, List.prod_ofFn, Function.comp_def, map_inv, map_one, mul_inv_cancel_comm, mul_inv_cancel, Finset.prod_const_one, one_mul] at this
  exact this
variable [Pf Q]
theorem d1_ext (h : F ∈ cuspKillingSubmodule S) (a : ∀ k, F (S.a k) = 0) (b : ∀ k, F (S.b k) = 0) : F = 0 := by
  have := MeasureValuedCocycles.continuous_hom_ext_of_topological_generators S.dense (additiveMapAsHom h.1) 1 (continuous_ofAdd.comp h.1.1) continuous_const (by
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [a i, b i, h.2 i])
  exact funext fun x => DFunLike.congr_fun this x
theorem d1_dual : ∃ A B : Fin g → Q → ℂ_[p], (∀ k, A k ∈ cuspKillingSubmodule S ∧ B k ∈ cuspKillingSubmodule S ∧ (∀ x, ∃ y z : ℚ_[p], A k x = algebraMap _ _ y ∧ B k x = algebraMap _ _ z) ∧
    ∀ i, (A k (S.a i) = if i = k then 1 else 0) ∧ A k (S.b i) = 0 ∧ B k (S.a i) = 0 ∧ B k (S.b i) = if i = k then 1 else 0) ∧
    ∀ m ∈ cuspKillingSubmodule S, m = ∑ k, (m (S.a k) • A k + m (S.b k) • B k) := by
  choose l l1 l2 l3 using fun k : Fin g => CuspidalExtension.exists_padic_character_trivial_on_cusps S (fun i => if i = k then 1 else 0) 0
  choose m m1 m2 m3 using fun k : Fin g => CuspidalExtension.exists_padic_character_trivial_on_cusps S 0 (fun i => if i = k then 1 else 0)
  have a : ∀ k, (fun x => zC p (l k x).toAdd) ∈ cuspKillingSubmodule S := fun k => ⟨d1_l _, fun i => by simp [l3]⟩
  have b : ∀ k, (fun x => zC p (m k x).toAdd) ∈ cuspKillingSubmodule S := fun k => ⟨d1_l _, fun i => by simp [m3]⟩
  refine ⟨_, _, fun k => ⟨a k, b k, fun x => ⟨_, _, rfl, rfl⟩, fun i => by simp [l1, l2, m1, m2, apply_ite (zC p)]⟩, fun f hf => sub_eq_zero.1 (d1_ext S
    (sub_mem hf (sum_mem fun k _ => add_mem (Submodule.smul_mem _ _ (a k)) (Submodule.smul_mem _ _ (b k)))) (fun i => ?_) fun i => ?_)⟩
  · simp [l1, m1, apply_ite (zC p)]
  · simp [l2, m2, apply_ite (zC p)]
theorem d1_fd (h : F ∈ cuspKillingSubmodule S) : FiniteDimensional ℚ_[p] (Submodule.span ℚ_[p] (Set.range F)) := by
  obtain ⟨A, B, v, e⟩ := d1_dual S
  have : FiniteDimensional ℚ_[p] (Submodule.span ℚ_[p] (Set.range (F ∘ S.a) ∪ Set.range (F ∘ S.b))) := .span_of_finite _ ((Set.finite_range _).union (Set.finite_range _))
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℚ_[p] (Set.range (F ∘ S.a) ∪ Set.range (F ∘ S.b))) (Submodule.span_le.2 ?_)
  rintro _ ⟨x, rfl⟩
  rw [congrFun (e F h) x, Finset.sum_apply]
  refine sum_mem fun k _ => ?_
  obtain ⟨y, z, a, b⟩ := (v k).2.2.1 x
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, a, b, smul_eq_mul, smul_eq_mul, mul_comm, ← Algebra.smul_def, mul_comm, ← Algebra.smul_def]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (.inl ⟨k, rfl⟩))) (Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨k, rfl⟩)))
theorem d1_res (i o : Fin n) : ∃ l : Q → ℂ_[p], IsZeroExtendedHom ⊤ l ∧ ∀ k, l (S.c k (ofAdd 1)) = (if k = i then 1 else 0) - if k = o then 1 else 0 := by
  have := (CuspidalExtension.padicPowersInProPGroups_holds p).1
  obtain ⟨l, ⟨-, -, a⟩, -⟩ := CuspidalExtension.surfaceUniversalProperty_holds p _ _ Q S (Multiplicative ℤ_[p]) (CuspidalExtension.padicPowersInProPGroups_holds p).2.1 (fun _ => 1) (fun _ => 1) (fun k => ofAdd ((if k = i then 1 else 0) - if k = o then 1 else 0)) (by
    rw [CuspidalExtension.rel, List.prod_ofFn, List.prod_ofFn, ← ofAdd_sum]; simp)
  exact ⟨_, d1_l l, fun k => by simp only [a, toAdd_ofAdd, map_sub, apply_ite (zC p), map_one, map_zero]⟩
end ProPGrothendieck.MotivicMarkedExtensions.W
