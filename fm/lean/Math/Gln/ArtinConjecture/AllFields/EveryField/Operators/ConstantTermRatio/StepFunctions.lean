import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.PowerSeriesUnits
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Filter Topology Function
namespace ArtinAllFields.EF.Op.ConstantTermRatio.OneFunction
open ArtinAllFields.Cx (integ)
open ArtinAllFields.Cx.Lc
open ArtinAllFields.Kron (IsDist IsTest)
variable {X Y B ι : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] [CommRing B] {I : Ideal B} {f χ : X → B} {m m' : Set X → B} {n : Set Y → B}

theorem exists_prod {Φ : X × Y → B} (h : IsSch .univ Φ) : ∃ (ι : Type) (_ : Fintype ι) (f : ι → X → B) (g : ι → Y → B),
    (∀ i, IsSch .univ (f i)) ∧ (∀ i, IsSch .univ (g i)) ∧ ∀ l, Φ l = ∑ i, f i l.1 * g i l.2 := by
  refine (LocalMeasure.isSchwartz_curry h).induction (P := fun Ψ => ∃ (ι : Type) (_ : Fintype ι) (f : ι → X → B) (g : ι → Y → B),
    (∀ i, IsSch .univ (f i)) ∧ (∀ i, IsSch .univ (g i)) ∧ ∀ l : X × Y, Ψ l.1 l.2 = ∑ i, f i l.1 * g i l.2) ⟨Empty, inferInstance, 0, 0, by simp⟩ ?_
    fun U x t => ⟨Unit, inferInstance, _, _, fun _ => .ite t 1, fun _ => LocalMeasure.isSchwartz_prodMk_right h x, fun l => by by_cases k : l.1 ∈ U <;> simp [k]⟩
  rintro _ _ ⟨ι, _, f, g, a, b, e⟩ ⟨ι', _, f', g', a', b', e'⟩
  exact ⟨ι ⊕ ι', inferInstance, Sum.elim f f', Sum.elim g g', Sum.rec a a', Sum.rec b b', fun l => by simp [e, e']⟩

theorem exists_steps (h : IsCont I f) (e : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (c : ι → B) (V : ι → Set B),
    (∀ i, IsTest .univ (f ⁻¹' V i)) ∧ ∀ x, f x - ∑ i, c i * (f ⁻¹' V i).indicator 1 x ∈ I ^ e := by
  refine ⟨(h.isSchwartz_quotient_pow e).finite.toFinset.erase 0, inferInstance, (·.1.out), fun w => Ideal.Quotient.mk _ ⁻¹' {w.1}, fun w => (h.isSchwartz_quotient_pow e).fibre (Finset.ne_of_mem_erase w.2), fun x => ?_⟩
  rw [← Ideal.Quotient.eq, map_sum]
  trans ∑ w ∈ (h.isSchwartz_quotient_pow e).finite.toFinset.erase 0, if Ideal.Quotient.mk _ (f x) = w then w else 0
  · rw [Finset.sum_erase _ (by simp)]; simp
  · rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun w _ => by split_ifs with k <;> simp [k]

theorem isSchwartz_indicator {O U : Set X} (t : IsTest O U) : IsSch O (U.indicator (1 : X → B)) := .ite t 1

variable [IsAdicComplete I B] [Fintype ι] (d : IsDist .univ m)
include d

theorem adic_steps (h : IsCont I f) {g : ι → X → B} (k : ∀ i, IsCont I (g i)) {c : ι → B} {e : ℕ} (s : ∀ x, f x - ∑ i, c i * g i x ∈ I ^ e) :
    adic I m f - ∑ i, c i * adic I m (g i) ∈ I ^ e := by
  have a (i) (_ : i ∈ Finset.univ) := (k i).const_mul (c i)
  simpa only [adic_sub d h (.sum a), adic_sum d a, adic_const_mul d (k _)] using adic_mem_pow d (h.sub (.sum a)) s

theorem adic_prod (d' : IsDist .univ n) {f : ι → X → B} {g : ι → Y → B} (h : ∀ i, IsCont I (f i)) (k : ∀ i, IsCont I (g i)) (c : B) :
    (adic I m fun x => adic I n fun y => ∑ i, c * f i x * g i y) = c * ∑ i, adic I m (f i) * adic I n (g i) := by
  have this (x) := adic_sum d' (s := .univ) fun i _ => (k i).const_mul (c * f i x)
  simp only [this, adic_const_mul d' (k _)]
  rw [adic_sum d fun i _ => ((h i).const_mul c).mul_const _, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [adic_mul_const d ((h i).const_mul c), adic_const_mul d (h i), mul_assoc]

section
variable (s : ∀ e, IsLocallyConstant (Ideal.Quotient.mk (I ^ e) ∘ χ))
include s

theorem dist_dens : IsDist .univ fun U : Set X => adic I m fun x => χ x * U.indicator 1 x := fun U V t u k => by
  simp only [Set.indicator_union_of_disjoint k, mul_add]
  exact adic_add d ((IsCont.of_isSchwartz (isSchwartz_indicator t)).mul_left s) ((IsCont.of_isSchwartz (isSchwartz_indicator u)).mul_left s)

theorem adic_dens (d' : IsDist .univ m') (eq : ∀ U, IsTest .univ U → m' U = adic I m fun x => χ x * U.indicator 1 x) (h : IsCont I f) :
    adic I m' f = adic I m fun x => χ x * f x := LocalMeasure.eq_of_sub I fun e => by
  refine h.induction e (P := fun f => adic I m' f - adic I m (fun x => χ x * f x) ∈ I ^ e)
    (fun g c k => sub_mem (adic_mem_pow d' c k) (adic_mem_pow d (c.mul_left s) fun x => Ideal.mul_mem_left _ _ (k x))) (fun f g a b u v => ?_) fun U b t => ?_
  · simp only [mul_add, adic_add d' a b, adic_add d (a.mul_left s) (b.mul_left s), add_sub_add_comm]
    exact add_mem u v
  · rw [adic_ite d' t, eq U t.univ, ← adic_mul_const d ((IsCont.of_isSchwartz (isSchwartz_indicator t)).mul_left s)]
    simp [Set.indicator_apply]
end

omit d in
theorem exists_dens [CommGroup X] [IsTopologicalGroup X] [CompactSpace X] {p : ℕ} [Fact p.Prime] [IsCentre p X] (hI : (p : B) ∈ I) (j : ArtinSoluble.L.Loc.Z2 p →+* B)
    (u : IsUnitDist m) {χ : X →* B} (s : ∀ e, IsLocallyConstant (Ideal.Quotient.mk (I ^ e) ∘ χ)) :
    ∃ κ, IsUnitDist κ ∧ (∀ U, ¬ IsClopen U → κ U = 0) ∧ ∀ f, IsCont I f → adic I κ f = adic I m fun x => χ x * f x := by
  obtain ⟨κ, z, e⟩ : ∃ κ : Set X → B, (∀ U, ¬ IsClopen U → κ U = 0) ∧ ∀ U, IsTest .univ U → κ U = adic I m fun x => χ x * U.indicator 1 x :=
    ⟨fun U => if IsClopen U then adic I m fun x => χ x * U.indicator 1 x else 0, fun _ k => if_neg k, fun _ t => if_pos ⟨t.1.isClosed, t.2⟩⟩
  have d : IsDist .univ κ := fun U V a b k => by
    rw [e U a, e V b, e _ ⟨a.1.union b.1, a.2.union b.2, Set.subset_univ _⟩]; exact dist_dens u.dist s U V a b k
  refine ⟨κ, isUnitDist_of_tame hI j d fun θ c _ => ?_, z, fun f => adic_dens u.dist s d e⟩
  have k : IsSch .univ fun z => j (θ z) := LocalMeasure.isSch_of_isLocallyConstant (c.comp fun x => j x.1)
  rw [← adic_eq_integ (I := I) d k, adic_dens u.dist s d e (.of_isSchwartz k)]
  exact u.isUnit_adic (χ := χ * j.toMonoidHom.comp ((Units.coeHom _).comp θ)) ((IsCont.of_isSchwartz k).mul_left s)

end ArtinAllFields.EF.Op.ConstantTermRatio.OneFunction
