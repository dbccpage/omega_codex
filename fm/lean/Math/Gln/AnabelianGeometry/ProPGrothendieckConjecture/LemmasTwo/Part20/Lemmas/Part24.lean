import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.AbelianCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.FreeActionCyclic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.PowerSeriesEvaluation

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology ProPGrothendieck.IR Multiplicative MvPowerSeries AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V]
def k4c (a b : ℤ_[p]) (l m : V →* Multiplicative ℤ_[p]) : V →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun y => ofAdd (a * (l y).toAdd - b * (m y).toAdd)) fun u v => by
  rw [← ofAdd_add]
  congr 1
  simp only [map_mul, toAdd_mul]
  ring
theorem continuous_linearCombination_padic_hom (a b : ℤ_[p]) {l m : V →* Multiplicative ℤ_[p]} (cl : Continuous l) (cm : Continuous m) : Continuous (k4c a b l m) :=
  continuous_ofAdd.comp ((continuous_const.mul (continuous_toAdd.comp cl)).sub (continuous_const.mul (continuous_toAdd.comp cm)))
variable {h : ℕ} [IsTopologicalGroup V]
def wallOfElement (χ : V →* SurfacePowerSeriesRing p h) (z : V) : Set V := {y | ∃ (n : ℕ) (t : Cyc z), n ≠ 0 ∧ χ y ^ n = χ t}
theorem self_mem_wallOfElement (χ : V →* SurfacePowerSeriesRing p h) (z : V) : z ∈ wallOfElement χ z := ⟨1, ⟨z, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers z)⟩, one_ne_zero, pow_one _⟩
theorem padic_hom_eq_one_of_mem_procyclic {f : V →* Multiplicative ℤ_[p]} (c : Continuous f) {z t : V} (m : t ∈ Cyc z) (e : f z = 1) : f t = 1 :=
  Subgroup.topologicalClosure_minimal _ (t := f.ker) (Subgroup.zpowers_le.2 e) (isClosed_eq c continuous_const) m
omit [IsTopologicalGroup V] in
theorem padic_hom_dependent_of_common_kernel {z y : V} (H : ∀ f : V →* Multiplicative ℤ_[p], Continuous f → f z = 1 → f y = 1) {l m : V →* Multiplicative ℤ_[p]} (cl : Continuous l) (cm : Continuous m) :
    (l y).toAdd * (m z).toAdd = (l z).toAdd * (m y).toAdd := by
  have := congrArg toAdd (H (k4c (m z).toAdd (l z).toAdd l m) (continuous_linearCombination_padic_hom _ _ cl cm) (congrArg ofAdd (by ring)))
  have e : (m z).toAdd * (l y).toAdd - (l z).toAdd * (m y).toAdd = 0 := this
  linear_combination e
variable {x : Fin h ⊕ Fin h → V} {χ : V →* SurfacePowerSeriesRing p h}
section
variable (u : VirtuallySolubleAction.IsUniversalCharacterBasis x χ)
include u
theorem padic_hom_eq_of_character_eq {a b : V} (e : χ a = χ b) (f : V →* Multiplicative ℤ_[p]) (c : Continuous f) : f a = f b := by
  obtain ⟨E, hE⟩ := VirtuallySolubleAction.exists_evaluation_universalCharacter u
  have : (f (a * b⁻¹)).toAdd = 0 := PadicInt.ext_of_toZModPow.1 fun n => by
    obtain ⟨ψ, s1, -, s2⟩ := CurveFamilyReduction.exists_locallyConstant_character_pow_eq_one (k := ℂ_[p]) f c n
    have k := (hE ((Units.coeHom _).comp ψ) (s1.comp Units.val).continuous).2
    have q : ψ a = ψ b := Units.ext ((k a).symm.trans ((congrArg _ e).trans (k b)))
    simpa using s2 (a * b⁻¹) 1 (by simp [q])
  exact mul_inv_eq_one.1 (by rw [← map_inv, ← map_mul]; exact toAdd_eq_zero.1 this)
theorem padic_hom_eq_one_of_mem_wallOfElement {z y : V} (m : y ∈ wallOfElement χ z) (f : V →* Multiplicative ℤ_[p]) (c : Continuous f) (e : f z = 1) : f y = 1 := by
  obtain ⟨n, t, n0, q⟩ := m
  have a := padic_hom_eq_of_character_eq u (a := y ^ n) (b := t) (by rw [map_pow]; exact q) f c
  rw [padic_hom_eq_one_of_mem_procyclic c t.2 e, map_pow] at a
  have : (n : ℤ_[p]) * (f y).toAdd = 0 := by simpa [toAdd_pow, nsmul_eq_mul] using congrArg toAdd a
  exact toAdd_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 n0))
theorem padic_hom_eq_one_iff_of_mem_wallOfElement {z y : V} (m : y ∈ wallOfElement χ z) {g : V →* Multiplicative ℤ_[p]} (cg : Continuous g) (n : g y ≠ 1) (f : V →* Multiplicative ℤ_[p]) (c : Continuous f) : f z = 1 ↔ f y = 1 :=
  ⟨padic_hom_eq_one_of_mem_wallOfElement u m f c, fun e => by
    have := padic_hom_dependent_of_common_kernel (padic_hom_eq_one_of_mem_wallOfElement u m) cg c
    rw [e, toAdd_one, mul_zero] at this
    exact toAdd_eq_zero.1 ((mul_eq_zero.1 this).resolve_left fun o => n (toAdd_eq_zero.1 o))⟩
end
variable [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (hV : ProP p V) (sf : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) (cχ : Continuous χ)
include hV sf
section
include cχ
theorem character_eq_of_forall_padic_hom_eq {a b : V} (H : ∀ f : V →* Multiplicative ℤ_[p], Continuous f → f a = f b) : χ a = χ b := by
  obtain ⟨l, l1, -, -, -, l4⟩ := SurfaceGroupOuterActions.A.padicCharacterCoordinates_holds p V h _ _ hV sf
  have e : χ (a * b⁻¹) = 1 := l4 χ.ker (isClosed_eq cχ continuous_const) (fun a b => by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, mul_right_comm (χ a), mul_assoc, ← map_mul, ← map_mul, ← map_mul]; simp) (a * b⁻¹) (.inl fun i => by rw [map_mul, map_inv, H _ (l1 i).1]; simp)
  calc χ a = χ (a * b⁻¹ * b) := by rw [inv_mul_cancel_right]
    _ = χ b := by rw [map_mul, e, one_mul]
theorem exists_padic_hom_ne_one_of_character_ne_one {z : V} (n : χ z ≠ 1) : ∃ f : V →* Multiplicative ℤ_[p], Continuous f ∧ f z ≠ 1 := by
  by_contra! H
  exact n ((character_eq_of_forall_padic_hom_eq hV sf cχ fun f c => (H f c).trans (map_one f).symm).trans (map_one χ))
end
theorem exists_mem_procyclic_padic_power (z : V) (c : ℤ_[p]) : ∃ t ∈ Cyc z, ∀ f : V →* Multiplicative ℤ_[p], Continuous f → (f t).toAdd = c * (f z).toAdd := by
  obtain ⟨l, l1, -, l3, -, -⟩ := SurfaceGroupOuterActions.A.padicCharacterCoordinates_holds p V h _ _ hV sf
  let π : V → (Fin h ⊕ Fin h → ℤ_[p]) := fun y i => (l i y).toAdd
  have cπ : Continuous π := continuous_pi fun i => continuous_toAdd.comp (l1 i).1
  have cl : IsClosed (π '' (Cyc z : Set V)) := ((Subgroup.isClosed_topologicalClosure _).isCompact.image cπ).isClosed
  have d : IsClosed {c : ℤ_[p] | c • π z ∈ π '' (Cyc z : Set V)} := cl.preimage (continuous_id.smul continuous_const)
  obtain ⟨t, ht, e⟩ : c • π z ∈ π '' (Cyc z : Set V) := d.closure_subset_iff.2 (by
    rintro _ ⟨n, rfl⟩
    exact ⟨z ^ n, Subgroup.le_topologicalClosure _ (Subgroup.zpow_mem_zpowers z n), funext fun i => by simp [π, map_zpow, toAdd_zpow, zsmul_eq_mul]⟩) (PadicInt.denseRange_intCast c)
  refine ⟨t, ht, fun f cf => ?_⟩
  rw [l3 f cf t, l3 f cf z, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [show (l i t).toAdd = c * (l i z).toAdd from congrFun e i, mul_assoc]
variable (u : VirtuallySolubleAction.IsUniversalCharacterBasis x χ)
include u
theorem wallOfElement_cut_out_by_padic_homs {z : V} (n : χ z ≠ 1) : VirtuallySolubleAction.IsCutOutByPadicHoms p (wallOfElement χ z) := fun y hy => by
  obtain ⟨g, cg, gz⟩ := exists_padic_hom_ne_one_of_character_ne_one hV sf u.2.2.2.1 n
  by_contra! H
  have D : ∀ l : V →* Multiplicative ℤ_[p], Continuous l → (g z).toAdd * (l y).toAdd = (l z).toAdd * (g y).toAdd := fun l cl => by
    by_contra o
    obtain ⟨b, hb, nb⟩ := H (k4c (g z).toAdd (l z).toAdd l g) (continuous_linearCombination_padic_hom _ _ cl cg) fun e => o (sub_eq_zero.1 (congrArg toAdd e))
    exact nb (padic_hom_eq_one_of_mem_wallOfElement u hb _ (continuous_linearCombination_padic_hom _ _ cl cg) (congrArg ofAdd (by ring)))
  have b0 : (g z).toAdd ≠ 0 := fun o => gz (toAdd_eq_zero.1 o)
  obtain ⟨t, ht, e⟩ := exists_mem_procyclic_padic_power hV sf z (((PadicInt.unitCoeff b0)⁻¹ : ℤ_[p]ˣ) * (g y).toAdd)
  refine hy ⟨p ^ (g z).toAdd.valuation, ⟨t, ht⟩, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, ?_⟩
  rw [← map_pow]
  refine character_eq_of_forall_padic_hom_eq hV sf u.2.2.2.1 fun l cl => toAdd.injective ?_
  rw [e l cl, map_pow, toAdd_pow, nsmul_eq_mul, mul_assoc, Units.eq_inv_mul_iff_mul_eq, Nat.cast_pow, ← mul_assoc, ← PadicInt.unitCoeff_spec b0, D l cl, mul_comm]
theorem padic_hom_dependent_of_mem_wallOfElement {t y₁ y₂ : V} (n : χ t ≠ 1) (m₁ : y₁ ∈ wallOfElement χ t) (m₂ : y₂ ∈ wallOfElement χ t) {l m : V →* Multiplicative ℤ_[p]} (cl : Continuous l) (cm : Continuous m) :
    (l y₁).toAdd * (m y₂).toAdd = (l y₂).toAdd * (m y₁).toAdd := by
  obtain ⟨f, cf, ft⟩ := exists_padic_hom_ne_one_of_character_ne_one hV sf u.2.2.2.1 n
  have a₁ := padic_hom_dependent_of_common_kernel (padic_hom_eq_one_of_mem_wallOfElement u m₁) cl cf
  have a₂ := padic_hom_dependent_of_common_kernel (padic_hom_eq_one_of_mem_wallOfElement u m₂) cl cf
  have b₁ := padic_hom_dependent_of_common_kernel (padic_hom_eq_one_of_mem_wallOfElement u m₁) cm cf
  have b₂ := padic_hom_dependent_of_common_kernel (padic_hom_eq_one_of_mem_wallOfElement u m₂) cm cf
  refine mul_left_cancel₀ (pow_ne_zero 2 fun o => ft (toAdd_eq_zero.1 o)) ?_
  linear_combination ((m y₂).toAdd * (f t).toAdd) * a₁ + ((l t).toAdd * (f y₁).toAdd) * b₂ - ((m y₁).toAdd * (f t).toAdd) * a₂ - ((l t).toAdd * (f y₂).toAdd) * b₁
omit hV sf [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [IsTopologicalGroup V] in
theorem exists_ringHom_character_comp (c' : V →* V) (k : Continuous c') : ∃ σ : SurfacePowerSeriesRing p h →+* SurfacePowerSeriesRing p h, Continuous σ ∧ ∀ y, σ (χ y) = χ (c' y) := by
  have c0 : ∀ y, constantCoeff (χ y) = 1 := VirtuallySolubleAction.mem_closed_subgroup_of_generators_mem₄ u ((constantCoeff (σ := Fin h ⊕ Fin h) (R := ℤ_[p])).toMonoidHom.comp χ).ker
    (isClosed_eq ((WithPiTopology.continuous_constantCoeff ℤ_[p]).comp u.2.2.2.1) continuous_const) fun i => by simp [MonoidHom.mem_ker, u.2.2.2.2.1]
  obtain ⟨σ, s1, s2⟩ := exists_continuous_eval_mvPowerSeries (fun i => χ (c' (x i)) - 1) fun i => by simp [c0]
  exact ⟨σ, s1, VirtuallySolubleAction.mem_closed_subgroup_of_generators_mem₄ u ((σ.toMonoidHom.comp χ).eqLocus (χ.comp c')) (isClosed_eq (s1.comp u.2.2.2.1) (u.2.2.2.1.comp k)) fun i => by
    show σ (χ (x i)) = χ (c' (x i))
    rw [u.2.2.2.2.1, map_add, map_one, s2]; ring⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
