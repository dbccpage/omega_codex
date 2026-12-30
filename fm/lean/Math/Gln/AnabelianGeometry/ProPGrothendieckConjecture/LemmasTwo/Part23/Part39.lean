import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part38
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ShapiroIsomorphism

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SenTheoryCharts (galois_smul_zC)
open ProPGrothendieck.SurfaceActionWeightCriterion (isometry_zC)
section
variable {p : ℕ} [Fact p.Prime]
theorem padicAbsGaloisGroup_smul_add₂ (s : padicAbsGaloisGroup p) (x y : ℂ_[p]) : s • (x + y) = s • x + s • y := smul_add _ _ _
theorem padicAbsGaloisGroup_smul_sub₂ (s : padicAbsGaloisGroup p) (x y : ℂ_[p]) : s • (x - y) = s • x - s • y := smul_sub _ _ _
theorem padicAbsGaloisGroup_smul_mul (s : padicAbsGaloisGroup p) (x y : ℂ_[p]) : s • (x * y) = s • x * s • y := smul_mul' _ _ _
theorem padicAbsGaloisGroup_mul_smul (s t : padicAbsGaloisGroup p) (x : ℂ_[p]) : (s * t) • x = s • t • x := mul_smul _ _ _
theorem padicAbsGaloisGroup_one_smul (x : ℂ_[p]) : (1 : padicAbsGaloisGroup p) • x = x := one_smul _ _
theorem galois_smul_inv_smul_padicComplex (s : padicAbsGaloisGroup p) (x : ℂ_[p]) : s • s⁻¹ • x = x := smul_inv_smul _ _
theorem padicAbsGaloisGroup_smul_sum {ι : Type} (s : padicAbsGaloisGroup p) (S : Finset ι) (f : ι → ℂ_[p]) : s • ∑ i ∈ S, f i = ∑ i ∈ S, s • f i := Finset.smul_sum
def twistedGaloisAction₂ (s : padicAbsGaloisGroup p) : ℂ_[p] →ₗ[ℚ_[p]] ℂ_[p] where
  toFun x := zC p (padicCyclotomicChar s : ℤ_[p]ˣ) * s • x
  map_add' x y := by rw [padicAbsGaloisGroup_smul_add₂, mul_add]
  map_smul' q x := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, padicAbsGaloisGroup_smul_mul, padicAbsGalois_smul_algebraMap]
    ring
theorem twistedGaloisAction_mul (s t : padicAbsGaloisGroup p) : twistedGaloisAction₂ (s * t) = twistedGaloisAction₂ s ∘ₗ twistedGaloisAction₂ t := LinearMap.ext fun x => by
  change zC p (padicCyclotomicChar (s * t) : ℤ_[p]ˣ) * (s * t) • x = zC p (padicCyclotomicChar s : ℤ_[p]ˣ) * s • (zC p (padicCyclotomicChar t : ℤ_[p]ˣ) * t • x)
  rw [padicAbsGaloisGroup_smul_mul, galois_smul_zC, padicAbsGaloisGroup_mul_smul, map_mul, Units.val_mul, map_mul]
  ring
theorem twistedGaloisAction_one : twistedGaloisAction₂ (1 : padicAbsGaloisGroup p) = LinearMap.id := LinearMap.ext fun x => by
  change zC p (padicCyclotomicChar (1 : padicAbsGaloisGroup p) : ℤ_[p]ˣ) * (1 : padicAbsGaloisGroup p) • x = x
  rw [map_one, Units.val_one, map_one, one_mul, padicAbsGaloisGroup_one_smul]
theorem cocycle_in_coordinates {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {r : E →* padicAbsGaloisGroup p} {c : E → ℂ_[p]} (rc : Continuous r) (cc : Continuous c)
    (c1 : ∀ e, r e = 1 → c e = 0) (cz : ∀ e e', c (e * e') = c e + zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) * r e • c e') (fd : FiniteDimensional ℚ_[p] (Submodule.span ℚ_[p] (Set.range c))) :
    ∃ (d : ℕ) (m : E →* Matrix (Fin d) (Fin d) ℚ_[p]) (k : E → Fin d → ℚ_[p]) (a : Fin d → ℂ_[p]), Continuous m ∧ (∀ e, r e = 1 → m e = 1) ∧ Continuous k ∧ (∀ e, r e = 1 → k e = 0) ∧
      (∀ e e', k (e * e') = k e ᵥ* m e' + k e') ∧ (∀ e, bc (m e) *ᵥ (fun i => r e • a i) = (zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ))⁻¹ • a) ∧ ∀ e, ∑ i, algebraMap ℚ_[p] ℂ_[p] (k e i) * r e • a i = r e • c e⁻¹ := by
  classical
  obtain ⟨V, hV⟩ : ∃ V, V = Submodule.span ℚ_[p] (Set.range c) := ⟨_, rfl⟩
  rw [← hV] at fd
  have cV : ∀ e, c e ∈ V := fun e => hV ▸ Submodule.subset_span ⟨e, rfl⟩
  have st : ∀ e, ∀ x ∈ V, twistedGaloisAction₂ (r e) x ∈ V := fun e => by
    have : V ≤ V.comap (twistedGaloisAction₂ (r e)) := by
      conv_lhs => rw [hV]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨e', rfl⟩
      change twistedGaloisAction₂ (r e) (c e') ∈ V
      rw [show twistedGaloisAction₂ (r e) (c e') = c (e * e') - c e by rw [cz]; exact (add_sub_cancel_left _ _).symm]
      exact sub_mem (cV _) (cV _)
    exact this
  let g : E → V →ₗ[ℚ_[p]] V := fun e => (twistedGaloisAction₂ (r e)).restrict (st e)
  have gm : ∀ e e', g (e * e') = g e ∘ₗ g e' := fun e e' => LinearMap.ext fun x => Subtype.ext (by
    change twistedGaloisAction₂ (r (e * e')) x.1 = twistedGaloisAction₂ (r e) (twistedGaloisAction₂ (r e') x.1)
    rw [map_mul, twistedGaloisAction_mul]
    rfl)
  have g1 : ∀ e, r e = 1 → g e = LinearMap.id := fun e h => LinearMap.ext fun x => Subtype.ext (by
    change twistedGaloisAction₂ (r e) x.1 = x.1
    rw [h, twistedGaloisAction_one]
    rfl)
  let b := Module.finBasis ℚ_[p] V
  let m : E →* Matrix (Fin (Module.finrank ℚ_[p] V)) (Fin (Module.finrank ℚ_[p] V)) ℚ_[p] :=
    { toFun := fun e => (LinearMap.toMatrix b b (g e⁻¹))ᵀ
      map_one' := by rw [inv_one, g1 1 (map_one r), LinearMap.toMatrix_id, transpose_one]
      map_mul' := fun e e' => by rw [_root_.mul_inv_rev, gm, LinearMap.toMatrix_comp b b b, transpose_mul] }
  have me : ∀ e i j, m e i j = b.repr (g e⁻¹ (b i)) j := fun e i j => LinearMap.toMatrix_apply _ _ _ _ _
  let k : E → Fin (Module.finrank ℚ_[p] V) → ℚ_[p] := fun e => b.repr ⟨c e⁻¹, cV _⟩
  let a : Fin (Module.finrank ℚ_[p] V) → ℂ_[p] := fun i => (b i).1
  have ri : ∀ e, r e = 1 → r e⁻¹ = 1 := fun e h => by rw [map_inv, h, inv_one]
  have cg : ∀ x : V, Continuous fun e : E => g e⁻¹ x := fun x => Continuous.subtype_mk
    ((isometry_zC.continuous.comp (padicCyclotomicChar_cont.comp (rc.comp continuous_inv))).mul ((continuous_padicAbsGalois_orbit x.1).comp (rc.comp continuous_inv))) _
  have cb : ∀ j, Continuous (b.coord j) := fun j => LinearMap.continuous_of_finiteDimensional _
  have co : ∀ y : V, ∑ j, algebraMap ℚ_[p] ℂ_[p] (b.repr y j) * a j = y.1 := fun y => by
    conv_rhs => rw [← b.sum_repr y]
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).symm
  have sco : ∀ (s : padicAbsGaloisGroup p) (y : V), ∑ j, algebraMap ℚ_[p] ℂ_[p] (b.repr y j) * s • a j = s • y.1 := fun s y => by
    rw [← co y, padicAbsGaloisGroup_smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [padicAbsGaloisGroup_smul_mul, padicAbsGalois_smul_algebraMap]
  refine ⟨_, m, k, a, continuous_pi fun i => continuous_pi fun j => ((cb j).comp (cg (b i))).congr fun e => (me e i j).symm, fun e h => ?_,
    continuous_pi fun j => (cb j).comp (Continuous.subtype_mk (cc.comp continuous_inv) _), fun e h => ?_, fun e e' => ?_, fun e => ?_, fun e => sco _ _⟩
  · change (LinearMap.toMatrix b b (g e⁻¹))ᵀ = 1
    rw [g1 _ (ri e h), LinearMap.toMatrix_id, transpose_one]
  · change ⇑(b.repr ⟨c e⁻¹, cV _⟩) = 0
    rw [show (⟨c e⁻¹, cV _⟩ : V) = 0 from Subtype.ext (c1 _ (ri e h)), map_zero]
    rfl
  · change ⇑(b.repr ⟨c (e * e')⁻¹, cV _⟩) = ⇑(b.repr ⟨c e⁻¹, cV _⟩) ᵥ* (LinearMap.toMatrix b b (g e'⁻¹))ᵀ + ⇑(b.repr ⟨c e'⁻¹, cV _⟩)
    rw [show (⟨c (e * e')⁻¹, cV _⟩ : V) = g e'⁻¹ ⟨c e⁻¹, cV _⟩ + ⟨c e'⁻¹, cV _⟩ from Subtype.ext (by
      change c (e * e')⁻¹ = twistedGaloisAction₂ (r e'⁻¹) (c e⁻¹) + c e'⁻¹
      rw [_root_.mul_inv_rev, cz, add_comm]
      rfl), map_add, Finsupp.coe_add, vecMul_transpose, LinearMap.toMatrix_mulVec_repr]
  · funext i
    change ∑ j, algebraMap ℚ_[p] ℂ_[p] (m e i j) * r e • a j = (zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ))⁻¹ * a i
    simp only [me]
    rw [sco]
    change r e • (zC p (padicCyclotomicChar (r e⁻¹) : ℤ_[p]ˣ) * r e⁻¹ • a i) = _
    rw [padicAbsGaloisGroup_smul_mul, galois_smul_zC, map_inv, galois_smul_inv_smul_padicComplex, map_inv]
    congr 1
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
end
end ProPGrothendieck.MotivicMarkedExtensions.W
