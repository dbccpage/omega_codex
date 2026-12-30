import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Slices.Flows
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Slice

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Polynomial Hurwitz Slices

variable {k A B : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] {g n : ℕ} {G : Type} [Group G]
  [Fintype G]

variable (k) in
def Slices.flows (W : Cover G n A) : Submodule A (Derivation k A A × A[X]) where
  carrier := {v | IsFlow W v.1 v.2}
  zero_mem' := by
    simpa [IsFlow] using lifts_sum (k := k) (W := W) (ι := Empty) (D := 0) (p := 0) nofun (.id A) 0
      (δ := (0 : Derivation k A A).toLinearMap.toAddMonoidHom) (by simp)
  add_mem' {v v'} h h' := by
    simpa [IsFlow] using lifts_sum (W := W) (D := ![v.1, v'.1]) (p := ![v.2, v'.2]) (Fin.forall_fin_two.2 ⟨h, h'⟩) (.id A) 1
      (δ := (v.1 + v'.1).toLinearMap.toAddMonoidHom) (by simp)
  smul_mem' a v h := by
    simpa [IsFlow] using IsFlow.lifts h (.id A) a (δ := (a • v.1).toLinearMap.toAddMonoidHom) (by simp)

variable (k) in
def Slices.vertical (W : Cover G n A) : Submodule A (Derivation k A A) where
  carrier := {D | ∃ p, (D, p) ∈ flows k W ∧ IsVertical W p}
  zero_mem' := ⟨0, zero_mem _, fun _ _ => by simp⟩
  add_mem' := fun ⟨p, h, e⟩ ⟨p', h', e'⟩ => ⟨p + p', by simpa using (flows k W).add_mem h h', fun q hq => by simp [e q hq, e' q hq]⟩
  smul_mem' a _ := fun ⟨p, h, e⟩ => ⟨a • p, by simpa using (flows k W).smul_mem a h, fun q hq => by simp [e q hq]⟩

omit [Algebra k B] in
theorem Slices.map_mem_vertical [CharZero k] {k' : Type} [Field k'] [Algebra k' B] {W : Cover G n A} {Δ : A[X]}
    (hW : W.IsStable g Δ) {D : Derivation k A A} (h : D ∈ vertical k W) (φ : A →+* B) {D' : Derivation k' B B}
    (e : ∀ a, D' (φ a) = φ (D a)) : D' ∈ vertical k' (W.map φ) :=
  letI := ratAlgebra k A
  h.elim fun _ h => ⟨_, IsFlow.map h.1 φ e, h.2.map hW φ⟩

namespace Chart
variable (U : Chart k g G n)

structure Transversal where
  A : Type
  [commRing : CommRing A]
  [isDomain : IsDomain A]
  [algebra : Algebra k A]
  centre : A →ₐ[k] k
  restrict : U.A →ₐ[k] A
  centre_restrict : centre.comp restrict = U.centre
  coordinate : Fin (3 * g - 3) → A
  etale : IsCoordinates k coordinate
  node : Fin U.nodes ↪ Fin (3 * g - 3)
  coordinate_node : ∀ e, coordinate (node e) = restrict (U.parameter e)
  frame : Fin (3 * g - 3) → Series G n A
  frame_mem : ∀ i, frame i ∈ (U.fibre restrict).quadratic
  kodairaSpencer : ∀ i, ∃ (δ : Derivation k A A) (p : A[X]), IsFlow (U.fibre restrict) δ p ∧ ∀ j,
    δ (coordinate j) = (if i = j then if ∃ e, node e = i then coordinate i else 1 else 0) ∧
    pairing p (frame j) = if i = j then (Fintype.card G : A) else 0

attribute [instance] Transversal.commRing Transversal.isDomain Transversal.algebra

variable [CharZero k]

variable {U} in
abbrev Transversal.slice (T : U.Transversal) : Slice k g G where
  __ := T
  n := n
  chart := U
  smooth := T.etale.smooth
  span_frame := by
    let := ratAlgebra k T.A
    choose δ p _ h using T.kodairaSpencer
    have hG : IsUnit (Fintype.card G : T.A) := isUnit_natCast k Fintype.card_ne_zero
    refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 T.frame_mem)) fun q hq => ?_
    rw [← Submodule.smul_mem_iff_of_isUnit _ hG,
      smul_eq_sum (U.isStable_fibre_map _) T.frame_mem hG.ne_zero (fun i j => (h i j).2) hq]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem nonempty_transversal [IsAlgClosed k] : Nonempty U.Transversal := by
  obtain ⟨ι, node, hι, h⟩ := U.exists_moduli
  obtain ⟨a, f, ha, hf, hd⟩ := exists_dual U.isStable U.centre _ h
  obtain ⟨N, ψ, _, hu, hc, hψ⟩ := U.isCoordinates_coordinate.exists_isDomain (isCoordinates_X k (Fin (3 * g - 3))) U.centre
    (MvPolynomial.aeval fun i => U.centre (U.coordinate (ι i)))
    (z := Function.extend ι .X fun l => algebraMap k _ (U.centre (U.coordinate l))) (a := a) (fun l => by
      obtain ⟨i, rfl⟩ | hl := em (∃ i, ι i = l)
      · simp [ι.injective.extend_apply]
      · simp [Function.extend_apply' _ _ _ hl]) (by simp [ha])
  obtain ⟨b, hb⟩ := hu.exists_left_inv
  have hx : IsCoordinates k fun i => ψ (U.coordinate (ι i)) := by
    simpa only [hψ, ι.injective.extend_apply] using (isCoordinates_X k _).comp N.etale
  refine ⟨⟨N.B, N.point, ψ, hc, _, hx, node, fun e => by rw [hι]; rfl,
    fun j => (Fintype.card G * b) • Series.map (ψ : U.A →+* N.B) (f j),
    fun j => Submodule.smul_mem _ _ (map_mem_quadratic _ (hf j)), fun i => ?_⟩⟩
  obtain ⟨δ, hδ⟩ := hx.exists_derivation fun j => if i = j then ψ (U.logFactor (ι i)) else 0
  refine ⟨δ, _, U.isFlow_fibre ψ (Pi.single (ι i) 1) fun l => ?_, fun j => ⟨?_, ?_⟩⟩
  · obtain ⟨j, rfl⟩ | hl := em (∃ i, ι i = l)
    · obtain rfl | hj := eq_or_ne i j <;> simp [*, -hψ]
    · rw [hψ, Function.extend_apply' _ _ _ hl, AlgHom.commutes, δ.map_algebraMap,
        Pi.single_eq_of_ne' (not_exists.1 hl i), zero_mul]
  · rw [hδ]
    congr 1
    simp only [← ι.injective.eq_iff, hι]
    obtain _ | _ | e := ι i <;> simp [logFactor, coordinate]
  · rw [Fintype.sum_single_smul, one_smul, map_smul, pairing_map, hd]
    split_ifs <;> simp [mul_assoc, hb]

end Chart

namespace Slice
variable (S : Slice k g G)

theorem isCoordinates_coordinate : IsCoordinates k S.coordinate := S.etale

def logFactor (i : Fin (3 * g - 3)) : S.A := if ∃ e, S.node e = i then S.coordinate i else 1

theorem prod_logFactor : ∏ i, S.logFactor i = S.boundary :=
  .symm <| Fintype.prod_of_injective _ S.node.injective (fun e => S.coordinate (S.node e)) S.logFactor
    (by simp +contextual [logFactor]) (by simp [logFactor])

theorem map_logFactor_ne_zero {t : S.A →ₐ[k] B} (h : t S.boundary ≠ 0) (i) : t (S.logFactor i) ≠ 0 := fun e =>
  h (by rw [← prod_logFactor, map_prod, Finset.prod_eq_zero (Finset.mem_univ i) e])

theorem restrict_chart_boundary : S.restrict S.chart.boundary = S.boundary := by
  simp [Chart.boundary, boundary, S.coordinate_node]

theorem boundary_ne_zero : S.boundary ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => S.isCoordinates_coordinate.algebraicIndependent.ne_zero _

theorem fibre_eq_chart_fibre (t : S.A →ₐ[k] B) : S.fibre t = S.chart.fibre (t.comp S.restrict) := Cover.map_map ..

def flow (i : Fin (3 * g - 3)) : Derivation k S.A S.A := (S.kodairaSpencer i).choose

def flowPolynomial (i : Fin (3 * g - 3)) : S.A[X] := (S.kodairaSpencer i).choose_spec.choose

theorem isFlow (i) : IsFlow S.cover (S.flow i) (S.flowPolynomial i) := (S.kodairaSpencer i).choose_spec.choose_spec.1

theorem flow_coordinate (i j) : S.flow i (S.coordinate j) = if i = j then S.logFactor i else 0 :=
  ((S.kodairaSpencer i).choose_spec.choose_spec.2 j).1

theorem pairing_frame (i j) : pairing (S.flowPolynomial i) (S.frame j) = if i = j then (Fintype.card G : S.A) else 0 :=
  ((S.kodairaSpencer i).choose_spec.choose_spec.2 j).2

theorem map_frame_mem_quadratic (t : S.A →ₐ[k] B) (i) : Series.map (t : S.A →+* B) (S.frame i) ∈ (S.fibre t).quadratic :=
  map_mem_quadratic _ (S.span_frame.le (Submodule.subset_span ⟨i, rfl⟩))

theorem pairing_sum_frame (t : S.A →ₐ[k] B) (c : Fin (3 * g - 3) → B) (j) :
    pairing (∑ i, c i • (S.flowPolynomial i).map (t : S.A →+* B)) (Series.map (t : S.A →+* B) (S.frame j)) =
      Fintype.card G * c j := by
  simp [pairing_frame, apply_ite t, mul_comm]

theorem tangent_eq_sum {t : S.A →ₐ[k] B} {δ : S.A →+ B} (hδ : IsTangent t δ) {c : Fin (3 * g - 3) → B}
    (h : ∀ i, δ (S.coordinate i) = c i * t (S.logFactor i)) (a) : δ a = ∑ i, c i * t (S.flow i a) :=
  S.isCoordinates_coordinate.eq_sum hδ c S.flow (by simp [h, flow_coordinate, apply_ite t]) a

variable [CharZero k]

theorem isSmooth_fibre {R : Type} [CommRing R] [Nontrivial R] [Algebra k R] (t : S.A →ₐ[k] R) :
    (S.fibre t).IsSmooth g ↔ IsUnit (t S.boundary) := by
  rw [fibre_eq_chart_fibre, Chart.isSmooth_fibre_iff, ← restrict_chart_boundary]; rfl

theorem eq_zero_of_lifts {K : Type} [Field K] [Algebra k K] (t : S.A →ₐ[k] K) (δ : S.A →ₗ[k] K)
    (hδ : ∀ a b, δ (a * b) = δ a * t b + t a * δ b) {ξ : Series G S.n K} (hξ : ξ ∈ degreeLE G S.n K 2)
    (h : S.cover.Lifts (t : S.A →+* K) δ.toAddMonoidHom ξ) : δ = 0 := by
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hT : IsTangent t δ.toAddMonoidHom := ⟨hδ, tangent_algebraMap (t := t) hδ⟩
  have hW := (S.fibre_eq_chart_fibre t ▸ S.chart.isStable_fibre_map (t.comp S.restrict)).toIsAdmissible
  obtain ⟨p, hv, hp⟩ := exists_isVertical hW hξ h
  obtain ⟨c, hc⟩ := S.chart.exists_dvd_sub_sum (t.comp S.restrict : S.chart.A →+* K) p
  have e := (S.chart.lifts_iff (hT.comp S.restrict) hc).1 ((lifts_map_iff (S.restrict : S.chart.A →+* S.A) hδ).1 hp)
  choose m hm hx using fun i => S.chart.exists_components S.restrict (S.isFlow i)
  let b := Function.extend S.node (fun e => c (.inr (.inr e))) fun i => δ (S.coordinate i)
  have hb := S.tangent_eq_sum hT (c := b) fun i => by
    obtain ⟨l, rfl⟩ | hi := em (∃ e, S.node e = i)
    · simpa [b, S.node.injective.extend_apply, logFactor, S.coordinate_node, Chart.coordinate, Chart.logFactor] using
        e (.inr (.inr l))
    · simp [b, logFactor, hi]
  have key (l) : c l = ∑ i, b i * t (m i l) := by
    by_cases hl : S.chart.logFactor l = 1
    · simpa [hx, hl] using (e l).symm.trans (hb _)
    obtain _ | _ | l := l <;> try exact (hl rfl).elim
    have (i : Fin (3 * g - 3)) : m i (.inr (.inr l)) = if i = S.node l then 1 else 0 := by
      have := hx i (.inr (.inr l))
      simp only [Chart.coordinate, Chart.logFactor, Sum.elim_inr, ← S.coordinate_node, flow_coordinate] at this
      refine mul_right_cancel₀ (S.isCoordinates_coordinate.algebraicIndependent.ne_zero (S.node l)) (this ▸ ?_)
      split_ifs with hi <;> simp [hi, logFactor]
    simp [this, apply_ite t, b, S.node.injective.extend_apply]
  suffices ∀ j, b j = 0 from LinearMap.ext fun a => (hb a).trans (by simp [this])
  refine fun j => (mul_eq_zero.1 ((S.pairing_sum_frame t b j).symm.trans ?_)).resolve_left (by simp)
  have hq := S.map_frame_mem_quadratic t j
  rw [← hv _ hq, pairing_congr hW hc hq.1.1]
  refine pairing_congr hW ?_ hq.1.1
  have := Finset.dvd_sum (s := .univ) fun i _ => dvd_smul_of_dvd (b i) (Polynomial.map_dvd (t : S.A →+* K) (hm i))
  simp only [Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_smul, Polynomial.map_map, smul_sub, Finset.smul_sum,
    smul_smul, Finset.sum_sub_distrib] at this
  simp only [key, Finset.sum_smul]
  rwa [Finset.sum_comm]

theorem exists_vertical (t : S.A →ₐ[k] k) (c : S.chart.Index → k) : ∃ V ∈ vertical k S.chart.cover,
    ∃ D : Derivation k S.A S.A, ∀ j, t (S.restrict (V (S.chart.coordinate j))) + t (D (S.restrict (S.chart.coordinate j))) = c j := by
  let := ratAlgebra k S.chart.A
  set u := t.comp S.restrict
  have flow (c : S.chart.Index → k) : ∃ v ∈ flows k S.chart.cover, (∀ j, u (v.1 (S.chart.coordinate j)) = c j * u (S.chart.logFactor j)) ∧
      v.2.map (u : S.chart.A →+* k) = ∑ i, c i • (S.chart.flowPolynomial i).map (u : S.chart.A →+* k) := by
    choose D hD hx using S.chart.exists_isFlow
    refine ⟨∑ i, algebraMap k S.chart.A (c i) • (D i, S.chart.flowPolynomial i),
      sum_mem fun i _ => Submodule.smul_mem _ _ (hD i), fun j => ?_, ?_⟩
    · simp [Prod.fst_sum, hx, Pi.single_apply, -Fintype.sum_sum_type]
    · simp [Prod.snd_sum, Polynomial.map_sum, -algebraMap_smul]
  obtain ⟨D, hD⟩ := S.isCoordinates_coordinate.exists_derivation
    (Function.extend S.node (fun e => algebraMap k _ (c (.inr (.inr e)))) 0)
  obtain ⟨v₀, hv₀, h₀, -⟩ := flow fun j => c j - t (D (S.restrict (S.chart.coordinate j)))
  replace h₀ (j) : u (v₀.1 (S.chart.coordinate j)) = c j - t (D (S.restrict (S.chart.coordinate j))) := by
    rw [h₀]
    obtain _ | _ | e := j <;> simp [Chart.logFactor, Chart.coordinate, ← S.coordinate_node, hD, S.node.injective.extend_apply]
  choose m hm hx using fun i => S.chart.exists_components S.restrict (S.isFlow i)
  choose v hv h₁ h₂ using fun i => flow fun l => t (m i l)
  replace h₁ (i j) : u ((v i).1 (S.chart.coordinate j)) = t (S.flow i (S.restrict (S.chart.coordinate j))) := by
    rw [h₁, hx, map_mul]; rfl
  obtain ⟨a, f, ha, hf, hd⟩ := exists_dual S.chart.isStable u (fun i => (v i).2) fun j => by
    have hq := S.fibre_eq_chart_fibre t ▸ S.map_frame_mem_quadratic t j
    refine ⟨_, Submodule.smul_mem _ (Fintype.card G : k)⁻¹ hq, fun i => ?_⟩
    have := Polynomial.map_dvd (t : S.A →+* k) (hm i)
    simp only [Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_smul, Polynomial.map_map] at this
    rw [map_smul, ← pairing_congr (p := (S.flowPolynomial i).map (t : S.A →+* k))
      (S.chart.isStable_fibre_map u).toIsAdmissible (by rwa [h₂]) hq.1.1]
    simp [pairing_frame, apply_ite t]
  let w := a • v₀ - ∑ i, pairing v₀.2 (f i) • v i
  have hw : w ∈ flows k S.chart.cover := sub_mem (Submodule.smul_mem _ _ hv₀) (sum_mem fun i _ => Submodule.smul_mem _ _ (hv i))
  refine ⟨w.1, ⟨w.2, hw, fun q hq => ?_⟩,
    D + ∑ i, u (pairing v₀.2 (f i)) • S.flow i, fun j => ?_⟩
  · simpa [w, Prod.snd_sum, sub_eq_zero, mul_comm] using
      congrArg (pairing v₀.2) (smul_eq_sum S.chart.isStable hf (fun h => by simp [h] at ha) hd hq)
  · change u _ + _ = _
    simp [w, Prod.fst_sum, ha, h₀, h₁]

end Slice
end MainClauses.AnabelianReciprocity.Forms.Moduli
