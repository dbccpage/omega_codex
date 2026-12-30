import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.RamisExponentialTorus.EvaluationMatrix
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.SemiInvariants

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Torus
open Filter Topology PowerSeries Laplace Descent Density
open scoped PowerSeries.WithPiTopology Matrix

variable {p r : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {Y : Curve p (PadicAlgCl p) P}
  (L : Leaf Y r) {ψ : Character p P}

def Laurent := FractionRing L.K⟦X⟧ deriving Field

def embed : L.K⟦X⟧ →+* Laurent L := algebraMap _ (FractionRing _)

theorem embed_injective : Function.Injective (embed L) := IsFractionRing.injective _ (FractionRing _)

theorem embed_eq_zero {f : L.K⟦X⟧} : embed L f = 0 ↔ f = 0 := map_eq_zero_iff _ (embed_injective L)

instance instCharZeroLaurent : CharZero (Laurent L) := charZero_of_injective_ringHom ((embed L).comp C).injective

def galois (g : L.G) : Laurent L →+* Laurent L :=
  IsFractionRing.lift (K := FractionRing L.K⟦X⟧) (g := (embed L).comp (L.series g)) ((embed_injective L).comp (series_injective g))

theorem galois_embed (g : L.G) (f : L.K⟦X⟧) : galois L g (embed L f) = embed L (L.series g f) :=
  IsFractionRing.lift_algebraMap (K := FractionRing L.K⟦X⟧) _ f

theorem map_series (g : L.G) (M : Matrix (Fin r) (Fin r) L.K⟦X⟧) :
    (M.map (L.series g)).map (embed L) = (M.map (embed L)).map (galois L g) := Matrix.ext fun _ _ => (galois_embed ..).symm

def fractions (S : Subring L.K⟦X⟧) : Subfield (Laurent L) := .closure (S.map (embed L))

def multiplier (y : P) : Laurent L := embed L (expSeries (L.ω y))

theorem multiplier_map_mul (x y : P) : multiplier L (x * y) = multiplier L x * multiplier L y := by
  simp only [multiplier, ω_mul, expSeries_add_eq_mul, map_mul]

theorem multiplier_ne_zero (y : P) : multiplier L y ≠ 0 := (embed_eq_zero L).not.2 (expSeries_ne_zero_series _)

theorem multiplier_div (x y : P) : multiplier L (x / y) = multiplier L x / multiplier L y :=
  eq_div_of_mul_eq (multiplier_ne_zero L y) (by rw [← multiplier_map_mul, div_mul_cancel])

def HasWeight (κ : L.G → P) (q : L.K) : Prop := L.HasImage (fun g => algebraMap _ L.K (L.α₀ (κ g))) q

theorem hasWeight (i : Fin r) : HasWeight L (L.κ i) (L.q i) := L.image₀ i

theorem q_injective : Function.Injective L.q := fun i j h => (L.isSidon i j j j (by rw [h])).elim id id

variable {L} {S : Subring L.K⟦X⟧} {κ κ' : L.G → P} {q q' : L.K}

theorem embed_mem {f : L.K⟦X⟧} (h : f ∈ S) : embed L f ∈ fractions L S := Subfield.subset_closure ⟨f, h, rfl⟩

theorem exists_denominator {x : Laurent L} (h : x ∈ fractions L S) : ∃ d n : S, d.1 ≠ 0 ∧ embed L n = embed L d * x := by
  rw [fractions, Subfield.mem_closure_iff, Subring.closure_eq] at h
  obtain ⟨_, ⟨n, hn, rfl⟩, _, ⟨d, hd, rfl⟩, rfl⟩ := h
  obtain rfl | ne := eq_or_ne d 0
  · exact ⟨1, 0, one_ne_zero, by simp⟩
  · exact ⟨⟨d, hd⟩, ⟨n, hn⟩, ne, (mul_div_cancel₀ _ ((embed_eq_zero L).not.2 ne)).symm⟩

theorem HasWeight.mul (h : HasWeight L κ q) (h' : HasWeight L κ' q') : HasWeight L (κ * κ') (q + q') :=
  (GaussPointField.HasImage.add h h').congr (.of_forall fun g => by rw [Pi.mul_apply, L.weight₀.1.2 _ trivial _ trivial, map_add])

theorem HasWeight.div (h : HasWeight L κ q) (h' : HasWeight L κ' q') : HasWeight L (κ / κ') (q - q') :=
  (GaussPointField.HasImage.sub h h').congr <| .of_forall fun g => by
    rw [sub_eq_iff_eq_add, ← map_add, ← L.weight₀.1.2 _ trivial _ trivial, Pi.div_apply, div_mul_cancel]

variable [CompactSpace P]

theorem HasWeight.eq_zero (h : HasWeight L κ q) {f : Laurent L} (hf : f ∈ fractions L (analytic L)) (ne : f ≠ 0)
    (semi : ∀ᶠ g in 𝓝 1, ∃ u, multiplier L (κ g) * galois L g f = embed L (C u) * f) : q = 0 := by
  obtain ⟨d, n, hd, eq⟩ := exists_denominator hf
  have hn : n.1 ≠ 0 := (embed_eq_zero L).not.1 (eq ▸ mul_ne_zero ((embed_eq_zero L).not.2 hd) ne)
  obtain ⟨k, l, a, b, e, hb⟩ := exists_mul_eq_exp_mul hn hd (c := fun g => L.ω (κ g)) <| semi.mono fun g ⟨u, hu⟩ =>
    ⟨u, embed_injective L <| by
      simp only [map_mul, ← galois_embed, eq, multiplier] at hu ⊢
      linear_combination embed L d * galois L g (embed L d) * hu⟩
  obtain ⟨y, rfl⟩ := mem_range (b := b) (mul_mem (mul_mem (C_mem L a) (pow_mem (X_mem L) k)) d.2)
    (right_ne_zero_of_mul (e ▸ mul_ne_zero (pow_ne_zero _ X_ne_zero) hn)) (e ▸ mul_mem (pow_mem (X_mem L) l) n.2)
  have fixed : L.ω y ∈ L.algebraic :=
    sub_mem (L.algebraMap_mem_algebraic _) (mul_mem L.t_mem_algebraic (L.algebraMap_mem_algebraic _))
  refine GaussPointField.HasImage.unique h (L.hasImage_zero.congr ?_)
  filter_upwards [hb, L.mem_algebraic.1 fixed] with g hb fixed
  rw [α₀_eq_zero L (y := κ g) (by linear_combination hb - fixed), map_zero]

open Submodule in
theorem span_le_span_homogeneous {ι J : Type} [Finite ι] {κ : ι → L.G → P} {q : ι → L.K} (h : ∀ i, HasWeight L (κ i) (q i))
    (v : J → ι → Laurent L) (mem : ∀ m i, v m i ∈ fractions L (analytic L))
    (stable : ∀ᶠ g in 𝓝 1, ∀ m, (fun i => multiplier L (κ i g) * galois L g (v m i)) ∈ span (Laurent L) (.range v)) :
    span (Laurent L) (.range v) ≤ span (Laurent L) {u ∈ span (Laurent L) (.range v) | ∃ i, ∀ j, u j ≠ 0 → q j = q i} := by
  refine (isDefinedOver_span mem).le_span (l := 𝓝 1) (σ := galois L) (w := fun i g => multiplier L (κ i g))
    (fun u hu => stable.mono fun g stable => ?_) fun i j f hf ne semi => ?_
  · obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hu
    convert sum_smul_mem (t := c.support) _ (fun m => galois L g (c m)) fun m _ => stable m
    simp [Finsupp.sum, Finset.mul_sum, mul_left_comm]
  · refine sub_eq_zero.1 (((h j).div (h i)).eq_zero hf ne (semi.mono fun g e => ⟨1, ?_⟩))
    rw [Pi.div_apply, multiplier_div, div_mul_eq_mul_div, e, mul_div_cancel_left₀ _ (multiplier_ne_zero L _), map_one, map_one, one_mul]

namespace HodgeTateEvaluationFrame
variable [IsTopologicalGroup P] (B : HodgeTateEvaluationFrame L ψ)

omit [CompactSpace P] in
theorem eventually_diagonal_mul_map : ∀ᶠ g in 𝓝 1, ∃ u : L.K⟦X⟧,
    .diagonal (fun i => multiplier L (L.κ i g)) * (B.R.map (embed L)).map (galois L g) =
      B.R.map (embed L) * (u • B.matrix (L.conj g)).map (embed L) :=
  B.eventually_diagonal_mul.mono fun g ⟨u, h⟩ => ⟨u, by
    rw [← Matrix.map_mul, ← h, Matrix.map_mul, map_series, Matrix.diagonal_map (map_zero _)]; rfl⟩

theorem isUnit_det : IsUnit (B.R.map (embed L)).det := by
  have le := span_le_span_homogeneous (hasWeight L) (B.R.map (embed L)).col (fun _ _ => embed_mem (B.evaluationMatrix_mem_analytic _ _)) <|
    B.eventually_diagonal_mul_map.mono fun g ⟨u, h⟩ k => (Matrix.range_mulVecLin _).le
      ⟨((u • B.matrix (L.conj g)).map (embed L)).col k, funext fun i => (congrFun₂ h i k).symm.trans (Matrix.diagonal_mul ..)⟩
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit, ← Matrix.coe_mulVecLin, ← LinearMap.range_eq_top,
    Matrix.range_mulVecLin, Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun ..)]
  intro i
  obtain ⟨k, hk⟩ := B.exists_constantCoeff_ne_zero.2 i
  contrapose! hk
  suffices embed L (B.R i k) = 0 by rw [(embed_eq_zero L).1 this, map_zero]
  refine (Submodule.span_le (p := LinearMap.ker (LinearMap.proj (φ := fun _ => Laurent L) i))).2 ?_ (le (Submodule.subset_span ⟨k, rfl⟩))
  refine fun u ⟨hu, l, h⟩ => by_contra fun ne : u i ≠ 0 => hk ((Submodule.smul_mem_iff _ ne).1 (Set.mem_of_eq_of_mem (funext fun j => ?_) hu))
  obtain rfl | hj := eq_or_ne j i
  · simp
  · have : u j = 0 := by_contra fun e => hj (q_injective L ((h j e).trans (h i ne).symm))
    simp [hj, this]

def inEvaluationBasis (M : Matrix (Fin r) (Fin r) L.K⟦X⟧) : Matrix (Fin r) (Fin r) (Laurent L) :=
  B.R.map (embed L) * M.map (embed L) * (B.R.map (embed L))⁻¹

theorem inEvaluationBasis_mul (M) : B.inEvaluationBasis M * B.R.map (embed L) = B.R.map (embed L) * M.map (embed L) :=
  Matrix.nonsing_inv_mul_cancel_right _ _ B.isUnit_det

omit [IsTopologicalGroup P] [CompactSpace P] in
theorem matrix_mem {D} (le : L.rational ψ ≤ S) (h : ∀ l x, D (B.c l) x ∈ S) (k l : Fin r) :
    embed L (B.matrix D k l) ∈ fractions L S := by
  rw [matrix, Matrix.of_apply, coord, map_mul, eq_inv_of_mul_eq_one_left (map_mul_eq_one (embed L) B.inv_mul_denominator)]
  exact mul_mem (inv_mem (embed_mem (le B.denominator.2))) (embed_mem (h ..))

omit [IsTopologicalGroup P] [CompactSpace P] in
theorem inEvaluationBasis_mem {D} (h : ∀ l x, D (B.c l) x ∈ analytic L) (i j : Fin r) :
    B.inEvaluationBasis (B.matrix D) i j ∈ fractions L (analytic L) := by
  obtain ⟨R, hR⟩ : ∃ R, B.R.map (embed L) = (fractions L (analytic L)).subtype.mapMatrix R :=
    ⟨.of fun i k => ⟨_, embed_mem (B.evaluationMatrix_mem_analytic i k)⟩, rfl⟩
  simp only [inEvaluationBasis, Matrix.mul_apply]
  refine sum_mem fun l _ => mul_mem (sum_mem fun k _ => mul_mem (embed_mem (B.evaluationMatrix_mem_analytic i k)) (B.matrix_mem B.rational_le h k l)) ?_
  rw [hR, Matrix.inv_def, Ring.inverse_eq_inv, ← RingHom.map_det, ← RingHom.map_adjugate]
  exact mul_mem (inv_mem R.det.2) (R.adjugate l j).2

theorem eventually_galois_inEvaluationBasis : ∀ᶠ g in 𝓝 1, ∀ M M' : Matrix (Fin r) (Fin r) L.K⟦X⟧,
    B.matrix (L.conj g) * M.map (L.series g) = M' * B.matrix (L.conj g) →
      ∀ i j, multiplier L (L.κ i g / L.κ j g) * galois L g (B.inEvaluationBasis M i j) = B.inEvaluationBasis M' i j := by
  filter_upwards [B.eventually_diagonal_mul_map] with g ⟨u, h⟩ M M' e i j
  replace e : u • B.matrix (L.conj g) * M.map (L.series g) = M' * u • B.matrix (L.conj g) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, e]
  have unit : IsUnit ((B.R.map (embed L)).map (galois L g)) :=
    ((Matrix.isUnit_iff_isUnit_det _).2 B.isUnit_det).map (galois L g).mapMatrix
  have : .diagonal (fun i => multiplier L (L.κ i g)) * (B.inEvaluationBasis M).map (galois L g) =
      B.inEvaluationBasis M' * .diagonal fun i => multiplier L (L.κ i g) := unit.mul_right_cancel <| by
    rw [mul_assoc, ← Matrix.map_mul, inEvaluationBasis_mul, Matrix.map_mul, ← mul_assoc, h, mul_assoc, ← map_series, ← Matrix.map_mul, e,
      Matrix.map_mul, ← mul_assoc, ← inEvaluationBasis_mul, mul_assoc, ← h, mul_assoc]
  rw [multiplier_div, div_mul_eq_mul_div, div_eq_iff (multiplier_ne_zero L _)]
  simpa using congrFun₂ this i j

theorem isDiag_operator {D} (hD : L.IsOperator ψ D) : (B.inEvaluationBasis (B.matrix D)).IsDiag := by
  refine fun i j hij => by_contra fun ne => hij <| q_injective L <| sub_eq_zero.1 <|
    ((hasWeight L i).div (hasWeight L j)).eq_zero (B.inEvaluationBasis_mem (fun l x => hD.isAnalytic x (B.isRational l)) i j) ne ?_
  filter_upwards [B.eventually_galois_inEvaluationBasis, hD.map_conj, B.facts.conj] with g h ⟨u, a, hu⟩ conj
  refine ⟨u, (h _ (C u • B.matrix D + a • 1) (Matrix.ext fun k l => ?_) i j).trans ?_⟩
  · have hc := (B.isRational l).1
    have : (B.matrix D * B.matrix (L.conj g)) k l = _ := (congrFun (B.coord_operator hD ((conj _).1 hc)) k).symm
    refine (congrFun (B.coord_conj g (hD.isCocycle hc)) k).symm.trans ?_
    rw [B.coord_congr (hu _ hc), Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply,
      Matrix.smul_apply, Matrix.smul_apply, this]
    simp only [matrix, coord, Matrix.of_apply, smul_eq_mul]
    ring
  · rw [inEvaluationBasis, Matrix.map_add _ (map_add _), Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_smul' _ _ _ (map_mul _)]
    simp [inEvaluationBasis, Matrix.mul_add, Matrix.add_mul, Matrix.mul_nonsing_inv _ B.isUnit_det, hij]

theorem embed_mulVec_of_isDiag {M} (h : (B.inEvaluationBasis M).IsDiag) (v : Fin r → L.K⟦X⟧) (i : Fin r) :
    embed L ((B.R *ᵥ M *ᵥ v) i) = B.inEvaluationBasis M i i * embed L ((B.R *ᵥ v) i) := by
  rw [Matrix.mulVec_mulVec, RingHom.map_mulVec, RingHom.map_mulVec, Matrix.map_mul, ← inEvaluationBasis_mul, ← Matrix.mulVec_mulVec,
    ← h.diagonal_diag, Matrix.mulVec_diagonal, Matrix.diagonal_apply_eq]

include B in
theorem operatorsKeepFiltration : L.OperatorsKeepFiltration ψ := by
  intro D c β β' hD hc eq mem
  obtain ⟨⟨i⟩, ne⟩ := B.exists_constantCoeff_ne_zero
  obtain ⟨k, ne⟩ := ne i
  rw [(B.mem_weightZero_iff hc fun y hy => (eq y hy).1).2 i] at mem
  rw [(B.mem_weightZero_iff (hD.isCocycle hc) fun y hy => (eq y hy).2).2 i, B.coord_operator hD hc]
  have : (B.R *ᵥ B.matrix D *ᵥ B.coord c) i * B.R i k = (B.R *ᵥ B.matrix D *ᵥ Pi.single k 1) i * (B.R *ᵥ B.coord c) i :=
    embed_injective L <| by
      simp only [map_mul, B.embed_mulVec_of_isDiag (B.isDiag_operator hD)]
      rw [Matrix.mulVec_single_one, Matrix.col_apply, mul_right_comm]
  exact mul_right_cancel₀ ne (by rw [← map_mul, this, map_mul, mem, mul_zero, zero_mul])

end HodgeTateEvaluationFrame
end Torus

theorem Leaf.operatorsKeepFiltration {p r : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] {Y : Curve p (PadicAlgCl p) P} (L : Leaf Y r) {ψ : Character p P} (hψ : IsOpen (ψ.ker : Set P))
    (facts : L.IwasawaImageIsCompactMeasureRing₂ ψ) (frame : L.RationalFrameExists₂ ψ) (classes : L.ClassesExtend ψ) (rows : ∀ i, ∃ ρ, L.IsHodgeTateEvaluationForm ψ i ρ)
    (hodgeTate : HasHodgeTateDecomposition₂ Y) : L.OperatorsKeepFiltration ψ := by
  choose ρ hρ using rows
  exact Torus.HodgeTateEvaluationFrame.operatorsKeepFiltration ⟨frame.choose, hψ, facts, classes, hodgeTate, ρ, hρ⟩

end MainClauses.AnabelianReciprocity.ProP.Two
