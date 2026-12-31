import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.RamisExponentialTorus
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Torelli

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Torus
open Filter Topology PowerSeries Laplace Descent Density
open scoped PowerSeries.WithPiTopology Matrix
open Density.Torelli (part continuous_part apply_eq_of_fixesClass)

theorem apply_eq_zero_of_common_kernel {O E k K : Type} [CommRing O] [Field E] [Field k] [IsAlgClosed k] [Field K] [CharZero K]
    {r : ℕ} (ι : O →+* E) (injective : Function.Injective ι) (val : O →+* K) (e : k →+* K) (R N : Matrix (Fin r) (Fin r) O)
    (x : Matrix (Fin r) (Fin r) k) (hN : ∀ i l, val (N i l) = ∑ m, val (R i m) * e (x m l))
    (common : ∀ (v : Fin r → k) i j, ∑ m, val (R i m) * e (v m) = 0 → ∑ m, val (R j m) * e (v m) = 0)
    (a : Fin r → E) (sum : ∑ i, a i = 0) (diag : ∀ i l, ι (N i l) = a i * ι (R i l)) (i l : Fin r) : val (N i l) = 0 := by
  by_cases! zero : ∀ m, val (R i m) = 0
  · simp [hN, zero]
  obtain ⟨m, hm⟩ := zero
  obtain ⟨μ, hμ⟩ : ∃ μ, ∀ l, val (N i l) = μ * val (R i l) := ⟨val (N i m) / val (R i m), fun l => by
    rw [div_mul_eq_mul_div, eq_div_iff hm, ← map_mul, ← map_mul]
    exact congrArg val (injective (by simp only [map_mul, diag]; ring))⟩
  obtain ⟨μ, rfl⟩ : μ ∈ e.range := (IsAlgClosed.splits x.charpoly).mem_range_of_isRoot x.charpoly_monic.ne_zero <| by
    rw [← Matrix.charpoly_map, Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨fun l => val (R i l), Function.ne_iff.2 ⟨m, hm⟩, funext fun l => ?_⟩
    rw [Matrix.vecMul_sub, Pi.sub_apply, Matrix.scalar_apply, Matrix.vecMul_diagonal, mul_comm, ← hμ, hN]
    exact sub_self _
  have ne (j : Fin r) : val (R j m) ≠ 0 := by simpa [Pi.single_apply, hm] using common (Pi.single m 1) j i
  have same (j : Fin r) : val (N j m) = e μ * val (R j m) := by
    simpa [mul_sub, ← hN, hμ, apply_ite e, sub_eq_zero, mul_comm (e μ)] using common (fun l => x l m - if l = m then μ else 0) i j
  have trace : ∑ j, N j m * ∏ j' ∈ Finset.univ.erase j, R j' m = 0 := injective <| by
    simp only [map_sum, map_mul, diag, mul_assoc]
    simp only [← map_mul, Finset.mul_prod_erase _ (R · m) (Finset.mem_univ _), ← Finset.sum_mul, sum, zero_mul, map_zero]
  replace trace := congrArg val trace
  simp only [map_sum, map_mul, same, mul_assoc] at trace
  simp only [← map_mul, Finset.mul_prod_erase _ (R · m) (Finset.mem_univ _)] at trace
  have : μ = 0 := by simpa [i.pos.ne', Finset.prod_eq_zero_iff, ne] using trace
  simp [hμ, this]

variable {p r : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {Y : Curve p (PadicAlgCl p) P}
  {L : Leaf Y r} {ψ : Character p P}

theorem exists_common_denominator {ι : Type} [Fintype ι] {S : Subring L.K⟦X⟧} (x : ι → fractions L S) :
    ∃ d ≠ 0, ∃ n : ι → S, ∀ i, embed L (n i) = d * (x i).1 := by
  classical
  choose d n ne eq using fun i => exists_denominator (x i).2
  refine ⟨∏ i, embed L (d i), Finset.prod_ne_zero_iff.2 fun i _ => (embed_eq_zero L).not.2 (ne i),
    fun i => (∏ j ∈ Finset.univ.erase i, d j) * n i, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp [eq, mul_assoc]

variable [IsTopologicalGroup P]

theorem conj_mem_torelliPart {σ : AnabelianReciprocityLaw.DeRham.LocalGroup p} (hσ : σ.toRingEquiv ∈ Y.galois) (n : part Y) :
    localAut Y σ * n * (localAut Y σ)⁻¹ ∈ part Y := by
  obtain ⟨_, ⟨τ, hτ, rfl⟩, h⟩ := n
  refine ⟨⟨σ * τ * σ⁻¹, Y.galois.mul_mem (mul_mem hσ hτ) (inv_mem hσ), ?_⟩, fun y => ?_⟩
  · exact (Y.aut_mul (mul_mem hσ hτ) (inv_mem hσ)).trans (by rw [Y.aut_mul hσ hτ, Y.aut_inv hσ])
  · refine Set.mem_of_eq_of_mem (by simp) (map_mem_closure (Y.continuous_aut σ.toRingEquiv) (h ((localAut Y σ)⁻¹ y))
      (Subgroup.characteristic_iff_le_comap.1 (inferInstance : (commutator P).Characteristic) (localAut Y σ)))

theorem isCocycle_comp (hψ : IsOpen (ψ.ker : Set P)) {f : P → L.K⟦X⟧} (hf : L.IsCocycle ψ f) (n : part Y) :
    L.IsCocycle ψ (f ∘ n.1) := by
  refine ⟨hf.1.comp (continuous_part n), fun x y => ?_⟩
  have : L.character ψ (n.1 x) = L.character ψ x := congrArg Units.val <| apply_eq_of_fixesClass (n.2.2 x) (universalCharacterHom L ψ).toHomUnits <| by
    rw [MonoidHom.ker_toHomUnits]
    exact isClosed_eq (continuous_character L hψ) continuous_const
  simp only [Function.comp_apply, map_mul, hf.2, this]

namespace HodgeTateEvaluationFrame
variable (B : HodgeTateEvaluationFrame L ψ)

def magnus : part Y →* Matrix (Fin r) (Fin r) L.K⟦X⟧ where
  toFun n := B.matrix (· ∘ ⇑n.1⁻¹)
  map_one' := B.matrix_id
  map_mul' n m := Matrix.ext fun k l => congrFun (B.coord_comp (.id _) n.1⁻¹ (isCocycle_comp B.isOpen (B.isRational l).1 m⁻¹)) k

theorem eventually_exists_conj : ∀ᶠ g in 𝓝 1, ∃ e : part Y →* part Y, ∀ n,
    B.matrix (L.conj g) * (B.magnus n).map (L.series g) = B.magnus (e n) * B.matrix (L.conj g) := by
  have : Tendsto L.res (𝓝 1) (𝓝 1) := L.map_nhds.le
  filter_upwards [this.eventually (eventually_map.1 (Density.Torelli.eventually_mem_galois Y)), B.facts.conj] with g hg conj
  refine ⟨.mk' (fun n => ⟨_, conj_mem_torelliPart hg n⟩) fun _ _ => Subtype.ext (by simp), fun n => Matrix.ext fun k l => ?_⟩
  have hc := (B.isRational l).1
  refine (congrFun (B.coord_conj g (isCocycle_comp B.isOpen hc n⁻¹)) k).symm.trans <| .trans ?_
    (congrFun (B.coord_comp (.id _) (localAut Y (L.res g) * n * (localAut Y (L.res g))⁻¹)⁻¹ ((conj _).1 hc)) k)
  simp [coord, Leaf.conj]

theorem isScalar_of_magnus (h : ∀ n, ∃ a : L.K⟦X⟧, B.magnus n = a • 1) : L.IsScalar ψ := by
  refine fun n hn => (h (⟨n, hn⟩ : part Y)⁻¹).imp fun a ha c hc => ?_
  obtain ⟨b, hb⟩ := B.cohomologous_sum hc
  obtain ⟨b', hb'⟩ := B.cohomologous_sum (isCocycle_comp B.isOpen hc ⟨n, hn⟩)
  have : B.coord (c ∘ n) = B.magnus (⟨n, hn⟩ : part Y)⁻¹ *ᵥ B.coord c := B.coord_comp (.id _) n hc
  simp only [this, ha, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hb'
  exact ⟨b' - a * b, fun y => by linear_combination hb' y - a * hb y⟩

variable [CompactSpace P]

theorem torus_mem_span (n : part Y) :
    letI a (n : part Y) := B.inEvaluationBasis (B.magnus n)
    letI q (i : Fin r) := embed L (C (L.q i))
    (fun i j k l => (q i - q j + q k - q l) * (a n i j * a n⁻¹ k l)) ∈
      Submodule.span (Laurent L) (Set.range fun m i j k l => a m i j * a m⁻¹ k l) := by
  let ι := (Fin r × Fin r) × Fin r × Fin r
  let v (m : part Y) (i : ι) := B.inEvaluationBasis (B.magnus m) i.1.1 i.1.2 * B.inEvaluationBasis (B.magnus m⁻¹) i.2.1 i.2.2
  let d (i : ι) := L.q i.1.1 - L.q i.1.2 + (L.q i.2.1 - L.q i.2.2)
  have mem (m : part Y) := B.inEvaluationBasis_mem (D := (· ∘ ⇑m.1⁻¹)) fun l _ => B.rational_le ((B.isRational l).2 _)
  have weight (i : Fin r × Fin r) := (hasWeight L i.1).div (hasWeight L i.2)
  have le := span_le_span_homogeneous (q := d) (fun i => (weight i.1).mul (weight i.2)) v
    (fun m _ => mul_mem (mem m _ _) (mem m⁻¹ _ _)) <| by
      filter_upwards [B.eventually_exists_conj, B.eventually_galois_inEvaluationBasis] with g ⟨e, he⟩ h m
      refine Submodule.subset_span ⟨e m, funext fun i => ?_⟩
      simp only [v, ← map_inv e, ← h _ _ (he _), Pi.mul_apply, Pi.div_apply, multiplier_map_mul, map_mul]
      ring
  have : (fun i => embed L (C (d i))) * v n ∈ Submodule.span (Laurent L) (.range v) := by
    refine (Submodule.span_le (p := .comap (.mulLeft (Laurent L) fun i => embed L (C (d i))) (.span _ (.range v)))).2 ?_
      (le (Submodule.subset_span ⟨n, rfl⟩))
    refine fun u ⟨hu, i, h⟩ => Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (funext fun j => ?_) (Submodule.smul_mem _ (embed L (C (d i))) hu))
    by_cases zero : u j = 0 <;> simp [zero, h j]
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 this
  refine Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨c, ?_⟩
  funext i j k l
  simpa [Finsupp.sum, v, d, add_sub_assoc] using congrFun hc ((i, j), k, l)

omit [IsTopologicalGroup P] [CompactSpace P] in
theorem exists_value_mulVec {θ : Character p P} (hθ : L.Contains θ) (v : Fin r → L.rational ψ) : ∃ w : Fin r → ℂ_[p], ∀ i,
    L.value θ ((B.R *ᵥ fun k => (v k).1) i) = (B.R.map (L.value θ) *ᵥ (algebraMap _ L.K ∘ w)) i := by
  obtain ⟨e, -, he⟩ := B.facts.exists_value hθ
  refine ⟨fun k => algebraMap _ _ (e (v k)), fun i => ?_⟩
  let R : Matrix (Fin r) (Fin r) (analytic L) := .of fun i k => ⟨_, B.evaluationMatrix_mem_analytic i k⟩
  let u (k : Fin r) : analytic L := ⟨_, B.rational_le (v k).2⟩
  exact ((congrArg (L.value θ) ((analytic L).subtype.map_mulVec R u i)).symm.trans ((valueHom hθ).map_mulVec R u i)).trans
    (congrArg (fun w => (B.R.map (L.value θ) *ᵥ w) i) (funext fun k => (he (v k)).symm))

theorem eq_zero_of_mulVec (v : Fin r → fractions L (L.rational ψ)) (i : Fin r)
    (h : (B.R.map (embed L) *ᵥ fun k => (v k).1) i = 0) : v = 0 := by
  obtain ⟨d, hd, n, hn⟩ := exists_common_denominator v
  have iff (j : Fin r) : (B.R *ᵥ fun k => (n k).1) j = 0 ↔ (B.R.map (embed L) *ᵥ fun k => (v k).1) j = 0 := by
    rw [← embed_eq_zero, RingHom.map_mulVec, show embed L ∘ (fun k => (n k).1) = d • fun k => (v k).1 from funext hn,
      Matrix.mulVec_smul, Pi.smul_apply, smul_eq_zero_iff_right hd]
  suffices (fun k => (v k).1) = 0 from funext fun k => Subtype.ext (congrFun this k)
  refine Matrix.eq_zero_of_mulVec_eq_zero B.isUnit_det.ne_zero (funext fun j => (iff j).1 (B.mulVec_eq_zero j n fun θ hθ => ?_))
  obtain ⟨w, hw⟩ := B.exists_value_mulVec hθ n
  refine (hw j).trans (B.common_kernel hθ w i j ?_)
  rw [← hw, (iff i).2 h]
  exact (valueHom hθ).map_zero

theorem eq_zero_of_isDiag (x : Matrix (Fin r) (Fin r) (fractions L (L.rational ψ))) (trace : x.trace = 0)
    (h : (B.R.map (embed L) * x.map Subtype.val * (B.R.map (embed L))⁻¹).IsDiag) : x = 0 := by
  obtain ⟨d, hd, n, hn⟩ := exists_common_denominator fun i : Fin r × Fin r => x i.1 i.2
  obtain ⟨a, ha⟩ : ∃ a, .diagonal a = B.R.map (embed L) * x.map Subtype.val * (B.R.map (embed L))⁻¹ := ⟨_, h.diagonal_diag⟩
  have sum : ∑ i, d * a i = 0 := by
    rw [← Finset.mul_sum, ← Matrix.trace_diagonal, ha, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ B.isUnit_det, one_mul]
    exact mul_eq_zero_of_right _ (by simpa [Matrix.trace] using congrArg Subtype.val trace)
  have eq (i l : Fin r) : embed L ((B.R *ᵥ fun k => (n (k, l)).1) i) = d * (B.R.map (embed L) * x.map Subtype.val) i l := by
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, hn, Finset.mul_sum, mul_left_comm]
  refine Matrix.ext fun i l => congrFun (B.eq_zero_of_mulVec (x · l) i ((mul_eq_zero_iff_left hd).1 ((eq i l).symm.trans ?_))) i
  refine (embed_eq_zero L).2 (B.mulVec_eq_zero i _ fun θ hθ => ?_)
  choose w hw using fun l => B.exists_value_mulVec hθ fun k => n (k, l)
  refine apply_eq_zero_of_common_kernel ((embed L).comp (analytic L).subtype) ((embed_injective L).comp Subtype.val_injective)
    (valueHom hθ) (algebraMap ℂ_[p] L.K) (.of fun i k => ⟨_, B.evaluationMatrix_mem_analytic i k⟩)
    (.of fun i l => ⟨(B.R *ᵥ fun k => (n (k, l)).1) i,
      (analytic L).sum_mem (t := .univ) fun k _ => mul_mem (B.evaluationMatrix_mem_analytic i k) (B.rational_le (n (k, l)).2)⟩)
    (.of fun k l => w l k) (fun i l => hw l i) (B.common_kernel hθ) _ sum (fun i l => (eq i l).trans ?_) i l
  rw [← Matrix.nonsing_inv_mul_cancel_right _ (_ * x.map Subtype.val) B.isUnit_det, ← ha, Matrix.diagonal_mul, mul_assoc]
  rfl

variable (L ψ) in
omit B in
theorem exists_character_ne_one (V : OpenSubgroup P) : ∃ y ∈ V, L.character ψ y ≠ 1 := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 L.ne_zero
  obtain ⟨n, hn, -, mem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero V.toSubgroup.index_ne_zero_of_finite y
  have pow (n : ℕ) : L.ω (y ^ n) = n * L.ω y := by
    induction n with
    | zero => simp [ω_one]
    | succ n ih => rw [pow_succ, ω_mul, ih, Nat.cast_succ, add_one_mul]
  refine ⟨_, mem, fun h => hy (α₀_eq_zero L ?_)⟩
  replace h := congrArg (coeff 1) h
  rw [Leaf.character, coeff_C_mul, coeff_expSeries_eq_pow_div_factorial₄, pow] at h
  simpa [hn.ne'] using h

variable (traces : ∀ θ, L.Contains θ → (ψ * θ) B.y ≠ 1 → ∀ n ∈ torelli Y,
  L.value θ (∑ k, B.c k (n (B.z k))) = L.const ((((ψ * θ) B.y).val - 1) ^ 2 * memberTrace (ψ * θ) n))
include traces

theorem isBig_of_hasGram (h : HasGram (adjoint fun n => embed L (B.magnus n).trace) (r ^ 2 - 1) .univ) : L.IsBig ψ := by
  intro V
  obtain ⟨n, -, gram⟩ := h
  obtain ⟨y, hy, ne⟩ := exists_character_ne_one L ψ V
  obtain ⟨τ, hτ⟩ : ∃ τ : part Y → L.rational ψ, ∀ m, (τ m).1 = ∑ k, B.c k (m.1 (B.z k)) :=
    ⟨fun m => ⟨∑ k, B.c k (m.1 (B.z k)), sum_mem fun k _ => (B.isRational k).2 _⟩, fun _ => rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : L.rational ψ, ∀ {k : Type} [Field k] (e : L.rational ψ →+* k) (φ : part Y → k), e B.denominator ≠ 0 →
      (∀ m, e (τ m) = e B.denominator * φ m) → (e Δ ≠ 0 ↔ (Matrix.of fun i j => adjoint φ (n i * n j)).det ≠ 0) := by
    refine ⟨(Matrix.of fun i j => τ (n i * n j) * τ (n i * n j)⁻¹ - B.denominator ^ 2).det, fun e φ ne h => ?_⟩
    rw [RingHom.map_det, show e.mapMatrix _ = e B.denominator ^ 2 • Matrix.of fun i j => adjoint φ (n i * n j) from
      Matrix.ext fun i j => by simp [h, adjoint]; ring, Matrix.det_smul]
    simp [ne]
  have nonzero : Δ.1 ≠ 0 := (embed_eq_zero L).not.1 <| by
    refine (hΔ ((embed L).comp (L.rational ψ).subtype) (fun m => embed L (B.magnus m⁻¹).trace)
      ((embed_eq_zero L).not.2 B.denominator_ne_zero) fun m => ?_).2 ?_
    · have : (B.magnus m⁻¹).trace = B.denominator.1⁻¹ * τ m := by rw [hτ, Finset.mul_sum]; rfl
      simp only [RingHom.comp_apply, Subring.subtype_apply, ← map_mul, this]
      rw [mul_left_comm, ← mul_assoc, inv_mul_denominator, one_mul]
    · refine ne_of_eq_of_ne (congrArg _ (Matrix.ext fun i j => ?_)) gram
      simp only [Matrix.of_apply, adjoint, inv_inv]
      rw [mul_comm]
  have := mt (B.facts.eq_zero (Δ * B.denominator * (⟨_, character_mem L y⟩ - 1)).2)
    (mul_ne_zero (mul_ne_zero nonzero B.denominator_ne_zero) (sub_ne_zero.2 ne))
  push Not at this
  obtain ⟨θ, hθ, value⟩ := this
  obtain ⟨e, -, he⟩ := B.facts.exists_value hθ
  have character (x : P) : e ⟨_, character_mem L x⟩ = (ψ * θ) x := L.const.injective ((he _).trans (B.facts.value_character x hθ))
  have den : e B.denominator = (((ψ * θ) B.y).val - 1) ^ 2 := by rw [denominator, map_pow, map_sub, character, map_one]
  rw [← he, map_ne_zero, map_mul, map_mul, map_sub, character, map_one, mul_ne_zero_iff, mul_ne_zero_iff] at value
  refine ⟨θ, hθ, ⟨y, hy, fun h => value.2 (by simp [h])⟩, fun i => n i, fun i => (n i).2,
    (hΔ e (fun m => memberTrace (ψ * θ) m.1) value.1.2 fun m => L.const.injective ?_).1 value.1.1⟩
  rw [he, hτ, den, traces θ hθ (fun h => value.1.2 (by simp [den, h])) _ m.2]

theorem isScalar_or_isBig (dichotomy : TorusDichotomy) : L.IsScalar ψ ∨ L.IsBig ψ := by
  let F := fractions L (L.rational ψ)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : part Y →* Matrix (Fin r) (Fin r) F, ∀ n, (ρ n).map (algebraMap F _) = (B.magnus n).map (embed L) := by
    let ρ (n : part Y) : Matrix (Fin r) (Fin r) F :=
      .of fun k l => ⟨_, B.matrix_mem (D := (· ∘ ⇑n.1⁻¹)) le_rfl (fun l _ => (B.isRational l).2 _) k l⟩
    have eq (n : part Y) : F.subtype.mapMatrix (ρ n) = (embed L).mapMatrix (B.magnus n) := rfl
    have injective : Function.Injective (F.subtype.mapMatrix (m := Fin r)) := Matrix.map_injective Subtype.val_injective
    exact ⟨⟨⟨ρ, injective (by simp only [eq, map_one])⟩, fun _ _ => injective (by simp only [eq, map_mul])⟩, eq⟩
  refine (dichotomy F (Laurent L) (part Y) r ρ (B.R.map (embed L)) (fun i => embed L (C (L.q i))) B.isUnit_det.ne_zero
    (fun i j k l h => L.isSidon i j k l (((embed L).comp C).injective (by simpa using h))) B.eq_zero_of_mulVec B.eq_zero_of_isDiag
    (by simp only [hρ]; exact B.torus_mem_span)).imp (fun h => B.isScalar_of_magnus fun n => ?_) fun ⟨n, hn, h⟩ => ?_
  · obtain ⟨i⟩ := B.exists_constantCoeff_ne_zero.1
    obtain ⟨c, hc⟩ := h n
    have eq (k l : Fin r) : embed L (B.magnus n k l) = ρ n k l := (congrFun₂ (hρ n) k l).symm
    exact ⟨B.magnus n i i, Matrix.ext fun k l => embed_injective L (by by_cases e : k = l <;> simp [eq, hc, e])⟩
  · have trace (m : part Y) : algebraMap F _ (ρ m).trace = embed L (B.magnus m).trace := by
      rw [AddMonoidHom.map_trace, AddMonoidHom.map_trace, hρ]
    rw [← map_ne_zero (algebraMap F (Laurent L)), RingHom.map_det] at h
    refine B.isBig_of_hasGram traces ⟨n, hn, ne_of_eq_of_ne (congrArg _ (Matrix.ext fun i j => ?_)) h⟩
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, adjoint, ← trace]
    rfl

end HodgeTateEvaluationFrame
end Torus

theorem Leaf.isScalar_or_isBig {p r : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] {Y : Curve p (PadicAlgCl p) P} (L : Leaf Y r) {ψ : Character p P} (hψ : IsOpen (ψ.ker : Set P))
    (facts : L.IwasawaImageIsCompactMeasureRing₂ ψ) (frame : L.RationalFrameExists₂ ψ) (classes : L.ClassesExtend ψ) (rows : ∀ i, ∃ ρ, L.IsHodgeTateEvaluationForm ψ i ρ)
    (hodgeTate : HasHodgeTateDecomposition₂ Y) (dichotomy : TorusDichotomy) : L.IsScalar ψ ∨ L.IsBig ψ := by
  choose ρ hρ using rows
  obtain ⟨B, traces⟩ := frame
  exact Torus.HodgeTateEvaluationFrame.isScalar_or_isBig ⟨B, hψ, facts, classes, hodgeTate, ρ, hρ⟩ traces dichotomy

end MainClauses.AnabelianReciprocity.ProP.Two
