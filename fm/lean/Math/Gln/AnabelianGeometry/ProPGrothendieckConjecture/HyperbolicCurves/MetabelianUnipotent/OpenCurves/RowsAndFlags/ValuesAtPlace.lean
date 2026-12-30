import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.RowsAndFlags.Flag
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Jets.LeadingTerm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Jets.SmallRepresentationGauge

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Asymptotics NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
theorem exists_det_mul_eq_sum_adjugate {D : Type} [CommRing D] {m : ℕ} (L : Subring D) (B : Matrix (Fin m) (Fin m) D) (μ ρ : Fin m → D) (h1 : ∀ i j, B i j ∈ L) (h2 : ∀ i, μ i ∈ L) (h3 : ∀ i, ρ i ∈ L) (j : Fin m) (h : ∀ k ≥ j, (B *ᵥ ρ) k = 0) :
    ∃ a : Fin m → D, (∀ n, a n ∈ L) ∧ ∀ m, B.det * (∏ n, μ n) * ρ m = ∑ n with n < j, a n * (μ n * B.adjugate m n) := by
  refine ⟨fun n => (B *ᵥ ρ) n * ∏ k ∈ Finset.univ.erase n, μ k, fun n => mul_mem (show ∑ k, B n k * ρ k ∈ L from sum_mem fun k _ => mul_mem (h1 n k) (h3 k)) (prod_mem fun k _ => h2 k), fun m => ?_⟩
  have e : ∑ n, B.adjugate m n * (B *ᵥ ρ) n = B.det * ρ m := by
    change (B.adjugate *ᵥ (B *ᵥ ρ)) m = _
    simp [Matrix.adjugate_mul, Matrix.smul_mulVec]
  rw [Finset.sum_filter_of_ne fun n _ o => lt_of_not_ge fun l => o (by simp [h n l]), mul_right_comm, ← e, Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ => by rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ n)]; ring
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : rfG p} {A : Cu X Y.Q} {l : Y.Q → ℂ_[p]} (hl : IsBoundedHom ⊤ l)
theorem smul_ex_mem_RR_range (c : ℂ_[p]) (u) : c • ex (l u) ∈ ExponentialSumRing (Set.range l) := by rw [smul_eq_C_mul, mul_comm]; exact exp_mul_C_mem_exponentialRing (Set.mem_range_self u) c
theorem exp_sub_one_mem_ring_of_range (u) : ex (l u) - 1 ∈ ExponentialSumRing (Set.range l) := sub_mem (one_smul ℂ_[p] (ex (l u)) ▸ smul_ex_mem_RR_range 1 u) (one_mem _)
theorem ga_mem_RR_range {σ} {κ : Y.Q → Y.Q} (b : ∀ u, l (κ u) = cyclotomicScalar σ * σ • l u) {f} (o : f ∈ ExponentialSumRing (Set.range l)) : ga σ f ∈ ExponentialSumRing (Set.range l) := galoisSeries_mem_exponentialRing σ (by rintro _ ⟨u, rfl⟩; exact ⟨_, b u⟩) o
theorem isCoeffOfOrder_at {V : A.P} {ψ c L} (a : isCoeffOfOrder V ψ c 0 L) : A.bz ψ c V = L := sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε y => by
  obtain ⟨_, _, _, y, w⟩ := isCoeffOfOrder_iff.1 a ε y
  simpa using w _ y.2.1))
section
variable {V : Fin Y.r → A.P} {d : Fin Y.r → ℕ} {B : Matrix (Fin Y.r) (Fin Y.r) (identityComponentFunctions l)} {μ : Fin Y.r → identityComponentFunctions l} (H : ∀ n, μ n ≠ 0 ∧
  (∀ q : identityComponentPoints l, (fun k => (B n k).1 q, (μ n).1 q) ∈ coeffOrderGraph (V n) (d n) q.1.2) ∧ ∀ m > n, ∀ q : identityComponentPoints l, (fun k => (B m k).1 q, 0) ∈ coeffOrderGraph (V n) (d n) q.1.2)
include H
theorem adjugate_quotient_mem_coeffOrderGraph (q : identityComponentPoints l) (o : (∏ n, μ n).1 q ≠ 0) : B.det.1 q ≠ 0 ∧ ∀ j w,
    (∀ L, (∀ n < j, (w, 0) ∈ coeffOrderGraph (V n) (d n) q.1.2) → (w, L) ∈ coeffOrderGraph (V j) (d j) q.1.2 → ∑ k, (μ j * B.adjugate k j).1 q * w k = B.det.1 q * L) ∧
    ((∀ n < j, ∑ k, (μ n * B.adjugate k n).1 q * w k = 0) → (w, (∑ k, (μ j * B.adjugate k j).1 q * w k) / B.det.1 q) ∈ coeffOrderGraph (V j) (d j) q.1.2) := by
  let π : identityComponentFunctions l →+* ℂ_[p] := (Pi.evalRingHom _ q).comp (identityComponentFunctions l).subtype
  have e1 : ∀ (w : Fin Y.r → ℂ_[p]) n, π (μ n) * (w ᵥ* π.mapMatrix B.adjugate) n = ∑ k, (μ n * B.adjugate k n).1 q * w k := fun w n => by
    rw [Matrix.vecMul, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (mul_left_comm (π (μ n)) (w k) (π (B.adjugate k n))).trans (mul_comm _ _)
  have := adjugate_coord_mem_graph_of_triangular (fun n => coeffOrderGraph (V n) (d n) q.1.2) (fun n L y => isCoeffOfOrder_unique y.2 (coeffOrderGraph (V n) (d n) q.1.2).zero_mem.2)
    (π.mapMatrix B) (fun n => π (μ n)) fun n => ⟨Finset.prod_ne_zero_iff.1 ((map_prod π μ .univ).symm.trans_ne o) n (Finset.mem_univ _), (H n).2.1 q, fun k y => (H n).2.2 k y q⟩
  simp only [← RingHom.map_det, ← RingHom.map_adjugate, e1] at this
  exact this
include hl
theorem prod_ne_zero_and_det_ne_zero₂ : ∏ n, μ n ≠ 0 ∧ B.det ≠ 0 := by
  obtain ⟨_, γ, -, gi, -⟩ := exists_injective_germ_at_one hl
  have := gi.isDomain γ
  have m0 : ∏ n, μ n ≠ 0 := Finset.prod_ne_zero_iff.2 fun n _ => (H n).1
  exact ⟨m0, fun o => m0 (Subtype.ext (funext fun q => by_contra fun y => (adjugate_quotient_mem_coeffOrderGraph H q y).1 (by rw [o]; rfl)))⟩
set_option maxHeartbeats 400000 in
theorem galois_adjugate_eq_sum_lower (tg : A.IsProPGroupOfCurve₂) (t : ∀ j, ∀ n ≤ d j, isCoeffOfOrder (V j) 1 l n 0) {pt : ℂ_[p] → identityComponentPoints l} {γ : identityComponentFunctions l →+* ℂ_[p]⟦X⟧}
    (hpt : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → (pt z).1.1 = z ∧ ∀ u, (pt z).1.2.1 u = exp (z * l u)) (gi : Function.Injective γ) (g1 : ∀ F, γ F ∈ ExponentialSumRing (Set.range l)) (g2 : ∀ F, (γ F, F.1 ∘ pt) ∈ k2T p)
    {s κ} {g : Fin Y.r → X.Au} {M : Matrix (Fin Y.r) (Fin Y.r) ℂ_[p]⟦X⟧} (G : A.IsCompatibleAutomorphismPair s κ) (st : s A.t = A.t) (b : ∀ u, l (κ u) = cyclotomicScalar (X.res s) * X.res s • l u) (u : ∀ j, g j ∈ A.J ∧ s • (V j).1 = g j • (V j).1)
    (mr : ∀ n m, M n m ∈ ExponentialSumRing (Set.range l)) (gM : ∀ n m, (M n m, fun z => flagGaloisElementMatrix (X.res s) κ (pt ((X.res s)⁻¹ • (cyclotomicScalar (X.res s) * z))).1.2.1 (pt z).1.2.1 n m) ∈ k2T p) (j) :
    ∃ (c : ℂ_[p]⟦X⟧) (a : Fin Y.r → ℂ_[p]⟦X⟧), c ≠ 0 ∧ c ∈ ExponentialSumRing (Set.range l) ∧ (∀ n, a n ∈ ExponentialSumRing (Set.range l)) ∧ ∀ k,
        c * (zC p (X.χ s) • ex (l (A.π (g j))) * ga (X.res s) (γ B.det) * (∑ n, γ (μ j * B.adjugate n j) * M n k) - γ B.det * (ex (l (Y.x 0)) - 1) * ga (X.res s) (γ (μ j * B.adjugate k j))) =
          ∑ n with n < j, a n * ga (X.res s) (γ (μ n * B.adjugate k n)) := by
  have := gi.isDomain γ
  have tz := form_sub_one_eq_mul_of_identityComponentPoints (A := A) hl
  replace t : ∀ (q : identityComponentPoints l) j, ∀ n ≤ d j, isCoeffOfOrder (V j) q.1.2.1 (q.1.2.1 - 1) n 0 := fun q j n y => ((t j n y).const_mul_left q.1.1).congr_left fun W => by rw [tz, zero_mul, sub_zero, sub_zero]
  obtain ⟨m0, d0⟩ := prod_ne_zero_and_det_ne_zero₂ hl H
  let γ' : identityComponentFunctions l →+* ℂ_[p]⟦X⟧ := (seriesGaloisRingEquiv (X.res s)).toRingHom.comp γ
  have gi' : Function.Injective γ' := (seriesGaloisRingEquiv (X.res s)).injective.comp gi
  have r' : ∀ F, γ' F ∈ ExponentialSumRing (Set.range l) := fun F => ga_mem_RR_range b (g1 F)
  refine (exists_det_mul_eq_sum_adjugate (ExponentialSumRing (Set.range l)) (γ'.mapMatrix B) (fun n => γ' (μ n)) (fun k => zC p (X.χ s) • ex (l (A.π (g j))) * γ' B.det * (∑ n, γ (μ j * B.adjugate n j) * M n k) -
    γ B.det * (ex (l (Y.x 0)) - 1) * γ' (μ j * B.adjugate k j)) (fun _ _ => r' _) (fun _ => r' _) (fun k => sub_mem (mul_mem (mul_mem (smul_ex_mem_RR_range _ _) (r' _)) (sum_mem fun n _ => mul_mem (g1 _) (mr n k)))
      (mul_mem (mul_mem (g1 _) (exp_sub_one_mem_ring_of_range _)) (r' _))) j fun k le => ?_).elim fun a ⟨ar, ha⟩ => ?_
  swap
  · rw [← RingHom.map_det, ← RingHom.map_adjugate] at ha
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ← map_prod, ← map_mul γ'] at ha
    exact ⟨_, a, (map_ne_zero_iff γ' gi').2 (mul_ne_zero d0 m0), r' _, ar, ha⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = if k = j then μ j else 0 := ⟨_, rfl⟩
  have n1 : ∀ q : identityComponentPoints l, (fun m => (B k m).1 q, ν.1 q) ∈ coeffOrderGraph (V j) (d j) q.1.2 := by
    rcases le.eq_or_lt with rfl | lt
    · rw [hν, if_pos rfl]; exact (H j).2.1
    · rw [hν, if_neg lt.ne']; exact (H j).2.2 k lt
  have n2 : ∑ m, γ' (B k m) * γ' (μ j * B.adjugate m j) = γ' B.det * γ' ν := by
    have := congrFun (congrFun B.mul_adjugate k) j
    simp only [← map_mul, ← map_sum, mul_left_comm _ (μ j), ← Finset.mul_sum]
    rw [show ∑ m, B k m * _ = _ from this, hν]
    simp [Matrix.one_apply, mul_comm]
  have y := seriesOnDisc_fst_eq (mul_mem (g2 (∏ n, μ n)) (mul_mem (mul_mem (C_mem_seriesOnDisc (cyclotomicScalar (X.res s))) (exp_mem_seriesOnDisc (hl.2 (A.π (g j)) trivial)))
      (sum_mem (t := Finset.univ) fun n _ => mul_mem (g2 (μ j * B.adjugate n j)) (sum_mem (t := Finset.univ) fun m _ => mul_mem (gM n m) (galoisSeries_mem_seriesOnDisc (X.res s) (g2 (B k m)))))))
    (mul_mem (g2 (∏ n, μ n)) (mul_mem (mul_mem (g2 B.det) (sub_mem (exp_mem_seriesOnDisc (hl.2 (Y.x 0) trivial)) (one_mem _))) (galoisSeries_mem_seriesOnDisc (X.res s) (g2 ν)))) fun z y => by
      simp only [Prod.snd_mul, Prod.snd_sum, Prod.snd_sub, Prod.snd_one, Pi.sub_apply, Pi.one_apply, Pi.mul_apply, Finset.sum_apply, Function.comp_apply, ← (hpt z y).2]
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z0 => ?_)
      have tr := fun n w L => coeffOrderGraph_gal (j := d n) (ψ := (pt ((X.res s)⁻¹ • (cyclotomicScalar (X.res s) * z))).1.2) (ψ' := (pt z).1.2) tg G st (u n).1 (u n).2
        (fun u => by rw [(hpt z y).2, (hpt _ ((norm_inv_smul_cyclotomicScalar_mul _ z).symm ▸ y)).2, k2_exp, b u]) (fun m le => ⟨t _ n m le, t _ n m le⟩) (w := w) (L := L)
      have w := ((adjugate_quotient_mem_coeffOrderGraph H (pt z) z0).2 j _).1 _ (fun n lt => by simpa [padicAbsGalois_smul_def] using tr n _ _ ((H n).2.2 k (lt.trans_le le) _)) (tr j _ _ (n1 _))
      have n : cyclotomicScalar (X.res s) * (pt z).1.2.1 (A.π (g j)) ≠ 0 := mul_ne_zero (cyclotomicScalar_ne_zero _) (right_ne_zero_of_mul_eq_one (dp_inv (pt z).1.2.2.1 (q := A.π (g j)) trivial).1)
      rw [← mul_assoc, ← mul_div_assoc, eq_div_iff n, mul_comm] at w
      exact w
  simp only [Prod.fst_mul, Prod.fst_sum, Prod.fst_sub, Prod.fst_one] at y
  replace y : C (zC p (X.χ s)) * ex (l (A.π (g j))) * ∑ n, γ (μ j * B.adjugate n j) * ∑ m, M n m * γ' (B k m) = γ B.det * (ex (l (Y.x 0)) - 1) * γ' ν :=
    mul_left_cancel₀ ((map_ne_zero_iff γ gi).2 m0) y
  rw [show ∑ n, γ (μ j * B.adjugate n j) * ∑ m, M n m * γ' (B k m) = ∑ m, γ' (B k m) * ∑ n, γ (μ j * B.adjugate n j) * M n m by
    simp only [Finset.mul_sum]; exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)] at y
  change ∑ m, γ' (B k m) * _ = 0
  simp only [mul_sub, Finset.sum_sub_distrib, smul_eq_C_mul, mul_left_comm (γ' (B k _)), ← Finset.mul_sum, n2]
  linear_combination γ' B.det * y
end
end
variable {p : ℕ} [Fact p.Prime] {Z : ClosedCurveField p} {Y : rfG p} {l : Y.Q → ℂ_[p]} {d : Y.Q → ℂ_[p]⟦X⟧} {A : Cu Z Y.Q} (hl : IsBoundedHom ⊤ l) {V : A.P}
theorem seriesFunctionPair_congr {x F} (a : x ∈ k2T p) (h : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → x.2 z = F z) : (x.1, F) ∈ k2T p := ⟨a.1, fun z o => (a.2 z o).trans (h z o)⟩
include hl
variable (V) in
def formValuesAt (k : Fin (Y.r + 1)) : identityComponentFunctions l := ⟨_, identityComponentFunctions_of fun _ => vnR_yv_of_Hb hl A k V⟩
variable (V) in
def formValueRow (k : Fin Y.r) : identityComponentFunctions l := formValuesAt hl V k.succ
theorem formValueRow_v (v : Fin Y.r → identityComponentFunctions l) (q : identityComponentPoints l) : (formValueRow hl V ⬝ᵥ v).1 q = A.bz q.1.2.1 (classOfCoordinates q.1.2 fun k => (v k).1 q) V := by
  rw [(classOfCoordinates_z _ _).2.2, dotProduct, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm (G := ℂ_[p]) _ _
variable {pt : ℂ_[p] → identityComponentPoints l} {γ : identityComponentFunctions l →+* ℂ_[p]⟦X⟧} (hpt : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → (pt z).1.1 = z ∧ ∀ u, (pt z).1.2.1 u = exp (z * l u)) (g2 : ∀ F, (γ F, F.1 ∘ pt) ∈ k2T p)
include hpt g2
theorem coeff_formValueRow_isLittleO (jl : LeadingCoefficientEstimate) (jm : VanishingOrderRises) {j : ℕ} (t : ∀ n ≤ j, isCoeffOfOrder V 1 l n 0) {v μ} (m : (v, μ) ∈ coeffOrderGraphOverRing V j l) (n : ℕ) :
    (fun W => coeff n (γ (formValueRow hl W ⬝ᵥ v)) - coeff n (γ μ) * localParameterAt V W ^ j) =o[nearbyPlacesFilter V] fun W => localParameterAt V W ^ j := by
  have p1 := rw_p1 (p := p)
  obtain ⟨M, hM⟩ := (form_isBigO_localParameterAt_pow (j := j + 1) hl jm fun n y => t n (by omega)).bound
  have o : ∀ z : {z : ℂ_[p] // ‖z‖ < (p : ℝ)⁻¹}, isLevelPointIdentityComponent 0 l (pt z).1.1 (pt z).1.2 := fun z =>
    ⟨by rw [(hpt z z.2).1, pow_zero]; exact z.2.le.trans (inv_le_one_of_one_le₀ p1.le), fun u _ => by rw [(hpt z z.2).1, (hpt z z.2).2]⟩
  choose K hK using fun k => identityComponentFunctions_bd hl (v k).2 0
  obtain ⟨L, U⟩ := exists_uniform_coeffOfOrder (V := V) (j := j) (K := ∑ k, K k) (M := p ^ 0 * M) jl jm (fun z : {z : ℂ_[p] // ‖z‖ < (p : ℝ)⁻¹} => (classOfCoordinates_z (A := A) (pt z).1.2 fun k => (v k).1 (pt z)).1) (fun z u => by
    rw [classOfCoordinates, Fintype.linearCombination_apply, Finset.sum_apply]
    exact norm_sum_le_of_le _ fun k _ => (norm_mul_le_mul_of_le_of_le (hK k _ (o z)) (norm_ec_single_le_one _ _ _)).trans_eq (mul_one _)) (fun ε ε0 => by
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_lt (cocycle_continuous_and_map_mul hl.1).2.1.norm (continuous_const (y := ε))) (by simpa [dp_one hl.1] using ε0)
    refine ⟨N.toOpenSubgroup, fun z u m => ?_⟩
    rw [(hpt z z.2).2, (norm_exp_sub_one_and_norm_exp_le Y.odd (norm_mul_line_le_inv hl z.2 trivial)).1]
    exact norm_mul_le_of_le_one_of_le₃ (z.2.le.trans (inv_le_one_of_one_le₀ p1.le)) (le_of_lt (hN m))) (fun z => (m (pt z)).1) (hM.mono fun W w z => by
    rw [form_sub_one_eq_mul_of_identityComponentPoints hl, mul_assoc, ← norm_pow]
    exact norm_mul_le_mul_of_le_of_le (o z).1 w)
  have L1 : ∀ z, L z = μ.1 (pt z) := fun z => isCoeffOfOrder_unique (isCoeffOfOrder_iff.2 fun ε a => (U ε a).mono fun W w => w z) (m (pt z)).2
  obtain ⟨ρ, r0, r1⟩ := NormedField.exists_norm_lt ℂ_[p] (k2_p0 (p := p))
  refine isLittleO_iff.2 fun ε a => (U (ε * ‖ρ‖ ^ n) (by positivity)).mono fun W w => ?_
  obtain ⟨⟨_, b⟩, c⟩ := sub_mem (g2 (formValueRow hl W ⬝ᵥ v)) (mul_mem (g2 μ) (C_mem_seriesOnDisc (localParameterAt V W ^ j)))
  have := mp_max b r1 (fun z y => by
    have := w ⟨z, y.trans_lt r1⟩
    rw [L1, ← formValueRow_v hl] at this
    exact (congrArg norm (c z (y.trans_lt r1))).trans_le this) n
  rw [mul_right_comm, mul_le_mul_iff_left₀ (by positivity)] at this
  simpa only [Prod.fst_sub, Prod.fst_mul, map_sub, coeff_mul_C] using this
theorem corner_jet_isLittleO {v} {a b : ℂ_[p]⟦X⟧} (a0 : a ≠ 0) (ho : ∀ W, ∃ E, (fun k => γ (formValueRow hl W k)) ⬝ᵥ v + b * A.bz 1 l W • X = a * E ∧ coeff 0 E = A.bz 1 (fun y => coeff 0 (d y)) W ∧
    coeff 1 E = A.co 1 l (fun y => coeff 0 (d y)) (fun y => coeff 1 (d y)) W) (b0 : A.bz 1 (fun y => coeff 0 (d y)) = 0) {B : Matrix (Fin Y.r) (Fin Y.r) (identityComponentFunctions l)} {α} {δ : ℂ_[p]⟦X⟧} (d0 : δ ≠ 0) (hv : δ • v = α ᵥ* γ.mapMatrix B)
    {j : ℕ} (t : ∀ n ≤ j, isCoeffOfOrder V 1 l n 0) {ν : Fin Y.r → identityComponentFunctions l} (m : ∀ n, α n = 0 ∨ (B n, ν n) ∈ coeffOrderGraphOverRing V j l) :
    ∃ L, (ν = 0 → L = 0) ∧ (fun W => A.co 1 l (fun y => coeff 0 (d y)) (fun y => coeff 1 (d y)) W - L * localParameterAt V W ^ j) =o[nearbyPlacesFilter V] fun W => localParameterAt V W ^ j := by
  obtain ⟨N, u, hu, u0⟩ : ∃ (N : ℕ) (u : ℂ_[p]⟦X⟧), X ^ N * u = δ * a ∧ coeff 0 u ≠ 0 := ⟨_, _, X_pow_order_mul_divXPowOrder, by simpa using coeff_order (mul_ne_zero d0 a0)⟩
  refine ⟨(coeff 0 u)⁻¹ * ∑ n, ∑ k ∈ Finset.HasAntidiagonal.antidiagonal (1 + N), coeff k.1 (α n) * coeff k.2 (γ (ν n)), by rintro rfl; simp, (isLittleO_const_mul_left_iff u0).1 (((IsLittleO.sum (s := .univ) fun n _ =>
    IsLittleO.sum (s := Finset.HasAntidiagonal.antidiagonal (1 + N)) (A := fun (k : ℕ × ℕ) (W : A.P) => coeff k.1 (α n) * (coeff k.2 (γ (formValueRow hl W ⬝ᵥ B n)) - coeff k.2 (γ (ν n)) * localParameterAt V W ^ j)) fun k _ => ?_).add
      ((t j le_rfl).const_mul_left (coeff (1 + N) (δ * (b * X))))).congr_left fun W => ?_)⟩
  · exact (m n).elim (fun o => by simp [o]) fun o => (coeff_formValueRow_isLittleO hl hpt g2 leadingCoefficientEstimate_holds jetGauge_holds t o _).const_mul_left _
  obtain ⟨E, e1, e2, e3⟩ := ho W
  have := congrArg (fun y => coeff (1 + N) (δ * y)) e1
  rw [b0] at e2
  simp only [mul_add, ← mul_assoc δ a, ← hu, mul_assoc, coeff_X_pow_mul, mul_smul_comm, map_add, map_smul] at this
  generalize coeff (1 + N) (δ * (b * X)) = y at this ⊢
  rw [← smul_eq_mul, ← dotProduct_smul, hv, show _ ⬝ᵥ _ = ∑ n, α n * γ (formValueRow hl W ⬝ᵥ B n) by
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]; simp [Matrix.mulVec, dotProduct, mul_comm], map_sum, coeff_one_mul, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, e2, e3] at this
  simp only [coeff_mul _ (α _), smul_eq_mul, Pi.zero_apply] at this
  simp only [Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, mul_inv_cancel₀ u0]
  linear_combination this
theorem formValuesAt_dotProduct_exp_sub_one : (fun k => γ (formValuesAt hl V k)) ⬝ᵥ ((ex ∘ l - 1) ∘ Y.x) = A.bz 1 l V • X := by
  have xm : (.X, id) ∈ k2T p := ⟨⟨(p : ℝ)⁻¹, fun k => by rw [coeff_X]; split_ifs with o <;> simp [o]⟩, fun z _ => mp_X z⟩
  have y := seriesOnDisc_fst_eq (sum_mem (t := Finset.univ) fun k _ => mul_mem (g2 (formValuesAt hl V k)) (sub_mem (exp_mem_seriesOnDisc (hl.2 (Y.x k) trivial)) (one_mem _))) (mul_mem (C_mem_seriesOnDisc (A.bz 1 l V)) xm) fun z o => by
    simp only [Prod.snd_mul, Prod.snd_sum, Prod.snd_sub, Prod.snd_one, Pi.sub_apply, Pi.one_apply, Pi.mul_apply, Finset.sum_apply, Function.comp_apply, ← (hpt z o).2, id]
    have := (bz_eq_yv_dotProduct V (cocycle_character_sub_one₂ (pt z).1.2.2.1)).symm.trans (form_sub_one_eq_mul_of_identityComponentPoints hl (pt z) V)
    rw [(hpt z o).1, mul_comm z] at this
    exact this
  simp only [Prod.fst_mul, Prod.fst_sum, Prod.fst_sub, Prod.fst_one] at y
  rw [smul_eq_C_mul]
  exact y
theorem formValuesAt_dotProduct_galois_twist (z0 : A.bz 1 l V = 0) {s g : Z.Au} {κ} (G : A.IsCompatibleAutomorphismPair s κ) (st : s A.t = A.t) (b : ∀ u, l (κ u) = cyclotomicScalar (Z.res s) * Z.res s • l u) (u : g ∈ A.J ∧ s • V.1 = g • V.1)
    {E : Fin (Y.r + 1) → Y.Q → ℂ_[p]⟦X⟧} (gE : ∀ m u, (E m u, fun z => ec ⊤ Y.x (pt z).1.2.1 (Pi.single m 1) u) ∈ k2T p) (e : d = ∑ m, d (Y.x m) • E m) :
    zC p (Z.χ s) • ex (l (A.π g)) * ((fun k => γ (formValuesAt hl V k)) ⬝ᵥ ((ga (Z.res s) ∘ d ∘ κ.symm) ∘ Y.x)) = ga (Z.res s) ((fun k => γ (formValuesAt hl V k)) ⬝ᵥ (d ∘ Y.x)) := by
  have y := fun m => seriesOnDisc_fst_eq (mul_mem (mul_mem (C_mem_seriesOnDisc (cyclotomicScalar (Z.res s))) (exp_mem_seriesOnDisc (hl.2 (A.π g) trivial))) (sum_mem (t := Finset.univ) fun j _ => mul_mem (g2 (formValuesAt hl V j)) (galoisSeries_mem_seriesOnDisc (Z.res s) (gE m (κ.symm (Y.x j))))))
    (galoisSeries_mem_seriesOnDisc (Z.res s) (g2 (formValuesAt hl V m))) fun z o => by
      simp only [Prod.snd_mul, Prod.snd_sum, Pi.mul_apply, Finset.sum_apply, Function.comp_apply, ← (hpt z o).2]
      have q : ∀ u, (pt z).1.2.1 (κ u) = Z.res s • (pt ((Z.res s)⁻¹ • (cyclotomicScalar (Z.res s) * z))).1.2.1 u := fun u => by rw [(hpt z o).2, (hpt _ ((norm_inv_smul_cyclotomicScalar_mul _ z).symm ▸ o)).2, k2_exp, b u]
      have c := (rowFlag_U.2 _ (Pi.single m 1) (pt ((Z.res s)⁻¹ • (cyclotomicScalar (Z.res s) * z))).1.2.2.1).1
      have w := (form_galois_twist_eq G st u.1 c (Zc_galoisExtendCompletion_comp_symm G.1 q c) (fun u => ⟨q u, by simp; rfl⟩) u.2).1
      rw [bz_eq_yv_dotProduct V (Zc_galoisExtendCompletion_comp_symm G.1 q c), form_sub_one_eq_mul_of_identityComponentPoints hl, z0, mul_zero, show Z.res s • (0 : ℂ_[p]) = 0 from map_zero (galoisExtendCompletion _), zero_mul, zero_add] at w
      exact w
  simp only [Prod.fst_mul, Prod.fst_sum] at y
  replace e := fun u => congrArg (seriesGaloisRingEquiv (Z.res s)) (congrFun e u)
  change _ * ∑ k, _ * seriesGaloisRingEquiv _ (d (κ.symm (Y.x k))) = seriesGaloisRingEquiv _ (∑ k, _ * d (Y.x k))
  replace y : ∀ m, C (zC p (Z.χ s)) * ex (l (A.π g)) * ∑ k, γ (formValuesAt hl V k) * seriesGaloisRingEquiv (Z.res s) (E m (κ.symm (Y.x k))) = seriesGaloisRingEquiv (Z.res s) (γ (formValuesAt hl V m)) := y
  simp only [fun k => e (κ.symm (Y.x k)), map_sum, map_mul, ← y, smul_eq_C_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
end ProPGrothendieck.HyperbolicCurves
