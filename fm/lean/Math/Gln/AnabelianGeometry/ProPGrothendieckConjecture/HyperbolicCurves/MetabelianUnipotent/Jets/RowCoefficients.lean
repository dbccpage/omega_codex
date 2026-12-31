import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Jets.Flag

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Asymptotics NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {h r : ℕ} {x : Ix h → Y.Q} (fr : Y.IsSurfaceSystemOf ⊤ x) {A : Cu X Y.Q} (i : Ix h) (e : Fin r → Ix h)
  {l : Y.Q → ℂ_[p]} (hl : IsBoundedHom ⊤ l)
theorem formValue_eq_of_isJetCoefficient_zero {V : A.P} {ψ c L} (a : isJetCoefficient V ψ c 0 L) : A.bz ψ c V = L := sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε y => by
  obtain ⟨_, _, _, y, w⟩ := isJetCoefficient_iff_eventually_norm_le.1 a ε y
  simpa using w _ y.2.1))
section
variable {V : Fin r → A.P} {d : Fin r → ℕ} {B : Matrix (Fin r) (Fin r) (identityComponentFunctions₂ l)} {μ : Fin r → identityComponentFunctions₂ l} (H : ∀ n, μ n ≠ 0 ∧
  (∀ q : identityComponentPoints₂ l, (fun k => (B n k).1 q, (μ n).1 q) ∈ jetCoeffGraph S fr i e (V n) (d n) q.1.2) ∧ ∀ m > n, ∀ q : identityComponentPoints₂ l, (fun k => (B m k).1 q, 0) ∈ jetCoeffGraph S fr i e (V n) (d n) q.1.2)
include H
theorem adjugate_row_mem_coeffGraph (q : identityComponentPoints₂ l) (o : (∏ n, μ n).1 q ≠ 0) : B.det.1 q ≠ 0 ∧ ∀ j w,
    (∀ L, (∀ n < j, (w, 0) ∈ jetCoeffGraph S fr i e (V n) (d n) q.1.2) → (w, L) ∈ jetCoeffGraph S fr i e (V j) (d j) q.1.2 → ∑ k, (μ j * B.adjugate k j).1 q * w k = B.det.1 q * L) ∧
    ((∀ n < j, ∑ k, (μ n * B.adjugate k n).1 q * w k = 0) → (w, (∑ k, (μ j * B.adjugate k j).1 q * w k) / B.det.1 q) ∈ jetCoeffGraph S fr i e (V j) (d j) q.1.2) := by
  let π : identityComponentFunctions₂ l →+* ℂ_[p] := (Pi.evalRingHom _ q).comp (identityComponentFunctions₂ l).subtype
  have e1 : ∀ (w : Fin r → ℂ_[p]) n, π (μ n) * (w ᵥ* π.mapMatrix B.adjugate) n = ∑ k, (μ n * B.adjugate k n).1 q * w k := fun w n => by
    rw [Matrix.vecMul, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (mul_left_comm (π (μ n)) (w k) (π (B.adjugate k n))).trans (mul_comm _ _)
  have := adjugate_coord_mem_graph_of_triangular (fun n => jetCoeffGraph S fr i e (V n) (d n) q.1.2) (fun n L y => isJetCoefficient_unique y.2 (jetCoeffGraph S fr i e (V n) (d n) q.1.2).zero_mem.2)
    (π.mapMatrix B) (fun n => π (μ n)) fun n => ⟨Finset.prod_ne_zero_iff.1 ((map_prod π μ .univ).symm.trans_ne o) n (Finset.mem_univ _), (H n).2.1 q, fun k y => (H n).2.2 k y q⟩
  simp only [← RingHom.map_det, ← RingHom.map_adjugate, e1] at this
  exact this
include hl
theorem prod_ne_zero_and_det_ne_zero : ∏ n, μ n ≠ 0 ∧ B.det ≠ 0 := by
  obtain ⟨_, γ, -, gi, -⟩ := exists_injective_germ_hom_at_one hl
  have := gi.isDomain γ
  have m0 : ∏ n, μ n ≠ 0 := Finset.prod_ne_zero_iff.2 fun n _ => (H n).1
  exact ⟨m0, fun o => m0 (Subtype.ext (funext fun q => by_contra fun y => (adjugate_row_mem_coeffGraph S fr i e H q y).1 (by rw [o]; rfl)))⟩
set_option maxHeartbeats 400000 in
theorem galois_adjugate_row_eq_sum_earlier_rows (tg : A.IsProPGroupOfCurve₂) (en : EnumeratesComplementOfPair₂ i e) (wv : A.HasWeight₂ ⊤ 1 l) (t : ∀ j, ∀ n ≤ d j, isJetCoefficient (V j) 1 l n 0) {pt : ℂ_[p] → identityComponentPoints₂ l} {γ : identityComponentFunctions₂ l →+* ℂ_[p]⟦X⟧}
    (hpt : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → (pt z).1.1 = z ∧ ∀ u, (pt z).1.2.1 u = exp (z * l u)) (gi : Function.Injective γ) (g2 : ∀ F, (γ F, F.1 ∘ pt) ∈ k2T p) :
    HoldsNearIdentity₃ X fun s => ∀ κ (g : Fin r → X.Au) (o : CharacterSpace₂ p ⊤) (M : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧), A.IsCompatibleAutomorphismPair s κ → (∀ j, g j ∈ A.J ∧ s • (V j).1 = g j • (V j).1) → o.1 = 1 →
      (∀ j k, IsGermAt l o (fun ψ => my ⊤ x i e κ ψ.1 j k) (M j k)) → ∀ j, ∃ (c : ℂ_[p]⟦X⟧) (a : Fin r → ℂ_[p]⟦X⟧), c ≠ 0 ∧ ∀ k,
        c * (zC p (X.χ s) • ex (l (A.π (g j))) * ga (X.res s) (γ B.det) * (∑ n, γ (μ j * B.adjugate n j) * M n k) - γ B.det * (ex (l (x i)) - 1) ^ 2 * ga (X.res s) (γ (μ j * B.adjugate k j))) =
          ∑ n with n < j, a n * ga (X.res s) (γ (μ n * B.adjugate k n)) := by
  have := gi.isDomain γ
  have tz := formValue_sub_one_eq_mul_on_identityComponent (A := A) S fr i hl
  replace t : ∀ (q : identityComponentPoints₂ l) j, ∀ n ≤ d j, isJetCoefficient (V j) q.1.2.1 (q.1.2.1 - 1) n 0 := fun q j n y => ((t j n y).const_mul_left q.1.1).congr_left fun W => by rw [tz, zero_mul, sub_zero, sub_zero]
  obtain ⟨m0, d0⟩ := prod_ne_zero_and_det_ne_zero S fr i e hl H
  refine nearOne_mono (nearOne_and ⟨{A.t}, Set.finite_singleton _, fun s => mem_Fx_singleton_iff.1⟩ wv.2) fun s ⟨st, b⟩ κ g o M ga u o1 hM j => ?_
  let γ' : identityComponentFunctions₂ l →+* ℂ_[p]⟦X⟧ := (seriesGaloisRingEquiv (X.res s)).toRingHom.comp γ
  have gi' : Function.Injective γ' := (seriesGaloisRingEquiv (X.res s)).injective.comp gi
  refine (det_mul_eq_sum_adjugate_of_mulVec_eq_zero (γ'.mapMatrix B) (fun n => γ' (μ n)) (fun k => zC p (X.χ s) • ex (l (A.π (g j))) * γ' B.det * (∑ n, γ (μ j * B.adjugate n j) * M n k) -
    γ B.det * (ex (l (x i)) - 1) ^ 2 * γ' (μ j * B.adjugate k j)) j fun k le => ?_).elim fun a ha => ?_
  swap
  · rw [← RingHom.map_det, ← RingHom.map_adjugate] at ha
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ← map_prod, ← map_mul γ'] at ha
    exact ⟨_, a, (map_ne_zero_iff γ' gi').2 (mul_ne_zero d0 m0), ha⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = if k = j then μ j else 0 := ⟨_, rfl⟩
  have n1 : ∀ q : identityComponentPoints₂ l, (fun m => (B k m).1 q, ν.1 q) ∈ jetCoeffGraph S fr i e (V j) (d j) q.1.2 := by
    rcases le.eq_or_lt with rfl | lt
    · rw [hν, if_pos rfl]; exact (H j).2.1
    · rw [hν, if_neg lt.ne']; exact (H j).2.2 k lt
  have n2 : ∑ m, γ' (B k m) * γ' (μ j * B.adjugate m j) = γ' B.det * γ' ν := by
    have := congrFun (congrFun B.mul_adjugate k) j
    simp only [← map_mul, ← map_sum, mul_left_comm _ (μ j), ← Finset.mul_sum]
    rw [show ∑ m, B k m * _ = _ from this, hν]
    simp [Matrix.one_apply, mul_comm]
  replace b : ∀ u, l (κ u) = cyclotomicScalar (X.res s) * X.res s • l u := fun u => by rw [b κ ga u trivial, pow_one]; rfl
  have gM : ∀ n m, (M n m, fun z => my ⊤ x i e κ (pt z).1.2.1 n m) ∈ k2T p := fun n m => ⟨(hM n m).1, fun z y => ((hM n m).2 z _ y fun u _ => by rw [(hpt z y).2, o1, Pi.one_apply, one_mul]).symm⟩
  have y := seriesOnDisc_fst_eq (mul_mem (g2 (∏ n, μ n)) (mul_mem (mul_mem (C_mem_seriesOnDisc (cyclotomicScalar (X.res s))) (exp_mem_seriesOnDisc (hl.2 (A.π (g j)) trivial)))
      (sum_mem (t := Finset.univ) fun n _ => mul_mem (g2 (μ j * B.adjugate n j)) (sum_mem (t := Finset.univ) fun m _ => mul_mem (gM n m) (galoisSeries_mem_seriesOnDisc (X.res s) (g2 (B k m)))))))
    (mul_mem (g2 (∏ n, μ n)) (mul_mem (mul_mem (g2 B.det) (pow_mem (sub_mem (exp_mem_seriesOnDisc (hl.2 (x i) trivial)) (one_mem _)) 2)) (galoisSeries_mem_seriesOnDisc (X.res s) (g2 ν)))) fun z y => by
      simp only [Prod.snd_mul, Prod.pow_snd, Pi.pow_apply, Prod.snd_sum, Prod.snd_sub, Prod.snd_one, Pi.sub_apply, Pi.one_apply, Pi.mul_apply, Finset.sum_apply, Function.comp_apply, ← (hpt z y).2]
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z0 => ?_)
      have tr := fun n w L => galois_mem_jetCoeffGraph S fr (j := d n) (ψ := (pt ((X.res s)⁻¹ • (cyclotomicScalar (X.res s) * z))).1.2) (ψ' := (pt z).1.2) tg en ga st (u n).1 (u n).2
        (fun u => by rw [(hpt z y).2, (hpt _ ((norm_inv_smul_cyclotomicScalar_mul _ z).symm ▸ y)).2, k2_exp, b u]) (fun m le => ⟨t _ n m le, t _ n m le⟩) (w := w) (L := L)
      have w := ((adjugate_row_mem_coeffGraph S fr i e H (pt z) z0).2 j _).1 _ (fun n lt => by simpa [padicAbsGalois_smul_def] using tr n _ _ ((H n).2.2 k (lt.trans_le le) _)) (tr j _ _ (n1 _))
      have n : cyclotomicScalar (X.res s) * (pt z).1.2.1 (A.π (g j)) ≠ 0 := mul_ne_zero (cyclotomicScalar_ne_zero _) (right_ne_zero_of_mul_eq_one (dp_inv (pt z).1.2.2.1 (q := A.π (g j)) trivial).1)
      rw [← mul_assoc, ← mul_div_assoc, eq_div_iff n, mul_comm] at w
      exact w
  simp only [Prod.fst_mul, Prod.pow_fst, Prod.fst_sum, Prod.fst_sub, Prod.fst_one] at y
  replace y : C (zC p (X.χ s)) * ex (l (A.π (g j))) * ∑ n, γ (μ j * B.adjugate n j) * ∑ m, M n m * γ' (B k m) = γ B.det * (ex (l (x i)) - 1) ^ 2 * γ' ν :=
    mul_left_cancel₀ ((map_ne_zero_iff γ gi).2 m0) y
  rw [show ∑ n, γ (μ j * B.adjugate n j) * ∑ m, M n m * γ' (B k m) = ∑ m, γ' (B k m) * ∑ n, γ (μ j * B.adjugate n j) * M n m by
    simp only [Finset.mul_sum]; exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)] at y
  change ∑ m, γ' (B k m) * _ = 0
  simp only [mul_sub, Finset.sum_sub_distrib, smul_eq_C_mul, mul_left_comm (γ' (B k _)), ← Finset.mul_sum, n2]
  linear_combination γ' B.det * y
end
include hl
theorem exists_jet_rows_galois_triangular (jl : LeadingCoefficientEstimate) (jm : VanishingOrderRises) (b9 : B9) (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) (en : EnumeratesComplementOfPair₂ i e) (wv : A.HasWeight₂ ⊤ 1 l) (x0 : l (x i) ≠ 0) {G} (lw : A.Lw ⊤ G) (rg : ∀ W, A.IsRegularAtPlace ⊤ G W) (hG : ∀ W, A.bz 1 l W = X.ev W G) :
    ∃ (V : Fin r → A.P) (d : Fin r → ℕ) (R : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧) (f δ : ℂ_[p]⟦X⟧), (∀ j, ∀ n ≤ d j, isJetCoefficient (V j) 1 l n 0) ∧ (∀ j, X.ev (V j) G = 0) ∧
      (∀ g, g = f ∨ g = δ ∨ (∃ j k, g = R j k) → g ∈ ExponentialSumRing (Set.range l) ∧ ∃ M, Bd (p : ℝ)⁻¹ M g) ∧ f ≠ 0 ∧ δ ≠ 0 ∧ R.det ≠ 0 ∧
      (∀ z (ψ : CharacterSpace₂ p ⊤), ‖z‖ < (p : ℝ)⁻¹ → (∀ u, ψ.1 u = exp (z * l u)) → sv δ z ≠ 0 → sv f z ≠ 0 ∧ ∀ j w,
        (∀ L, (∀ n < j, (w, 0) ∈ jetCoeffGraph S fr i e (V n) (d n) ψ) → (w, L) ∈ jetCoeffGraph S fr i e (V j) (d j) ψ → ∑ k, sv (R j k) z * w k = sv f z * L) ∧
        ((∀ n < j, ∑ k, sv (R n k) z * w k = 0) → (w, (∑ k, sv (R j k) z * w k) / sv f z) ∈ jetCoeffGraph S fr i e (V j) (d j) ψ)) ∧
      HoldsNearIdentity₃ X fun s => ∀ κ (g : Fin r → X.Au) (o : CharacterSpace₂ p ⊤) (M : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧), A.IsCompatibleAutomorphismPair s κ → (∀ j, g j ∈ A.J ∧ s • (V j).1 = g j • (V j).1) → o.1 = 1 →
        (∀ j k, IsGermAt l o (fun ψ => my ⊤ x i e κ ψ.1 j k) (M j k)) → ∀ j, ∃ (c : ℂ_[p]⟦X⟧) (a : Fin r → ℂ_[p]⟦X⟧), c ≠ 0 ∧ ∀ k,
          c * (zC p (X.χ s) • ex (l (A.π (g j))) * ga (X.res s) f * (R * M) j k - f * (ex (l (x i)) - 1) ^ 2 * ga (X.res s) (R j k)) = ∑ n with n < j, a n * ga (X.res s) (R n k) := by
  obtain ⟨pt, γ, hpt, gi, g1, g2⟩ := exists_injective_germ_hom_at_one hl
  have := gi.isDomain γ
  obtain ⟨t, B, μ, H⟩ := exists_jet_flag_ordered_places S fr i e hl jl jm b9 tg nc en x0 lw rg hG (𝒱 := .univ) (fun W => ⟨W, trivial, 1, ⟨one_mem _, trivial⟩, one_smul _ _⟩) fun _ => False
  replace H := fun n => (⟨(H n).1, (H n).2.1, (H n).2.2.1⟩ : _ ∧ _ ∧ _)
  obtain ⟨m0, d0⟩ := prod_ne_zero_and_det_ne_zero S fr i e hl (B := .of B) H
  refine ⟨fun n => (t n).1.1, fun n => (t n).1.2, .of fun n k => γ (μ n * (Matrix.of B).adjugate k n), γ (Matrix.of B).det, γ (∏ n, μ n), fun n => (t n).2.2,
    fun n => (algebraMap (Qb p) ℂ_[p]).injective ((hG _).symm.trans ((formValue_eq_of_isJetCoefficient_zero ((t n).2.2 0 (Nat.zero_le _))).trans (map_zero _).symm)),
    by rintro _ (rfl | rfl | ⟨_, _, rfl⟩) <;> (try rw [Matrix.of_apply]) <;> exact ⟨g1 _, (g2 _).1⟩, (map_ne_zero_iff γ gi).2 d0, (map_ne_zero_iff γ gi).2 m0, ?_, fun z ψ y w => ?_,
    galois_adjugate_row_eq_sum_earlier_rows S fr i e hl (B := .of B) H tg en wv (fun n => (t n).2.2) hpt gi g2⟩
  · rw [show Matrix.of _ = γ.mapMatrix (.diagonal μ * (Matrix.of B).adjugateᵀ) from Matrix.ext fun _ _ => by simp, ← RingHom.map_det, map_ne_zero_iff γ gi, Matrix.det_mul, Matrix.det_diagonal,
      Matrix.det_transpose, Matrix.det_adjugate]
    exact mul_ne_zero m0 (pow_ne_zero _ d0)
  · obtain rfl : ψ = (pt z).1.2 := Subtype.ext (funext fun u => (w u).trans ((hpt z y).2 u).symm)
    simp only [Matrix.of_apply, show ∀ F, sv (γ F) z = F.1 (pt z) from fun F => (g2 F).2 z y]
    exact adjugate_row_mem_coeffGraph S fr i e (B := .of B) H (pt z)
end
theorem j3_of (jl : ProPGrothendieck.HyperbolicCurves.LeadingCoefficientEstimate) (jm : ProPGrothendieck.HyperbolicCurves.VanishingOrderRises) (b9 : ProPGrothendieck.HyperbolicCurves.B9) : ProPGrothendieck.HyperbolicCurves.J3 := by
  rintro p _ Y S _ h x fr ch X A tg nc rfl r i e l G en hl wv x0 lw rg hG
  obtain ⟨V, _, R, f, _, -, a, b, c, -, d, -, k⟩ := exists_jet_rows_galois_triangular S fr i e hl jl jm b9 tg nc en wv x0 lw rg hG
  exact ⟨V, a, R, fun _ => f, fun _ => ⟨(b f (.inl rfl)).1, c⟩, fun j k => (b _ (.inr (.inr ⟨j, k, rfl⟩))).1, d, k⟩
end ProPGrothendieck.HyperbolicCurves
