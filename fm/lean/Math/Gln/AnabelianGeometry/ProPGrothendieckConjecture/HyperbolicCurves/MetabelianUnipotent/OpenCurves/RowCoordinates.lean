import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.KoszulCocycleGerms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CohomologyCoordinates

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
theorem rc_div {Λ M : Type} [CommRing Λ] [IsDomain Λ] [AddCommGroup M] [Module Λ M] {r : ℕ} (ρ : M →ₗ[Λ] Fin r → Λ) {u : Fin r → Λ} (n : ∀ j, u j ≠ 0) (d : ∀ c j, u j ∣ ρ c j) :
    ∃ R : M →ₗ[Λ] Fin r → Λ, ∀ c j, ρ c j = u j * R c j := by
  choose R hR using d
  exact ⟨⟨⟨R, fun a b => funext fun j => mul_left_cancel₀ (n j) (by rw [← hR, Pi.add_apply, mul_add, ← hR, ← hR, map_add, Pi.add_apply])⟩,
    fun a b => funext fun j => mul_left_cancel₀ (n j) (by simp only [← hR, Pi.smul_apply, RingHom.id_apply, mul_smul_comm, map_smul])⟩, hR⟩
theorem rc_holds : ProPGrothendieck.HyperbolicCurves.RowsAtZerosFirstCase := by
  classical
  rintro p _ Y S _ h x hs ch X A tg nc rfl l G hl wv l0 lw rg hG
  obtain ⟨i, x0⟩ : ∃ i, l (x i) ≠ 0 := not_forall.1 fun o => l0 (funext fun a => (((systemsCocyclesSecondHomology_holds p _ ⊤).2 _ _ hs).2.2.1 _ _ _ _ hl.1 (dp_z0 hl.1) rfl).2 (funext o) trivial)
  obtain ⟨r, e, en⟩ := exists_enumeratesComplementOfPair i
  have U := (m4_H S hs i).U
  obtain ⟨V, T, B, f, v, ⟨f1, B1, B2, ev⟩, fin⟩ := j4_holds p Y S ⊤ h x hs ch X A tg nc rfl r i e l G en hl wv x0 lw rg hG
  obtain ⟨Ψ, F, hΨ, hF, F3⟩ := exists_koszul_cocycle_germs S hs hl i
  let ζ : CharacterSpace₂ p (⊤ : Subgroup Y.Q) := ⟨1, dp_z0 hl.1, fun u o => (o trivial).elim⟩
  have z0 : ∀ j, A.bz 1 l (V j) = 0 := fun j => by rw [hG, (v j).1, coe_Qb_eq_algebraMap, map_zero]
  have zb : ∀ j z, ‖z‖ < (p : ℝ)⁻¹ → A.bz (Ψ z).1 ((Ψ z).1 - 1) (V j) = 0 := fun j z o => by
    rw [((koszulCocycleRows_holds p Y S ⊤ h x hs ch X A i i).2.2.2 l hl).1 _ _ _ (isExponentialOnLine_and_eq_one Y.odd hl ζ o (fun u _ => one_pow (p ^ 0)) _ fun u _ => (hΨ z o u).trans (one_mul _).symm).1, Pi.smul_apply, z0, smul_zero]
  have gB : ∀ j ∈ T, ∀ k, (B j k, fun z => A.bz (Ψ z).1 (kc ⊤ x i (Ψ z).1 (e k)) (V j)) ∈ k2T p := fun j m k =>
    let y := ((v j).2.2 m).2 ζ k rfl
    ⟨y.1, fun z o => (y.2 z _ o fun u _ => (hΨ z o u).trans (one_mul _).symm).symm⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (ex (l (x i)) - 1) ^ 2 := ⟨_, rfl⟩
  have t0 : t ≠ 0 := ht ▸ pow_ne_zero _ (coeff_zero_exp_sub_one_and_ne_zero x0).2
  have t1 : t ∈ ExponentialSumRing (Set.range l) := ht ▸ pow_mem (sub_mem (ex_apply_mem_RR_range _) (one_mem _)) _
  obtain ⟨u, u', u1, u2⟩ : ∃ u u' : Fin r → ℂ_[p]⟦X⟧, (∀ j ∈ T, u j = t ∧ u' j = 1) ∧ ∀ j ∉ T, u j = 1 ∧ u' j = t :=
    ⟨fun j => if j ∈ T then t else 1, fun j => if j ∈ T then 1 else t, fun j m => ⟨if_pos m, if_pos m⟩, fun j m => ⟨if_neg m, if_neg m⟩⟩
  have uu : ∀ j, u' j * u j = t ∧ u j ∈ ExponentialSumRing (Set.range l) ∧ u' j ∈ ExponentialSumRing (Set.range l) := fun j => by
    by_cases m : j ∈ T
    · simp [u1 j m, t1]
    · simp [u2 j m, t1]
  have u0 : ∀ j, u' j ≠ 0 ∧ u j ≠ 0 := fun j => mul_ne_zero_iff.1 ((uu j).1 ▸ t0)
  obtain ⟨R, hR⟩ := rc_div (B.mulVecLin ∘ₗ formalClassCoordinates l x i e) (fun j => (u0 j).2) fun c j => by
    by_cases m : j ∈ T
    · rw [(u1 j m).1, ht, sq]
      change _ ∣ ∑ k, B j k * (_ * (_ - _ * (ex (l (x (e k).swap)) - 1)))
      refine Finset.dvd_sum fun k _ => mul_dvd_mul (exp_sub_one_dvd_of_coeff_zero x0 ?_) (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right (exp_sub_one_dvd_of_coeff_zero x0 (mul_one (ex (l (x (e k).swap)) - 1) ▸ (coeff_exp_sub_one_mul _ 1).1)) _)) _)
      have o : ‖(0 : ℂ_[p])‖ < (p : ℝ)⁻¹ := by simpa using k2_p0 (p := p)
      refine (mp_at_zero _).symm.trans (((gB j m k).2 0 o).trans (Eq.trans (congrArg (A.bz _ · _) (funext fun a => ?_)) (zb j 0 o)))
      exact U.ex (U.k (Ψ 0).2.1 i _) (cocycle_character_sub_one₂ (Ψ 0).2.1) (fun b => by simp [U.v (Ψ 0).2.1, kv, hΨ 0 o]) trivial
    · rw [(u2 j m).1]
      exact one_dvd _
  replace hR : ∀ c j, (B *ᵥ formalClassCoordinates l x i e c) j = u j * R c j := hR
  have hD : ∀ c, Matrix.diagonal u *ᵥ R c = B *ᵥ formalClassCoordinates l x i e c := fun c => funext fun j => (Matrix.mulVec_diagonal _ _ _).trans (hR c j).symm
  have vc := fun d => ht ▸ h1c_vc U x0 hF hs hl.1 en (d := d)
  have o1 : ∀ j ∈ T, ∀ d, IsFormalCocycle l d → coeff 0 (R d j) = A.bz 1 (fun y => coeff 0 (d y)) (V j) ∧ coeff 1 (R d j) = A.co 1 l (fun y => coeff 0 (d y)) (fun y => coeff 1 (d y)) (V j) := fun j m d o => by
    obtain ⟨E, e1, e2⟩ := o1_holds p Y S ⊤ h x hs ch X A tg nc rfl r i e l _ _ d _ _ hl (z0 j) ((v j).2.2 m).2 (vc d o)
    rwa [mul_left_cancel₀ t0 (e1.symm.trans ((u1 j m).1 ▸ hR d j))] at e2
  have dm : ∀ {u : Fin r → ℂ_[p]⟦X⟧}, (∀ j, u j ∈ ExponentialSumRing (Set.range l)) → ∀ j k, Matrix.diagonal u j k ∈ ExponentialSumRing (Set.range l) := fun m j k => by
    rw [Matrix.diagonal_apply]
    split_ifs
    exacts [m j, zero_mem _]
  refine ⟨r, R, V, T, fun j => f j * u' j, ⟨fun d o => ⟨fun q => ⟨t, t0, (ex (l (x i)) - 1) * d (x i), ?_⟩, fun ⟨a, a0, b, q⟩ => funext fun j => ?_⟩, fun k => F (e k), fun k => (hF _).1, ?_⟩, fun κ tv => ?_,
    fun j => ⟨mul_mem (f1 j).1 (uu j).2.2, mul_ne_zero (f1 j).2 (u0 j).1, (v j).1, (v j).2.1, fun m => ⟨fun k c => by_contra fun n => ?_, o1 j m⟩⟩,
    nearOne_mono (nearOne_and ev wv.2) fun s ⟨E, b⟩ κ g ga q j => ?_, fun d o b0 r0 c0 => fin d _ _ (vc d o) b0 (fun j m => (hR d j).trans (by rw [r0 j m, mul_zero])) fun j m => (o1 j m d o).2.symm.trans (c0 j m)⟩
  · have := smul_formalCocycle_eq_sum_formalClassCoordinates hs U hl.1 en hF o
    rw [Matrix.eq_zero_of_mulVec_eq_zero B2 ((hD d).symm.trans (by rw [q, Matrix.mulVec_zero]))] at this
    simpa [ht, smul_sub, smul_smul, sub_eq_zero, sq] using this
  · have := congrArg (formalClassCoordinates l x i e) q
    rw [map_smul, map_smul, formalClassCoordinates_exp_sub_one, smul_zero, smul_eq_zero, or_iff_right a0] at this
    simpa [this, (u0 j).2] using hR d j
  · refine right_ne_zero_of_mul (a := (Matrix.diagonal u).det) ?_
    rw [← Matrix.det_mul, show Matrix.diagonal u * _ = t • B from Matrix.ext fun j k => by
      rw [Matrix.diagonal_mul, Matrix.of_apply, ← hR, rc_id en hF, ← ht]; simp [mul_comm], Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ t0) B2
  · have g1 : HyperbolicCurves.ga (1 : padicAbsGaloisGroup p) = id := funext fun _ => k2_g1
    refine ⟨B.det * t * t, mul_mem (mul_mem (rc_mem B1).1 t1) t1, .diagonal u' * B * (Matrix.of fun j k => formalClassCoordinates l x i e (F (e k) ∘ κ.symm) j) * B.adjugate * .diagonal u,
      ⟨mul_ne_zero (mul_ne_zero B2 t0) t0, fun d o => ?_⟩,
      rc_mul (rc_mul (rc_mul (rc_mul (dm fun j => (uu j).2.2) B1) fun j k => formalClassCoordinates_mem_seriesRing (fun a => (F3 _ _).1) j) (rc_mem B1).2) (dm fun j => (uu j).2.1)⟩
    have := rc_tw U (σ := 1) (κ := κ) (fun a => by simp [tv.2 l hl.1 a trivial, cyclotomicScalar, k2_1]) hs hl.1 en hF o
    simp only [show ⇑(seriesGaloisRingEquiv (1 : padicAbsGaloisGroup p)) = id from g1, g1, Function.id_comp, id, ← ht] at this
    rw [← Matrix.mulVec_mulVec, hD, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ B.adjugate, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, ← this,
      Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, hR, ← mul_assoc (u' j), (uu j).1, mul_assoc]
  · have m' := (v k).2.1.2 (rc_val c lw ((v j).2.1.1 m))
    obtain ⟨g, g1, g2⟩ := c
    have := congrFun (Matrix.eq_zero_of_vecMul_eq_zero B2 (v := Pi.single k 1 - Pi.single j (ex (l (A.π g)))) (funext fun a => by
      have y := seriesOnDisc_fst_eq (gB k m' a) (mul_mem (exp_mem_seriesOnDisc (hl.2 (A.π g) trivial)) (gB j m a)) fun z o => (formValue_smul_place g1 g2 (U.k (Ψ z).2.1 i _) (zb j z o)).trans (by rw [hΨ z o]; rfl)
      simpa [Matrix.sub_vecMul, sub_eq_zero] using y)) k
    simp [Ne.symm n] at this
  have w : ∀ a, l (κ a) = cyclotomicScalar (X.res s) * X.res s • l a := fun a => by rw [b κ ga a trivial, pow_one]; rfl
  have gr : ∀ {f}, f ∈ ExponentialSumRing (Set.range l) → seriesGaloisRingEquiv (X.res s) f ∈ ExponentialSumRing (Set.range l) := galoisSeries_mem_exponentialRing _ (by rintro _ ⟨a, rfl⟩; exact ⟨_, w a⟩)
  obtain ⟨c, a, c0, a0, E⟩ := E κ g ζ (.of fun j k => formalClassCoordinates l x i e (HyperbolicCurves.ga (X.res s) ∘ F (e k) ∘ κ.symm) j) ga q rfl (isGermAt_formalClassCoordinates_galois U w hl hΨ (fun k a => (F3 k a).2) rfl) j
  have tw := fun d => ht ▸ rc_tw U w hs hl.1 en hF (d := d)
  have M1 := rc_mul B1 (B' := .of fun j k => formalClassCoordinates l x i e (HyperbolicCurves.ga (X.res s) ∘ F (e k) ∘ κ.symm) j) fun j k => formalClassCoordinates_mem_seriesRing (fun a => gr (F3 _ _).1) j
  have e1 : zC p (X.χ s) • ex (l (A.π (g j))) ∈ ExponentialSumRing (Set.range l) := by rw [smul_eq_C_mul, mul_comm]; exact exp_mul_C_mem_exponentialRing (Set.mem_range_self _) _
  rw [← ht] at E
  simp only [show HyperbolicCurves.ga (X.res s) = seriesGaloisRingEquiv (X.res s) from rfl] at E tw M1 ⊢
  generalize zC p (X.χ s) • ex (l (A.π (g j))) = ε at E e1 ⊢
  generalize seriesGaloisRingEquiv (X.res s) = σ at E tw M1 gr ⊢
  generalize (Matrix.of fun j k => formalClassCoordinates l x i e (σ ∘ F (e k) ∘ κ.symm) j) = M at E tw M1
  have B3 : ∀ j k, B.map σ j k ∈ ExponentialSumRing (Set.range l) := fun j k => gr (B1 j k)
  obtain ⟨a', a1, a2⟩ := rc_alg B3 (y := fun k => ε * σ (f j) * (B * M) j k - f j * t * σ (B j k)) (a := fun n => if n < j then a n else 0)
    (fun k => sub_mem (mul_mem (mul_mem e1 (gr (f1 j).1)) (M1 j k)) (mul_mem (mul_mem (f1 j).1 t1) (B3 j k))) c0 (funext fun k => (E k).trans (by
      simp [Finset.sum_filter, Matrix.vecMul, dotProduct]))
  refine ⟨(B.map σ).det * u j * σ (u j), a', mul_ne_zero (mul_ne_zero (σ.toRingHom.map_det B ▸ (map_ne_zero_iff σ σ.injective).2 B2 :) (u0 j).2) ((map_ne_zero_iff σ σ.injective).2 (u0 j).2),
    mul_mem (mul_mem (rc_mem B3).1 (uu j).2.1) (gr (uu j).2.1), fun n => ⟨(a1 n).1, fun o => (a1 n).2 (by simp [a0 n o])⟩, fun d o => ?_⟩
  have sR : ∀ n, (B.map σ *ᵥ (σ ∘ formalClassCoordinates l x i e d)) n = σ (u n) * σ (R d n) := fun n => by
    rw [← map_mul, ← hR]
    exact (σ.toRingHom.map_mulVec B _ n).symm
  have y1 : ((B * M) *ᵥ (σ ∘ formalClassCoordinates l x i e d)) j = σ t * (u j * R (σ ∘ d ∘ κ.symm) j) := by rw [← Matrix.mulVec_mulVec, ← tw d o, Matrix.mulVec_smul, Pi.smul_apply, hR, smul_eq_mul]
  have y := congrArg (· ⬝ᵥ (σ ∘ formalClassCoordinates l x i e d)) a2
  simp only [smul_dotProduct, ← Matrix.dotProduct_mulVec] at y
  rw [show _ ⬝ᵥ (σ ∘ formalClassCoordinates l x i e d) = ε * σ (f j) * ((B * M) *ᵥ (σ ∘ formalClassCoordinates l x i e d)) j - f j * t * (B.map σ *ᵥ (σ ∘ formalClassCoordinates l x i e d)) j by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, Matrix.map_apply, sub_mul, mul_assoc], y1, sR, smul_eq_mul, dotProduct] at y
  rw [Finset.sum_filter, ← Finset.sum_congr rfl (f := fun n => a' n * (B.map σ *ᵥ (σ ∘ formalClassCoordinates l x i e d)) n) fun n _ => ?_, ← y, ← (uu j).1, map_mul, map_mul]
  · ring
  rw [sR]
  split_ifs with lt
  · by_cases m : n ∈ T
    · simp [(a1 n).2 (by simp [a0 n (.inr m)])]
    · simp [u2 n m]
  · rw [(a1 n).2 (if_neg lt), zero_mul]
end ProPGrothendieck.HyperbolicCurves
