import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.JetEigenrows
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.OrthogonalDeformation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Intertwining.LineGerms

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {Λ : Type} [CommRing Λ] {r : ℕ} {K : Subring Λ} {B : Matrix (Fin r) (Fin r) Λ} (hB : ∀ j k, B j k ∈ K)
include hB
theorem rc_mem : B.det ∈ K ∧ ∀ j k, B.adjugate j k ∈ K := by
  obtain ⟨B, rfl⟩ : ∃ B' : Matrix (Fin r) (Fin r) K, K.subtype.mapMatrix B' = B := ⟨fun j k => ⟨_, hB j k⟩, rfl⟩
  rw [← RingHom.map_det, ← RingHom.map_adjugate]
  exact ⟨Subtype.prop _, fun j k => Subtype.prop _⟩
theorem rc_mul {B' : Matrix (Fin r) (Fin r) Λ} (hB' : ∀ j k, B' j k ∈ K) (j k) : (B * B') j k ∈ K := sum_mem (t := .univ) fun n _ => mul_mem (hB j n) (hB' n k)
theorem rc_alg [IsDomain Λ] {y a : Fin r → Λ} (hy : ∀ k, y k ∈ K) {c : Λ} (c0 : c ≠ 0) (h : c • y = a ᵥ* B) :
    ∃ a' : Fin r → Λ, (∀ n, a' n ∈ K ∧ (a n = 0 → a' n = 0)) ∧ B.det • y = a' ᵥ* B := by
  refine ⟨y ᵥ* B.adjugate, fun n => ⟨sum_mem (t := .univ) fun k _ => mul_mem (hy k) ((rc_mem hB).2 k n), fun o => ?_⟩, by rw [Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one]⟩
  have := congrFun (congrArg (· ᵥ* B.adjugate) h) n
  simp only [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one, Matrix.smul_vecMul, Pi.smul_apply, o, smul_eq_mul, mul_zero] at this
  exact (mul_eq_zero.1 this).resolve_left c0
end
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {l : Y.Q → ℂ_[p]} {h r : ℕ} {x : Ix h → Y.Q} {i : Ix h} {e : Fin r → Ix h}
theorem exp_sub_one_dvd_of_coeff_zero {a : ℂ_[p]} (n : a ≠ 0) {f : ℂ_[p]⟦X⟧} (o : coeff 0 f = 0) : ex a - 1 ∣ f := by
  have c := coeff_exp_sub_one_mul a 1
  obtain ⟨g, hg⟩ : X ∣ ex a - 1 := X_dvd_iff.2 (by simpa using c.1)
  rw [mul_one, hg] at c
  rw [hg, IsUnit.mul_right_dvd (isUnit_iff_constantCoeff.2 (IsUnit.mk0 _ (by simpa [n] using c.2.trans_ne (by simpa using n))))]
  exact X_dvd_iff.2 (by simpa using o)
theorem formValue_smul_place {X : ClosedCurveField p} {A : Cu X Y.Q} {V W : A.P} {g : X.Au} (hg : g ∈ A.LayerAutomorphismSet ⊤) (e : g • V.1 = W.1) {ψ c} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (b : A.bz ψ (ψ - 1) V = 0) : A.bz ψ c W = ψ (A.π g) * A.bz ψ c V := by
  have hp := Y.odd
  have r := affine_matrix_cocycle_comp_openSubgroup A.mp ⊤ z
  have m := th_smul_mul_eq_mul_th fieldNaturality_holds hp V.2 r hg (mem_Fx_singleton_iff.1 (A.mp.ft hg.1))
  have t := cr_coboundary fieldNaturality_holds hp V.2 (rc_character_of_affine r) 1
  simp only [one_mul] at t
  rw [th_affine_eq fieldNaturality_holds hp V.2 r, t.symm.trans b, e] at m
  have n : ψ (A.π g) ≠ 0 := left_ne_zero_of_mul_eq_one ((z.2.2.2 _ trivial _ trivial).1.symm.trans (by rw [mul_inv_cancel, z.2.2.1]))
  change th X A.t (fun s => !![(ψ ∘ A.π) s, (c ∘ A.π) s; 0, 1]) W.1 0 1 = _
  generalize th X A.t (fun s => !![(ψ ∘ A.π) s, (c ∘ A.π) s; 0, 1]) W.1 = T at m ⊢
  have m0 := congrFun (congrFun m 0) 0
  have m1 := congrFun (congrFun m 0) 1
  simp [Matrix.mul_apply, n] at m0 m1
  rw [m0, zero_mul, zero_add] at m1
  exact m1
theorem rc_val {X : ClosedCurveField p} {A : Cu X Y.Q} {V W : A.P} (c : A.AreConjugatePlaces₂ ⊤ V W) {G} (lw : A.Lw ⊤ G) (o : V.1.valuation G = V.1.valuation (A.t - X.c (X.ev V A.t))) :
    W.1.valuation G = W.1.valuation (A.t - X.c (X.ev W A.t)) := by
  obtain ⟨q, a, e⟩ := c
  have e1 := ev_smul_apply_of_fixes_c V.2.1 (mem_Fx_Cs_iff.1 (A.mp.rc.2.2.1 a.1)) V.2.2.1
  rw [e, mem_Fx_singleton_iff.1 (A.mp.ft a.1)] at e1
  have k : ∀ {f g}, q f = f → q g = g → V.1.valuation f ≤ V.1.valuation g → W.1.valuation f ≤ W.1.valuation g := fun {f g} u v w => by
    obtain ⟨c, w⟩ := (V.1.valuation_le_iff _ _).1 w
    exact (W.1.valuation_le_iff _ _).2 ⟨⟨q c, e ▸ ValuationSubring.smul_mem_pointwise_smul q c.1 V.1 c.2⟩, by rw [← u, ← w, map_mul, v]⟩
  rw [e1]
  exact le_antisymm (k (lw.1 q a) (parameter_sub_const_mem_fibreSums q a) o.le) (k (parameter_sub_const_mem_fibreSums q a) (lw.1 q a) o.ge)
theorem exists_koszul_cocycle_germs (S : NodalCurveWithGroup p Y.Q Y.g) (hs : Y.IsSurfaceSystemOf ⊤ x) (hl : IsBoundedHom ⊤ l) (i : Ix h) : ∃ (Ψ : ℂ_[p] → CharacterSpace₂ p (⊤ : Subgroup Y.Q)) (F : Ix h → Y.Q → ℂ_[p]⟦X⟧), (∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ u, (Ψ z).1 u = NormedSpace.exp (z * l u)) ∧
    (∀ k, F k ∈ formalCocycleModule l ∧ F k ∘ x = kv i k (ex ∘ l ∘ x - 1)) ∧ ∀ k u, F k u ∈ ExponentialSumRing (Set.range l) ∧ (F k u, fun z => kc ⊤ x i (Ψ z).1 k u) ∈ k2T p := by
  have hp := Y.odd
  have Hd := m4_H S hs i
  have U := Hd.U
  have ch := Hd.ch
  obtain ⟨w0, w1⟩ := (properRingLawsAndGerms_holds p Y S ⊤ h x hs ch).2 l hl
  let ζ : CharacterSpace₂ p (⊤ : Subgroup Y.Q) := ⟨1, dp_z0 hl.1, fun u o => (o trivial).elim⟩
  have : ∀ z : ℂ_[p], ∃ ψ : CharacterSpace₂ p ⊤, ‖z‖ < (p : ℝ)⁻¹ → ∀ u, ψ.1 u = NormedSpace.exp (z * l u) := fun z => by
    by_cases o : ‖z‖ < (p : ℝ)⁻¹
    · exact (k2_pt hp hl ζ o).imp fun _ a _ u => (a u trivial).trans (one_mul _)
    · exact ⟨ζ, fun a => (o a).elim⟩
  choose Ψ hΨ using this
  have gm : ∀ k u, ∃ f ∈ ExponentialSumRing (Set.range l), (f, fun z => kc ⊤ x i (Ψ z).1 k u) ∈ k2T p := fun k u => by
    obtain ⟨⟨f, a, -⟩, b⟩ := (w1 _ _ (w0 _ (Hd.R i k u trivial))).2.2 ζ ⟨0, fun u _ => one_pow _⟩
    exact ⟨f, by simpa using (b f a).1, a.1, fun z o => (a.2 z _ o fun u _ => (hΨ z o u).trans (one_mul _).symm).symm⟩
  choose F g1 F3 using gm
  have ex1 := fun u => exp_mem_seriesOnDisc (hl.2 u trivial)
  obtain ⟨z0, z1, z2⟩ := NormedField.exists_norm_lt ℂ_[p] (k2_p0 (p := p))
  refine ⟨Ψ, F, hΨ, fun k => ⟨⟨fun n => ?_, fun u v => ?_⟩, funext fun j => ?_⟩, fun k u => ⟨g1 k u, F3 k u⟩⟩
  · refine continuous_coeff_of_continuous_series_value z1 n _ 1 (fun u => mp_max (F3 k u).1.choose_spec z2 fun z o => ?_) fun z _ o => ((continuousOn_univ.1 (U.k (Ψ z).2.1 i k).2.1)).congr fun u => ((F3 k u).2 z (o.trans z2)).symm
    exact (congrArg _ ((F3 k u).2 z (o.trans_lt z2))).trans_le (norm_kc_le_one characterDiscOfFreeGroup_holds S hs characteristic_top_surfaceGroup _ i _ trivial)
  · exact seriesOnDisc_fst_eq (F3 k _) (add_mem (F3 k u) (mul_mem (ex1 u) (F3 k v))) fun z o => ((U.k (Ψ z).2.1 i k).2.2.2 u trivial v trivial).2.trans (by rw [hΨ z o]; rfl)
  · obtain ⟨j, rfl⟩ : ∃ k : Ix h, k.swap = j := ⟨j.swap, Sum.swap_swap j⟩
    refine (seriesOnDisc_fst_eq (F3 k (x j.swap)) (sub_mem (mul_mem (sub_mem (ex1 (x i)) (one_mem _)) (intCast_mem _ (if j = k then symplecticIndexSign k else 0))) (mul_mem (sub_mem (ex1 (x k)) (one_mem _)) (intCast_mem _ (if j = i then symplecticIndexSign i else 0))))
      fun z o => ?_).trans ?_
    · simp only [U.v (Ψ z).2.1, kv_swap_eq_ite_sub_ite]
      split_ifs <;> simp [hΨ z o]
    · rw [kv_swap_eq_ite_sub_ite]
      split_ifs <;> simp
theorem ex_apply_mem_RR_range (u) : ex (l u) ∈ ExponentialSumRing (Set.range l) := by simpa using exp_mul_C_mem_exponentialRing (L := Set.range l) ⟨u, rfl⟩ 1
theorem formalClassCoordinates_mem_seriesRing {c : Y.Q → ℂ_[p]⟦X⟧} (o : ∀ u, c u ∈ ExponentialSumRing (Set.range l)) (j) : formalClassCoordinates l x i e c j ∈ ExponentialSumRing (Set.range l) :=
  mul_mem (intCast_mem _ _) (sub_mem (mul_mem (sub_mem (ex_apply_mem_RR_range _) (one_mem _)) (o _)) (mul_mem (o _) (sub_mem (ex_apply_mem_RR_range _) (one_mem _))))
variable {F : Ix h → Y.Q → ℂ_[p]⟦X⟧} {σ : padicAbsGaloisGroup p} {κ : MulAut Y.Q}
theorem rc_id (en : EnumeratesComplementOfPair₂ i e) (hF : ∀ k, F k ∈ formalCocycleModule l ∧ F k ∘ x = kv i k (ex ∘ l ∘ x - 1)) (k) : formalClassCoordinates l x i e (F (e k)) = Pi.single k ((ex (l (x i)) - 1) ^ 2) := by
  funext j
  have : ∀ a, F (e k) (x a) = kv i (e k) (ex ∘ l ∘ x - 1) a := congrFun (hF _).2
  change _ * (_ * F (e k) _ - F (e k) _ * _) = _
  simp only [this, kv_swap_eq_ite_sub_ite, koszulVector_apply_self_eq_zero ((en.2 _).1 ⟨k, rfl⟩).2, if_neg ((en.2 _).1 ⟨j, rfl⟩).1, en.1.eq_iff, Pi.single_apply]
  split_ifs with a
  · subst a
    simp only [Pi.sub_apply, Function.comp_apply, Pi.one_apply]
    linear_combination (ex (l (x i)) - 1) ^ 2 * symplecticSign_mul_self (R := ℂ_[p]⟦X⟧) (e j)
  · simp
variable (U : cocyclesDeterminedByValues₂ p ⊤ x) (w : ∀ u, l (κ u) = cyclotomicScalar σ * σ • l u)
include U w
theorem rc_tw (hs : Y.IsSurfaceSystemOf ⊤ x) (hl : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (en : EnumeratesComplementOfPair₂ i e) (hF : ∀ k, F k ∈ formalCocycleModule l ∧ F k ∘ x = kv i k (ex ∘ l ∘ x - 1)) {d} (o : IsFormalCocycle l d) :
    seriesGaloisRingEquiv σ ((ex (l (x i)) - 1) ^ 2) • formalClassCoordinates l x i e (ga σ ∘ d ∘ κ.symm) = (Matrix.of fun j k => formalClassCoordinates l x i e (ga σ ∘ F (e k) ∘ κ.symm) j) *ᵥ (seriesGaloisRingEquiv σ ∘ formalClassCoordinates l x i e d) := by
  have : seriesGaloisRingEquiv σ ((ex (l (x i)) - 1) ^ 2) • (ga σ ∘ d ∘ κ.symm) = ∑ k, seriesGaloisRingEquiv σ (formalClassCoordinates l x i e d k) • (ga σ ∘ F (e k) ∘ κ.symm) + seriesGaloisRingEquiv σ ((ex (l (x i)) - 1) * d (x i)) • (ex ∘ l - 1) := funext fun u => by
    have := congrArg (seriesGaloisRingEquiv σ) (congrFun (smul_formalCocycle_eq_sum_formalClassCoordinates hs U hl en hF o) (κ.symm u))
    have q : seriesGaloisRingEquiv σ (ex (l (κ.symm u))) = ex (l u) := (galoisSeries_exp σ _).trans (by rw [← w, κ.apply_symm_apply])
    simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Function.comp_apply, smul_eq_mul, map_sum, map_mul, map_sub, map_one, map_pow, q,
      show ga σ = seriesGaloisRingEquiv σ from rfl] at this ⊢
    linear_combination this
  rw [← map_smul, this, map_add, map_smul, formalClassCoordinates_exp_sub_one, smul_zero, add_zero, map_sum]
  funext j
  simp [Matrix.mulVec, dotProduct, mul_comm]
theorem isGermAt_formalClassCoordinates_galois (hl : IsBoundedHom ⊤ l) {Ψ : ℂ_[p] → CharacterSpace₂ p (⊤ : Subgroup Y.Q)} (hΨ : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ u, (Ψ z).1 u = NormedSpace.exp (z * l u)) (F3 : ∀ k u, (F k u, fun z => kc ⊤ x i (Ψ z).1 k u) ∈ k2T p)
    {o : CharacterSpace₂ p (⊤ : Subgroup Y.Q)} (o1 : o.1 = 1) (j k) : IsGermAt l o (fun ψ => my ⊤ x i e κ ψ.1 j k) (formalClassCoordinates l x i e (ga σ ∘ F (e k) ∘ κ.symm) j) := by
  have ex1 := fun u => sub_mem (exp_mem_seriesOnDisc (hl.2 u trivial)) (one_mem _)
  have y := mul_mem (intCast_mem _ (symplecticIndexSign (e j))) (sub_mem (mul_mem (ex1 (x i)) (galoisSeries_mem_seriesOnDisc σ (F3 (e k) (κ.symm (x (e j).swap))))) (mul_mem (galoisSeries_mem_seriesOnDisc σ (F3 (e k) (κ.symm (x i)))) (ex1 (x (e j).swap))))
  refine ⟨y.1, fun z ψ v q => Eq.trans ?_ (y.2 z v).symm⟩
  obtain rfl : ψ = Ψ z := Subtype.ext (funext fun u => by rw [q u trivial, o1, hΨ z v, Pi.one_apply, one_mul])
  have key : (Ψ z).1 ∘ κ = fun u => galoisExtendCompletion σ ((Ψ (σ⁻¹ • (cyclotomicScalar σ * z))).1 u) := funext fun u => by
    rw [Function.comp_apply, hΨ z v, hΨ _ ((norm_inv_smul_cyclotomicScalar_mul _ z).symm ▸ v) u, w u, ← k2_exp]; rfl
  have t := (Ψ (σ⁻¹ • (cyclotomicScalar σ * z))).2.1
  have s := galoisExtendCompletion_continuous σ
  have := fun u => U.ex (U.k (dp_gal s t) i (e k)) (dp_gal s (U.k t i (e k))) (fun a => by
    obtain ⟨a, rfl⟩ : ∃ k, Sum.swap k = a := ⟨a.swap, Sum.swap_swap a⟩
    simp only [U.v t, U.v (dp_gal s t), kv_swap_eq_ite_sub_ite]; split_ifs <;> simp) (show u ∈ ⊤ from trivial)
  simp only [my_apply, signedCocycleCoordinates, key, Function.comp_apply, this, hΨ z v]
  rfl
end ProPGrothendieck.HyperbolicCurves
