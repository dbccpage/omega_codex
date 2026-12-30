import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Intertwining.MatrixCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Intertwining.FormalCocycles

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise Kronecker
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {l : Y.Q → ℂ_[p]} {h r : ℕ} {x : Ix h → Y.Q} {i : Ix h} {e : Fin r → Ix h}
theorem m4_H (S : NodalCurveWithGroup p Y.Q Y.g) (hs : Y.IsSurfaceSystemOf ⊤ x) (i) : analyticCocycleFamilyData p ⊤ x i := analyticCocycleFamilyData_of_analytic_koszulCocycle S characterDiscOfFreeGroup_holds properRingLawsAndGerms_holds properSmallGrowthVanishing_holds qc_holds hs (fun _ _ _ => Iff.rfl) (fun i j _ => kc_apply_mem_la characterDiscOfFreeGroup_holds S hs (fun _ _ _ => Iff.rfl) properRingLawsAndGerms_holds i j) i
theorem line_germs_adjugate_det_ne_zero (S : NodalCurveWithGroup p Y.Q Y.g) (hs : Y.IsSurfaceSystemOf ⊤ x) (hl : IsBoundedHom ⊤ l) (en : EnumeratesComplementOfPair₂ i e) (x0 : l (x i) ≠ 0) {X : ClosedCurveField p} (A : Cu X Y.Q) {H : Type} [Group H] (s : H → X.Au) (κ : H →* MulAut Y.Q) (G : ∀ g, A.IsCompatibleAutomorphismPair (s g) (κ g))
    (σ : H → padicAbsGaloisGroup p) (w : ∀ g u, l (κ g u) = cyclotomicScalar (σ g) * σ g • l u) (D : Subgroup H) (wD : ∀ g ∈ D, ∀ u, l (κ g u) = l u) :
    ∃ (M : H → Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧) (F : Ix h → Y.Q → ℂ_[p]⟦X⟧) (o : CharacterSpace₂ p (⊤ : Subgroup Y.Q)), o.1 = 1 ∧ (∀ g j k, IsGermAt l o (fun ψ => my ⊤ x i e (κ g) ψ.1 j k) (M g j k)) ∧
      (∀ L ⊇ Set.range l, ∀ R : Matrix _ _ _, (∀ j k, R j k ∈ ExponentialSumRing (Set.range l)) → R.det ≠ 0 → m4S (ExponentialSumRing L) D (fun g => seriesGaloisRingEquiv (σ g)) M R ((ex (l (x i)) - 1) ^ 2)) ∧
      (∀ k, F k ∈ formalCocycleModule l ∧ F k ∘ x = kv i k (ex ∘ l ∘ x - 1)) ∧ (∀ g ∈ D, ∀ j k, M g j k = formalClassCoordinates l x i e (F (e k) ∘ (κ g).symm) j) ∧ (∃ ψ : CharacterSpace₂ p ⊤, ψ.1 (x i) ≠ 1 ∧ ∀ a, l a = 0 → ψ.1 a = 1) ∧
      ∀ ψ : CharacterSpace₂ p ⊤, (∀ φ ∈ AnalyticFunctionAlgebra₂ p ⊤, IsGermAt l o φ 0 → φ ψ = 0) → ∀ N (γ : Fin N → H) (c : Fin N → (Fin r × Fin r) × Fin r × Fin r),
        (Matrix.of fun k a => (my ⊤ x i e (κ (γ k)) ψ.1 ⊗ₖ (my ⊤ x i e (κ (γ k)) ψ.1).adjugateᵀ) (c a).1 (c a).2).det ≠ 0 → (Matrix.of fun k a => (M (γ k) ⊗ₖ (M (γ k)).adjugateᵀ) (c a).1 (c a).2).det ≠ 0 := by
  have hp := Y.odd
  have Hd := m4_H S hs i
  have U := Hd.U
  have ch := Hd.ch
  have := Hd.dm
  obtain ⟨_, _, km⟩ := q1_of j_B koszulCocycleRows_holds p Y S ⊤ h x hs ch X A r i e en
  choose a _ ha using fun g => (km ⟨(s g, κ g), G g⟩).2
  obtain ⟨w0, w1⟩ := (properRingLawsAndGerms_holds p Y S ⊤ h x hs ch).2 l hl
  let ζ : CharacterSpace₂ p (⊤ : Subgroup Y.Q) := ⟨1, dp_z0 hl.1, fun u o => (o trivial).elim⟩
  have : ∀ z : ℂ_[p], ∃ ψ : CharacterSpace₂ p ⊤, ‖z‖ < (p : ℝ)⁻¹ → ∀ u, ψ.1 u = NormedSpace.exp (z * l u) := fun z => by
    by_cases o : ‖z‖ < (p : ℝ)⁻¹
    · exact (k2_pt hp hl ζ o).imp fun _ a _ u => (a u trivial).trans (one_mul _)
    · exact ⟨ζ, fun a => (o a).elim⟩
  choose Ψ hΨ using this
  have gm : ∀ φ : AnalyticFunctionAlgebra₂ p ⊤, ∃ f ∈ ExponentialSumRing (Set.range l), IsGermAt l ζ φ f ∧ (f, φ.1 ∘ Ψ) ∈ k2T p := fun φ => by
    obtain ⟨⟨f, a, -⟩, b⟩ := (w1 _ φ (w0 _ φ.2)).2.2 ζ ⟨0, fun u _ => one_pow _⟩
    exact ⟨f, by simpa using (b f a).1, a, a.1, fun z o => (a.2 z _ o fun u _ => (hΨ z o u).trans (one_mul _).symm).symm⟩
  choose γ0 g1 g2 g3 using gm
  let γ : AnalyticFunctionAlgebra₂ p ⊤ →+* ℂ_[p]⟦X⟧ :=
    { toFun := γ0
      map_one' := seriesOnDisc_fst_eq (g3 1) (one_mem _) fun _ _ => rfl
      map_zero' := seriesOnDisc_fst_eq (g3 0) (zero_mem _) fun _ _ => rfl
      map_mul' := fun a b => seriesOnDisc_fst_eq (g3 _) (mul_mem (g3 a) (g3 b)) fun _ _ => rfl
      map_add' := fun a b => seriesOnDisc_fst_eq (g3 _) (add_mem (g3 a) (g3 b)) fun _ _ => rfl }
  have ex1 := fun u => exp_mem_seriesOnDisc (hl.2 u trivial)
  have ci : ∀ g, Continuous (κ g).symm := fun g => by simpa using (G g⁻¹).1
  have mu : ∀ g τ, (∀ u, l (κ g u) = cyclotomicScalar τ * τ • l u) → ∀ g', (a g).map γ * ((a g').map γ).map (seriesGaloisRingEquiv τ) = seriesGaloisRingEquiv τ ((ex (l (x i)) - 1) ^ 2) • (a (g * g')).map γ := fun g τ b g' => by
    ext1 j k
    have y := seriesOnDisc_fst_eq (sum_mem (t := Finset.univ) fun m _ => mul_mem (g3 (a g j m)) (galoisSeries_mem_seriesOnDisc τ (g3 (a g' m k)))) (mul_mem (pow_mem (sub_mem (ex1 (κ g (x i))) (one_mem _)) 2) (g3 (a (g * g') j k))) fun z o => by
      have key : (Ψ z).1 ∘ κ g = fun u => galoisExtendCompletion τ ((Ψ (τ⁻¹ • (cyclotomicScalar τ * z))).1 u) := funext fun u => by
        rw [Function.comp_apply, hΨ z o, hΨ _ ((norm_inv_smul_cyclotomicScalar_mul _ z).symm ▸ o) u, b u, ← k2_exp]; rfl
      have := congrFun (congrFun (actionMatrix_mul_eq_smul_actionMatrix U en ch (G g).1 (G g').1 (ci g') (Ψ z).2.1) j) k
      simp only [Matrix.mul_apply, key, actionMatrix_ringHom_comp_character U ch (G g').1 (Ψ _).2.1 (galoisExtendCompletion_continuous τ), hΨ z o] at this
      simp only [Prod.snd_mul, Prod.pow_snd, Pi.pow_apply, Prod.snd_sum, Prod.snd_sub, Prod.snd_one, Pi.sub_apply, Pi.one_apply, Pi.mul_apply, Finset.sum_apply, Function.comp_apply, ha, map_mul]
      exact this
    simp only [Prod.fst_mul, Prod.pow_fst, Prod.fst_sum, Prod.fst_sub, Prod.fst_one, b, ← galoisSeries_exp] at y
    rw [map_pow, map_sub, map_one]
    exact y
  let F : Ix h → Y.Q → ℂ_[p]⟦X⟧ := fun k u => γ0 ⟨_, Hd.R i k u trivial⟩
  have F3 : ∀ k u, (F k u, fun z => kc ⊤ x i (Ψ z).1 k u) ∈ k2T p := fun k u => g3 _
  obtain ⟨z0, z1, z2⟩ := NormedField.exists_norm_lt ℂ_[p] (k2_p0 (p := p))
  refine ⟨fun g => (a g).map γ, F, ζ, rfl, fun g j k => funext (ha g · j k) ▸ g2 (a g j k), fun L o R R1 R2 => ⟨⟨fun g j k => seriesRing_mono o (g1 _), fun j k => seriesRing_mono o (R1 j k),
    pow_mem (sub_mem (by simpa using exp_mul_C_mem_exponentialRing (o ⟨x i, rfl⟩) 1) (one_mem _)) _⟩, ⟨pow_ne_zero _ (coeff_zero_exp_sub_one_and_ne_zero x0).2, R2⟩, ?_, fun g => mu g _ (w g), fun g o g' => ?_⟩, fun k => ⟨⟨fun n => ?_, fun u v => ?_⟩, funext fun j => ?_⟩,
    fun g o j k => ?_, ⟨Ψ z0, fun v => ?_, fun u o => by rw [hΨ z0 z2, o, mul_zero, NormedSpace.exp_zero]⟩, fun ψ o N n c d q => d ?_⟩
  · ext1 j k
    refine (seriesOnDisc_fst_eq (g3 (a 1 j k)) (mul_mem (pow_mem (sub_mem (ex1 (x i)) (one_mem _)) 2) (C_mem_seriesOnDisc ((1 : Matrix _ _ ℂ_[p]) j k))) fun z o => ?_).trans ?_
    · simp [ha, actionMatrix_one_eq_smul_one U en (Ψ z).2.1, hΨ z o]
    · simp [Matrix.one_apply, apply_ite C]
  · have := mu g 1 (fun u => by simp [wD g o, cyclotomicScalar, k2_1]) g'
    rwa [show ⇑(seriesGaloisRingEquiv (1 : padicAbsGaloisGroup p)) = id from funext fun _ => k2_g1, Matrix.map_id] at this
  · refine continuous_coeff_of_continuous_series_value z1 n _ 1 (fun u => mp_max (F3 k u).1.choose_spec z2 fun z o => ?_) fun z _ o => ((continuousOn_univ.1 (U.k (Ψ z).2.1 i k).2.1)).congr fun u => ((F3 k u).2 z (o.trans z2)).symm
    obtain ⟨q1, -, q3⟩ := characterDiscOfFreeGroup_holds p Y S ⊤ h x hs ch
    obtain ⟨c, c1, c2, c3⟩ := (q3 _ (kv i k ((Ψ z).1 ∘ x - 1)) (Ψ z).2.1).2 (by rw [symplecticForm_koszulVector, mul_comm, sub_self])
    refine ((congrArg _ (((F3 k u).2 z (o.trans_lt z2)).trans (U.ex (U.k c1 i k) c1 (fun j => (U.v c1 i k j).trans (congrFun c2 j).symm) trivial))).trans_le (c3 u trivial)).trans
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_)
    obtain ⟨j, rfl⟩ : ∃ k : Ix h, k.swap = j := ⟨j.swap, Sum.swap_swap j⟩
    have t : ∀ (j k : Ix h) (P : Prop) [Decidable P], ‖if P then ((Ψ z).1 ∘ x - 1) j * symplecticIndexSign k else 0‖ ≤ 1 := fun j k P _ => by
      split_ifs
      · exact (norm_mul _ _).trans_le (mul_le_one₀ ((q1 _).2 ⟨Ψ z, rfl⟩ j).le (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _))
      · simp
    rw [kv_swap_eq_ite_sub_ite]
    exact ultrametric_norm_sub_le_of_le_of_le (t _ _ _) (t _ _ _)
  · exact seriesOnDisc_fst_eq (F3 k _) (add_mem (F3 k u) (mul_mem (ex1 u) (F3 k v))) fun z o => ((U.k (Ψ z).2.1 i k).2.2.2 u trivial v trivial).2.trans (by rw [hΨ z o]; rfl)
  · obtain ⟨j, rfl⟩ : ∃ k : Ix h, k.swap = j := ⟨j.swap, Sum.swap_swap j⟩
    refine (seriesOnDisc_fst_eq (F3 k (x j.swap)) (sub_mem (mul_mem (sub_mem (ex1 (x i)) (one_mem _)) (intCast_mem _ (if j = k then symplecticIndexSign k else 0))) (mul_mem (sub_mem (ex1 (x k)) (one_mem _)) (intCast_mem _ (if j = i then symplecticIndexSign i else 0))))
      fun z o => ?_).trans ?_
    · simp only [U.v (Ψ z).2.1, kv_swap_eq_ite_sub_ite]
      split_ifs <;> simp [hΨ z o]
    · rw [kv_swap_eq_ite_sub_ite]
      split_ifs <;> simp
  · refine seriesOnDisc_fst_eq (g3 (a g j k)) (mul_mem (intCast_mem _ (symplecticIndexSign (e j))) (sub_mem (mul_mem (sub_mem (ex1 (x i)) (one_mem _)) (F3 _ _)) (mul_mem (F3 _ _) (sub_mem (ex1 _) (one_mem _))))) fun z v => ?_
    have : (Ψ z).1 ∘ κ g = (Ψ z).1 := funext fun u => by rw [Function.comp_apply, hΨ z v, hΨ z v, wD g o]
    simp [ha, my_apply, this, signedCocycleCoordinates, hΨ z v]
  · have y := ((ex_holds₂ p ℂ_[p] hp norm_one.le).1 _ 0 (norm_mul_line_le_inv hl z2 (u := x i) trivial) (by simp)).2.1
    rw [NormedSpace.exp_zero, ← hΨ z0 z2, v, sub_self, norm_zero, sub_zero, eq_comm, norm_eq_zero] at y
    exact mul_ne_zero (norm_pos_iff.1 z1) x0 y
  · have t : ∀ {B : Type} [CommRing B] (f : AnalyticFunctionAlgebra₂ p ⊤ →+* B), f (Matrix.of fun k b => (a (n k) ⊗ₖ (a (n k)).adjugateᵀ) (c b).1 (c b).2).det =
        (Matrix.of fun k b => ((a (n k)).map f ⊗ₖ ((a (n k)).map f).adjugateᵀ) (c b).1 (c b).2).det := fun f => (f.map_det _).trans (congrArg _ (Matrix.ext fun k b =>
      (map_mul f _ _).trans (congrArg (_ * ·) (congrFun (congrFun (f.map_adjugate _) _) _))))
    have := t ((Pi.evalRingHom _ ψ).comp (AnalyticFunctionAlgebra₂ p ⊤).val.toRingHom)
    simp only [show ∀ g, (a g).map ((Pi.evalRingHom _ ψ).comp (AnalyticFunctionAlgebra₂ p ⊤).val.toRingHom) = my ⊤ x i e (κ g) ψ.1 from fun g => Matrix.ext (ha g ψ)] at this
    exact this.symm.trans (o _ (Subtype.property _) (((t γ).trans q) ▸ g2 _))
end ProPGrothendieck.HyperbolicCurves
