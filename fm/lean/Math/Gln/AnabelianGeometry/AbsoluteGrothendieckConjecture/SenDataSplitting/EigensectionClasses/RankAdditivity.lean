import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.BasisMultiplicitiesAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.FunctionSpace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.Substitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.Defs

namespace AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  Filter Topology PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R R'' q : ℕ} {β : (Fin h → ℤ_[p]) → CC}

open Classical in
theorem exists_finset_class_representatives (hc : holomorphicClosureProperties β) {ι : Type} [Fintype ι] (x : ι → CC) :
    ∃ XX : Finset CC, (∀ y ∈ XX, ∀ y' ∈ XX, Eqv β y y' → y = y') ∧ ∀ i, ∃ y ∈ XX, Eqv β y (x i) := by
  let r : CC → CC := fun y => Classical.epsilon (Eqv β y)
  have h1 : ∀ y, Eqv β y (r y) := fun y => Classical.epsilon_spec ⟨y, exponentEqv_refl hc y⟩
  refine ⟨Finset.univ.image fun i => r (x i), fun y hy y' hy' e => ?_, fun i =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), exponentEqv_symm hc (h1 _)⟩⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy'
  have h2 : Eqv β (x i) (x j) := exponentEqv_trans hc (exponentEqv_trans hc (h1 _) e) (exponentEqv_symm hc (h1 _))
  exact congrArg Classical.epsilon (funext fun t => propext
    ⟨exponentEqv_trans hc (exponentEqv_symm hc h2), exponentEqv_trans hc h2⟩)

open Classical in
theorem sum_card_filter_eqv_eq (hc : holomorphicClosureProperties β) {n : ℕ} (x : Fin n → CC) {XX : Finset CC}
    (h1 : ∀ y ∈ XX, ∀ y' ∈ XX, Eqv β y y' → y = y') (h2 : ∀ i, ∃ y ∈ XX, Eqv β y (x i)) :
    ∑ y ∈ XX, (Finset.univ.filter fun i => Eqv β (x i) y).card = n := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, Finset.sum_congr rfl (g := fun _ => 1) fun i _ => ?_]
  · simp
  · obtain ⟨y0, h3, h4⟩ := h2 i
    rw [Finset.sum_eq_single_of_mem y0 h3 fun y hy hne =>
      if_neg fun h5 => hne (h1 y0 h3 y hy (exponentEqv_trans hc h4 h5)).symm, if_pos (exponentEqv_symm hc h4)]

open Classical in
theorem card_filter_eqv_congr (hc : holomorphicClosureProperties β) {n : ℕ} (x : Fin n → CC) {y y' : CC} (e : Eqv β y y') :
    (Finset.univ.filter fun i => Eqv β (x i) y').card = (Finset.univ.filter fun i => Eqv β (x i) y).card :=
  congrArg _ (Finset.filter_congr fun _ _ =>
    ⟨fun h1 => exponentEqv_trans hc h1 (exponentEqv_symm hc e), fun h1 => exponentEqv_trans hc h1 e⟩)

open Classical in
theorem eigensection_rank_add_le (hc : holomorphicClosureProperties β)
    (hL3 : ∀ (y : CC) (f : PowerSeries CC), f ≠ 0 → Hol β f → Hol β (es y * f) → Eqv β 0 y)
    {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {T'' : Matrix (Fin R'') (Fin R'') (PowerSeries CC)}
    {Φ : Matrix (Fin R'') (Fin R) (PowerSeries CC)} {S : Matrix (Fin R) (Fin R'') (PowerSeries CC)}
    {W : Matrix (Fin R) (Fin q) (PowerSeries CC)} {B : Matrix (Fin q) (Fin R) (PowerSeries CC)} {α : Fin q → CC}
    (hΦ : ∀ i j, Hol β (Φ i j)) (hB : ∀ i j, Hol β (B i j))
    (hT : Φ.map (fun f => X * derivative (R := CC) f) + T'' * Φ = Φ * T) (e1 : S * Φ + W * B = 1) (e2 : B * W = 1)
    (hW : ∀ i r, ThetaConnection T (fun r => W r i) r = (1 + C (α i) * X) * W r i) (y : CC)
    [FiniteDimensional CC (Eig β T y)] [FiniteDimensional CC (Eig β T'' y)] :
    Module.finrank CC (Eig β T y) ≤ Module.finrank CC (Eig β T'' y) +
      (Finset.univ.filter fun i => Eqv β (α i) y).card := by
  let L : (Fin R → PowerSeries CC) →ₗ[CC] (Fin R'' → PowerSeries CC) :=
    { toFun := fun v => Φ *ᵥ v, map_add' := mulVec_add Φ, map_smul' := fun c v => by rw [mulVec_smul]; rfl }
  have hr := LinearMap.finrank_range_add_finrank_ker (L.domRestrict (Eig β T y))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq _ (Submodule.comap _ _),
    Submodule.map_comap_subtype] at hr
  rw [← hr]
  refine add_le_add (Submodule.finrank_mono ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩
    have hv := (mem_Eig hc T y v).mp hv
    refine (mem_Eig hc T'' y _).mpr ⟨fun i => show ∑ j, Φ i j * v j ∈ holomorphicSubring hc from
      (holomorphicSubring hc).sum_mem fun j _ => (holomorphicSubring hc).mul_mem (hΦ i j) (hv.1 j), fun i => ?_⟩
    have h1 : Φ *ᵥ ThetaConnection T v = (1 + C y * X : PowerSeries CC) • Φ *ᵥ v := by
      rw [← mulVec_smul]
      exact congrArg _ (funext hv.2)
    refine Eq.trans ?_ (congrFun h1 i)
    have h2 : ThetaConnection T v = (fun r => X * derivative (R := CC) (v r)) + T *ᵥ v := rfl
    show ThetaConnection T'' (Φ *ᵥ v) i = _
    rw [h2, mulVec_add, mulVec_mulVec, ← hT, add_mulVec]
    simp only [ThetaConnection, mulVec_mulVec, Pi.add_apply]
    rw [← add_assoc]
    congr 1
    simp only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.mul_sum,
      Matrix.map_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  · let g : {i // Eqv β (α i) y} → Fin R → PowerSeries CC := fun i => es (y - α i) • fun r => W r i
    have : FiniteDimensional CC (Submodule.span CC (Set.range g)) :=
      FiniteDimensional.span_of_finite CC (Set.finite_range g)
    refine (Submodule.finrank_mono (t := Submodule.span CC (Set.range g)) ?_).trans
      ((finrank_range_le_card g).trans (Fintype.card_subtype _).le)
    rintro v ⟨hv, h0⟩
    have hv := (mem_Eig hc T y v).mp hv
    have h0 : Φ *ᵥ v = 0 := h0
    have hsum : ∀ f : Fin q → PowerSeries CC, W *ᵥ f = ∑ i, f i • fun r => W r i := fun f => by
      funext r
      simp [Matrix.mulVec, dotProduct, mul_comm]
    have h1 : v = ∑ i, (B *ᵥ v) i • fun r => W r i := by
      rw [← hsum, mulVec_mulVec, eq_sub_of_add_eq' e1, sub_mulVec, one_mulVec, ← mulVec_mulVec, h0, mulVec_zero,
        sub_zero]
    set f := B *ᵥ v
    have fh : ∀ i, Hol β (f i) := fun i => show ∑ j, B i j * v j ∈ holomorphicSubring hc from
      (holomorphicSubring hc).sum_mem fun j _ => (holomorphicSubring hc).mul_mem (hB i j) (hv.1 j)
    have h2 : W *ᵥ (fun i => X * (derivative (R := CC) (f i) - C (y - α i) * f i)) = 0 := by
      funext r
      have h3 := hv.2 r
      rw [h1, thetaOperator_sum] at h3
      simp only [Finset.sum_apply, thetaOperator_smul₂, hW, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at h3
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h3
      rw [Pi.zero_apply, ← h3, hsum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_sub, Pi.smul_apply, smul_eq_mul]
      ring
    have h4 := congrArg (fun z => B *ᵥ z) h2
    simp only [mulVec_mulVec, e2, one_mulVec, mulVec_zero] at h4
    have h5 := fun i => series_eq_of_derivative_equation (sub_eq_zero.mp ((mul_eq_zero.mp (congrFun h4 i)).resolve_left X_ne_zero))
    rw [h1]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases h6 : constantCoeff (f i) = 0
    · rw [h5 i, h6]
      simp
    · obtain ⟨a, ha⟩ := hL3 (y - α i) (C (constantCoeff (f i))) (by simpa using h6) (hol_C₂ hc.zero _)
        (by rw [mul_comm, ← h5 i]; exact fh i)
      have e : ∀ (c : CC) (u : Fin R → PowerSeries CC), (C c : PowerSeries CC) • u = c • u := fun c u => by
        funext r
        simp [smul_eq_C_mul]
      rw [h5 i, mul_smul, e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨⟨i, a, by rw [← zero_add (β a), ← ha]; ring⟩, rfl⟩)
end

theorem exists_matrix_splitting {A : Type} [CommRing A] {R R'' q : ℕ} {Φ : Matrix (Fin R'') (Fin R) A} {m : Fin q → Fin R → A}
    (hon : Function.Surjective Φ.mulVec) (hli : LinearIndependent A m)
    (hker : ∀ v, Φ.mulVec v = 0 ↔ v ∈ Submodule.span A (Set.range m)) :
    ∃ (S : Matrix (Fin R) (Fin R'') A) (W : Matrix (Fin R) (Fin q) A) (B : Matrix (Fin q) (Fin R) A),
      (∀ r i, W r i = m i r) ∧ Φ * S = 1 ∧ S * Φ + W * B = 1 ∧ B * W = 1 := by
  choose s hs using fun k => hon (Pi.single k 1)
  let S : Matrix (Fin R) (Fin R'') A := Matrix.of fun r k => s k r
  have e0 : Φ * S = 1 := Matrix.ext fun i k => (congrFun (hs k) i).trans (by simp [Pi.single_apply, one_apply])
  let W : Matrix (Fin R) (Fin q) A := Matrix.of fun r i => m i r
  have hW : ∀ f, W *ᵥ f = ∑ i, f i • m i := fun f => by
    funext r
    simp [W, Matrix.mulVec, dotProduct, mul_comm]
  choose b hb using fun k => (Submodule.mem_span_range_iff_exists_fun _).mp
    ((hker ((1 - S * Φ) *ᵥ Pi.single k 1)).mp (by
      rw [mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, e0, Matrix.mul_one, Matrix.one_mul, sub_self,
        zero_mulVec]))
  let B : Matrix (Fin q) (Fin R) A := Matrix.of fun i k => b k i
  have e1 : S * Φ + W * B = 1 := by
    rw [← eq_sub_iff_add_eq']
    refine Matrix.ext fun r k => ?_
    have h1 := congrFun ((hW (b k)).trans (hb k)) r
    rw [mulVec_single_one] at h1
    exact h1
  have e3 : Φ * W = 0 := Matrix.ext fun i k =>
    congrFun ((hker (m k)).mpr (Submodule.subset_span ⟨k, rfl⟩)) i
  have e2 : B * W = 1 := by
    have h1 : W * (B * W - 1) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, eq_sub_of_add_eq' e1, Matrix.sub_mul, Matrix.mul_assoc, e3]
      simp
    refine sub_eq_zero.mp (Matrix.ext fun i k => ?_)
    exact Fintype.linearIndependent_iff.mp hli (fun i => (B * W - 1 : Matrix (Fin q) (Fin q) A) i k)
      ((hW _).symm.trans (funext fun r => congrFun (congrFun h1 r) k)) i
  exact ⟨S, W, B, fun _ _ => rfl, e0, e1, e2⟩

theorem map_substAction_eq_inertiaAction_map {h : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p h) :
    MvPowerSeries.map (GaussFieldAbelConverse.zc p) (openActionSubst p act σ f) = semilinearSeriesAction₂ p act σ (MvPowerSeries.map (GaussFieldAbelConverse.zc p) f) := by
  have e : (fun I => σ • MvPowerSeries.coeff I (MvPowerSeries.map (GaussFieldAbelConverse.zc p) f) : padicComplexPowerSeries p h) =
      MvPowerSeries.map (GaussFieldAbelConverse.zc p) f := funext fun I => by
    rw [MvPowerSeries.coeff_map, ← rankOneBaseCp_iota_eq_zc]
    exact HodgeTateAction.ht_fix σ _
  rw [semilinearSeriesAction₂, e, rankOneBaseCp_iota_eq_zc]
  exact MvPowerSeries.map_subst (OpenGroupFoxCalculus.T_hasSubst (openActionMatrixEntry p act σ)) f

theorem rankAdditivity_of_splitting (hF : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p) (h0 : FreeModuleSplittingOnSigma p) (hE : EigenvectorStatement p) (hQ : SenCommutesEquivariantMap p) :
    RankAdditivity p := by
  intro hp d e R R'' q act c up U T U'' T'' hB hB'' H Φ m y a hH hΦ hon hli hker hm g G ι β hβ x
  classical
  obtain ⟨⟨j, hj, -⟩, -, hlin, hE0⟩ := hO d e c up G.CC G.io fun j => G.θ (ι j)
  obtain ⟨x1, w1, hE1⟩ := h0 hp d e R act c up U T hB g G ι
  obtain ⟨x2, w2, hE2⟩ := h0 hp d e R'' act c up U'' T'' hB'' g G ι
  have hEm := fun i => hE hp d e R act c up U T hB H (m i) 1 (y i) (a i) hH
    (fun σ hσ => by rw [pow_one]; exact (hm i σ hσ).1) (fun σ hσ => (hm i σ hσ).2) G.CC G.io fun j => G.θ (ι j)
  have hl := hlin hB.1.2.2.1
  rw [← hβ] at hj hl hE0 hE1 hE2 hEm
  obtain ⟨hops, -, -, -, -, -, hL3, -, -, hon'⟩ := hF G.CC G.io _ β G.io_norm hl
  obtain ⟨l0, l1, l2, -⟩ := pointMap_padicInt_linear hl
  have hc : holomorphicClosureProperties β := ⟨l0, l1, l2, fun r hr f g hf hg =>
    ⟨(hops r hr f g hf hg).1, (hops r hr f g hf hg).2.1, (hops r hr f g hf hg).2.2.1⟩⟩
  let jz : padicIntMvPowerSeries p (d + 1 + e) →+* PowerSeries G.CC := j.comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p))
  have hjz : ∀ f, jz f = onZ G.io β f := fun f => hj _
  have hta : ∀ (f : padicIntMvPowerSeries p (d + 1 + e)), ∀ r ∈ admissibleNormRadii ℂ_[p] p,
      MvPowerSeries.map (GaussFieldAbelConverse.zc p) f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r := fun f r hr => by
    rw [← rankOneBaseCp_iota_eq_zc]
    exact AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.map_padicInt_mem_tateAlgebra (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr).1 hr.2.1 _
  have hol : ∀ f, Hol β (jz f) := fun f => by
    rw [hjz]
    exact (hon' _ (hta f)).1
  obtain ⟨S, W, B, hWm, e0, e1, e2⟩ := exists_matrix_splitting hon hli hker
  have hR : R = R'' + q := by
    have h1 := congrArg Matrix.trace e1
    rw [trace_add, trace_mul_comm S, trace_mul_comm W, e0, e2, trace_one, trace_one, trace_one] at h1
    have h2 := congrArg MvPowerSeries.constantCoeff h1
    simp only [Fintype.card_fin, map_add, map_natCast] at h2
    exact_mod_cast h2.symm
  obtain ⟨H0, H1, n1, c1, -, hS⟩ := hB.2
  obtain ⟨H0', H1', n1', c1', -, hS'⟩ := hB''.2
  obtain ⟨t, u, hL⟩ := hS.2.2.2.2.1
  have hT := hQ hp d e act c up hB.1 R R'' H0 H1 H0' H1' H U U'' T T'' n1 n1' c1 c1' hS hS' 0
    (Φ.map (MvPowerSeries.map (GaussFieldAbelConverse.zc p))) (fun i k => hta _ _ (AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ 0)) hH (fun σ hσ => by
      have h1 : Φ * U σ = U'' σ * Φ.map (openActionSubst p act σ) := Matrix.ext fun i k => by
        have h2 := congrFun (hΦ σ hσ (Pi.single k 1)) i
        rw [OpenGroupFoxCalculus.omv_single_eq_column, mulVec_single_one] at h2
        exact h2
      have h3 := congrArg (fun A => A.map (MvPowerSeries.map (GaussFieldAbelConverse.zc p))) h1
      simp only [Matrix.map_mul] at h3
      rw [cocycleOverPadicComplex, cocycleOverPadicComplex, rankOneBaseCp_iota_eq_zc, h3]
      congr 1
      exact Matrix.ext fun i k => map_substAction_eq_inertiaAction_map act σ _) t u hL
  have hle : ∀ y, Module.finrank G.CC (Eig β (T.map (onS G.io β)) y) ≤
      Module.finrank G.CC (Eig β (T''.map (onS G.io β)) y) +
        (Finset.univ.filter fun i => Eqv β (∑ j, G.θ (ι j) * G.io (a i j)) y).card := fun y => by
    have := (hE1.2.2.2.2 y).2.2.1
    have := (hE2.2.2.2.2 y).2.2.1
    refine eigensection_rank_add_le hc hL3 (Φ := Φ.map jz) (S := S.map jz) (W := W.map jz) (B := B.map jz) (fun i k => hol _)
      (fun i k => hol _) ?_ ?_ ?_ (fun i r => ?_) y
    · have h1 := congrArg (fun A => A.map j) hT
      simp only [Matrix.map_mul, Matrix.map_add _ (map_add j)] at h1
      rw [show T.map (onS G.io β) = T.map j from Matrix.ext fun _ _ => (hj _).symm,
        show T''.map (onS G.io β) = T''.map j from Matrix.ext fun _ _ => (hj _).symm]
      refine Eq.trans ?_ h1
      congr 1
      exact Matrix.ext fun i k => ((hj _).trans (((hE0 act t u hB.1 hL).2.2 _).trans (by rw [← hj]; rfl))).symm
    · rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add jz), e1,
        Matrix.map_one _ (map_zero jz) (map_one jz)]
    · rw [← Matrix.map_mul, e2, Matrix.map_one _ (map_zero jz) (map_one jz)]
    · have h1 := hEm i r
      simp only [← hjz, Nat.cast_one] at h1
      simp only [Matrix.map_apply, hWm]
      exact h1
  simp only [fun y => (hE1.2.2.2.2 y).2.2.2, fun y => (hE2.2.2.2.2 y).2.2.2] at hle ⊢
  obtain ⟨XX, h1, h2⟩ := exists_finset_class_representatives hc (Sum.elim (fun _ : Unit => x) (Sum.elim x1 (Sum.elim x2
    fun i => ∑ j, G.θ (ι j) * G.io (a i j))))
  obtain ⟨y0, h3, h4⟩ := h2 (Sum.inl ())
  have h5 := (Finset.sum_eq_sum_iff_of_le fun y (_ : y ∈ XX) => hle y).mp (by
    rw [Finset.sum_add_distrib, sum_card_filter_eqv_eq hc x1 h1 fun i => h2 (Sum.inr (Sum.inl i)),
      sum_card_filter_eqv_eq hc x2 h1 fun i => h2 (Sum.inr (Sum.inr (Sum.inl i))),
      sum_card_filter_eqv_eq hc (fun i => ∑ j, G.θ (ι j) * G.io (a i j)) h1 fun i => h2 (Sum.inr (Sum.inr (Sum.inr i))), hR]) y0 h3
  have h4 : Eqv β y0 x := h4
  rw [card_filter_eqv_congr hc x1 h4, card_filter_eqv_congr hc x2 h4, card_filter_eqv_congr hc _ h4]
  exact h5

end
end AbsoluteGrothendieck.W71.Ch
