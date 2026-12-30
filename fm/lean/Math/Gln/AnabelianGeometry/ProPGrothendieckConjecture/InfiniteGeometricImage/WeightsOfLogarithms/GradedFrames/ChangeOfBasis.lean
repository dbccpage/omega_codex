import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GradedFrames.HomogeneousEigenvectors

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
section
variable {R T I J : Type} [CommRing R] [CommRing T] [Fintype I] [Fintype J] {h : ℕ} (φ : R →+* T)
omit [Fintype I] in
theorem map_comp_mulVec (M : Matrix I J R) (v : J → R) : φ ∘ (M *ᵥ v) = M.map φ *ᵥ (φ ∘ v) := funext (φ.map_mulVec M v)
theorem mu_comp_map (ξ z : Fin h ⊕ Fin h → R) : mu (φ ∘ ξ) (φ ∘ z) = φ (mu ξ z) := by simp [mu]
theorem mu_map_mulVec_eq_zero {ξ : Fin h ⊕ Fin h → R} {p : Matrix (Fin h ⊕ Fin h) J R} (H : ∀ b, mu ξ (p · b) = 0) (x) : mu (φ ∘ ξ) (p.map φ *ᵥ x) = 0 := by
  rw [mu_eq_dotProduct, dotProduct_mulVec, show mv (φ ∘ ξ) ᵥ* p.map φ = 0 from funext fun b => (mu_eq_dotProduct (φ ∘ ξ) (φ ∘ (p · b))).symm.trans (by rw [mu_comp_map, H, map_zero]; rfl), zero_dotProduct]
theorem exists_map_decomposition_of_mu_eq_zero {ξ : Fin h ⊕ Fin h → R} {p : Matrix (Fin h ⊕ Fin h) J R} {q : Matrix J (Fin h ⊕ Fin h) R} (H : ∀ z, mu ξ z = 0 → ∃ f : R, z = p *ᵥ (q *ᵥ z) + f • ξ) {i} (u : IsUnit (φ (ξ i))) {z}
    (o : mu (φ ∘ ξ) z = 0) : ∃ g : T, z = p.map φ *ᵥ (q.map φ *ᵥ z) + g • (φ ∘ ξ) := by
  obtain ⟨g, e⟩ := Submodule.mem_span_singleton.1 (mem_of_mu_map_eq_zero_of_isUnit φ u ((T ∙ (φ ∘ ξ)).comap (LinearMap.id - (p.map φ * q.map φ).mulVecLin)) (fun y a => by
    obtain ⟨f, e⟩ := H y a
    refine Submodule.mem_span_singleton.2 ⟨φ f, eq_sub_of_add_eq' ?_⟩
    rw [mulVecLin_apply, ← mulVec_mulVec, ← map_comp_mulVec, ← map_comp_mulVec, LinearMap.id_apply]
    exact funext fun a => by simpa using (congrArg φ (congrFun e a)).symm) o)
  exact ⟨g, by rw [e, mulVec_mulVec]; simp⟩
theorem map_mulVec_eq_of_isUnit_coord {S : Type} [CommRing S] (c : R →+* S) (ψ : S →+* T) {ξ : Fin h ⊕ Fin h → R} {A A' : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) R} (H : ∀ z, mu (c ∘ ξ) z = 0 → A.map c *ᵥ z = A'.map c *ᵥ z)
    {i} (u : IsUnit (ψ.comp c (ξ i))) {z} (o : mu (ψ.comp c ∘ ξ) z = 0) : A.map (ψ.comp c) *ᵥ z = A'.map (ψ.comp c) *ᵥ z :=
  mem_of_mu_map_eq_zero_of_isUnit (ψ.comp c) u (LinearMap.eqLocus (A.map (ψ.comp c)).mulVecLin (A'.map (ψ.comp c)).mulVecLin) (fun y a => by
    have := congrArg (ψ ∘ ·) (H (c ∘ y) (by rw [mu_comp_map, a, map_zero]))
    simp only [map_comp_mulVec, Matrix.map_map] at this
    exact this) o
theorem mulVec_derivation_sub_eq_add_mul [DecidableEq J] (D : R →+ R) (hD : ∀ a b, D (a * b) = D a * b + a * D b) {A : Matrix I I R} {ξ : I → R} {p : Matrix I J R} {q : Matrix J I R} {ν : J → R} (h1 : q * p = 1) (h2 : q *ᵥ ξ = 0)
    (h3 : D ∘ ξ - A *ᵥ ξ = 0) (h4 : ∀ b, q *ᵥ (D ∘ (p · b) - A *ᵥ (p · b)) = Pi.single b (ν b)) (t : J → R) (g : R) : q *ᵥ (D ∘ (p *ᵥ t + g • ξ) - A *ᵥ (p *ᵥ t + g • ξ)) = fun a => D (t a) + ν a * t a := by
  have e : q * (p.map D - A * p) = diagonal ν := Matrix.ext fun a b => (congrFun (h4 b) a).trans (by simp [Pi.single_apply, diagonal_apply]; split_ifs with h <;> simp [h])
  have : D ∘ (p *ᵥ t + g • ξ) - A *ᵥ (p *ᵥ t + g • ξ) = (p.map D - A * p) *ᵥ t + p *ᵥ (D ∘ t) + D g • ξ + g • (D ∘ ξ - A *ᵥ ξ) := by
    rw [mulVec_add, mulVec_smul, sub_mulVec, ← mulVec_mulVec]
    funext a
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Function.comp, map_add, smul_eq_mul, hD, show D ((p *ᵥ t) a) = (p.map D *ᵥ t) a + (p *ᵥ (D ∘ t)) a by simp [mulVec, dotProduct, hD, Finset.sum_add_distrib]]
    ring
  rw [this, h3, smul_zero, add_zero, mulVec_add, mulVec_add, mulVec_smul, h2, smul_zero, add_zero, mulVec_mulVec, mulVec_mulVec, e, h1, one_mulVec]
  funext a
  simp [mulVec_diagonal, add_comm]
end
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {h r r' n n' : ℕ} {β β' : k} {P P' : GeneratorValueData k h} {μ : Fin r → k} {μ' : Fin r' → k} {p q B p' q' B'}
omit [Algebra k Ω] in
theorem Up_mulVec₂ {T : Matrix (Fin r') (Fin r) Ω} {m : k} (H : ∀ a b, T a b ≠ 0 → ∃ i : ℕ, μ' a = μ b + i) {x} (u : Up μ m x) : Up μ' m (T *ᵥ x) := fun a o => by
  obtain ⟨b, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ b, T a b * x b ≠ 0 from o)
  obtain ⟨i, hi⟩ := H a b (left_ne_zero_of_mul e)
  obtain ⟨l, hl⟩ := u b (right_ne_zero_of_mul e)
  exact ⟨l + i, by rw [hi, hl]; push_cast; ring⟩
theorem cf_C_constantCoeff (i m j) (x : PolynomialPowerSeries k⟦X⟧) : cf i m j (C (constantCoeff x)) = if j = 0 then cf i m 0 x else 0 := by
  rw [cf, coeff_C]; split_ifs <;> simp [cf]
theorem C_constantCoeff_D0 (x : PolynomialPowerSeries k⟦X⟧) : C (constantCoeff (D0 (-1) β x)) = D0 (-1) β' (C (constantCoeff x)) := polynomialPowerSeries_ext_cf fun i m j => by
  simp only [cf_C_constantCoeff, cf_D0₂]; split_ifs with o <;> simp [o]
theorem isUnit_of_cf_ne_zero (o : P.IsCocycleOperatorPair β n) {i} (u : cf 0 0 0 (P.ξ i) ≠ 0) : IsUnit (P.ξ i) := isUnit_of_cf_ne_zero_of_cf_succ_eq_zero u fun a m => (o.1 i i a m).2.2
theorem changeOfBasis_raises_weight [CharZero k] (o : P.IsCocycleOperatorPair β n) (o' : P'.IsCocycleOperatorPair β' n') (g : P.IsGradedCohomologyBasis β n μ p q B) (g' : P'.IsGradedCohomologyBasis β' n' μ' p' q' B') {i} (u : IsUnit (P'.ξ i)) (e : P'.AgreeAfterMaps P constantCoeff constantCoeff) (a b l)
    (z : cf l 0 0 ((q' * p) a b) ≠ 0) : μ' a = μ b + l := by
  obtain ⟨s, hs, eξ, eA⟩ : ∃ s : PolynomialPowerSeries k⟦X⟧ →+* PolynomialPowerSeries k⟦X⟧, (∀ x, s x = C (constantCoeff x)) ∧ s ∘ P'.ξ = s ∘ P.ξ ∧ ∀ z, mu (s ∘ P'.ξ) z = 0 → P'.A.map s *ᵥ z = P.A.map s *ᵥ z :=
    ⟨(C (R := Polynomial k⟦X⟧)).comp constantCoeff, fun _ => rfl, congrArg (C ∘ ·) e.1, fun z a => map_mulVec_eq_of_isUnit_coord (constantCoeff (R := Polynomial k⟦X⟧)) (C (R := Polynomial k⟦X⟧)) (ξ := P'.ξ) (A := P'.A) (A' := P.A) (fun z o => (e.2 z o).1) (i := i) (u.map ((C (R := Polynomial k⟦X⟧)).comp constantCoeff)) a⟩
  have th : ∀ (P : GeneratorValueData k h) β y, s ∘ P.th β y = (a0 (-1) β').toAddMonoidHom ∘ (s ∘ y) - P.A.map s *ᵥ (s ∘ y) := fun P β y => by
    rw [← map_comp_mulVec]
    exact funext fun a => (map_sub s _ _).trans (congrArg (· - _) (by rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, hs, hs]; exact C_constantCoeff_D0 _))
  have sa : ∀ c : k, s (algebraMap k _ c) = algebraMap k _ c := fun c => by simp [hs, PowerSeries.algebraMap_apply]
  have ss : ∀ (c : k) x, s (c • x) = c • s x := fun c x => by rw [Algebra.smul_def, map_mul, sa, ← Algebra.smul_def]
  have q0 : q'.map s *ᵥ (s ∘ P'.ξ) = 0 := by rw [← map_comp_mulVec, g'.2.2.1]; exact funext fun _ => map_zero s
  have co : mu (s ∘ P'.ξ) (s ∘ (p · b)) = 0 := by rw [eξ, mu_comp_map, (g.2.2.2.2.2 b).1, map_zero]
  obtain ⟨c, hc⟩ := exists_map_decomposition_of_mu_eq_zero s g'.2.2.2.1 (u.map s) co
  have := mulVec_derivation_sub_eq_add_mul (a0 (-1) β').toAddMonoidHom a0_mul₂ (A := P'.A.map s) (p := p'.map s) (ν := fun a => algebraMap k _ (μ' a)) (by rw [← Matrix.map_mul, g'.2.1, Matrix.map_one _ (map_zero s) (map_one s)]) q0
    (by rw [← th P' β', o'.2.1]; exact funext fun _ => map_zero s) (fun b => by
      rw [show (p'.map s · b) = s ∘ (p' · b) from rfl, ← th P' β', ← map_comp_mulVec, (g'.2.2.2.2.2 b).2.1]
      exact funext fun a => by simp [Pi.single_apply, apply_ite s, sa]) (q'.map s *ᵥ (s ∘ (p · b))) c
  obtain ⟨m, hm⟩ := o.2.2.2
  obtain ⟨d, hd⟩ := g.2.2.2.1 _ (hm _ (g.2.2.2.2.2 b).1).1
  rw [← hc, eA _ co, ← th P β, hd, (g.2.2.2.2.2 b).2.1, show s ∘ (p *ᵥ Pi.single b (algebraMap k _ (μ b)) + d • P.ξ) =
    algebraMap k (PolynomialPowerSeries k⟦X⟧) (μ b) • (s ∘ (p · b)) + s d • (s ∘ P'.ξ) from by rw [eξ]; funext a; simp [ss], mulVec_add, mulVec_smul, mulVec_smul, q0, ← map_comp_mulVec] at this
  have t := congrFun this a
  simp only [smul_zero, add_zero, Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def] at t
  have := (weight_eq_of_D0_eigenvector (β := β') (c := μ b - μ' a) (f := s ((q' * p) a b)) (j := 0) (fun i m => by
    rw [show D0 (-1) β' (s ((q' * p) a b)) = (μ b - μ' a) • s ((q' * p) a b) by rw [sub_smul]; exact eq_sub_of_add_eq t.symm, cf_eq_cl, map_smul]; rfl) (i := l) (m := 0) (by rwa [hs, cf_C_constantCoeff])).1
  linear_combination this
theorem map_connection_changeOfBasis {T : Type} [CommRing T] (φ : PolynomialPowerSeries k⟦X⟧ →+* T) (o : P.IsCocycleOperatorPair β n) (g : P.IsGradedCohomologyBasis β n μ p q B) (H : ∀ x, φ ((1 - β) • (X * x)) = 0) :
    P.B.map φ *ᵥ (φ ∘ P.ξ) = 0 ∧ ∀ u, ∃ (e : _ → T) (c : T), P.B.map φ *ᵥ (p.map φ *ᵥ u) = -(p.map φ *ᵥ (B.map φ *ᵥ u)) + φ X ^ n • e + c • (φ ∘ P.ξ) := by
  have de : ∀ y, P.B.map φ *ᵥ (φ ∘ y) = -(φ ∘ P.de β y) := fun y => by rw [← map_comp_mulVec]; funext a; simp [GeneratorValueData.de, H]
  refine ⟨by rw [de, o.2.2.1]; funext a; simp, fun u => ?_⟩
  obtain ⟨m, hm⟩ := o.2.2.2
  choose d hd using fun b => g.2.2.2.1 _ (hm _ (g.2.2.2.2.2 b).1).2.1
  choose E hE using fun b => (g.2.2.2.2.2 b).2.2
  have : P.B.map φ * p.map φ = -(p.map φ * B.map φ) + φ X ^ n • -(p.map φ * (Matrix.of fun a b => E b a).map φ) + vecMulVec (φ ∘ P.ξ) fun b => -φ (d b) := Matrix.ext fun a b => by
    have := congrFun (de (p · b)) a
    rw [hd b, show q *ᵥ P.de β (p · b) = (B · b) + (X : PolynomialPowerSeries k⟦X⟧) ^ n • E b from funext fun a => eq_add_of_sub_eq' (hE b a)] at this
    refine this.trans ?_
    simp [mulVec, dotProduct, mul_apply, vecMulVec_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
    ring
  refine ⟨-(p.map φ * (Matrix.of fun a b => E b a).map φ) *ᵥ u, (fun b => -φ (d b)) ⬝ᵥ u, ?_⟩
  rw [mulVec_mulVec, this, add_mulVec, add_mulVec, neg_mulVec, mulVec_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
theorem exists_coeff_ne_zero_of_constantCoeff (j : k⟦X⟧ →ₐ[k] Ω) {x : Polynomial k⟦X⟧} (o : j x.constantCoeff ≠ 0) : ∃ i, coeff i (x.coeff 0) ≠ 0 := by
  by_contra! a
  exact o (by rw [show x.constantCoeff = 0 from PowerSeries.ext a, map_zero])
theorem secondPlaneAtGoodPoint_of_gradedCohomologyBasis (gt : GradedCohomologyBasis) (sq : StrictAtGoodPoint) : SecondPlaneAtGoodPoint := by
  intro k Ω _ _ _ _ _ j h r Q Q' n μ p q B f o go g o' e hf z hz hu
  obtain ⟨i₀, u₀⟩ := Function.ne_iff.1 go.1
  have u₁ : cf 0 0 0 (Q'.ξ i₀) ≠ 0 := fun a => u₀ (by simpa [cf, show constantCoeff (Q.ξ i₀) = constantCoeff (Q'.ξ i₀) from congrFun e.1 i₀] using a)
  have u := isUnit_of_cf_ne_zero o u₀
  have u' := isUnit_of_cf_ne_zero o' u₁
  obtain ⟨r', μ', p', q', B', g'⟩ := gt k h Q' 1 2 (.inr rfl) o' (Function.ne_iff.2 ⟨i₀, u₁⟩)
  replace g' : Q'.IsGradedCohomologyBasis 1 2 μ' p' q' B' := g'
  have e' : Q'.AgreeAfterMaps Q constantCoeff constantCoeff := ⟨e.1.symm, fun z o => (e.2 z (e.1 ▸ o)).imp .symm .symm⟩
  obtain ⟨ε, hε, eξ, eB⟩ : ∃ ε : PolynomialPowerSeries k⟦X⟧ →+* Ω, j ∘ e0 _ = ε ∧ ε ∘ Q'.ξ = ε ∘ Q.ξ ∧ ∀ z, mu (ε ∘ Q.ξ) z = 0 → Q.B.map ε *ᵥ z = Q'.B.map ε *ᵥ z :=
    ⟨(j.toRingHom.comp Polynomial.constantCoeff).comp constantCoeff, rfl, congrArg ((j.toRingHom.comp Polynomial.constantCoeff) ∘ ·) e'.1, fun z a => map_mulVec_eq_of_isUnit_coord (constantCoeff (R := Polynomial k⟦X⟧)) (j.toRingHom.comp Polynomial.constantCoeff) (ξ := Q.ξ) (A := Q.B) (A' := Q'.B) (fun z o => (e.2 z o).2) (i := i₀) (u.map ((j.toRingHom.comp Polynomial.constantCoeff).comp constantCoeff)) a⟩
  have S := sq k Ω j h r Q n μ p q B _ o go g rfl
  rw [hε] at hu S ⊢
  have hε' : ∀ x, ε x = j (constantCoeff x).constantCoeff := fun x => (congrFun hε x).symm
  have cf' : ∀ m x, coeff m (f x) = j (coeff m x).constantCoeff := fun m x => by simp [hf, mp]
  have cε : ∀ x, constantCoeff (f x) = ε x := fun x => by simpa [hε'] using cf' 0 x
  have cm : ∀ {I J : Type} (M : Matrix I J (PolynomialPowerSeries k⟦X⟧)), (M.map f).map constantCoeff = M.map ε := fun M => Matrix.ext fun a b => cε _
  have fX : f X = X := by simp [hf, mp]
  have cξ : constantCoeff ∘ f ∘ Q'.ξ = ε ∘ Q.ξ := eξ ▸ funext fun a => cε _
  have w : ∀ a b, (q.map ε * p'.map ε) a b ≠ 0 → ∃ i : ℕ, μ a = μ' b + i := fun a b t => (exists_coeff_ne_zero_of_constantCoeff j (by rwa [← Matrix.map_mul, map_apply, hε'] at t)).imp fun l t => changeOfBasis_raises_weight o' o g' g u e a b l (by simpa [cf] using t)
  have w' : ∀ a b, (q'.map ε * p.map ε) a b ≠ 0 → ∃ i : ℕ, μ' a = μ b + i := fun a b t => (exists_coeff_ne_zero_of_constantCoeff j (by rwa [← Matrix.map_mul, map_apply, hε'] at t)).imp fun l t => changeOfBasis_raises_weight o o' g g' u' e' a b l (by simpa [cf] using t)
  have q0 : q.map ε *ᵥ (ε ∘ Q.ξ) = 0 := by rw [← map_comp_mulVec, g.2.2.1]; exact funext fun _ => map_zero ε
  have q0' : q'.map ε *ᵥ (ε ∘ Q.ξ) = 0 := by rw [← eξ, ← map_comp_mulVec, g'.2.2.1]; exact funext fun _ => map_zero ε
  have q1 : ∀ x, q.map ε *ᵥ (p.map ε *ᵥ x) = x := fun x => by rw [mulVec_mulVec, ← Matrix.map_mul, g.2.1, Matrix.map_one _ (map_zero ε) (map_one ε), one_mulVec]
  have q1' : ∀ x, q'.map ε *ᵥ (p'.map ε *ᵥ x) = x := fun x => by rw [mulVec_mulVec, ← Matrix.map_mul, g'.2.1, Matrix.map_one _ (map_zero ε) (map_one ε), one_mulVec]
  have co : ∀ x, mu (ε ∘ Q.ξ) (p'.map ε *ᵥ x) = 0 := fun x => eξ ▸ mu_map_mulVec_eq_zero ε (fun b => (g'.2.2.2.2.2 b).1) x
  have K := fun x => exists_map_decomposition_of_mu_eq_zero ε g.2.2.2.1 (u.map ε) (co x)
  have εX : ε X = 0 := by simp [hε']
  obtain ⟨d1, d2⟩ := map_connection_changeOfBasis ε o g fun x => by simp [εX]
  obtain ⟨-, d2'⟩ := map_connection_changeOfBasis ε o' g' fun x => by simp
  obtain ⟨d3, d4⟩ := map_connection_changeOfBasis f o' g' fun x => by simp
  have c1 : ∀ x, q.map ε *ᵥ (p'.map ε *ᵥ (B'.map ε *ᵥ x)) = B.map ε *ᵥ (q.map ε *ᵥ (p'.map ε *ᵥ x)) := fun x => by
    obtain ⟨_, c, a⟩ := d2' x
    obtain ⟨c', a'⟩ := K x
    obtain ⟨_, c'', a''⟩ := d2 (q.map ε *ᵥ (p'.map ε *ᵥ x))
    rw [← eB _ (co x), a', mulVec_add, mulVec_smul, d1, a'', eξ, εX] at a
    simpa [mulVec_add, mulVec_neg, mulVec_smul, q0, q1, -mulVec_mulVec] using (congrArg (q.map ε *ᵥ ·) a).symm
  have c2 : ∀ x, q'.map ε *ᵥ (p.map ε *ᵥ (q.map ε *ᵥ (p'.map ε *ᵥ x))) = x := fun x => by
    obtain ⟨c, a⟩ := K x
    simpa [mulVec_add, mulVec_smul, q0', q1'] using (congrArg (q'.map ε *ᵥ ·) a).symm
  obtain ⟨a, ha⟩ := hz
  obtain ⟨v, hv⟩ : IsUnit (mv (f ∘ Q'.ξ) i₀.swap) := by cases i₀ <;> simpa [mv] using u'.map f
  obtain ⟨z', e₁, hz', z0⟩ : ∃ z' e₁ : _ → Ω⟦X⟧, z = z' + (X : Ω⟦X⟧) ^ 2 • e₁ ∧ mu (f ∘ Q'.ξ) z' = 0 := ⟨z - (X : Ω⟦X⟧) ^ 2 • Pi.single i₀.swap (v⁻¹.1 * a), _, (sub_add_cancel _ _).symm, by
    rw [mu_eq_dotProduct, dotProduct_sub, ← mu_eq_dotProduct, ha, dotProduct_smul ((X : Ω⟦X⟧) ^ 2), dotProduct_single, ← hv, Units.mul_inv_cancel_left, smul_eq_mul, sub_self]⟩
  obtain ⟨c₁, h₁⟩ := exists_map_decomposition_of_mu_eq_zero f g'.2.2.2.1 (u'.map f) z0
  generalize q'.map f *ᵥ z' = x at h₁
  obtain ⟨e₂, c₂, h₂⟩ := d4 x
  have hx : q.map ε *ᵥ (constantCoeff ∘ z) = q.map ε *ᵥ (p'.map ε *ᵥ (constantCoeff ∘ x)) := by
    rw [show constantCoeff ∘ z = p'.map ε *ᵥ (constantCoeff ∘ x) + constantCoeff c₁ • (ε ∘ Q.ξ) from ?_, mulVec_add, mulVec_smul, q0, smul_zero, add_zero]
    rw [← cm, ← map_comp_mulVec, ← cξ, hz', h₁]
    funext a; simp
  rw [hx] at hu
  have x1 : Up μ' 1 (constantCoeff ∘ x) := by rw [← c2 (constantCoeff ∘ x), mulVec_mulVec]; exact Up_mulVec₂ w' hu
  have x0 : constantCoeff ∘ (B'.map f *ᵥ x) = 0 := by rw [map_comp_mulVec, cm, ← c2 (B'.map ε *ᵥ _), c1, (S _).1 hu, mulVec_zero, mulVec_zero]
  choose W hW using fun a => X_dvd_iff.2 (congrFun x0 a)
  have W0 : constantCoeff ∘ W = B'.map (coeff 1 ∘ f) *ᵥ (constantCoeff ∘ x) + B'.map ε *ᵥ (coeff 1 ∘ x) := funext fun a => by
    have := congrArg (coeff 1) (hW a)
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at this
    simp [← this, mulVec, dotProduct, coeff_one_mul, cε, Finset.sum_add_distrib, mul_comm, add_comm]
  obtain ⟨c₃, h₃⟩ := K (constantCoeff ∘ W)
  refine ⟨c₂ - X * C c₃, -(q.map ε *ᵥ (p'.map ε *ᵥ (constantCoeff ∘ W))), fun a t => ?_, fun i => ?_⟩
  · rw [W0, mulVec_add, mulVec_add, c1, Pi.neg_apply, neg_ne_zero, Pi.add_apply] at t
    by_cases t' : (B.map ε *ᵥ (q.map ε *ᵥ (p'.map ε *ᵥ (coeff 1 ∘ x)))) a = 0
    · rw [t', add_zero, mulVec_mulVec] at t
      obtain ⟨l, hl⟩ := Up_mulVec₂ w (Up_mulVec₂ (fun a b t => (exists_coeff_ne_zero_of_constantCoeff j (by rwa [← cf'])).imp fun l t => by linear_combination g'.2.2.2.2.1 a b l 0 1 t) x1) a t
      exact ⟨l + 2, by rw [hl]; push_cast; ring⟩
    · exact (S _).2.1 a t'
  · have k1 : (Q'.B.map f *ᵥ z) i = -(X * (p'.map f *ᵥ W) i) + X ^ 2 * (e₂ i + (Q'.B.map f *ᵥ e₁) i) + c₂ * f (Q'.ξ i) := by
      rw [hz', h₁, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, d3, h₂, show B'.map f *ᵥ x = (X : Ω⟦X⟧) • W from funext hW, mulVec_smul, fX]
      simp; ring
    obtain ⟨y₁, k2⟩ := X_dvd_iff.2 (show constantCoeff ((p'.map f *ᵥ W) i - C ((p'.map ε *ᵥ (constantCoeff ∘ W)) i)) = 0 by rw [← cm, ← map_comp_mulVec]; simp)
    obtain ⟨y₂, k3⟩ := X_dvd_iff.2 (show constantCoeff (f (Q'.ξ i) - C (ε (Q.ξ i))) = 0 by rw [map_sub, constantCoeff_C]; exact sub_eq_zero.2 (congrFun cξ i))
    have k4 := congrArg C (congrFun h₃ i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, Function.comp_apply] at k4
    refine ⟨e₂ i + (Q'.B.map f *ᵥ e₁) i - y₁ + C c₃ * y₂, ?_⟩
    rw [k1, mulVec_neg, Pi.neg_apply, map_neg]
    linear_combination (-X) * k2 + X * C c₃ * k3 - X * k4
end ProPGrothendieck.SO.F
