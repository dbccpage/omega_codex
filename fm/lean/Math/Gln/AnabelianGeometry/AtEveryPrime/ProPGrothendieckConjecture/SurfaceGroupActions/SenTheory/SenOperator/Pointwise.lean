import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Pointwise
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.CanonicalOperatorStatements
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Uniqueness


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

theorem exp_mul_exp_smul_mul_exp_eq_atEveryPrime {p : ℕ} [Fact p.Prime] (hp : 2 ≤ p) {E : Type} [NormedRing E] [NormedAlgebra ℚ_[p] E] [Algebra ℚ E] [IsUltrametricDist E] [CompleteSpace E] (o : ‖(1 : E)‖ ≤ 1) {Θ N B : E} {l : ℚ_[p]}
    (h : Θ * B = B * Θ + B) (n : IsNilpotent N) (n' : IsNilpotent B) (c : Commute N B) (l1 : ‖l‖ ≤ ((p : ℝ)⁻¹ ^ 2)) (l2 : ‖l • Θ‖ ≤ ((p : ℝ)⁻¹ ^ 2)) :
    exp N * exp (l • Θ) * IsNilpotent.exp B = IsNilpotent.exp (N + exp l • B) * exp (l • Θ) := by
  have e1 : exp N = IsNilpotent.exp N := by
    obtain ⟨k, hk⟩ := n
    rw [IsNilpotent.exp_eq_sum hk, exp_eq_tsum_rat]
    exact tsum_eq_sum fun j hj => by rw [pow_eq_zero_of_le (by simpa using hj) hk, smul_zero]
  have l3 : ‖algebraMap ℚ_[p] E l‖ ≤ ((p : ℝ)⁻¹ ^ 2) := by
    rw [Algebra.algebraMap_eq_smul_one]; exact (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) o).trans l1)
  have e2 := norm_mul_exp_sub_exp_mul_atEveryPrime hp B ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le l3 l2)) l2
  rw [show B * (algebraMap ℚ_[p] E l + l • Θ) - l • Θ * B = 0 by rw [smul_mul_assoc, h, Algebra.algebraMap_eq_smul_one]; simp [mul_add, add_comm], norm_zero, norm_eq_zero, sub_eq_zero,
    ((ex_holds₂_atEveryPrime p E hp o).1 _ _ l3 l2).2.2 (Algebra.commutes _ _), ← (ey_holds₂_atEveryPrime p ℚ_[p] hp (by simp) l l1).2 E _ (continuous_algebraMap _ _), ← mul_assoc, ← Algebra.commutes, ← Algebra.smul_def] at e2
  have s : SemiconjBy (exp (l • Θ)) B (exp l • B) := e2.symm
  obtain ⟨k, hk⟩ := id n'
  rw [IsNilpotent.exp_add_of_commute (c.smul_right _) n (n'.smul _), e1, mul_assoc, mul_assoc, IsNilpotent.exp_eq_sum hk, IsNilpotent.exp_eq_sum (a := exp l • B) (k := k) (by rw [_root_.smul_pow, hk, smul_zero])]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, (s.pow_right _).eq]

theorem senOperator_at_place_atEveryPrime (ex : PadicExponentialAtEveryPrime) (la : LA) {p : ℕ} [Fact p.Prime] (hp : 2 ≤ p) {X : ClosedCurveField p} {c' : AnnulusChart X} (M : CompletedChartRing c') {T : Set X.Ω} (fT : T.Finite) {k n : ℕ} {e H 𝒩}
    (ts : TateSenConditions p (⊤ : Subring M.A) (c'.κ ∘ c'.G.subtype.comp ((X.PointwiseFixingSubgroup T).subgroupOf c'.G).subtype) (X.χ.comp (c'.G.subtype.comp (Subgroup.subtype _))) k e H 𝒩)
    {ρ : X.Au → Matrix (Fin n) (Fin n) ℤ_[p]} {V : X.ValuationRings} (m : V ∈ c'.Y) (ψ : Mx (Fin n) M.A →+* Mx (Fin n) ℂ_[p]) (hψ : ∀ x a b, ψ x a b = M.e ⟨V, m⟩ (x a b))
    (d : (Mx (Fin n) M.A)ˣ) (θ Θ : Mx (Fin n) M.A) (u : (X.PointwiseFixingSubgroup T).subgroupOf c'.G → Mx (Fin n) M.A) (hu : ∀ t, ψ (u t) = unU X ρ t.1.1)
    (f1 : ∀ s : (X.PointwiseFixingSubgroup T).subgroupOf c'.G, s • θ = θ ∧ s • Θ = Θ) (f2 : Θ * θ = θ * Θ + θ)
    (f4 : ∀ (s : (X.PointwiseFixingSubgroup T).subgroupOf c'.G) (l : ℤ_[p]), ‖l‖ < (p : ℝ)⁻¹ → exp (l : ℚ_[p]) = (X.χ s.1.1 : ℤ_[p]) → u s * s • d.1 = d * exp ((c'.κ s.1.1 : ℚ_[p]) • θ) * exp ((l : ℚ_[p]) • Θ))
    (hb : ∀ a b, ‖θ a b‖ ≤ p ^ k * ((p : ℝ)⁻¹ ^ 2) ∧ ‖Θ a b‖ ≤ p ^ k * ((p : ℝ)⁻¹ ^ 2)) {β : ℂ_[p]} (hβ : ∀ s ∈ c'.G, s • V = V → zC p (c'.κ s) + zC p (X.χ s) * X.res s • β = β) :
    X.IsSenOperatorAtValuationAtEveryPrime ρ V (ψ (d.1 * Θ * d⁻¹.1) + -β • ψ (d.1 * θ * d⁻¹.1) : Mx (Fin n) ℂ_[p]) := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let _ : Algebra ℚ (Mx (Fin n) ℂ_[p]) := Matrix.instAlgebra
  have ψn : ∀ x, ‖ψ x‖ ≤ ‖x‖ := fun x => (Mx.le_iff _ (norm_nonneg _)).2 fun a b => hψ x a b ▸ (M.nm _ _).1 (Mx.ent x a b) _
  have ψc : Continuous ψ := AddMonoidHomClass.continuous_of_bound ψ 1 fun x => by simpa using ψn x
  have ψs : ∀ (a : ℚ_[p]) x, ψ (a • x) = a • ψ x := fun a x =>
    (Padic.denseRange_ratCast p).induction_on a (isClosed_eq (ψc.comp (by fun_prop)) (by fun_prop)) fun q => map_ratCast_smul ψ ℚ_[p] ℚ_[p] q x
  have r : ψ Θ * ψ θ = ψ θ * ψ Θ + ψ θ := by rw [← map_mul, ← map_mul, ← map_add]; exact congrArg ψ f2
  have rz : ∀ z : ℂ_[p], ψ Θ * (z • ψ θ) = z • ψ θ * ψ Θ + z • ψ θ := fun z => by rw [mul_smul_comm, r, smul_add, smul_mul_assoc]
  have nl : IsNilpotent (ψ θ) := ⟨n, ((la ℂ_[p] n).1 _ _ 0 r).1⟩
  obtain ⟨P, hP⟩ := IsNilpotent.isUnit_exp (nl.smul β)
  let D : (Mx (Fin n) ℂ_[p])ˣ := Units.map ψ.toMonoidHom d
  refine (senOperator_iff_exists_isExponentialBasis_atEveryPrime ex hp).2 ⟨D * P, ψ Θ, ?_, insert (c'.τ 0) T, fT.insert _, fun s hs sV l l1 l2 => ?_⟩
  · have a : ∀ x, ψ (d.1 * x * d⁻¹.1) = D * ψ x * D⁻¹.1 := fun x => (map_mul ψ _ _).trans (congrArg (· * D⁻¹.1) (map_mul ψ _ _))
    rw [a, a, Units.val_mul, mul_assoc D.1 P.1, hP, ← sub_mul_exp_eq_exp_mul_of_commutator (rz β) (nl.smul β)]
    simp only [add_mul, smul_mul_assoc, mul_assoc, Units.inv_mul_cancel_left, sub_eq_add_neg, neg_smul, neg_mul, mul_add, mul_neg, mul_smul_comm]
  · let t : (X.PointwiseFixingSubgroup T).subgroupOf c'.G := ⟨⟨s, mem_chartGroup_iff_fixes_coord.2 (mem_Fx_iff_forall_apply_eq.1 hs _ (.inl rfl))⟩, Fx_le_Fx_of_subset (Set.subset_insert _ _) hs⟩
    have ψa : ∀ x, ψ (t • x) = X.res s • ψ x := fun x => Matrix.ext fun a b => (hψ _ a b).trans ((M.eq t.1 _ _ _ sV.symm).trans (congrArg (X.res s • ·) (hψ x a b).symm))
    have sm : ∀ (a : ℚ_[p]) (x : Mx (Fin n) M.A), ‖a‖ * p ^ k ≤ 1 → (∀ u v, ‖x u v‖ ≤ p ^ k * ((p : ℝ)⁻¹ ^ 2)) → ‖a • x‖ ≤ ((p : ℝ)⁻¹ ^ 2) := fun a x h1 h2 => (norm_smul_le _ _).trans
      ((mul_le_mul_of_nonneg_left ((Mx.le_iff _ (by positivity)).2 h2) (norm_nonneg a)).trans (by rw [← mul_assoc]; exact mul_le_of_le_one_left (by positivity) h1))
    obtain ⟨l', a1, a2, -, a4⟩ := ts.exists_log_character_norm_eq_atEveryPrime ex hp t
    have := ((ex p ℚ_[p] hp (by simp)).1 _ _ (norm_padicInt_coe_le_inv_prime_sq_atEveryPrime a1) (norm_padicInt_coe_le_inv_prime_sq_atEveryPrime l1)).2.1
    rw [a2, l2, show ((X.χ.comp (c'.G.subtype.comp (Subgroup.subtype _))) t) = X.χ s from rfl, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at this
    have n1 := sm (c'.κ s) θ (ts.kn t) fun u v => (hb u v).1
    have n2 := sm l Θ (this ▸ a4) fun u v => (hb u v).2
    have o := Mx.one_le (n := Fin n) ts.one
    have q : unU X ρ s * X.res s • D.1 = D * exp ((c'.κ s : ℚ_[p]) • ψ θ) * exp ((l : ℚ_[p]) • ψ Θ) := by
      rw [← ψs, ← ψs, ← (ey_holds₂_atEveryPrime p _ hp o _ n2).2 _ ψ ψc, ← ((ey_holds₂_atEveryPrime p _ hp o _ n1).2 _ ψ ψc : _ = exp (ψ ((c'.κ s : ℚ_[p]) • _))), ← hu t,
        show D.1 = ψ d.1 from rfl, ← ψa, ← map_mul, ← map_mul, ← map_mul]
      exact congrArg ψ (f4 t l l1 l2)
    have sb : X.res s • β • ψ θ = (X.res s • β) • ψ θ := by
      have : X.res s • ψ θ = ψ θ := (ψa θ).symm.trans (congrArg ψ (f1 t).1)
      conv_rhs => rw [← this]
      exact Matrix.ext fun a b => smul_mul' (X.res s) β (ψ θ a b)
    rw [Units.val_mul, smul_mul', ← mul_assoc, q, hP, ← IsNilpotent.exp_smul _ (nl.smul β), sb, mul_assoc D.1, mul_assoc D.1, mul_assoc D.1,
      exp_mul_exp_smul_mul_exp_eq_atEveryPrime hp norm_one_matrix_le_one (rz _) (nl.smul _) (nl.smul _) (((Commute.refl _).smul_left _).smul_right _) (norm_padicInt_coe_le_inv_prime_sq_atEveryPrime l1) (ψs _ _ ▸ (ψn _).trans n2), l2]
    congr 3
    conv_rhs => rw [← hβ s t.1.2 sV]
    exact Matrix.ext fun a b => by
      show (c'.κ s : ℚ_[p]) • ψ θ a b + ((X.χ s : ℤ_[p]) : ℚ_[p]) • (X.res s • β * ψ θ a b) = _ * ψ θ a b
      rw [Algebra.smul_def, Algebra.smul_def, add_mul, mul_assoc]; rfl

theorem sn_of_ex_la_ev_ku_mo_be_cp_ch_atEveryPrime : PadicExponentialAtEveryPrime → LA → PlaceValuesAndConjugacyAtEveryPrime → KummerTowerGroupAtEveryPrime → CompletedChartRingExistsAtEveryPrime → KummerCocyclesCoboundaryAtEveryPrime → TateSenCompletion → ChartBasisAndOperatorsAtEveryPrime → SenOperatorsOnChartAtEveryPrime := by
  intro ex la ev ku mo be cp ch p _ X hp c n S ρ hρ hU
  classical
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨e, c', -, -, hY, hY0, -, h⟩ := ch p X hp c n S ρ ∅ ((p : ℝ)⁻¹ ^ 2) hρ hU Set.finite_empty (Set.empty_subset _) (by positivity)
  obtain ⟨M⟩ := mo p X hp c'
  obtain ⟨k, T, sT, fT, -, ok, -, h⟩ := (h M).exists
  let i := c'.G.subtype.comp ((X.PointwiseFixingSubgroup T).subgroupOf c'.G).subtype
  have ts := ok.top M cp i fun _ => rfl
  obtain ⟨d, θ, Θ, ⟨f1, f2, f3, f4⟩, hb⟩ := h _ i rfl fun _ => rfl
  have f2 := f2 (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  let F : Matrix (Fin n) (Fin n) M.A → X.ValuationRings → Matrix (Fin n) (Fin n) ℂ_[p] := fun a V => if h : V ∈ c'.Y then (M.e ⟨V, h⟩).mapMatrix (d.1 * a * d⁻¹.1) else 0
  refine ⟨F Θ, F θ, fun a b η h => ?_, fun V hV => ?_⟩
  · obtain ⟨_, ⟨f, hf, rfl⟩, l⟩ := M.de.exists_dist_lt ((d.1 * Θ * d⁻¹.1) a b) h
    refine ⟨f, hf.2.imp fun _ h V hV => h V (hY ▸ hV), fun V hV => ?_⟩
    have m : V ∈ c'.Y := hY ▸ Y0_subset_Y hV
    have := (M.nm _ _).1 ((dist_eq_norm _ _).symm.trans_le l.le) ⟨V, m⟩
    rw [map_sub, M.ej f hf] at this
    simp only [F, dif_pos m]
    exact this
  have m : V ∈ c'.Y := hY ▸ Y0_subset_Y hV
  simp only [F, dif_pos m]
  refine ⟨?_, ?_, fun C hC => ?_⟩
  · rw [← map_mul, ← map_mul, ← map_add]; congr 1
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc Θ, f2]; noncomm_ring
  · obtain ⟨β, hβ⟩ := be p X hp c' V (hY0 ▸ hV)
    exact ⟨-β, senOperator_at_place_atEveryPrime ex la hp M fT ts m (M.e ⟨V, m⟩).mapMatrix (fun _ _ _ => rfl) d θ Θ _ (fun t => Matrix.ext fun a b => M.ek _ _) f1 f2 f4 (fun a b => (hb a b).2) hβ⟩
  · let g : ℚ_[p] →+* M.A := M.k.comp (algebraMap _ _)
    have e1 : d.1 * (d⁻¹.1 * C.map g * d.1) * d⁻¹.1 = C.map g := by simp [mul_assoc]
    obtain ⟨-, c1, c2⟩ := f3 (d⁻¹.1 * C.map g * d.1) fun s => by
      beta_reduce
      rw [e1, show (C.map g).map (s • ·) = C.map g from Matrix.ext fun a b => (M.k_act (fun _ hs _ => smul_mem_Y_of_mem_G hs) s.1 _).trans (congrArg M.k (padicAbsGalois_smul_algebraMap _ _))]
      exact ((hC _ (Fx_le_Fx_of_subset (Set.subset_union_left.trans sT) s.2)).map g.mapMatrix).eq.symm
    have e2 : C.map (algebraMap _ _) = (M.e ⟨V, m⟩).mapMatrix (d.1 * (d⁻¹.1 * C.map g * d.1) * d⁻¹.1) := by rw [e1]; exact Matrix.ext fun a b => (M.ek _ _).symm
    rw [e2]
    have cj : ∀ x y : Matrix (Fin n) (Fin n) M.A, Commute x y → Commute (d.1 * x * d⁻¹.1) (d.1 * y * d⁻¹.1) := fun x y h => by
      show _ * _ = _ * _
      simp only [mul_assoc, Units.inv_mul_cancel_left]
      rw [← mul_assoc x, h.eq, mul_assoc]
    exact ⟨(cj _ _ c2).map _, (cj _ _ c1).map _⟩

end ProPGrothendieck.SenTheoryCharts
