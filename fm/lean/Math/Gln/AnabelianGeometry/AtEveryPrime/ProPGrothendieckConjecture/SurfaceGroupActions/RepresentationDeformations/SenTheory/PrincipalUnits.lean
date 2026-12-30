import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.PrincipalUnits
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.CocycleLogarithm
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Products


noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Matrix NormedSpace ProPGrothendieck.SenTheoryCharts
open scoped Topology

theorem lc_of_atEveryPrime : SmallConstantsOnTowerAtEveryPrime → LCAtEveryPrime := by
  intro l1 p _ T hT
  have hp := (Fact.out : p.Prime).one_lt
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp
  have : CompactSpace T := isCompact_iff_compactSpace.1 (T.isClosed_of_isOpen hT.2.1).isCompact
  obtain ⟨γ, B, hγ, ev⟩ := l1 p T hT
  obtain ⟨m0, hm⟩ := eventually_atTop.1 ev
  obtain ⟨b, hb⟩ := exists_nat_ge B
  obtain ⟨j, j1, j2⟩ : ∃ j, m0 ≤ j ∧ 3 * b + 4 ≤ j := ⟨_, le_max_left _ _, le_max_right _ _⟩
  refine ⟨p ^ (j + 3), 1, fun ι _ _ ρ N k cρ h => ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, l = Nat.log p N + 1 := ⟨_, rfl⟩
  obtain ⟨n1, n2, n3⟩ := rpow_exponent_inequalities hp b j l j2
  obtain ⟨n4, n5, -⟩ := rpow_exponent_inequalities hp b j (j + l) j2
  obtain ⟨s1, s2⟩ := hm (j + l) (j1.trans (Nat.le_add_right _ _))
  have o := Od_inertiaCyclotomicChar_of_isOpen_atEveryPrime hT.1 T hT.2.1
  have o' := Od_matrix (n := ι) o
  let u : T → Mx ι ℂ_[p] := fun s => bc (ρ s)
  obtain ⟨D, d1, d2, d3⟩ := exists_approximate_trivialisation o.iso (by positivity) n2.le n1 ρ (fun i => k i) (fun i => (k i).2.trans (hl ▸ Nat.lt_pow_succ_log_self hp N)) h u fun _ => rfl
  obtain ⟨g1, g2⟩ := cocycle_twist_by_coboundary o' (u := u) (fun s t => by
    rw [show s • u t = u t from Matrix.ext fun i j => padicAbsGalois_smul_algebraMap s.1.1 _]
    exact (congrArg bc (map_mul ρ s t)).trans Matrix.map_mul) (cρ.matrix_map (continuous_algebraMap _ _)) D
  have e0 : 0 < ((b : ℝ) + 1) / (p : ℝ) ^ (j + l) := by positivity
  have e1 : (p : ℝ) ^ (B / (p : ℝ) ^ (j + l)) ≤ (p : ℝ) ^ (((b : ℝ) + 1) / (p : ℝ) ^ (j + l)) :=
    Real.rpow_le_rpow_of_exponent_le p1.le (div_le_div_of_nonneg_right (by linarith) (by positivity))
  obtain ⟨P, A, a0, a1, a2, a3⟩ := exists_odG_norm_le_atEveryPrime hT.1 o' g2 g1 d3 (Real.one_le_rpow p1.le e0.le) n3 n5 n4.le (fun N => by
      obtain ⟨x, ⟨h1, h2⟩, h3⟩ := top_inf_eq ((inertiaCyclotomicChar p).comp T.subtype).ker ▸ exists_traceOne_norm_le (inertiaCyclotomicChar p) T hT.2.1 (AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_two_le_atEveryPrime p (by have := hT.1; omega) _ e0) ⟨⊤, inferInstanceAs (⊤ : Subgroup T).Normal⟩ N
      let f : ℂ_[p] →+* Mx ι ℂ_[p] := Matrix.scalar ι
      have e : ∀ s : T, s • f x = f (s • x) := fun s => Matrix.diagonal_map (smul_zero s)
      have := Subgroup.finiteIndex_of_finite_quotient (H := N.toSubgroup)
      refine ⟨f x, ⟨fun s hs => (e s).trans (congrArg f (h1 s hs)), ?_⟩, (Mx.le_iff _ (by positivity)).2 fun i j => ?_⟩
      · simp only [e]
        rw [← map_finsum f (Set.toFinite _)]; exact (congrArg f h2).trans (map_one f)
      · show ‖Matrix.diagonal (fun _ => x) i j‖ ≤ _
        rw [Matrix.diagonal_apply]; split_ifs
        exacts [h3, norm_zero.trans_le (by positivity)]) (g := γ) hγ ((unitsOneModPow p (j + l)).comap ((inertiaCyclotomicChar p).comp T.subtype)) (fun s hs => hs)
    (fun x hx => (Mx.le_iff _ (by positivity)).2 fun i i' => (s1 (x i i') fun s hs => congrFun (congrFun (hx.2 s hs) i) i').trans (mul_le_mul_of_nonneg_left (Mx.ent x i i') (by positivity)))
    fun f hf M hM => by
      choose a ha y hy h1 h2 h3 using fun i i' => s2 (f i i') fun s hs => congrFun (congrFun (hf.2 s hs) i) i'
      have M0 := (norm_nonneg f).trans hM
      have w := fun i i' => mul_le_mul e1 ((Mx.ent f i i').trans hM) (norm_nonneg _) (by positivity)
      exact ⟨a, ⟨trivial, fun s hs => Matrix.ext fun i i' => ha i i' s hs⟩, y, ⟨trivial, fun s hs => Matrix.ext fun i i' => hy i i' s hs⟩, Matrix.ext h1,
        (Mx.le_iff _ (by positivity)).2 fun i i' => (h2 i i').trans (w i i'), (Mx.le_iff _ (by positivity)).2 fun i i' => (h3 i i').trans (w i i')⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : Mx ι ℂ_[p], Θ = (D * P).1 * A * (D * P)⁻¹.1 := ⟨_, rfl⟩
  refine ⟨Θ, ⟨D * P, a0.mono fun s hs r r1 r2 => ?_⟩, fun i i' => (Mx.ent Θ i i').trans ?_⟩
  · have e := exp_smul_mul_unit_eq_unit_mul_exp_smul (D * P) (x := Θ) (y := A) (by rw [hΘ, Units.inv_mul_cancel_right]) (r : ℚ_[p])
    have e' := hs r ⟨r1, (exp_zC_eq_zC_iff_atEveryPrime ex_holds₂_atEveryPrime hT.1 r1).1 r2⟩
    have e2 : u s * s • (D * P).1 = exp ((r : ℚ_[p]) • Θ) * (D * P).1 := by rw [e, Units.val_mul, smul_mul', mul_assoc, ← e', ← mul_assoc D.1, Units.mul_inv_cancel_left, mul_assoc]
    rw [show (r : ℚ_[p]) • Θ = zC p r • Θ from Matrix.ext fun i j => Algebra.smul_def (r : ℚ_[p]) (Θ i j)] at e2
    exact e2
  · have : (p : ℝ) ^ Nat.log p N ≤ N := by exact_mod_cast Nat.pow_log_le_self p (k i).pos.ne'
    rw [hΘ, _root_.mul_inv_rev]
    refine norm_mul_le_of_le_of_mul_le₂ (norm_mul_le_of_le_of_mul_le₂ (norm_mul_le_of_le_of_mul_le₂ d1 a1 (one_mul _).le) a3 (one_mul _).le) (norm_mul_le_of_le_of_mul_le₂ a2 d2 (one_mul _).le) ?_
    rw [hl, pow_one, show (p : ℝ) ^ (j + (Nat.log p N + 1) + 1) * p = p ^ (j + 3) * p ^ Nat.log p N by ring]
    exact mul_le_mul_of_nonneg_left this (by positivity)

end ProPGrothendieck.SurfaceGroupOuterActions.C
