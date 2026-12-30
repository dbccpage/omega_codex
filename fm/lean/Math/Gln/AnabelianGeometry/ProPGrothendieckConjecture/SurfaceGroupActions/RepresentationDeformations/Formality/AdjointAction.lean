import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Formality.ArcCoefficients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.RingFiltration

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open scoped PowerSeries
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n : Type} [Fintype n] [DecidableEq n]
omit [DecidableEq n] in
theorem gc_mul {T : X.F → X.F} (h : EvOp T) {a b : X.Q → Matrix n n (PS p σ)} (u : a ∈ evM X σ n (evS X)) (v : b ∈ evM X σ n (evS X)) (w : a * b ∈ evM X σ n (evS X)) (q) :
    cw T (a * b) q = cw T a q * b q + a q * cw T b q := Matrix.ext fun k l => funext fun I => by
  classical
  have e : ∀ x y : Matrix n n (PS p σ), (x * y) k l I = ∑ s : n × Finset.HasAntidiagonal.antidiagonal I, x k s.1 s.2.1.1 * y s.1 l s.2.1.2 := fun x y => by
    show MvPowerSeries.coeff I ((x * y) k l) = _
    rw [mul_apply, map_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun m _ => by rw [MvPowerSeries.coeff_mul, ← Finset.sum_coe_sort]; rfl
  refine (h.cop _ (fun x _ => x) Eq (fun _ _ _ e => ⟨rfl, e ▸ rfl⟩) (fun s : n × Finset.HasAntidiagonal.antidiagonal I => (a · k s.1 s.2.1.1)) (fun s => (b · s.1 l s.2.1.2)) _
    (fun s => ⟨u _ _ _, v _ _ _⟩) (w k l I) (fun x y o => o ▸ e _ _) q q rfl).trans ?_
  show _ = (cw T a q * b q) k l I + (a q * cw T b q) k l I
  rw [e, e, Finset.sum_add_distrib]; rfl
def gcD (a : Matrix n n ℂ_[p]⟦X⟧) : Matrix n n ℂ_[p]⟦X⟧ := a.map (PowerSeries.derivative (R := ℂ_[p]))
omit [DecidableEq n] in
theorem gc_d (a b : Matrix n n ℂ_[p]⟦X⟧) : gcD (a * b) = gcD a * b + a * gcD b := Matrix.ext fun k l => by
  simp only [gcD, map_apply, mul_apply, map_sum, Matrix.add_apply, ← Finset.sum_add_distrib, Derivation.leibniz, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
omit [Fintype n] [DecidableEq n] in
theorem gc_t (a : Matrix n n ℂ_[p]⟦X⟧) (k l j) : gcC k l j ((PowerSeries.X : ℂ_[p]⟦X⟧) • gcD a) = j * gcC k l j a := by
  show PowerSeries.coeff j ((PowerSeries.X : ℂ_[p]⟦X⟧) * PowerSeries.derivative (R := ℂ_[p]) (a k l)) = j * PowerSeries.coeff j (a k l)
  cases j with
  | zero => simp
  | succ j => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring
def gcA (α : X.Q →* Matrix n n ℂ_[p]⟦X⟧) : X.Q →* Module.End ℂ_[p]⟦X⟧ (Matrix n n ℂ_[p]⟦X⟧ × ℂ_[p]⟦X⟧) where
  toFun q := ((LinearMap.mulLeftRight ℂ_[p]⟦X⟧ (α q, α q⁻¹)).coprod (LinearMap.toSpanSingleton ℂ_[p]⟦X⟧ _ ((PowerSeries.X : ℂ_[p]⟦X⟧) • gcD (α q) * α q⁻¹))).prod (.snd _ _ _)
  map_one' := LinearMap.ext fun x => by simp [show gcD (1 : Matrix n n ℂ_[p]⟦X⟧) = 0 by simpa using gc_d (1 : Matrix n n ℂ_[p]⟦X⟧) 1]
  map_mul' x y := LinearMap.ext fun r => by
    have : ∀ s, α y * (α y⁻¹ * s) = s := fun s => by rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    simp [gc_d, mul_add, add_mul, mul_assoc, this]; abel
theorem gc_lie (Y : X.I → Matrix n n ℂ_[p]) (y : X.I → Module.End ℂ_[p]⟦X⟧ (Matrix n n ℂ_[p]⟦X⟧ × ℂ_[p]⟦X⟧))
    (h : ∀ k r, matrixConstantCoeff (y k r).1 = ⁅Y k, matrixConstantCoeff r.1⁆ + PowerSeries.constantCoeff r.2 • Y k ∧ (y k r).2 = 0) {j : ℕ} {t : GeneratorFreeAlgebra X} (m : t ∈ HomogeneousFreeAlgebraPart X j) :
    ∃ u ∈ HomogeneousFreeAlgebraPart X j, ∃ s : ℚ_[p], u ∈ LieSubalgebra.lieSpan ℚ_[p] (GeneratorFreeAlgebra X) (Set.range (FreeAlgebra.ι ℚ_[p])) ∧ (j ≠ 0 → s = 0) ∧
      matrixConstantCoeff (FreeAlgebra.lift ℚ_[p] y t (0, 1)).1 = FreeAlgebra.lift ℚ_[p] Y u ∧ (FreeAlgebra.lift ℚ_[p] y t (0, 1)).2 = s • 1 := by
  induction m using Submodule.pow_induction_on_left' with
  | algebraMap r => exact ⟨0, zero_mem _, r, zero_mem _, by simp, by simp, by simp⟩
  | add _ _ i _ _ a b =>
    obtain ⟨u, a1, s, a2, a3, a4, a5⟩ := a
    obtain ⟨v, b1, r, b2, b3, b4, b5⟩ := b
    exact ⟨u + v, add_mem a1 b1, s + r, add_mem a2 b2, fun o => by simp [a3 o, b3 o], by simp [a4, b4], by simp [a5, b5, add_smul]⟩
  | mem_mul m o i v _ a =>
    obtain ⟨u, a1, s, a2, a3, a4, a5⟩ := a
    have k : ∀ r, matrixConstantCoeff (FreeAlgebra.lift ℚ_[p] y m r).1 = ⁅FreeAlgebra.lift ℚ_[p] Y m, matrixConstantCoeff r.1⁆ + PowerSeries.constantCoeff r.2 • FreeAlgebra.lift ℚ_[p] Y m ∧
        (FreeAlgebra.lift ℚ_[p] y m r).2 = 0 := fun r => by
      induction o using Submodule.span_induction with
      | mem _ e => obtain ⟨k, rfl⟩ := e; simpa using h k r
      | zero => simp
      | add _ _ _ _ a b => simp [a, b]; abel
      | smul c _ _ a => simp [a, smul_comm c]
    have o' := LieSubalgebra.submodule_span_le_lieSpan o
    refine ⟨⁅m, u⁆ + s • m, add_mem (sub_mem ((pow_succ' (Submodule.span ℚ_[p] (Set.range (FreeAlgebra.ι ℚ_[p]))) i).ge (Submodule.mul_mem_mul o a1)) (Submodule.mul_mem_mul a1 o)) ?_, 0,
      add_mem (LieSubalgebra.lie_mem _ o' a2) (LieSubalgebra.smul_mem _ _ o'), fun _ => rfl, ?_, by simp [k]⟩
    · obtain rfl | z := eq_or_ne i 0
      exacts [Submodule.smul_mem _ _ (by simpa using o), by simp [a3 z]]
    rw [map_mul, Module.End.mul_apply, (k _).1, a4, a5]
    simp [Ring.lie_def, ← Algebra.algebraMap_eq_smul_one, PowerSeries.algebraMap_apply]
theorem gc_dyn (an : LogarithmConvergenceBounds) (α : X.Q →* Matrix n n (PS p Unit)) (f : ∀ k l I, Continuous fun q => α q k l I) (h : ∀ q k l, (α q - 1) k l 0 = 0) {w : GeometricWordSpace X} {m δ} (s : HasLeadingTerm₃ w m δ) (i)
    (d : δ i ∈ HomogeneousFreeAlgebraPart X (m + 1)) : ∃ u ∈ HomogeneousFreeAlgebraPart X (m + 1), u ∈ LieSubalgebra.lieSpan ℚ_[p] (GeneratorFreeAlgebra X) (Set.range (FreeAlgebra.ι ℚ_[p])) ∧
      FreeAlgebra.lift ℚ_[p] (fun i => (of fun l m => α (X.z i) l m (.single () 1) : Matrix n n ℂ_[p])) (δ i - u) = 0 := by
  obtain ⟨a, e⟩ := gc_div α h
  have z1 : ∀ q, matrixConstantCoeff (α q) = 1 := fun q => Matrix.ext fun k l => by rw [(e q).1, map_add, map_one, Matrix.add_apply, ← gc_0, ← pow_one (PowerSeries.X : ℂ_[p]⟦X⟧), gc_c]; simp
  let y : X.Q → Module.End ℂ_[p]⟦X⟧ (Matrix n n ℂ_[p]⟦X⟧ × ℂ_[p]⟦X⟧) := fun q => ((LinearMap.mulLeftRight ℂ_[p]⟦X⟧ (a q, α q⁻¹) - LinearMap.mulRight ℂ_[p]⟦X⟧ (a q * α q⁻¹)).coprod
    (LinearMap.toSpanSingleton ℂ_[p]⟦X⟧ _ (gcD (α q) * α q⁻¹))).prod 0
  obtain ⟨u, u1, _, u2, -, u3, -⟩ := gc_lie (fun i => of fun l m => α (X.z i) l m (.single () 1)) (y ∘ X.z) (fun k r => ⟨by
    rw [← (e _).2]
    have : matrixConstantCoeff (gcD (α (X.z k))) = matrixConstantCoeff (a (X.z k)) := (Matrix.ext fun k l => by rw [← gc_0]; exact (PowerSeries.coeff_derivative _ 0).trans (by simp; rfl)).trans (e _).2.symm
    have b : ∀ (c : ℂ_[p]⟦X⟧) (x : Matrix n n ℂ_[p]⟦X⟧), matrixConstantCoeff (c • x) = PowerSeries.constantCoeff c • matrixConstantCoeff x := fun c x => Matrix.ext fun k l => map_mul PowerSeries.constantCoeff c _
    simp [y, b, z1, this, Ring.lie_def], rfl⟩) d
  let F : X.Q → Matrix n n (PS p Unit) := fun q => (PowerSeries.X : ℂ_[p]⟦X⟧) • gcD (α q) * α q⁻¹
  have th : ∀ k l j, (fun q => ((PowerSeries.X : ℂ_[p]⟦X⟧) • gcD (α q)) k l (.single () j)) = (j : ℂ_[p]) • fun q => α q k l (.single () j) := fun k l j => funext fun q => gc_t _ k l j
  have g : ∀ k l j, (IsKilledByAugmentationPower ⊤ (j + 1) fun q => F q k l (.single () j)) ∧ gcP (fun q => F q k l (.single () j)) (δ i) = gcC k l j ((PowerSeries.X : ℂ_[p]⟦X⟧) ^ (m + 1) • (FreeAlgebra.lift ℚ_[p] (y ∘ X.z) (δ i) (0, 1)).1) := fun k l j => by
    obtain ⟨b, c⟩ := gc_arc (x := algebraMap ℂ_[p]⟦X⟧ _ (PowerSeries.X : ℂ_[p]⟦X⟧)) (fun s => Algebra.commutes _ s) (gcA α) y (fun q => LinearMap.ext fun r => by
      have : α q * α q⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      rw [(e q).1, add_mul, one_mul, smul_mul_assoc] at this
      refine Prod.ext ?_ (by simp [gcA, y])
      show α q * r.1 * α q⁻¹ + r.2 • ((PowerSeries.X : ℂ_[p]⟦X⟧) • gcD (α q) * α q⁻¹) = r.1 + (PowerSeries.X : ℂ_[p]⟦X⟧) • (a q * r.1 * α q⁻¹ - r.1 * (a q * α q⁻¹) + r.2 • (gcD (α q) * α q⁻¹))
      rw [smul_add, smul_sub, smul_comm (PowerSeries.X : ℂ_[p]⟦X⟧) r.2, ← mul_smul_comm (PowerSeries.X : ℂ_[p]⟦X⟧) r.1, eq_sub_of_add_eq' this, smul_mul_assoc]
      conv_lhs => rw [(e q).1, add_mul, add_mul, one_mul, smul_mul_assoc, smul_mul_assoc, ← (e q).1]
      rw [mul_sub, mul_one]; abel) (gcC k l j ∘ₗ ⟨⟨fun s => (s (0, 1)).1, fun _ _ => rfl⟩, fun _ _ => rfl⟩)
    have o : (fun q => F q k l (.single () j)) = fun q => gcC k l j (gcA α q (0, 1)).1 := funext fun q => congrArg (gcC k l j) (show F q = α q * 0 * α q⁻¹ + (1 : ℂ_[p]⟦X⟧) • F q by simp)
    rw [o]
    refine ⟨b _ (o ▸ r1_cm (fun k l I => ?_) (fun k l I => (f k l I).comp continuous_inv) k l _) fun s => ?_, (c _ _ d).trans ?_⟩
    · rw [Finsupp.unique_single I]; exact th k l _ ▸ (f k l _).const_smul _
    all_goals rw [← map_pow, ← Algebra.smul_def]
    exacts [(gc_c k l j _ _).trans (if_neg (by omega)), rfl]
  have m1 : ⇑α ∈ evM X Unit n (evS X) := fun k l I => Finsupp.unique_single I ▸ mem_evS_of_polynomialOnSubgroup an isOpen_univ (gc_fam α f h k l _).1
  have Fα : F * ⇑α = fun q => (PowerSeries.X : ℂ_[p]⟦X⟧) • gcD (α q) := funext fun q => by rw [Pi.mul_apply, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  have q := gc_mul (ev_ev an w) (a := F) (fun k l I => Finsupp.unique_single I ▸ mem_evS_of_polynomialOnSubgroup an isOpen_univ (g k l _).1) m1
    (fun k l I => by rw [Fα, Finsupp.unique_single I]; exact th k l _ ▸ Submodule.smul_mem _ _ (m1 k l _)) (X.z i)
  have c1 : ∀ k l, ∀ j ≤ m + 1, gcC k l j (cw (ev w) α (X.z i)) = _ := fun k l j o => (s _ (polynomialOnSubgroup_mono (gc_fam α f h k l j).1 le_rfl (by omega)) i).trans ((gc_fam α f h k l j).2 _ o _ d)
  have c2 : ∀ k l, ∀ j ≤ m + 1, gcC k l j (cw (ev w) F (X.z i)) = _ := fun k l j o => (s _ (polynomialOnSubgroup_mono (g k l j).1 le_rfl (by omega)) i).trans (g k l j).2
  choose D e1 using fun k l => (PowerSeries.X_pow_dvd_iff (n := m + 1) (φ := cw (ev w) α (X.z i) k l)).2 fun j o => (c1 k l j o.le).trans (if_neg o.ne')
  choose G e2 using fun k l => (PowerSeries.X_pow_dvd_iff (n := m + 1) (φ := cw (ev w) F (X.z i) k l)).2 fun j o => (c2 k l j o.le).trans ((gc_c ..).trans (if_neg o.not_ge))
  replace e1 : cw (ev w) α (X.z i) = (PowerSeries.X : ℂ_[p]⟦X⟧) ^ (m + 1) • of D := Matrix.ext e1
  replace e2 : cw (ev w) F (X.z i) = (PowerSeries.X : ℂ_[p]⟦X⟧) ^ (m + 1) • of G := Matrix.ext e2
  refine ⟨(m + 1 : ℚ_[p])⁻¹ • u, Submodule.smul_mem _ _ u1, LieSubalgebra.smul_mem _ _ u2, ?_⟩
  rw [map_sub, map_smul, sub_eq_zero, eq_inv_smul_iff₀ (Nat.cast_add_one_ne_zero m), ← u3]
  ext k l
  have q1 : gcC k l (m + 1) (cw (ev w) (F * ⇑α) (X.z i)) = (m + 1 : ℕ) * gcC k l (m + 1) (cw (ev w) α (X.z i)) := by
    rw [Fα]; exact (congrArg (ev w · _) (th k l _)).trans (congrFun ((ev_ev an w).smul _ _ (m1 k l _)) _)
  have q2 := c2 k l _ le_rfl
  have z2 : matrixConstantCoeff (F (X.z i)) = 0 := Matrix.ext fun k l => by rw [← gc_0, show F _ = _ from smul_mul_assoc .., ← pow_one (PowerSeries.X : ℂ_[p]⟦X⟧), gc_c]; simp
  rw [c1 k l _ le_rfl, if_pos rfl, q, e1, e2, smul_mul_assoc, mul_smul_comm, ← smul_add, gc_c, if_pos le_rfl, Nat.sub_self, gc_0, map_add, map_mul, map_mul, z1, z2] at q1
  rw [e2, gc_c, gc_c, if_pos le_rfl, if_pos le_rfl, Nat.sub_self, gc_0, gc_0] at q2
  rw [← q2]
  simpa [Algebra.smul_def] using q1.symm
theorem gc_main (an : LogarithmConvergenceBounds) (fm : GradedRingOneRelation) (arc : ForAllFrattiniTrivialActions fun p _ X => ∀ c, ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (α : X.Q →* Matrix n n (PS p Unit)), IsIntegralResiduallyTrivial α ∧ (∀ q k l, (α q - 1) k l 0 = 0) ∧
    ∀ t ∈ HomogeneousFreeAlgebraPart X c, FreeAlgebra.lift ℚ_[p] (fun k => (of fun l m => α (X.z k) l m (.single () 1) : Matrix n n ℂ_[p])) t = 0 → t ∈ SurfaceRelationIdeal X) : SurfaceLeadingTermLieRepresentative := by
  rintro p _ X m δ ⟨⟨w, s⟩, d⟩
  obtain ⟨n, _, _, α, f, h, k⟩ := arc p X (m + 1)
  choose u u1 u2 u3 using fun i => gc_dyn an α (fun k l I => (f k l I).1) h s i (d i)
  have z := (fm p X m (δ - u) fun i => sub_mem (d i) (u1 i)).2 fun i => k _ (sub_mem (d i) (u1 i)) (u3 i)
  exact ⟨u, ⟨⟨w, fun φ o i => (s φ o i).trans (sub_eq_zero.1 ((gc_sub φ _ _).symm.trans (z φ o i).symm))⟩, u1⟩, z, u2⟩
end ProPGrothendieck.SurfaceGroupOuterActions.A
