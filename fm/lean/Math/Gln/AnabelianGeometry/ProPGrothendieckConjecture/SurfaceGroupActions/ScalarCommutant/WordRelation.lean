import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FirstOrderBlockStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Decomposition
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.AnalyticClosure
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.GradingCommutator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.FreeAlgebraNaturality

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix PowerSeries
variable {p : ℕ} [Fact p.Prime] {Y : Fr p}
theorem Pl_coeff_twisted_cocycle {ch : Y.Q →* ℂ_[p]⟦X⟧} {c : Y.Q → ℂ_[p]⟦X⟧} (z : ∀ x y, c (x * y) = c x + ch x * c y) {O : Subgroup Y.Q} (h : ∀ x ∈ O, constantCoeff (ch x) = 1) (k)
    (t : Continuous fun q => coeff k (c q)) : IsKilledByIteratedDifferences O (k + 2) fun q => coeff k (c q) := by
  have u : ∀ l : List Y.Q, (∀ x ∈ l, x ∈ O) → ∃ A B : ℂ_[p]⟦X⟧, X ^ l.length ∣ B ∧ X ^ l.length ∣ X * A ∧ ∀ y, IteratedDifference₂ l (fun q => coeff k (c q)) y = coeff k (A + B * c y) := fun l => by
    induction l with
    | nil => exact fun _ => ⟨0, 1, by simp, by simp, fun y => by simp [IteratedDifference₂]⟩
    | cons x l i =>
      intro m
      obtain ⟨A, B, a, -, d⟩ := i fun y s => m y (by simp [s])
      refine ⟨B * c x, B * (ch x - 1), ?_, ?_, fun y => ?_⟩
      · rw [List.length_cons, pow_succ]
        exact mul_dvd_mul a (X_dvd_iff.2 (by simp [h x (m x (by simp))]))
      · rw [List.length_cons, pow_succ']
        exact mul_dvd_mul_left _ (a.mul_right _)
      · simp only [IteratedDifference₂, d, ← map_sub, z]; congr 1; ring
  refine ⟨t, fun l e m => funext fun y => ?_⟩
  obtain ⟨A, B, a, b, d⟩ := u l m
  rw [e] at a b
  rw [d, map_add, ← coeff_succ_X_mul k A, X_pow_dvd_iff.1 b _ (by omega), X_pow_dvd_iff.1 (a.mul_right _) _ (by omega), add_zero]; rfl
theorem degreeBelow_two_of_cocycle {θ f : Y.F} (z : ∀ x y, f (x * y) = f x + θ x * f y) {O : Subgroup Y.Q} (h : ∀ x ∈ O, θ x = 1) (t : Continuous f) : IsKilledByIteratedDifferences O 2 f := by
  refine ⟨t, fun l e m => funext fun y => ?_⟩
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 e
  simp [IteratedDifference₂, z b, h b (m b (by simp))]
theorem ev_coeff_generator_eq_triangular_lift {ch : Y.Q →* ℂ_[p]⟦X⟧} {c : Y.Q → ℂ_[p]⟦X⟧} (z : ∀ x y, c (x * y) = c x + ch x * c y) (h : ∀ x, constantCoeff (ch x) = 1) (t : ∀ k, Continuous fun q => coeff k (c q))
    {α ξ : Y.I → ℂ_[p]} (a : ∀ k, ch (Y.z k) = 1 + X * C (α k)) (e : ∀ k, c (Y.z k) = C (ξ k)) {w n δ} (s : HasOrderWithLeadingTerm w n δ) (d : IsHomogeneousLeadingTerm₂ n δ) (i) (j) (u : j < n + 1) :
    ev w (fun q => coeff j (c q)) (Y.z i) = coeff j (X ^ n * C (FreeAlgebra.lift ℚ_[p] (fun k => !![α k, ξ k; 0, 0]) (δ i) 0 1)) := by
  obtain ⟨ρ, r, r'⟩ := A.exists_triangular_representation_of_cocycle (K := ℚ_[p]) (S := ℂ_[p]) ch z X
  obtain ⟨φ, f⟩ : ∃ φ : ℂ_[p] →ₐ[ℚ_[p]] ℂ_[p]⟦X⟧, ∀ a, φ a = C a := ⟨IsScalarTower.toAlgHom _ _ _, fun _ => rfl⟩
  have b : ∀ x : MonoidAlgebra ℚ_[p] Y.Q, (x.coeff.sum fun q r => r • coeff j (c q)) = coeff (j + 1) (MonoidAlgebra.lift ℚ_[p] _ _ ρ x 0 1) := fun x => by
    simp only [MonoidAlgebra.lift_apply, Finsupp.sum, Matrix.sum_apply, map_sum, Matrix.smul_apply, r, LinearMap.map_smul_of_tower, coeff_succ_X_mul]
  rw [s _ (unipotent_mono (Pl_coeff_twisted_cocycle z (O := ⊤) (fun x _ => h x) j (t j)) le_rfl (by omega)), b, ← AlgHom.comp_apply,
    A.apply_eq_pow_smul_of_mem_span_pow _ (φ.mapMatrix.comp (FreeAlgebra.lift ℚ_[p] fun k => !![α k, ξ k; 0, 0])) (X : ℂ_[p]⟦X⟧) (fun k => by
      simp only [AlgHom.comp_apply, FreeAlgebra.lift_ι_apply, map_sub, map_one, MonoidAlgebra.lift_of]
      exact r' φ _ _ _ (by rw [a, f]) ((e k).trans (f _).symm)) _ _ (d.2 i),
    Matrix.smul_apply, AlgHom.comp_apply, AlgHom.mapMatrix_apply, map_apply, f, smul_eq_mul, pow_succ', mul_assoc, coeff_succ_X_mul]
theorem cocycle_relator_eq_sum {G R : Type} [Group G] [CommRing R] {g : ℕ} (a b : Fin g → G) (ch : G →* R) {c : G → R} (z : ∀ x y, c (x * y) = c x + ch x * c y) (h : ∀ i, ch (b i) = 1) :
    c (rel a b) = ∑ i, (ch (a i) - 1) * c (b i) := by
  have c1 : c 1 = 0 := by simpa using z 1 1
  have s : ∀ l : List G, (∀ x ∈ l, ch x = 1) → c l.prod = (l.map c).sum := fun l => by
    induction l with
    | nil => simpa using c1
    | cons a l i => exact fun u => by rw [List.prod_cons, z, u a (by simp), i fun x m => u x (by simp [m]), one_mul]; rfl
  have k : ∀ x y, ch (x * y * x⁻¹ * y⁻¹) = 1 := fun x y => by
    rw [map_mul, map_mul, map_mul, mul_right_comm (ch x), ← map_mul ch x, mul_inv_cancel, map_one, one_mul, ← map_mul, mul_inv_cancel, map_one]
  rw [rel, s _ fun x m => let ⟨_, e⟩ := List.mem_ofFn.1 m; e ▸ k _ _, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := z (a i * b i * (a i)⁻¹ * (b i)⁻¹) (b i * a i)
  rw [k, show _ * (_ * _) = a i * b i by group, z, z (b i), h] at this
  show c _ = _
  linear_combination -this
theorem hasGeometricDecay_one (an : LogarithmConvergenceBounds₂) : HasGeometricDecay (1 : Y.F) := mem_evS_of_unipotent an (O := ⊤) (c := 1) isOpen_univ ⟨continuous_const, fun l e _ => by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 e
  funext y; simp [IteratedDifference₂]⟩
theorem cf_twisted_cocycle (an : LogarithmConvergenceBounds₂) {T : Y.F → Y.F} (g : IsBoundedBiderivation T) {ch : Y.Q →* ℂ_[p]⟦X⟧} (m : ∀ k, HasGeometricDecay fun q => coeff k (ch q)) (h0 : T (fun q => coeff 0 (ch q)) = 0)
    (hh : ∀ f, Continuous f → (∀ x y, f (x * y) = f x + f y) → T f = 0) {c : Y.Q → ℂ_[p]⟦X⟧} (z : ∀ x y, c (x * y) = c x + ch x * c y) (n : ∀ k, HasGeometricDecay fun q => coeff k (c q)) (x y) :
    SurfaceGroupOuterActions.M.cf T c (x * y) = SurfaceGroupOuterActions.M.cf T c x + ch x * SurfaceGroupOuterActions.M.cf T c y := by
  have t1 : T 1 = 0 := (g.2.2.1 1 (hasGeometricDecay_one an)).2.2.1 (IsLocallyConstant.const _)
  have cn : ∀ k, Continuous fun q => coeff k (ch q) := fun k => let ⟨_, _, _, a⟩ := m k; a.1
  obtain ⟨L, e⟩ := LinearMap.exists_extend (p := evS Y) ⟨⟨fun f => T f, fun f h => (g.2.1 _ _ f.2 h.2).1⟩, fun c f => (g.2.2.1 _ f.2).1 c⟩
  replace e : ∀ f, HasGeometricDecay f → L f = T f := fun f m => LinearMap.congr_fun e ⟨f, m⟩
  let l q := derivative (R := ℂ_[p]) (ch q) * ch q⁻¹
  have i : ∀ q, ch q⁻¹ * ch q = 1 := fun q => by rw [← map_mul, inv_mul_cancel, map_one]
  have l1 : ∀ k, Continuous fun q => coeff k (l q) := fun k => by
    simp only [l, coeff_mul, coeff_derivative]
    exact continuous_finsetSum _ fun _ _ => ((cn _).mul continuous_const).mul ((cn _).comp continuous_inv)
  have l2 : ∀ k x y, coeff k (l (x * y)) = coeff k (l x) + coeff k (l y) := fun k x y => by
    rw [← map_add]; congr 1
    simp only [l, map_mul, Derivation.leibniz, smul_eq_mul, _root_.mul_inv_rev]
    linear_combination derivative (R := ℂ_[p]) (ch y) * ch y⁻¹ * i x + derivative (R := ℂ_[p]) (ch x) * ch x⁻¹ * i y
  have l3 : ∀ k, HasGeometricDecay fun q => coeff k (l q) := fun k => mem_evS_of_unipotent an (O := ⊤) isOpen_univ (degreeBelow_two_of_cocycle (θ := 1) (by simpa using l2 k) (fun _ _ => rfl) (l1 k))
  have k0 : ∀ k, T (fun q => coeff k (ch q)) = 0 := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    rcases k with _ | k
    · exact h0
    have : ((k : ℂ_[p]) + 1) • (fun q => coeff (k + 1) (ch q)) = ∑ j ∈ Finset.HasAntidiagonal.antidiagonal k, (fun q => coeff j.1 (l q)) * fun q => coeff j.2 (ch q) := funext fun q => by
      simp only [Finset.sum_apply, Pi.mul_apply, ← coeff_mul, l, mul_assoc, i, mul_one, coeff_derivative, Pi.smul_apply, smul_eq_mul]; exact mul_comm _ _
    have := congrArg L this
    rw [map_smul, map_sum, e _ (m _), Finset.sum_eq_zero fun j hj => by
      rw [e _ (k0_ac_mul (l3 _) (m _)), (g.2.1 _ _ (l3 _) (m _)).2, hh _ (l1 _) (l2 _), ih _ (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hj; omega)]; simp] at this
    exact (smul_eq_zero.1 this).resolve_left (Nat.cast_add_one_ne_zero k)
  refine ext fun k => ?_
  have := g.2.2.2.2 _ (Finset.HasAntidiagonal.antidiagonal k).insertNone (·.elim (fun q => coeff k (c q)) fun j q => coeff j.1 (ch q)) (·.elim 1 fun j q => coeff j.2 (c q)) _ (n k)
    (by rintro (_ | k) -; exacts [⟨n _, hasGeometricDecay_one an⟩, ⟨m _, n _⟩]) (fun x y => by simp [z, coeff_mul]) x y
  simp only [Finset.sum_insertNone, Option.elim, t1, k0, Pi.zero_apply, Pi.one_apply, zero_mul, mul_zero, zero_add, add_zero, mul_one] at this
  rw [map_add, coeff_mul]
  exact this
theorem word_eval_sum_smul (s : Finset ℕ) (g : ℕ → ℚ_[p]) (w : ℕ → WordCombination Y) (f : Y.F) : ev (∑ i ∈ s, g i • w i) f = ∑ i ∈ s, g i • ev (w i) f := by
  have : ∀ w : WordCombination Y, ev w f = Finsupp.linearCombination ℚ_[p] (fun u => wd u.1 f) w := fun w => (Finsupp.linearCombination_apply _ _).symm
  simp only [this, map_sum, map_smul]
theorem exists_nontrivial_word_relation (an : LogarithmConvergenceBounds₂) (k0 : K0) {O : Subgroup Y.Q} (o : IsOpen (O : Set Y.Q)) (c : ℕ) (w : ℕ → WordCombination Y) :
    ∃ (s : Finset ℕ) (g : ℕ → ℚ_[p]), (∃ i ∈ s, g i ≠ 0) ∧ ∀ f, IsKilledByIteratedDifferences O c f → ev (∑ i ∈ s, g i • w i) f = 0 := by
  obtain ⟨N, le, o', -, st, -⟩ := dc_of_an an p Y O o
  obtain ⟨d, -, φ, -, -, a, b⟩ := ((an p Y).2 N c o').2.2
  obtain ⟨r, hr⟩ := (Algebra.linearMap ℚ_[p] ℂ_[p]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ_[p] ℂ_[p]).injective)
  replace hr : ∀ x, r (algebraMap _ _ x) = x := fun x => LinearMap.congr_fun hr x
  let F (i : Fin d) : Y.F := fun q => algebraMap _ _ (φ i q)
  have pl : ∀ i, IsKilledByIteratedDifferences N c (F i) := fun i => by
    convert b st (Pi.single i 1) using 1
    funext q; simp [cb, F, Pi.single_apply, Algebra.algebraMap_eq_smul_one]
  have : ∀ l i, ∃ ψ : Submodule.span ℚ_[p] (Set.range φ), ∀ q, ev (w l) (F i) q = algebraMap _ _ (ψ.1 q) := fun l i => by
    have g := (k0 p Y).2.2.1 (w l)
    choose ψ h using (g.2.2.1 _ (mem_evS_of_unipotent an o' (pl i))).2.2.2 fun q => ⟨_, rfl⟩
    obtain ⟨x, e⟩ := a _ (g.2.2.2.1 N c _ o' (pl i))
    refine ⟨⟨ψ, (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun k => r (x k), funext fun q => ?_⟩⟩, fun q => (h q).symm⟩
    rw [← hr (ψ q), h, e]; simp [cb, mul_comm]
  choose ψ h using this
  have := FiniteDimensional.span_of_finite ℚ_[p] (Set.finite_range φ)
  obtain ⟨s, g, e, n⟩ := not_linearIndependent_iff.1 (Module.Finite.not_linearIndependent_of_infinite (R := ℚ_[p]) ψ)
  refine ⟨s, g, n, fun f t => ?_⟩
  obtain ⟨x, rfl⟩ := a f (unipotent_mono t le le_rfl)
  obtain ⟨L, u⟩ := (ev_ev an (∑ i ∈ s, g i • w i)).lin
  rw [u _ (mem_evS_of_unipotent an o t), show cb φ x = ∑ i, x i • F i from funext fun q => by simp [cb, F, Algebra.smul_def, mul_comm], map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, ← u _ (mem_evS_of_unipotent an o' (pl i)), word_eval_sum_smul]
  refine smul_eq_zero_of_right _ (funext fun q => ?_)
  have := congrArg (algebraMap ℚ_[p] ℂ_[p]) (congrFun (congrArg Subtype.val (congrFun e i)) q)
  simpa [h, Algebra.smul_def] using this
end ProPGrothendieck.SurfaceGroupOuterActions.K
