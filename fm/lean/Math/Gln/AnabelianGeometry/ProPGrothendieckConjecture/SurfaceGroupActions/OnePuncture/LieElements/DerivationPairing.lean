import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.LieElements.DualOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.HomogeneousTensors

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.A (gcC matrixConstantCoeff gc_c gc_0 gcD gc_d gc_t r1_cm)
open scoped PowerSeries
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem evalPairing_eq_at_one (f : X.F) (t : GeneratorFreeAlgebra₂ X) : gcP f t = gbP f 1 t := by simp [gcP, gbP, Finsupp.linearCombination_apply, ← MonoidAlgebra.one_def]
theorem exists_tensor_pairing_eq_functional (an : LogarithmConvergenceBounds₂) (m : ℕ) (L : X.F →ₗ[ℂ_[p]] ℂ_[p]) (h : ∀ f, IsKilledByIteratedDifferences ⊤ m f → L f = 0)
    (r : ∀ f ∈ evS X, (∀ q, f q ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])) → L f ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])) : ∃ v ∈ homogeneousTensors X m, ∀ f, IsKilledByIteratedDifferences ⊤ (m + 1) f → L f = gcP f v := by
  obtain ⟨d, φ, hφ⟩ := exists_rational_spanning_evP (X := X) an (m + 1)
  obtain ⟨π, hπ⟩ := (Algebra.linearMap ℚ_[p] ℂ_[p]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ_[p] ℂ_[p]).injective)
  choose t t1 t2 using exists_homogeneous_pairing_eq_difference (X := X)
  let μ : List.Vector X.I m → X.F →ₗ[ℂ_[p]] ℂ_[p] := fun l => (LinearMap.proj 1).comp (iteratedDifferenceLinearMap (l.1.map X.z))
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (mem_span_of_iInf_ker_le_ker (L := fun l => (μ l).comp (evP ⊤ (m + 1)).subtype)
    (K := L.comp (evP ⊤ (m + 1)).subtype) fun f z => h _ (unipotent_of_generator_differences f.2 fun l u => (Submodule.mem_iInf _).1 z ⟨l, u⟩))
  refine ⟨∑ l, π (a l) • t l.1, Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (by have := t1 l.1; rwa [l.2] at this), fun f hf => ?_⟩
  have : L f = (∑ l, algebraMap ℚ_[p] ℂ_[p] (π (a l)) • μ l) f := by
    refine LinearMap.eqOn_span ?_ (hφ.le hf)
    rintro _ ⟨j, rfl⟩
    have mj : IsKilledByIteratedDifferences ⊤ (m + 1) fun q => algebraMap ℚ_[p] ℂ_[p] (φ j q) := hφ.ge (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨s, hr⟩ := r _ (mem_evS_of_unipotent an isOpen_univ mj) fun q => ⟨_, rfl⟩
    have e1 : ∑ l, IteratedDifference₂ (l.1.map X.z) (φ j) 1 • a l = algebraMap ℚ_[p] ℂ_[p] s := by
      simpa [hr, μ, iteratedDifferenceLinearMap, iteratedDifference_algebraMap₂, Algebra.smul_def, mul_comm] using LinearMap.congr_fun ha ⟨_, mj⟩
    have e2 := (congrArg π e1).trans (LinearMap.congr_fun hπ s)
    simp only [map_sum, map_smul, smul_eq_mul, LinearMap.id_apply] at e2
    simp [← hr, ← e2, μ, iteratedDifferenceLinearMap, iteratedDifference_algebraMap₂, Algebra.smul_def, mul_comm]
  simpa [evalPairing_eq_at_one, t2, μ, iteratedDifferenceLinearMap] using this
theorem gcP_eq_rightDifferenceAction_apply_one (f : X.F) (t : GeneratorFreeAlgebra₂ X) : gcP f t = rightDifferenceAction X t f 1 := by simp only [pairing_rightDifferenceAction_eq_sum_coeff, one_mul, gcP]
theorem pairing_lie_generator (f : X.F) (i : X.I) (t : GeneratorFreeAlgebra₂ X) : gcP f ⁅t, FreeAlgebra.ι ℚ_[p] i⁆ = gcP ((fun y => f (y * X.z i)) - fun y => f (X.z i * y)) t := by
  have := rightDifferenceAction_leftTranslation t f (X.z i) 1
  simp only [gcP_eq_rightDifferenceAction_apply_one, Ring.lie_def, map_sub, map_mul, rightDifferenceAction_i, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, Pi.sub_apply, rightTranslationHom₂_apply, one_mul, mul_one] at this ⊢
  rw [← this, sub_sub_sub_cancel_right]; rfl
variable {n : Type} [Fintype n] [DecidableEq n]
theorem exists_lieSpan_lift_sub_eq_zero (α : X.Q →* Matrix n n (PS p Unit)) (f : ∀ k l I, Continuous fun q => α q k l I) (h : ∀ q k l, (α q - 1) k l 0 = 0) {m} {L : X.F →ₗ[ℂ_[p]] ℂ_[p]} {v : GeneratorFreeAlgebra₂ X}
    (s : ∀ f, IsKilledByIteratedDifferences ⊤ (m + 2) f → L f = gcP f v) (s' : ∀ f h, IsKilledByIteratedDifferences ⊤ (m + 2) f → IsKilledByIteratedDifferences ⊤ (m + 2) h → L (f * h) = L f * h 1 + f 1 * L h)
    (d : v ∈ homogeneousTensors X (m + 1)) : ∃ u ∈ homogeneousTensors X (m + 1), u ∈ LieSubalgebra.lieSpan ℚ_[p] (GeneratorFreeAlgebra₂ X) (Set.range (FreeAlgebra.ι ℚ_[p])) ∧
      FreeAlgebra.lift ℚ_[p] (fun i => (of fun l m => α (X.z i) l m (.single () 1) : Matrix n n ℂ_[p])) (v - u) = 0 := by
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
  have g : ∀ k l j, (IsKilledByIteratedDifferences ⊤ (j + 1) fun q => F q k l (.single () j)) ∧ gcP (fun q => F q k l (.single () j)) v = gcC k l j ((PowerSeries.X : ℂ_[p]⟦X⟧) ^ (m + 1) • (FreeAlgebra.lift ℚ_[p] (y ∘ X.z) v (0, 1)).1) := fun k l j => by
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
  refine ⟨(m + 1 : ℚ_[p])⁻¹ • u, Submodule.smul_mem _ _ u1, LieSubalgebra.smul_mem _ _ u2, ?_⟩
  rw [map_sub, map_smul, sub_eq_zero, eq_inv_smul_iff₀ (Nat.cast_add_one_ne_zero m), ← u3]
  ext k l
  have ex : ∀ x y : Matrix n n ℂ_[p]⟦X⟧, gcC k l (m + 1) (x * y) = ∑ s, ∑ j ∈ Finset.HasAntidiagonal.antidiagonal (m + 1), gcC k s j.1 x * gcC s l j.2 y := fun x y => by
    show PowerSeries.coeff _ ((x * y) k l) = _
    rw [mul_apply, map_sum]
    exact Finset.sum_congr rfl fun _ _ => PowerSeries.coeff_mul ..
  have q1 : ((m + 1 : ℕ) : ℂ_[p]) • (fun q => α q k l (.single () (m + 1))) = ∑ s, ∑ j ∈ Finset.HasAntidiagonal.antidiagonal (m + 1),
      (fun q => F q k s (.single () j.1)) * fun q => α q s l (.single () j.2) := (th k l _).symm.trans (funext fun q => by
    simp only [Finset.sum_apply, Pi.mul_apply]
    exact (congrArg (gcC k l (m + 1)) (by rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one])).trans (ex (F q) (α q)))
  let N : Matrix n n ℂ_[p]⟦X⟧ := of fun k s => PowerSeries.mk fun j => L fun q => F q k s (.single () j)
  have hN : ∀ k s j, gcC k s j N = L fun q => F q k s (.single () j) := fun k s j => PowerSeries.coeff_mk j fun j => L fun q => F q k s (.single () j)
  have F1 : F 1 = 0 := by simp [F, show gcD (1 : Matrix n n ℂ_[p]⟦X⟧) = 0 by simpa using gc_d (1 : Matrix n n ℂ_[p]⟦X⟧) 1]
  have q2 : L (((m + 1 : ℕ) : ℂ_[p]) • fun q => α q k l (.single () (m + 1))) = gcC k l (m + 1) (N * α 1) := by
    rw [q1, ex, map_sum]
    refine Finset.sum_congr rfl fun s _ => (map_sum ..).trans (Finset.sum_congr rfl fun j o => ?_)
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 o
    rw [s' _ _ (unipotent_mono (g ..).1 le_rfl (by omega)) (unipotent_mono (gc_fam α f h ..).1 le_rfl (by omega)), F1, hN]
    exact (congrArg _ (zero_mul _)).trans (add_zero _)
  rw [map_one, mul_one, hN, map_smul, s _ (g ..).1, (g ..).2, s _ (gc_fam α f h ..).1, (gc_fam α f h ..).2 _ le_rfl _ d, if_pos rfl, gc_c, if_pos le_rfl, Nat.sub_self, gc_0] at q2
  simpa [Algebra.smul_def] using q2
theorem mem_lieSpan_of_derivation_pairing (rp : FamiliesFromGenerators₂) {m} {L : X.F →ₗ[ℂ_[p]] ℂ_[p]} {v : GeneratorFreeAlgebra₂ X} (s : ∀ f, IsKilledByIteratedDifferences ⊤ (m + 1) f → L f = gcP f v)
    (s' : ∀ f h, IsKilledByIteratedDifferences ⊤ (m + 1) f → IsKilledByIteratedDifferences ⊤ (m + 1) h → L (f * h) = L f * h 1 + f 1 * L h) (d : v ∈ homogeneousTensors X m) : v ∈ LieSubalgebra.lieSpan ℚ_[p] (GeneratorFreeAlgebra₂ X) (Set.range (FreeAlgebra.ι ℚ_[p])) := by
  rcases m with _ | m
  · obtain ⟨r, rfl⟩ := Submodule.mem_one.1 (show v ∈ (1 : Submodule ℚ_[p] _) from d)
    have := s' 1 1 (unipotent_const 1) (unipotent_const 1)
    rw [mul_one, s 1 (unipotent_const 1)] at this
    obtain rfl : r = 0 := by simpa [gcP] using this
    simp
  obtain ⟨n, _, _, Y, b, k⟩ := gc_sh (X := X) (m + 1)
  let A : X.I → Matrix n n ℂ_[p]⟦X⟧ := fun i => 1 + (PowerSeries.X : ℂ_[p]⟦X⟧) • (Y i).map PowerSeries.C
  have c : ∀ i k l j, (A i k l).coeff j = if j = 0 then (1 : Matrix n n ℂ_[p]) k l else if j = 1 then Y i k l else 0 := fun i k l j => by
    rcases j with _ | _ | j <;> simp [A, one_apply, apply_ite, PowerSeries.coeff_one, PowerSeries.coeff_X]
  have c0 : ∀ i, matrixConstantCoeff (A i) = 1 := fun i => Matrix.ext fun k l => (gc_0 ..).symm.trans (c i k l 0)
  obtain ⟨α, ⟨f, e⟩, -⟩ := rp.1 p X Unit n A fun i k l I => ⟨by
    rw [Finsupp.unique_single I]
    refine (congrArg _ (c i k l _)).trans_le ?_
    rw [one_apply]; split_ifs <;> simp [b], by
    rw [show (A i - 1) k l 0 = matrixConstantCoeff (A i - 1) k l from rfl, map_sub, c0, map_one]; simp⟩
  have h : ∀ q, matrixConstantCoeff (α q) = 1 := mem_closed_submonoid_of_generators₂ X.pro X.fr (MonoidHom.mker ((matrixConstantCoeff : _ →ₐ[ℚ_[p]] Matrix n n ℂ_[p]).toMonoidHom.comp α))
    (isClosed_eq (X := n → n → ℂ_[p]) (continuous_pi fun k => continuous_pi fun l => (f k l 0).1) continuous_const) fun i => (congrArg matrixConstantCoeff (congrFun e i)).trans (c0 i)
  obtain ⟨u, u1, u2, u3⟩ := exists_lieSpan_lift_sub_eq_zero α (fun k l I => (f k l I).1) (fun q k l => by
    rw [show (α q - 1) k l 0 = matrixConstantCoeff (α q - 1) k l from rfl, map_sub, h, map_one]; simp) s s' d
  rw [show (fun i => (of fun l m => α (X.z i) l m (.single () 1) : Matrix n n ℂ_[p])) = Y from funext fun i => Matrix.ext fun l m => by
    rw [show α (X.z i) = A i from congrFun e i]; exact c i l m 1] at u3
  exact sub_eq_zero.1 (k _ (sub_mem d u1) u3) ▸ u2
end ProPGrothendieck.SurfaceGroupOuterActions.K
