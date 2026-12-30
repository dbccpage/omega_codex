import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.StableLevelsDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.GoodThickening

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix IsLocalRing
variable {A B n : Type} [CommRing A] [CommRing B] [Fintype n] [DecidableEq n] {g : ℕ}
def commutatorSumAddSingle (a : Fin g → Matrix n n A) (o : n) : (Fin g → Matrix n n A) × A →ₗ[A] Matrix n n A where
  toFun b := ∑ i, (a i * b.1 i - b.1 i * a i) + single o o b.2
  map_add' b c := by simp [mul_add, add_mul, single_add, Finset.sum_add_distrib]; abel
  map_smul' r b := by simp [Finset.smul_sum, smul_sub]
theorem mapMatrix_commutatorSumAddSingle (f : A →+* B) (a : Fin g → Matrix n n A) (o : n) (b) :
    f.mapMatrix (commutatorSumAddSingle a o b) = commutatorSumAddSingle (fun i => f.mapMatrix (a i)) o (fun i => f.mapMatrix (b.1 i), f b.2) := by
  simp only [commutatorSumAddSingle, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_sub, map_mul]
  congr 1
  exact map_single _ _ _ f
theorem trace_mul_commutatorSumAddSingle (a : Fin g → Matrix n n A) (o : n) (b) (Z : Matrix n n A) : (Z * commutatorSumAddSingle a o b).trace = ∑ i, ((Z * a i - a i * Z) * b.1 i).trace + Z o o * b.2 := by
  simp only [commutatorSumAddSingle, LinearMap.coe_mk, AddHom.coe_mk, mul_add, Finset.mul_sum, trace_add, trace_sum, mul_sub, sub_mul, trace_sub, trace_mul_single]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← mul_assoc Z (b.1 i), trace_mul_comm (Z * b.1 i), mul_assoc]
theorem surjective_commutatorSumAddSingle_of_field {k : Type} [Field k] (a : Fin g → Matrix n n k) (o : n) (h : ∀ Z, (∀ i, Z * a i - a i * Z = 0) → Z o o = 0 → Z = 0) : Function.Surjective (commutatorSumAddSingle a o) := by
  rw [← LinearMap.range_eq_top]
  by_contra c
  obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 c)
  have e : ∀ W, f W = (of (fun l k => f (single k l 1)) * W).trace := fun W => by
    conv_lhs => rw [matrix_eq_sum_single W]
    simp only [map_sum, trace, diag_apply, mul_apply, of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm, ← smul_eq_mul, ← map_smul]; simp
  have z := fun b => (trace_mul_commutatorSumAddSingle a o b _).symm.trans ((e _).symm.trans (hf ⟨b, rfl⟩))
  refine f0 (LinearMap.ext fun W => ?_)
  rw [e, h (of fun l k => f (single k l 1)) (fun i => ?_) (by simpa using z (0, 1))]
  · simp
  · ext k l
    have := z (Pi.single i (single l k 1), 0)
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)] at this
    simpa [trace_mul_single] using this
theorem surjective_commutatorSumAddSingle_of_residue [IsLocalRing A] (a : Fin g → Matrix n n A) (o : n) (h : Function.Surjective (commutatorSumAddSingle (fun i => (residue A).mapMatrix (a i)) o)) : Function.Surjective (commutatorSumAddSingle a o) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal A) Module.Finite.fg_top (maximalIdeal_le_jacobson _) fun W _ => ?_
  obtain ⟨⟨b, s⟩, e⟩ := h ((residue A).mapMatrix W)
  choose b' hb using fun i k l => residue_surjective (b i k l)
  obtain ⟨s, rfl⟩ := residue_surjective s
  obtain rfl : b = fun i => (residue A).mapMatrix (of (b' i)) := by funext i k l; exact (hb i k l).symm
  rw [← mapMatrix_commutatorSumAddSingle _ a o (fun i => of (b' i), s), eq_comm, ← sub_eq_zero, ← map_sub] at e
  rw [← add_sub_cancel (commutatorSumAddSingle a o (fun i => of (b' i), s)) W]
  refine Submodule.add_mem_sup ⟨_, rfl⟩ ?_
  rw [matrix_eq_sum_single (_ - _)]
  refine sum_mem fun k _ => sum_mem fun l _ => ?_
  simpa using Submodule.smul_mem_smul ((residue_eq_zero_iff _).1 (congrFun (congrFun e k) l)) (Submodule.mem_top (x := single k l (1 : A)))
theorem scalar_of_commute_of_surjective_commutatorSum (f : A →+* B) (a : Fin g → Matrix n n A) (o : n) (h : Function.Surjective (commutatorSumAddSingle a o)) (Z : Matrix n n B)
    (c : ∀ i, Z * f.mapMatrix (a i) = f.mapMatrix (a i) * Z) : ∃ s, Z = scalar n s := by
  refine ⟨Z o o, sub_eq_zero.1 (Matrix.ext fun k l => ?_)⟩
  obtain ⟨b, e⟩ := h (single l k 1)
  have := trace_mul_commutatorSumAddSingle (fun i => f.mapMatrix (a i)) o (fun i => f.mapMatrix (b.1 i), f b.2) (Z - scalar n (Z o o))
  rw [← mapMatrix_commutatorSumAddSingle, e, Finset.sum_eq_zero fun i _ => by
    rw [sub_mul Z, mul_sub _ Z, c, (scalar_commute (Z o o) (fun _ => .all _ _) _).eq, sub_self, zero_mul, trace_zero]] at this
  simpa [map_single, trace_mul_single] using this
variable (Y Y' Z : Fin g ⊕ Fin g → Matrix n n A) (c : A)
theorem mu_add_smul_left : mu (Y + c • Y') Z = mu Y Z + c • mu Y' Z := by
  simp only [mu, Finset.smul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, add_mul, smul_mul_assoc, smul_sub]
  exact Finset.sum_congr rfl fun _ _ => by abel
theorem mu_r : mu Z (Y + c • Y') = mu Z Y + c • mu Z Y' := by
  simp only [mu, Finset.smul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, mul_add, mul_smul_comm, smul_sub]
  exact Finset.sum_congr rfl fun _ _ => by abel
theorem mu_l0 : mu (c • Y') Z = c • mu Y' Z := by simpa [mu] using mu_add_smul_left 0 Y' Z c
theorem mu_r0 : mu Z (c • Y') = c • mu Z Y' := by simpa [mu] using mu_r 0 Y' Z c
theorem mu_mapMatrix_comp (f : A →+* B) : mu (f.mapMatrix ∘ Y) (f.mapMatrix ∘ Z) = f.mapMatrix (mu Y Z) := by
  simp only [mu, map_sum, map_sub, map_mul, Function.comp_apply]
theorem mu_L (o : n) (b) : commutatorSumAddSingle (Y ∘ .inl) o b = mu Y (Sum.elim 0 b.1) + mu (Sum.elim 0 b.1) Y + single o o b.2 := by
  simp [commutatorSumAddSingle, mu, sub_eq_add_neg, Finset.sum_add_distrib]
theorem exists_gl_vl_eq_one_add_smul [IsLocalRing A] (h : c ∈ maximalIdeal A) : ∃ α β : Fin g → GL n A, vl α β = 1 + c • Y := by
  have u : ∀ i, IsUnit ((1 + c • Y) i) := fun i => by
    rw [isUnit_iff_isUnit_det, ← isUnit_map_iff (residue A), RingHom.map_det, show (residue A).mapMatrix ((1 + c • Y) i) = 1 from ?_]
    · simp
    · rw [Pi.add_apply, Pi.one_apply, map_add, map_one, add_eq_left]
      ext k l
      simp [(residue_eq_zero_iff _).2 h]
  exact ⟨fun i => (u (.inl i)).unit, fun i => (u (.inr i)).unit, by funext i; rcases i with i | i <;> rfl⟩
variable {Y c} {α β : Fin g → GL n A}
theorem vl_map_comp (f : A →+* B) : vl (GeneralLinearGroup.map f ∘ α) (GeneralLinearGroup.map f ∘ β) = f.mapMatrix ∘ vl α β := by
  funext i; rcases i with i | i <;> rfl
theorem lr_and_rel_expansion_of_vl_eq_one_add_smul (lk : LinearisedRelationProperties) (h : vl α β = 1 + c • Y) : (∀ ξ, ∃ S, RelationDerivative α β ξ = c • (mu Y ξ + mu ξ Y + c • S)) ∧ ∃ S, (rel α β).1 = 1 + c ^ 2 • (mu Y Y + c • S) := by
  have k := fun ξ => (lk A n g α β).2.2.2.2.1 (Ideal.span {c}) ξ fun i k l => by
    rw [h, Ideal.mem_span_singleton]; simp
  simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton, h, add_sub_cancel_left, mu_l0, mu_r0] at k
  refine ⟨fun ξ => ?_, ?_⟩
  · choose S hS using fun i j => (k ξ i j).1
    refine ⟨of S, Matrix.ext fun i j => ?_⟩
    have := hS i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply] at this ⊢
    linear_combination this
  · choose S hS using fun i j => (k 0 i j).2
    refine ⟨of S, Matrix.ext fun i j => ?_⟩
    have := hS i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply] at this ⊢
    linear_combination this
theorem hd_of_mu_add_single_eq_single (lk : LinearisedRelationProperties) (h : vl α β = 1 + c • (Z + c • Y)) {K : Ideal A} (cK : c ∈ K) (c0 : c ∈ nonZeroDivisors A) {o : n} {ξ : n × n → Fin g ⊕ Fin g → Matrix n n A}
    (e : ∀ x, ∃ s, mu Z (ξ x) + mu (ξ x) Z + single o o s = single x.1 x.2 1) : IsGeneratorCorrectionData α β K c o ξ := by
  refine ⟨c0, fun x _ => ?_⟩
  obtain ⟨S, hS⟩ := (lr_and_rel_expansion_of_vl_eq_one_add_smul lk h).1 (ξ x)
  obtain ⟨s, hs⟩ := e x
  refine ⟨_, hS, fun y hy => ?_⟩
  rw [← hs, mu_add_smul_left, mu_r]
  convert K.mul_mem_right ((mu Y (ξ x) + mu (ξ x) Y + S) y.1 y.2) cK using 1
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [single_apply_of_ne _ _ _ _ _ fun k => hy (Prod.ext k.1.symm k.2.symm)]
  ring
theorem exists_mu_add_smul_eq_zero_of_surjective (lk : LinearisedRelationProperties) [IsDomain A] (c0 : c ≠ 0) (h : vl α β = 1 + c • Y) (r : rel α β = 1) {o : n} (su : Function.Surjective (commutatorSumAddSingle (Y ∘ .inl) o)) :
    ∃ ξ : Fin g ⊕ Fin g → Matrix n n A, (∀ i, ξ (.inl i) = 0) ∧ mu (Y + c • ξ) (Y + c • ξ) = 0 := by
  obtain ⟨S, hS⟩ := (lr_and_rel_expansion_of_vl_eq_one_add_smul lk h).2
  rw [r, Units.val_one, left_eq_add, smul_eq_zero_iff_right (pow_ne_zero 2 c0)] at hS
  obtain ⟨b, rfl⟩ := su S
  have t := trace_mul_commutatorSumAddSingle (Y ∘ .inl) o b 1
  have t0 : (mu Y Y).trace = 0 := by simp [mu, trace_mul_comm (Y (.inl _))]
  have t1 := congrArg trace hS
  simp only [one_mul, mul_one, sub_self, zero_mul, trace_zero, Finset.sum_const_zero, zero_add, one_apply_eq] at t
  rw [trace_add, t0, zero_add, trace_smul, t, trace_zero, smul_eq_zero_iff_right c0] at t1
  rw [mu_L, t1, single_zero, add_zero] at hS
  refine ⟨Sum.elim 0 b.1, fun _ => rfl, ?_⟩
  rw [mu_add_smul_left, mu_r, mu_r, show mu (Sum.elim 0 b.1) (Sum.elim 0 b.1) = 0 by simp [mu], smul_zero, add_zero, add_assoc, ← smul_add, hS]
theorem mapMatrix_smul_eq_map_smul (f : A →+* B) (c : A) (M : Matrix n n A) : f.mapMatrix (c • M) = f c • f.mapMatrix M := by
  ext k l; simp
theorem exists_powerSeries_lift_of_vl (lk : LinearisedRelationProperties) (hr : RelationHenselLemma) [IsDomain A] [IsLocalRing A] (c0 : c ≠ 0) (cm : c ∈ maximalIdeal A) (h : vl α β = 1 + c • (Z + c • Y)) (r : rel α β = 1) {o : n}
    (su : Function.Surjective (commutatorSumAddSingle (Z ∘ .inl) o)) (z : mu Z Z = 0) (φ : MvPowerSeries Unit A →+* A) (φ1 : φ (.X ()) = c) (φ2 : ∀ x, φ (.C x) = x) (φ3 : ∀ f, f 0 = 0 → φ f ∈ maximalIdeal A) :
    ∃ (α' β' : Fin g → GL n (MvPowerSeries Unit A)) (M : _), rel α' β' = 1 ∧ vl α' β' = 1 + (.X () : MvPowerSeries Unit A) • M ∧
      (MvPowerSeries.constantCoeff.mapMatrix ∘ M = Z) ∧ φ.mapMatrix ∘ vl α' β' = vl α β := by
  choose b hb using fun x : n × n => su (single x.1 x.2 1)
  simp only [mu_L] at hb
  obtain ⟨ξ, hξ⟩ : ∃ ξ : n × n → Fin g ⊕ Fin g → Matrix n n A, ∀ x, ∃ s, mu Z (ξ x) + mu (ξ x) Z + single o o s = single x.1 x.2 1 := ⟨_, fun x => ⟨_, hb x⟩⟩
  let C : A →+* MvPowerSeries Unit A := MvPowerSeries.C
  let μ : MvPowerSeries Unit A := .X ()
  have μ0 : MvPowerSeries.constantCoeff μ = 0 := MvPowerSeries.constantCoeff_X ()
  have e1 : ∀ M : Matrix n n A, MvPowerSeries.constantCoeff.mapMatrix (C.mapMatrix M) = M := fun M => by ext k l; simp [C]
  have e2 : ∀ M : Matrix n n A, φ.mapMatrix (C.mapMatrix M) = M := fun M => by ext k l; exact φ2 _
  obtain ⟨a, b, hab⟩ := exists_gl_vl_eq_one_add_smul (C.mapMatrix ∘ Z + μ • C.mapMatrix ∘ Y) μ fun u => not_isUnit_zero (μ0 ▸ u.map MvPowerSeries.constantCoeff)
  obtain ⟨S, hS⟩ := (lr_and_rel_expansion_of_vl_eq_one_add_smul lk hab).2
  obtain ⟨W, a', b', w0, w1, w2, w3⟩ := hr.2 A Unit n g a b μ o (fun x => C.mapMatrix ∘ ξ x) _ (hd_of_mu_add_single_eq_single _ lk hab μ0 (mem_nonZeroDivisors_of_ne_zero fun e => c0 (by rw [← φ1]; exact (congrArg φ e).trans (map_zero φ)))
    fun x => (hξ x).elim fun s hs => ⟨C s, by
      rw [mu_mapMatrix_comp, mu_mapMatrix_comp, ← map_add, ← map_single _ _ _ C, ← map_one C, ← map_single _ _ _ C, ← hs]; exact (map_add C.mapMatrix _ _).symm⟩) hS fun k l => by
      refine congrFun (congrFun (?_ : MvPowerSeries.constantCoeff.mapMatrix (mu (C.mapMatrix ∘ Z + μ • C.mapMatrix ∘ Y) (C.mapMatrix ∘ Z + μ • C.mapMatrix ∘ Y) + μ • S) = (0 : Matrix n n A)) k) l
      rw [mu_add_smul_left, mu_r, mu_mapMatrix_comp, z]
      simp only [map_add, mapMatrix_smul_eq_map_smul, μ0, zero_smul, map_zero, add_zero]
  have w4 : φ.mapMatrix ∘ vl a' b' = vl α β + c • ∑ x, φ (W x) • ξ x := by
    funext i
    simp only [w3, hab, h, Function.comp_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, Finset.sum_apply, map_add, map_one, map_sum, mapMatrix_smul_eq_map_smul, e2, μ, φ1]
  have w5 := hr.1 A n g α β _ c o ξ _ _ (fun x => φ (W x)) (hd_of_mu_add_single_eq_single _ lk h cm (mem_nonZeroDivisors_of_ne_zero c0) hξ) (maximalIdeal_le_jacobson _) r
    ((ProSigmaSurfaceGroups.map_surfaceRel (GeneralLinearGroup.map φ) a' b').symm.trans (by rw [w2, map_one])) (by rw [w0, map_zero]) (fun x => φ3 _ (w1 x)) ((vl_map_comp φ).trans w4)
  refine ⟨a', b', _, w2, by rw [w3, hab, add_assoc, ← smul_add], ?_, by simp [w4, fun x => congrFun w5 x]⟩
  funext i
  have : ∀ x, MvPowerSeries.constantCoeff (W x) = 0 := w1
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, map_add, map_sum, mapMatrix_smul_eq_map_smul, e1, μ0, this, zero_smul, add_zero, Finset.sum_const_zero]
end ProPGrothendieck.SurfaceGroupOuterActions.B
