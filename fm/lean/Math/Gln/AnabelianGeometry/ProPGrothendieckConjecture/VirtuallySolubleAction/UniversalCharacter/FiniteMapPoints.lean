import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.DeepGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.PowerSeriesRing

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR IsLocalRing TensorProduct
section
open MvPowerSeries
theorem exists_algEquiv_map_residue_ne_zero {A : Type} [CommRing A] [IsLocalRing A] {n : ℕ} (g : MvPowerSeries (Fin (n + 1)) A) (h : g.map (residue A) ≠ 0) :
    ∃ e : MvPowerSeries (Fin (n + 1)) A ≃ₐ[A] PowerSeries (MvPowerSeries (Fin n) A), (e g).map (residue _) ≠ 0 := by
  obtain ⟨w, w1, c, m, k⟩ := exists_weights_unique_minimizer (n + 1) {d | coeff (Finsupp.equivFunOnFinite.symm d) (g.map (residue A)) ≠ 0} (by
    obtain ⟨d, a⟩ := not_forall.1 (mt MvPowerSeries.ext h)
    exact ⟨d, by simpa using a⟩)
  obtain ⟨a, a0, a1⟩ : ∃ a : ℤ → Fin (n + 1) → MvPowerSeries (Fin (n + 1)) A, (∀ s, a s 0 = X 0) ∧ ∀ s (i : Fin n), a s i.succ = X i.succ + Int.cast s * X 0 ^ w i.succ :=
    ⟨fun s => Fin.cons (X 0) fun i => X i.succ + Int.cast s * X 0 ^ w i.succ, fun _ => rfl, fun _ _ => rfl⟩
  have ha : ∀ s, HasSubst (a s) := fun s => hasSubst_of_constantCoeff_zero fun i => i.cases (by simp [a0]) fun i => by simp [a1, (w1 _).1]
  have cp : ∀ s t : ℤ, s + t = 0 → (substAlgHom (ha s)).comp (substAlgHom (ha t)) = .id A (MvPowerSeries (Fin (n + 1)) A) := fun s t z => AlgHom.ext fun f => by
    have : (fun i => substAlgHom (ha s) (a t i)) = X := funext fun i => i.cases (by rw [a0, substAlgHom_X, a0]) fun i => by
      rw [a1, map_add, map_mul, map_pow, map_intCast, substAlgHom_X, substAlgHom_X, a0, a1, add_assoc, ← add_mul, ← Int.cast_add, z, Int.cast_zero, zero_mul, add_zero]
    rw [AlgHom.comp_apply, substAlgHom_comp_substAlgHom_apply, substAlgHom_apply, this, subst_self]
    rfl
  refine ⟨(AlgEquiv.ofAlgHom _ _ (cp 1 (-1) rfl) (cp (-1) 1 rfl)).trans (finSuccEquiv A n), fun z => ?_⟩
  have z := congrArg (PowerSeries.coeff (∑ i, w i * c i)) z
  rw [PowerSeries.coeff_map, map_zero, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply] at z
  refine z ?_
  show IsUnit (coeff 0 (PowerSeries.coeff _ (finSuccEquiv A n (substAlgHom (ha (1 : ℤ)) g))))
  rw [coeff_coeff_finSuccEquiv, ← residue_ne_zero_iff_isUnit, substAlgHom_apply, coeff_subst (ha _), map_finsum _ (coeff_subst_finite (ha _) _ _)]
  let θ := (PowerSeries.map constantCoeff).comp (finSuccEquiv A n).toAlgHom.toRingHom
  have t : ∀ (d : Fin (n + 1) →₀ ℕ) N, coeff (Finsupp.cons N 0) (d.prod fun s e => a (1 : ℤ) s ^ e) = if N = ∑ i, w i * d i then 1 else 0 := fun d N => by
    have : ∀ i, θ (a (1 : ℤ) i) = .X ^ w i := fun i => i.cases (by simp [θ, a0, (w1 0).2 rfl]) fun i => by simp [θ, a1]
    rw [← coeff_coeff_finSuccEquiv, coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_map, ← PowerSeries.coeff_X_pow, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    refine congrArg _ ((map_prod θ _ _).trans ?_)
    simp only [map_pow, this, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [finsum_eq_single _ (Finsupp.equivFunOnFinite.symm c) fun d u => ?_]
  · rw [t]
    simpa using m
  · rw [t]
    split_ifs with v
    · by_contra y
      exact u (by rw [← k d (by simpa using y) v.ge]; simp)
    · simp
end
variable {p : ℕ} [Fact p.Prime]
variable (p) in
abbrev krL (n : ℕ) : Type := MvPowerSeries (Fin n) ℤ_[p]
variable (p) in
abbrev krB (n : ℕ) : Type := krL p n ⊗[ℤ_[p]] PadicAlgCl p
def krG {A : Type} [CommRing A] (φ : A →+* ℂ_[p]) : Prop := ∀ a, ‖φ a‖ ≤ 1 ∧ (¬ IsUnit a → ‖φ a‖ < 1)
def isTensorPoint {n : ℕ} (φ : krB p n →+* ℂ_[p]) : Prop := (∀ c, φ (1 ⊗ₜ c) = algebraMap _ _ c) ∧ krG (φ.comp Algebra.TensorProduct.includeLeftRingHom)
instance krF : FaithfulSMul ℤ_[p] (PadicAlgCl p) := (faithfulSMul_iff_algebraMap_injective _ _).2 ((algebraMap ℚ_[p] (PadicAlgCl p)).injective.comp Subtype.val_injective)
instance isDomain_coeffRing (n : ℕ) : IsDomain (krL p n) := NoZeroDivisors.to_isDomain _
instance krD (n : ℕ) : IsDomain (krB p n) := by
  classical
  have : IsDomain (MvPowerSeries (Fin n) (PadicAlgCl p)) := NoZeroDivisors.to_isDomain _
  let T : krB p n →ₐ[ℤ_[p]] MvPowerSeries (Fin n) (PadicAlgCl p) := Algebra.TensorProduct.lift (MvPowerSeries.mapAlgHom (Algebra.ofId _ _)) (IsScalarTower.toAlgHom _ _ _) fun _ _ => .all _ _
  refine Function.Injective.isDomain T.toRingHom ((injective_iff_map_eq_zero _).2 fun t z => ?_)
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset t
  let M := Submodule.span ℤ_[p] (Prod.snd '' (S : Set (krL p n × PadicAlgCl p)))
  have : Module.Finite ℤ_[p] M := .span_of_finite _ (S.finite_toSet.image _)
  let b := Module.Free.chooseBasis ℤ_[p] M
  choose! c hc using fun i (m : i ∈ S) => show ∃ c : _ → ℤ_[p], ∑ k, c k • (b k).1 = i.2 from ⟨_, by simpa only [map_sum, map_smul, Submodule.subtype_apply] using congrArg M.subtype (b.sum_repr ⟨i.2, Submodule.subset_span ⟨_, m, rfl⟩⟩)⟩
  obtain ⟨g, e⟩ : ∃ g : _ → krL p n, ∑ i ∈ S, i.1 ⊗ₜ[ℤ_[p]] i.2 = ∑ k, g k ⊗ₜ (b k).1 := ⟨fun k => ∑ i ∈ S, c i k • i.1, by
    simp only [sum_tmul, smul_tmul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i m => by rw [← tmul_sum, hc i m]⟩
  rw [e] at z ⊢
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [show g k = 0 from MvPowerSeries.ext fun d => Fintype.linearIndependent_iff.1 (b.linearIndependent.map' M.subtype (Submodule.ker_subtype _)) (fun k => MvPowerSeries.coeff d (g k)) (by
    simpa [T, MvPowerSeries.mapAlgHom_apply, MvPowerSeries.algebraMap_apply, Algebra.smul_def] using congrArg (MvPowerSeries.coeff d) z) k, zero_tmul]
theorem exists_tmul_mem_ideal_residue_ne_zero {n : ℕ} {I : Ideal (krB p n)} (h : I ≠ ⊥) : ∃ f : krL p n, f.map (residue _) ≠ 0 ∧ f ⊗ₜ 1 ∈ I := by
  obtain ⟨s, m, s0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have : FaithfulSMul ℤ_[p] (krL p n) := (faithfulSMul_iff_algebraMap_injective _ _).2 MvPowerSeries.C_injective
  have : Algebra.IsAlgebraic ℤ_[p] (PadicAlgCl p) := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ_[p])).2 inferInstance
  obtain ⟨r, r0, d⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := krL p n) s).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero s0)
  obtain ⟨k, f, a, rfl⟩ := WfDvdMonoid.max_power_factor' r0 (x := (p : krL p n)) fun u => PadicInt.p_nonunit (p := p) (by simpa using u.map MvPowerSeries.constantCoeff)
  refine ⟨f, fun z => a ?_, ?_⟩
  · choose q e using fun d => show (p : ℤ_[p]) ∣ MvPowerSeries.coeff d f by
      simpa [residue_eq_zero_iff, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, -mem_maximalIdeal] using congrArg (MvPowerSeries.coeff d) z
    exact ⟨q, MvPowerSeries.ext fun d => (e d).trans ((MvPowerSeries.coeff_C_mul d q _).symm.trans (by rw [map_natCast]))⟩
  · have u : IsUnit (p : krB p n) := by simpa using (Ne.isUnit (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).map (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := krL p n) (B := PadicAlgCl p))
    have := Ideal.mem_of_dvd I d m
    rwa [map_mul, map_pow, map_natCast, I.unit_mul_mem_iff_mem (u.pow k)] at this
open Polynomial in
theorem exists_weierstrass_adjoinRoot_division {n : ℕ} {f : krL p (n + 1)} (f0 : f.map (residue _) ≠ 0) : ∃ (j : (krL p n)[X] →ₐ[ℤ_[p]] krL p (n + 1)) (w : _) (σ : _ →+* AdjoinRoot w), w.IsDistinguishedAt (maximalIdeal _) ∧ Associated (j w) f ∧
    (∀ g, ∃ r, j w ∣ g - j r) ∧ (∀ r, σ (j r) = AdjoinRoot.mk _ r) ∧ ∀ a, ¬ IsUnit a → ∃ b c, ¬ IsUnit c ∧ a = j X * b + j (C c) := by
  obtain ⟨e, k⟩ := exists_algEquiv_map_residue_ne_zero f f0
  have := (isAdicComplete_and_uniqueFactorization_mvPowerSeries (A := ℤ_[p]) n).1
  obtain ⟨w, u, H⟩ := (e f).exists_isWeierstrassFactorization k
  have d := H.isDistinguishedAt
  obtain ⟨j, hj⟩ : ∃ j : (krL p n)[X] →ₐ[ℤ_[p]] krL p (n + 1), ∀ r, e (j r) = r := ⟨e.symm.toAlgHom.comp ((coeToPowerSeries.algHom _).restrictScalars _), fun _ => by simp⟩
  have q : ∀ r, d.algEquivQuotient (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (e (j r)) := fun r => by simp [hj]
  refine ⟨j, w, d.algEquivQuotient.symm.toAlgHom.toRingHom.comp ((Ideal.Quotient.mk _).comp e.toAlgHom.toRingHom), d, ⟨(H.isUnit.map e.symm).unit, e.injective (by simpa [hj] using H.eq_mul.symm)⟩, fun g => ?_,
    fun r => d.algEquivQuotient.symm_apply_eq.2 (q r).symm, fun a v => ⟨e.symm _, _, fun o => v ((MulEquiv.isUnit_map e).1 (PowerSeries.isUnit_iff_constantCoeff.2 o)), e.injective (by simpa [hj] using (e a).eq_X_mul_shift_add_const)⟩⟩
  obtain ⟨r, o⟩ := (d.algEquivQuotient.surjective.comp Ideal.Quotient.mk_surjective) (Ideal.Quotient.mk _ (e g))
  exact ⟨r, (map_dvd_iff e).1 (by simpa [hj] using Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (o.symm.trans (q r))))⟩
open Polynomial in
theorem exists_baseChange_division {R A B K : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing K] [Algebra R A] [Algebra R B] [Algebra R K] (j : A[X] →ₐ[R] B) {w} (σ : _ →+* AdjoinRoot w) (dv : ∀ g, ∃ r, j w ∣ g - j r)
    (s0 : ∀ r, σ (j r) = AdjoinRoot.mk _ r) {W} (e : W = w.map Algebra.TensorProduct.includeLeftRingHom) : ∃ ι : (A ⊗[R] K)[X] →+* B ⊗[R] K, (∀ a c, ι (C (a ⊗ₜ c)) = j (C a) ⊗ₜ c) ∧ ι W = j w ⊗ₜ 1 ∧
    (∀ s, ∃ r, ι W ∣ s - ι r) ∧ ∀ r, ι W ∣ ι r → W ∣ r := by
  let l : A →+* A ⊗[R] K := Algebra.TensorProduct.includeLeftRingHom
  let l' : B →+* B ⊗[R] K := Algebra.TensorProduct.includeLeftRingHom
  let ι := eval₂RingHom (Algebra.TensorProduct.map (j.comp (IsScalarTower.toAlgHom R A _)) (.id R K)).toRingHom (l' (j X))
  have a0 : ∀ a c, ι (C (a ⊗ₜ c)) = j (C a) ⊗ₜ c := fun a c => by simp [ι]
  have a1 : ∀ r, ι (r.map l) = l' (j r) := DFunLike.congr_fun (show ι.comp (mapRingHom l) = l'.comp j.toRingHom from ringHom_ext (fun a => by simpa [l, l'] using a0 a 1) (by simp [ι]))
  obtain ⟨τ₀, s2⟩ : ∃ τ : AdjoinRoot w →+* AdjoinRoot W, ∀ r, τ (AdjoinRoot.mk _ r) = AdjoinRoot.mk _ (r.map l) :=
    ⟨Ideal.quotientMap _ (mapRingHom l) ((Ideal.span_singleton_le_iff_mem _).2 (e ▸ Ideal.mem_span_singleton_self _)), fun _ => rfl⟩
  obtain ⟨τ, s1⟩ : ∃ τ : B →+* AdjoinRoot W, ∀ r, τ (j r) = AdjoinRoot.mk _ (r.map l) := ⟨τ₀.comp σ, fun r => (congrArg τ₀ (s0 r)).trans (s2 r)⟩
  let ρ := Algebra.TensorProduct.lift (S := R) ⟨τ, fun a => (congrArg τ (j.commutes a).symm).trans ((s1 _).trans (congrArg _ (map_C _)))⟩ ((AdjoinRoot.ofAlgHom R W).comp Algebra.TensorProduct.includeRight) fun _ _ => .all _ _
  have r1 : ∀ r, ρ (ι r) = AdjoinRoot.mk _ r := DFunLike.congr_fun (show ρ.toRingHom.comp ι = AdjoinRoot.mk _ from ringHom_ext (fun a => by
    induction a with
    | zero => simp
    | add a b s t => simp only [map_add, s, t]
    | tmul a c => simp [a0, ρ, s1, l, ← map_mul]) (by simp [ι, ρ, l', s1, ← Algebra.TensorProduct.one_def]))
  refine ⟨ι, a0, e ▸ a1 w, fun s => ?_, fun r ⟨t, o⟩ => AdjoinRoot.mk_eq_zero.1 (by rw [← r1, o, map_mul, r1, AdjoinRoot.mk_self, zero_mul])⟩
  induction s with
  | zero => exact ⟨0, by simp⟩
  | add a b s t => exact let ⟨r, s⟩ := s; let ⟨r', t⟩ := t; ⟨r + r', by convert dvd_add s t using 1; rw [map_add]; ring⟩
  | tmul a c =>
    obtain ⟨r, o⟩ := dv a
    refine ⟨r.map l * C (1 ⊗ₜ c), ?_⟩
    rw [map_mul, e, a1, a1, a0]
    convert (_root_.map_dvd l' o).mul_right (1 ⊗ₜ c) using 1
    simp [l', sub_tmul, sub_mul]
open Polynomial in
theorem exists_weierstrass_division {n : ℕ} {I : Ideal (krB p (n + 1))} (h : I ≠ ⊥) : ∃ (ι : (krB p n)[X] →+* krB p (n + 1)) (W : _), W.Monic ∧ ι W ∈ I ∧ ι W ≠ 0 ∧ (∀ s, ∃ r, ι W ∣ s - ι r) ∧ (∀ r, ι W ∣ ι r → W ∣ r) ∧
    ∀ φ : _ →+* ℂ_[p], φ (ι W) = 0 → isTensorPoint (φ.comp (ι.comp C)) → isTensorPoint φ := by
  obtain ⟨f, f0, m⟩ := exists_tmul_mem_ideal_residue_ne_zero h
  obtain ⟨j, w, σ, d, ef, dv, s0, nu⟩ := exists_weierstrass_adjoinRoot_division f0
  obtain ⟨ι, a0, a1, a2, a3⟩ := exists_baseChange_division (K := PadicAlgCl p) j σ dv s0 rfl
  let l : krL p (n + 1) →+* krB p (n + 1) := Algebra.TensorProduct.includeLeftRingHom
  refine ⟨ι, _, d.monic.map _, a1 ▸ Ideal.mem_of_dvd _ (ef.map l).symm.dvd m, fun z => f0 ?_, a2, a3, fun φ z ⟨b, g⟩ => ⟨fun c => by simpa [a0] using b c, ?_⟩⟩
  · have : Module.IsTorsionFree ℤ_[p] (krL p (n + 1)) := Module.isTorsionFree_iff_algebraMap_injective.2 MvPowerSeries.C_injective
    rw [ef.eq_zero_iff.1 ((map_eq_zero_iff _ (Algebra.TensorProduct.includeLeft_injective (S := ℤ_[p]) (FaithfulSMul.algebraMap_injective _ _))).1 (a1.symm.trans z)), map_zero]
  rw [a1] at z
  obtain ⟨θ, e1, e2⟩ : ∃ θ : krL p (n + 1) →+* ℂ_[p], θ = φ.comp l ∧ krG (θ.comp (j.toRingHom.comp C)) := ⟨_, rfl, fun a => by simpa [a0, l] using g a⟩
  replace z : θ (j w) = 0 := e1 ▸ z
  rw [← e1]
  have ev : ∀ r, θ (j r) = ∑ i ∈ Finset.range (r.natDegree + 1), θ (j (C (r.coeff i))) * θ (j X) ^ i := fun r => by
    conv_lhs => rw [r.as_sum_range_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow]
  have x1 : ‖θ (j X)‖ < 1 := by
    by_contra! o
    rw [ev, Finset.sum_range_succ, d.monic.coeff_natDegree, map_one, map_one, map_one, one_mul, add_eq_zero_iff_neg_eq] at z
    have o' : 0 < ‖θ (j X)‖ := one_pos.trans_le o
    rcases (Finset.range w.natDegree).eq_empty_or_nonempty with v | v
    · rw [v] at z; simp [Finset.range_eq_empty_iff.1 v] at z
    obtain ⟨i, i1, i2⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty v fun i => θ (j (C (w.coeff i))) * θ (j X) ^ i
    rw [← norm_neg, z, norm_mul, norm_pow, norm_pow] at i2
    exact i2.not_gt ((mul_lt_of_lt_one_left (pow_pos o' _) ((e2 _).2 (d.mem (Finset.mem_range.1 i1)))).trans_le (pow_le_pow_right₀ o (Finset.mem_range.1 i1).le))
  have b1 : ∀ a, ‖θ a‖ ≤ 1 := fun a => by
    obtain ⟨r, t, o⟩ := dv a
    rw [eq_add_of_sub_eq o, map_add, map_mul, z, zero_mul, zero_add, ev]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by rw [norm_mul, norm_pow]; exact mul_le_one₀ (e2 _).1 (by positivity) (pow_le_one₀ (norm_nonneg _) x1.le)
  refine fun a => ⟨b1 a, fun v => ?_⟩
  obtain ⟨b, c, v', rfl⟩ := nu a v
  rw [map_add, map_mul]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((norm_mul _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) x1 (b1 _))) ((e2 _).2 v'))
open Polynomial in
theorem exists_point_extension_along_finite_map {A B F : Type} [CommRing A] [CommRing B] [Field F] [IsAlgClosed F] {ι : A[X] →+* B} {W} (w1 : W.Monic) {I : Ideal B} [I.IsPrime] (w2 : ι W ∈ I) (w4 : ∀ s, ∃ r, ι W ∣ s - ι r) {φ : A →+* F}
    (k : RingHom.ker φ = I.comap (ι.comp C)) : ∃ ψ : B →+* F, ψ.comp (ι.comp C) = φ ∧ RingHom.ker ψ = I := by
  let R := A ⧸ I.comap (ι.comp C)
  let _ : Algebra R F := (Ideal.Quotient.lift _ φ fun a m => k.ge m).toAlgebra
  let _ : Algebra R (B ⧸ I) := (Ideal.quotientMap I (ι.comp C) le_rfl).toAlgebra
  have iF : Function.Injective (algebraMap R F) := RingHom.lift_injective_of_ker_le_ideal _ _ k.le
  have := Module.isTorsionFree_iff_algebraMap_injective.2 iF
  have : Module.IsTorsionFree R (B ⧸ I) := Module.isTorsionFree_iff_algebraMap_injective.2 Ideal.quotientMap_injective
  have e : ∀ r, aeval (Ideal.Quotient.mk I (ι X)) (r.map (Ideal.Quotient.mk _ : _ →+* R)) = Ideal.Quotient.mk I (ι r) :=
    DFunLike.congr_fun (show (aeval _).toRingHom.comp (mapRingHom _) = (Ideal.Quotient.mk I).comp ι from ringHom_ext (fun a => by simp; rfl) (by simp))
  have i : IsIntegral R (Ideal.Quotient.mk I (ι X)) := ⟨_, w1.map _, (e W).trans (Ideal.Quotient.eq_zero_iff_mem.2 w2)⟩
  have : Algebra.IsAlgebraic R (B ⧸ I) := ⟨Ideal.Quotient.mk_surjective.forall.2 fun s => by
    obtain ⟨r, d⟩ := w4 s
    rw [Ideal.Quotient.eq.2 (Ideal.mem_of_dvd _ d w2), ← e]
    exact IsIntegral.isAlgebraic (adjoin_le_integralClosure i (aeval_mem_adjoin_singleton _ _))⟩
  let L : (B ⧸ I) →ₐ[R] F := IsAlgClosed.lift
  refine ⟨L.toRingHom.comp (Ideal.Quotient.mk I), RingHom.ext fun a => L.commutes (Ideal.Quotient.mk _ a), ?_⟩
  rw [← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot _).1 ((injective_iff_map_eq_zero _).2 fun s o => by_contra fun s0 => ?_), ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  obtain ⟨r, r0, t, d⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) s).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero s0)
  exact r0 (iF (by rw [← L.commutes, d, map_mul, show L s = 0 from o, zero_mul, map_zero]))
open Polynomial in
theorem isNoetherianRing_ufm_prime_eq_ker_isTensorPoint (z : ∀ n, ∃ φ : krB p n →+* ℂ_[p], isTensorPoint φ ∧ RingHom.ker φ = ⊥) (n : ℕ) :
    IsNoetherianRing (krB p n) ∧ UniqueFactorizationMonoid (krB p n) ∧ ∀ P : Ideal (krB p n), P.IsPrime → ∃ φ, isTensorPoint φ ∧ RingHom.ker φ = P := by
  induction n with
  | zero =>
    have t : ∀ I : Ideal (krB p 0), I ≠ ⊥ → I = ⊤ := fun I h => by
      obtain ⟨f, a, m⟩ := exists_tmul_mem_ideal_residue_ne_zero h
      refine I.eq_top_of_isUnit_mem m (IsUnit.map Algebra.TensorProduct.includeLeftRingHom (MvPowerSeries.isUnit_iff_constantCoeff.2 ((residue_ne_zero_iff_isUnit _).1 fun o => a (MvPowerSeries.ext fun d => ?_))))
      rwa [Subsingleton.elim d 0]
    exact ⟨⟨fun I => (em (I = ⊥)).elim (fun o => o ▸ Submodule.fg_bot) fun o => t I o ▸ Ideal.fg_top _⟩, UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.2 fun I o q => (q.ne_top (t I o)).elim,
      fun P q => (show P = ⊥ from by_contra fun o => q.ne_top (t P o)) ▸ z 0⟩
  | succ n ih =>
    obtain ⟨_, _, ih⟩ := ih
    refine ⟨⟨fun I => (em (I = ⊥)).elim (fun o => o ▸ Submodule.fg_bot) fun o => ?_⟩, UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.2 fun I o q => ?_, fun I q => (em (I = ⊥)).elim (fun o => o ▸ z _) fun o => ?_⟩ <;>
      obtain ⟨ι, W, w1, w2, w3, w4, w5, w6⟩ := exists_weierstrass_division o
    · refine (le_antisymm (Ideal.map_comap_le (f := ι) (K := I)) fun s m => ?_) ▸ Ideal.FG.map (IsNoetherian.noetherian (Ideal.comap ι I)) ι
      obtain ⟨r, d⟩ := w4 s
      rw [← sub_add_cancel s (ι r)]
      exact add_mem (Ideal.mem_of_dvd _ d (Ideal.mem_map_of_mem ι w2)) (Ideal.mem_map_of_mem ι (by simpa using sub_mem m (Ideal.mem_of_dvd _ d w2)))
    · obtain ⟨F, f1, f2⟩ := UniqueFactorizationMonoid.exists_prime_factors W w1.ne_zero
      obtain ⟨π, m, a⟩ := (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem (Ideal.comap_isPrime ι I) F).1 (Ideal.mem_of_dvd _ f2.symm.dvd w2)
      have d := (Multiset.dvd_prod m).trans f2.dvd
      have d' := _root_.map_dvd ι d
      refine ⟨_, a, ne_zero_of_dvd_ne_zero w3 d', fun u => q.ne_top (I.eq_top_of_isUnit_mem a u), fun s t ⟨c, e⟩ => ?_⟩
      obtain ⟨s', a1⟩ := w4 s
      obtain ⟨t', a2⟩ := w4 t
      obtain ⟨c', a3⟩ := w4 c
      have : π ∣ s' * t' := (dvd_sub_left (dvd_mul_right π c')).1 (d.trans (w5 _ (by
        convert dvd_sub (dvd_sub (a3.mul_left (ι π)) (a1.mul_right t)) (a2.mul_left (ι s')) using 1
        simp only [map_sub, map_mul]; linear_combination e)))
      exact ((f1 π m).dvd_or_dvd this).imp (fun o => (dvd_sub_left (_root_.map_dvd ι o)).1 (d'.trans a1)) fun o => (dvd_sub_left (_root_.map_dvd ι o)).1 (d'.trans a2)
    obtain ⟨φ, g, k⟩ := ih (I.comap (ι.comp C)) inferInstance
    obtain ⟨ψ, rfl, l⟩ := exists_point_extension_along_finite_map w1 w2 w4 k
    exact ⟨ψ, w6 _ (l.ge w2) g, l⟩
end ProPGrothendieck.VirtuallySolubleAction
