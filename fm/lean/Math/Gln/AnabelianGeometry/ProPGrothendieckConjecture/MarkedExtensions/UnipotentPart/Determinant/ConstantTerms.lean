import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.Part02

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter MvPowerSeries Matrix
open scoped MvPowerSeries.WithPiTopology
def symplecticRotation {A : Type} [CommRing A] {g : ℕ} (x : Fin g ⊕ Fin g → A) : Fin g ⊕ Fin g → A := Sum.elim (fun i => -x (.inr i)) fun i => x (.inl i)
theorem relationRow_eq_symplecticRotation_dotProduct {A : Type} [CommRing A] {g : ℕ} (x v : Fin g ⊕ Fin g → A) : mu x v = symplecticRotation x ⬝ᵥ v := by
  simp [mu, symplecticRotation, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg, add_comm, Finset.sum_add_distrib]
theorem map_symplecticRotation {A B F : Type} [CommRing A] [CommRing B] [FunLike F A B] [AddMonoidHomClass F A B] (f : F) {g : ℕ} (x : Fin g ⊕ Fin g → A) (i) : f (symplecticRotation x i) = symplecticRotation (f ∘ x) i := by
  rcases i with i | i <;> simp [symplecticRotation]
theorem eq_zero_of_symplecticRotation_eq_zero {A : Type} [CommRing A] {g : ℕ} {x : Fin g ⊕ Fin g → A} (h : symplecticRotation x = 0) : x = 0 := funext fun i => by
  rcases i with i | i
  · exact congrFun h (.inr i)
  · exact neg_eq_zero.1 (congrFun h (.inl i))
theorem symplecticRotation_dotProduct {A : Type} [CommRing A] {g : ℕ} (x v : Fin g ⊕ Fin g → A) : symplecticRotation x ⬝ᵥ symplecticRotation v = x ⬝ᵥ v := by simp [symplecticRotation, dotProduct, Fintype.sum_sum_type, add_comm]
theorem symplecticRotation_dotProduct_eq_sum {A B I : Type} [CommRing A] [CommRing B] [Fintype I] (ι : A →+* B) {g : ℕ} {x : Fin g ⊕ Fin g → B} {c : I → B} {u : I → Fin g ⊕ Fin g → A} (h : ∀ i, x i = ∑ k, ι (u k i) * c k) (v) :
    symplecticRotation x ⬝ᵥ ι ∘ v = ∑ k, c k * ι (mu (u k) v) := by
  simp only [← relationRow_eq_symplecticRotation_dotProduct, mu, Function.comp, map_sum, Finset.mul_sum, h, Finset.sum_mul, ← Finset.sum_sub_distrib, map_sub, map_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
section
variable {A I σ : Type} [CommRing A] [Fintype I] [DecidableEq I]
theorem dotProduct_single_sub_single_eq_zero (d : I → A) (i k) : d ⬝ᵥ (Pi.single k (d i) - Pi.single i (d k)) = 0 := by simp [dotProduct_sub, mul_comm]
theorem exists_eq_smul_of_dotProduct_ker_le [IsDomain A] {d : I → MvPowerSeries σ A} {s t : σ} (n : s ≠ t) (h : ∀ s, ∃ c, c ⬝ᵥ d = X s) (φ : I → MvPowerSeries σ A) (k : ∀ v, d ⬝ᵥ v = 0 → φ ⬝ᵥ v = 0) : ∃ m : MvPowerSeries σ A, φ = m • d := by
  classical
  choose c e using h
  have a (s i) : X s * φ i = (c s ⬝ᵥ φ) * d i := by
    rw [← e s, dotProduct, dotProduct, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := k _ (dotProduct_single_sub_single_eq_zero d l i)
    simp only [dotProduct_sub, dotProduct_single] at this
    linear_combination c s l * this
  have b : X s * (c t ⬝ᵥ φ) = X t * (c s ⬝ᵥ φ) := by
    rw [dotProduct, Finset.mul_sum, ← e t, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_left_comm, a]; ring
  obtain ⟨m, w⟩ : X s ∣ c s ⬝ᵥ φ := X_dvd_iff.2 fun u z => by
    have := X_dvd_iff.1 ⟨_, b.symm⟩ (Finsupp.single t 1 + u) (by simp [z, n.symm])
    rwa [X_def, coeff_add_monomial_mul, one_mul] at this
  exact ⟨m, funext fun i => mul_left_cancel₀ (show (X s : MvPowerSeries σ A) ≠ 0 from fun z => by simpa [coeff_X] using congrArg (coeff (Finsupp.single s 1)) z) (by rw [a, w, mul_assoc]; rfl)⟩
theorem mul_det_eq_mul_det_of_agree_on_ker [IsDomain A] {d d' : I → A} (n : d ≠ 0) (h : ∀ φ : I → A, (∀ v, d ⬝ᵥ v = 0 → φ ⬝ᵥ v = 0) → ∃ m : A, φ = m • d) {M M' : Matrix I I A} {m m' : A} (u : IsUnit M.det)
    (e : ∀ v, d ⬝ᵥ v = 0 → M' *ᵥ v = M *ᵥ v) (a : d' ᵥ* M = m • d) (a' : d' ᵥ* M' = m' • d) : m * M'.det = m' * M.det := by
  choose w r using fun i => h ((M' - M) i) fun v z => congrFun (show (M' - M) *ᵥ v = 0 by rw [sub_mulVec, e v z, sub_self]) i
  obtain rfl : M' = M + replicateCol Unit w * replicateRow Unit d := by
    ext i k
    simpa [mul_apply, sub_eq_iff_eq_add'] using congrFun (r i) k
  have b : d' = m • (d ᵥ* M⁻¹) := by rw [← smul_vecMul, ← a, vecMul_vecMul, mul_nonsing_inv _ u, vecMul_one]
  obtain rfl : m' = m + d' ⬝ᵥ w := smul_left_injective A n (by
    dsimp only
    rw [← a', vecMul_add, a, add_smul, ← vecMulVec_eq, vecMul_vecMulVec])
  rw [det_add_replicateCol_mul_replicateRow u, det_unique (1 + _), ← replicateRow_vecMul, Matrix.add_apply, one_apply_eq, replicateRow_mul_replicateCol_apply, b, smul_dotProduct, smul_eq_mul]
  ring
theorem coeff_single_one_mul₃ (s : σ) (f g : MvPowerSeries σ A) : coeff (Finsupp.single s 1) (f * g) = coeff (Finsupp.single s 1) f * constantCoeff g + constantCoeff f * coeff (Finsupp.single s 1) g := by
  classical
  simp [coeff_mul, Finsupp.antidiagonal_single, Finset.Nat.antidiagonal_succ, add_comm]
end
theorem det_eq_det_restrict_ker_mul_det {K M V : Type} [Field K] [AddCommGroup M] [Module K M] [Module.Finite K M] [AddCommGroup V] [Module K V] (π : M →ₗ[K] V) (s : Function.Surjective π) (f : Module.End K M)
    (g : Module.End K V) (e : ∀ v, π (f v) = g (π v)) (h : ∀ v ∈ π.ker, f v ∈ π.ker) : f.det = (f.restrict h).det * g.det := by
  rw [f.det_eq_det_mul_det π.ker h, ← LinearMap.det_conj _ (π.quotKerEquivOfSurjective s)]
  congr 2
  ext v
  obtain ⟨v, rfl⟩ := s v
  simp [e]
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} (L : ProfiniteLayer W)
theorem continuous_kappa_apply [Pf E] (e : E) : Continuous (L.κ e) := (L.j.continuous.isClosedEmbedding L.inj).isInducing.continuous_iff.2 
  ((show Continuous fun x => e * L.j x * e⁻¹ by fun_prop).congr fun x => (L.act e x).symm)
theorem exists_basis_homs_with_multiplier [Pf E] : ∃ η : _ → L.O → ℤ_[p], (∀ k, IsContinuousCocycle₃ 1 (η k) ∧ η k ∘ L.z = Pi.single k 1) ∧ (∀ z : L.O → PadicAlgCl p, IsContinuousCocycle₃ 1 z → ∀ y, z y = ∑ k, algebraMap ℚ_[p] _ (η k y) * z (L.z k)) ∧
    ∀ e k l, mu (η k ∘ L.κ e ∘ L.z) (η l ∘ L.κ e ∘ L.z) = W.χ e * mu (η k ∘ L.z) (η l ∘ L.z) := by
  choose η a b c using fun k : Fin (L.h + 2) ⊕ Fin (L.h + 2) => exists_padic_character_trivial_on_cusps L.S (Pi.single k 1 ∘ Sum.inl) (Pi.single k 1 ∘ Sum.inr)
  have v (k) : (fun y => toAdd (η k y)) ∘ L.z = Pi.single k 1 := funext fun i => by
    rcases i with i | i
    · exact a k i
    · exact b k i
  refine ⟨fun k y => toAdd (η k y), fun k => ⟨⟨by fun_prop, fun x y => by simp⟩, v k⟩, fun z h => ?_, fun e k l => (L.ex e).2 _ _ (c k) (c l)⟩
  let t : L.O →* Multiplicative (PadicAlgCl p) := .mk' (fun y => ofAdd (z y - ∑ k, algebraMap ℚ_[p] _ (toAdd (η k y) : ℤ_[p]) * z (L.z k))) fun x y => by
    rw [← ofAdd_add, h.2]; congr 1; simp [add_mul, Finset.sum_add_distrib]; ring
  have w (i) : t (L.z i) = 1 := sub_eq_zero.2 (show z (L.z i) = ∑ k, algebraMap ℚ_[p] _ (toAdd (η k (L.z i)) : ℤ_[p]) * z (L.z k) by
    simp [-Fintype.sum_sum_type, show ∀ k, toAdd (η k (L.z i)) = _ from fun k => congrFun (v k) i, Pi.single_apply, apply_ite (fun t : ℤ_[p] => algebraMap ℚ_[p] (PadicAlgCl p) t)])
  have := h.1
  exact fun y => sub_eq_zero.1 (closure_minimal (t := (t.ker : Set L.O)) ((Subgroup.closure_le _).2 (by
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [w (.inl i), w (.inr i), i.elim0])) (isClosed_eq (g := fun _ => (0 : PadicAlgCl p)) (show Continuous fun y => z y - ∑ k, algebraMap ℚ_[p] _ (toAdd (η k y) : ℤ_[p]) * z (L.z k) by fun_prop) continuous_const :) (L.S.dense y))
variable {L} {o : Subring (PadicAlgCl p)} (Φ : UniversalCharacter₂ L o)
theorem constantCoeff_universalCharacter_eq_one (y) : constantCoeff (Φ.θ y) = 1 := by
  let S := (constantCoeff.toMonoidHom.comp Φ.θ).ker
  have c : IsClosed (S.map L.l.toMonoidHom : Set (Multiplicative (Fin L.d → ℤ_[p]))) :=
    ((isClosed_eq ((WithPiTopology.continuous_constantCoeff o).comp Φ.ct.1) continuous_const).isCompact.image L.l.continuous).isClosed
  have a (i) (t : ℤ_[p]) : ofAdd (Pi.single i t) ∈ S.map L.l.toMonoidHom := by
    refine PadicInt.denseRange_natCast.induction_on t (c.preimage (f := fun t : ℤ_[p] => ofAdd (Pi.single i t : Fin L.d → ℤ_[p])) (continuous_single (A := fun _ => ℤ_[p]) i)) fun n => ?_
    obtain ⟨x, e⟩ := L.onto (ofAdd (Pi.single i 1))
    rw [← nsmul_one, Pi.single_smul, ofAdd_nsmul]
    exact pow_mem (⟨x, show constantCoeff (Φ.θ x) = 1 by simp [(Φ.val x).2 i e], e⟩ : _ ∈ S.map L.l.toMonoidHom) n
  obtain ⟨x, m, e⟩ : L.l y ∈ S.map L.l.toMonoidHom := by
    rw [← ofAdd_toAdd (L.l y), ← Finset.univ_sum_single (toAdd _), ofAdd_sum]
    exact prod_mem fun i _ => a i _
  rw [← mul_inv_cancel_left x y, map_mul, (Φ.val (x⁻¹ * y)).1 (by rw [map_mul, map_inv, ← e]; exact inv_mul_cancel _), mul_one]
  exact m
theorem det_cocycles_mul_det_eq_one [Pf E] {ψ U} {V : Type} [AddCommGroup V] [Module (PadicAlgCl p) V] {ρ : _ →* Module.End _ V} {π} (h : L.IsCohomologyOfCharacter ψ U ρ π) (x : U) {M : Type} [AddCommGroup M] [Module (PadicAlgCl p) M]
    [Module.Finite (PadicAlgCl p) M] (s : M →ₗ[PadicAlgCl p] L.O → PadicAlgCl p) (i : Function.Injective s) (r : ∀ z, IsContinuousCocycle₃ ψ z ↔ z ∈ s.range) (f : Module.End _ M)
    (e : ∀ v, s (f v) = s v ∘ L.κ x) : f.det * (ρ x).det = 1 := by
  have z (v) := h.2.2.2 _ ((r _).2 ⟨v, rfl⟩)
  have k (v) (m : v ∈ (π ∘ₗ s).ker) : f v = v := i (by
    obtain ⟨t, w⟩ := Submodule.mem_span_singleton.1 ((z v).1.1 m)
    rw [e, ← w]
    exact funext fun y => congrArg (fun u => t * (u - 1)) (congrFun ((h.1 x).1 x.2) y))
  rw [det_eq_det_restrict_ker_mul_det (π ∘ₗ s) (fun v => by
    obtain ⟨w, a, rfl⟩ := h.2.2.1 v
    obtain ⟨v, rfl⟩ := (r w).1 a
    exact ⟨v, rfl⟩) f (ρ x⁻¹) (fun v => (congrArg π (e v)).trans ((z v).2 x).symm) fun v m => (k v m).symm ▸ m,
    show f.restrict (p := (π ∘ₗ s).ker) (q := (π ∘ₗ s).ker) _ = 1 from LinearMap.ext fun v => Subtype.ext (k v v.2), map_one, one_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
variable [Pf E] (J : L.O → Fin (L.h + 2) ⊕ Fin (L.h + 2) → MvPowerSeries (Fin L.d) o)
def generatorImageMatrix (e : E) : Matrix (Fin (L.h + 2) ⊕ Fin (L.h + 2)) (Fin (L.h + 2) ⊕ Fin (L.h + 2)) (MvPowerSeries (Fin L.d) o) := of fun i k => J (L.κ e (L.z i)) k
variable {J}
theorem cocycle_eq_sum_constantCoeff_mul (r0 : R0) (j2 : ∀ z, IsContinuousCocycle₃ (constantCoeff.toMonoidHom.comp Φ.θ) z → ∀ x, z x = ∑ i, constantCoeff (J x i) * z (L.z i)) : (∀ e, IsUnit (generatorImageMatrix J e).det) ∧
    (∀ e (m : MvPowerSeries (Fin L.d) o), symplecticRotation (Φ.θ ∘ L.κ e ∘ L.z - 1) ᵥ* generatorImageMatrix J e = m • symplecticRotation (Φ.θ ∘ L.z - 1) → IsUnit m ∧ (constantCoeff m).1 = algebraMap ℚ_[p] _ (W.χ e : ℤ_[p])) ∧
    (∀ k, IsContinuousCocycle₃ 1 (fun y => (constantCoeff (J y k)).1) ∧ (fun i => (constantCoeff (J (L.z i) k)).1) = Pi.single k 1) ∧
    ∀ z : L.O → PadicAlgCl p, IsContinuousCocycle₃ 1 z → ∀ y, z y = ∑ k, (constantCoeff (J y k)).1 * z (L.z k) := by
  obtain ⟨η, e1, e2', e3⟩ := exists_basis_homs_with_multiplier L
  let ι : ℤ_[p] →+* o := ((algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom).codRestrict o (r0.2 p o 0 Φ.oi).2.2.2.1
  have ci : Continuous ι := Continuous.subtype_mk (show Continuous fun t : ℤ_[p] => algebraMap ℚ_[p] (PadicAlgCl p) t by fun_prop) _
  have e2 (z : L.O → o) (h : IsContinuousCocycle₃ 1 z) (y) : z y = ∑ k, ι (η k y) * z (L.z k) := Subtype.ext ((e2' (o.subtype ∘ z) ⟨continuous_subtype_val.comp h.1, fun x y => by simp [h.2]⟩ y).trans (by
    rw [AddSubmonoidClass.coe_finsetSum]; rfl))
  have zη (k) (e : E) : IsContinuousCocycle₃ 1 (ι ∘ η k ∘ L.κ e) := ⟨ci.comp ((e1 k).1.1.comp (continuous_kappa_apply L e)), fun x y => by simp [(e1 k).1.2]⟩
  have ηz (k i) : ι (η k (L.z i)) = (1 : Matrix _ _ o) i k := by rw [show η k (L.z i) = _ from congrFun (e1 k).2 i, Pi.single_apply, one_apply, apply_ite ι, map_one, map_zero]
  have cJ (y k) : constantCoeff (J y k) = ι (η k y) := by
    simpa [-Fintype.sum_sum_type, ηz, one_apply] using (j2 _ ⟨(zη k 1).1, fun u v => by simp [(e1 k).1.2, constantCoeff_universalCharacter_eq_one]⟩ y).symm
  choose y hy using fun s => L.onto (ofAdd (Pi.single s 1))
  replace hy (s) := (Φ.val _).2 s (hy s)
  have f4 := L.four
  simp only [cJ]
  refine ⟨fun e => ?_, fun e m hm => ?_, fun k => ⟨⟨continuous_subtype_val.comp (ci.comp (e1 k).1.1), fun u v => by simp [(e1 k).1.2]⟩, funext fun i => by
    by_cases n : i = k <;> simp [ηz, n]⟩, e2'⟩
  · rw [isUnit_iff_constantCoeff, RingHom.map_det]
    refine isUnit_det_of_right_inverse (B := (generatorImageMatrix J e⁻¹).map constantCoeff) (Matrix.ext fun i k => ?_)
    have := e2 _ (zη k e⁻¹) (L.κ e (L.z i))
    simp only [Function.comp, ← MulAut.mul_apply, ← map_mul L.κ, inv_mul_cancel, map_one, MulAut.one_apply, ηz, ← cJ] at this
    exact this.symm
  suffices cm : constantCoeff m = ι (W.χ e) from ⟨by rw [isUnit_iff_constantCoeff, cm]; exact (W.χ e).isUnit.map ι, congrArg _ cm⟩
  let D : MvPowerSeries (Fin L.d) o →ₗ[o] o := coeff (Finsupp.single ⟨0, by omega⟩ 1)
  have l : IsContinuousCocycle₃ 1 (D ∘ Φ.θ) := ⟨(WithPiTopology.continuous_coeff o _).comp Φ.ct.1, fun x y => by simp [D, coeff_single_one_mul₃, constantCoeff_universalCharacter_eq_one]⟩
  have w (u : _ → L.O) : D ∘ (Φ.θ ∘ u - 1) = D ∘ Φ.θ ∘ u ∧ constantCoeff ∘ (Φ.θ ∘ u - 1) = (0 : Fin (L.h + 2) ⊕ Fin (L.h + 2) → o) := ⟨funext fun i => by simp [D, coeff_one], funext fun i => by simp [constantCoeff_universalCharacter_eq_one]⟩
  have q (u : _ → L.O) := symplecticRotation_dotProduct_eq_sum ι (g := L.h + 2) (x := D ∘ Φ.θ ∘ u) (u := fun k => η k ∘ u) fun i => e2 _ l (u i)
  refine smul_left_injective o (m := symplecticRotation (D ∘ Φ.θ ∘ L.z)) (fun n => ?_) (funext fun k => ?_)
  · simpa [D, hy, coeff_one, coeff_X, show ∀ i, D (Φ.θ (L.z i)) = 0 from congrFun (eq_zero_of_symplecticRotation_eq_zero n)] using e2 _ l (y ⟨0, by omega⟩)
  have := congrArg D (congrFun hm k)
  have z0 (i) : symplecticRotation (0 : Fin (L.h + 2) ⊕ Fin (L.h + 2) → o) i = 0 := by rcases i with i | i <;> simp [symplecticRotation]
  simp only [vecMul, dotProduct, map_sum, Pi.smul_apply, smul_eq_mul, show ∀ f g, D (f * g) = D f * _ + _ * D g from coeff_single_one_mul₃ _, map_symplecticRotation, w, z0, zero_mul, mul_zero, add_zero, zero_add, generatorImageMatrix, of_apply, cJ] at this
  refine this.symm.trans ((q (L.κ e ∘ L.z) (η k ∘ L.κ e ∘ L.z)).trans ?_)
  simp only [e3, map_mul, mul_left_comm _ (ι (W.χ e)), ← Finset.mul_sum, ← q]
  simp [dotProduct, ηz, one_apply]
variable (j1 : ∀ z, IsContinuousCocycle₃ Φ.θ z → ∀ x, z x = ∑ i, J x i * z (L.z i)) (z1 : ∀ v, symplecticRotation (Φ.θ ∘ L.z - 1) ⬝ᵥ v = 0 ↔ ∃ z, IsContinuousCocycle₃ Φ.θ z ∧ z ∘ L.z = v)
include j1
omit [Pf E] in
theorem universalCharacter_sub_one_eq_dotProduct (y) : Φ.θ y - 1 = J y ⬝ᵥ (Φ.θ ∘ L.z - 1) := j1 (Φ.θ · - 1) ⟨Φ.ct.1.sub continuous_const, fun x y => by simp only [map_mul]; ring⟩ y
include z1
theorem exists_multiplier_det_cocycle_relation (ud : ∀ e, IsUnit (generatorImageMatrix J e).det) : ∃ m : E → MvPowerSeries (Fin L.d) o, (∀ e, symplecticRotation (Φ.θ ∘ L.κ e ∘ L.z - 1) ᵥ* generatorImageMatrix J e = m e • symplecticRotation (Φ.θ ∘ L.z - 1)) ∧
    ∀ e e', m (e * e') * (Φ.γ e (generatorImageMatrix J e').det * (generatorImageMatrix J e).det) = Φ.γ e (m e') * m e * (generatorImageMatrix J (e * e')).det := by
  choose y hy using fun s => L.onto (ofAdd (Pi.single s 1))
  replace hy (s) := (Φ.val _).2 s (hy s)
  have f4 := L.four
  have Av (e z) (h : IsContinuousCocycle₃ Φ.θ z) : generatorImageMatrix J e *ᵥ (z ∘ L.z) = z ∘ L.κ e ∘ L.z := funext fun i => (j1 z h _).symm
  have gen (s) : ∃ c, c ⬝ᵥ symplecticRotation (Φ.θ ∘ L.z - 1) = X s := ⟨symplecticRotation (J (y s)), by rw [symplecticRotation_dotProduct, ← universalCharacter_sub_one_eq_dotProduct Φ j1, hy, add_sub_cancel_left]⟩
  have int := exists_eq_smul_of_dotProduct_ker_le (s := ⟨0, by omega⟩) (t := ⟨1, by omega⟩) (Fin.ne_of_val_ne zero_ne_one) gen
  have d0 : symplecticRotation (Φ.θ ∘ L.z - 1) ≠ 0 := fun n => by
    obtain ⟨c, e⟩ := gen ⟨0, by omega⟩
    simpa [n, coeff_X] using congrArg (coeff (Finsupp.single ⟨0, by omega⟩ 1)) e
  have tw (e z) (h : IsContinuousCocycle₃ Φ.θ z) : IsContinuousCocycle₃ Φ.θ ((Φ.γ e).symm ∘ z ∘ L.κ e) := ⟨((Φ.ct.2.comp (.prodMk_right e⁻¹)).congr fun _ => by simp).comp (h.1.comp (continuous_kappa_apply L e)), fun x y => by
    simp [h.2, ← Φ.eqv]⟩
  have gd (e e' i) : Φ.γ e (symplecticRotation (Φ.θ ∘ L.κ e' ∘ L.z - 1) i) = symplecticRotation (Φ.θ ∘ L.κ (e * e') ∘ L.z - 1) i := by
    rw [map_symplecticRotation]; congr 1; funext i; simp [Φ.eqv]
  have gd' (e i) : Φ.γ e (symplecticRotation (Φ.θ ∘ L.z - 1) i) = symplecticRotation (Φ.θ ∘ L.κ e ∘ L.z - 1) i := by simpa using gd e 1 i
  choose m hm using fun e => int (symplecticRotation (Φ.θ ∘ L.κ e ∘ L.z - 1) ᵥ* generatorImageMatrix J e) fun v h => by
    obtain ⟨z, a, rfl⟩ := (z1 v).1 h
    rw [← dotProduct_mulVec, Av e z a]
    simpa only [dotProduct, map_sum, map_mul, gd', map_zero, Function.comp, AlgEquiv.apply_symm_apply] using congrArg (Φ.γ e) ((z1 _).2 ⟨_, tw e z a, rfl⟩)
  refine ⟨m, hm, fun e e' => ?_⟩
  have := NoZeroDivisors.to_isDomain (MvPowerSeries (Fin L.d) o)
  have := mul_det_eq_mul_det_of_agree_on_ker d0 int (M' := (Φ.γ e).toRingEquiv.toRingHom.mapMatrix (generatorImageMatrix J e') * generatorImageMatrix J e) (m' := Φ.γ e (m e') * m e) (ud (e * e')) (fun v h => by
    obtain ⟨z, a, rfl⟩ := (z1 v).1 h
    rw [← mulVec_mulVec, Av _ z a, Av _ z a]
    funext i
    simpa [mulVec, dotProduct] using congrArg (Φ.γ e) (congrFun (Av e' _ (tw e z a)) i)) (hm _) (by
    rw [← vecMul_vecMul, mul_smul, ← hm, ← smul_vecMul]
    congr 1
    funext k
    have := congrArg (Φ.γ e) (congrFun (hm e') k)
    simp only [vecMul, dotProduct, map_sum, map_mul (Φ.γ e), gd, gd', Pi.smul_apply, smul_eq_mul] at this
    exact this)
  rwa [det_mul, ← RingHom.map_det] at this
omit j1 z1
theorem determinantOfComplex_of (r0 : R0) (ev : SubstitutionsAndPoints) (zv : CocyclesFromValues) (bc : UniversalCharacterBaseChange) (_hs : HS) : DeterminantOfComplex := by
  intro p _ E _ _ _ W hp ax L o Φ
  obtain ⟨z1, ⟨J, j1, j2⟩, -⟩ := zv p E W hp ax L o _ Φ.θ Φ.θ Φ.oi Φ.ct.1 Φ.ct.1
  simp only [relationRow_eq_symplecticRotation_dotProduct] at z1
  obtain ⟨ud, cm, e1, e2⟩ := cocycle_eq_sum_constantCoeff_mul Φ r0 j2
  obtain ⟨m, hm, co⟩ := exists_multiplier_det_cocycle_relation Φ j1 z1 ud
  have um (e) := (cm e _ (hm e)).1
  obtain ⟨j, jd⟩ : ∃ j : E → (MvPowerSeries (Fin L.d) o)ˣ, ∀ e, j e * (generatorImageMatrix J e).det = m e := ⟨fun e => (um e).unit * (ud e).unit⁻¹, fun e => by simp [mul_assoc]⟩
  refine ⟨j, fun e e' => ?_, fun a ta U V _ _ ρ π h x => ?_⟩
  · have := co e e'
    rw [← jd, ← jd e, ← jd e', map_mul] at this
    refine mul_right_cancel₀ (((ud (e * e')).mul (((ud e').map (Φ.γ e)).mul (ud e))).ne_zero) ?_
    rw [← mul_assoc]
    exact this.trans (by ring)
  let s : (_ → PadicAlgCl p) →ₗ[PadicAlgCl p] L.O → PadicAlgCl p := (of fun y i => a (J y i)).mulVecLin
  let f := toLin' (a.mapMatrix (generatorImageMatrix J x))
  have fs (v) : f v = (s v ∘ L.κ x) ∘ L.z := rfl
  have fx (y) : a (Φ.θ (L.κ x y)) = a (Φ.θ y) := congrFun ((h.1 x).1 x.2) y
  have zk (z) (b : IsContinuousCocycle₃ (a.toMonoidHom.comp Φ.θ) z) : IsContinuousCocycle₃ (a.toMonoidHom.comp Φ.θ) (z ∘ L.κ x) := ⟨b.1.comp (continuous_kappa_apply L x), fun u v => by simp [b.2, fx]⟩
  have aj := congrArg a (jd x)
  rw [map_mul, a.map_det, ← LinearMap.det_toLin'] at aj
  let Z : Submodule (PadicAlgCl p) (L.O → PadicAlgCl p) := ⟨⟨⟨{z | IsContinuousCocycle₃ (a.toMonoidHom.comp Φ.θ) z}, fun b c => ⟨b.1.add c.1, fun u v => by simp only [Pi.add_apply, b.2, c.2]; ring⟩⟩,
    continuous_const, by simp⟩, fun t _ b => ⟨b.1.const_smul t, fun u v => by simp only [Pi.smul_apply, smul_eq_mul, b.2]; ring⟩⟩
  let P := Z.comap s ⊓ LinearMap.eqLocus (LinearMap.funLeft _ _ L.z ∘ₗ s) .id
  have sa (z) (b : IsContinuousCocycle₃ Φ.θ z) : s (a ∘ z ∘ L.z) = a ∘ z := funext fun y => by rw [Function.comp, j1 z b y, map_sum]; simp only [map_mul]; rfl
  refine ⟨fun n => ?_, fun n => ?_⟩
  · let δ := dotProductBilin (PadicAlgCl p) (PadicAlgCl p) (a ∘ symplecticRotation (Φ.θ ∘ L.z - 1))
    obtain ⟨i, n0⟩ : ∃ i, a (symplecticRotation (Φ.θ ∘ L.z - 1) i) ≠ 0 := by
      by_contra! c
      obtain ⟨y, n⟩ := n
      have := congrArg a (universalCharacter_sub_one_eq_dotProduct Φ j1 y)
      simp only [dotProduct, map_sum, map_mul, show ∀ i, a ((Φ.θ ∘ L.z - 1) i) = 0 from congrFun (eq_zero_of_symplecticRotation_eq_zero (funext fun i => (map_symplecticRotation a _ i).symm.trans (c i))), mul_zero, Finset.sum_const_zero] at this
      exact n (by rwa [map_sub, map_one, sub_eq_zero] at this)
    have p1 (v) (b : v ∈ δ.ker) : v ∈ P := by
      rw [← P.smul_mem_iff n0, show a (symplecticRotation (Φ.θ ∘ L.z - 1) i) • v = ∑ k, v k • a ∘ (Pi.single k (symplecticRotation (Φ.θ ∘ L.z - 1) i) - Pi.single i (symplecticRotation (Φ.θ ∘ L.z - 1) k)) from funext fun l => by
        have : ∑ k, v k * a (symplecticRotation (Φ.θ ∘ L.z - 1) k) = 0 := (dotProduct_comm _ _).trans b
        by_cases c : l = i <;> simp [-Fintype.sum_sum_type, Pi.single_apply, apply_ite a, mul_sub, this, c, mul_comm (a _)]]
      refine sum_mem fun k _ => P.smul_mem _ ?_
      obtain ⟨z, c, e⟩ := (z1 _).1 (dotProduct_single_sub_single_eq_zero _ i k)
      rw [← e]
      exact ⟨show IsContinuousCocycle₃ _ _ from (sa z c).symm ▸ ⟨ta.1.comp c.1, fun u v => by simp [c.2]⟩, congrArg (· ∘ L.z) (sa z c)⟩
    have p2 (z) (b : IsContinuousCocycle₃ (a.toMonoidHom.comp Φ.θ) z) : z ∈ δ.ker.comap (LinearMap.funLeft _ _ L.z) ⊓ LinearMap.eqLocus (s ∘ₗ LinearMap.funLeft _ _ L.z) .id := by
      refine Submodule.span_le.2 ?_ (((bc p E W hp ax L o Φ _ _ Φ.ct.1 Φ.ct.1).2 a ta n).1.ge (Submodule.subset_span ⟨z, b, rfl⟩))
      rintro _ ⟨z, c, rfl⟩
      exact ⟨(a.map_dotProduct _ _).symm.trans ((congrArg a ((z1 _).2 ⟨z, c, rfl⟩)).trans a.map_zero), sa z c⟩
    have st (v) (b : v ∈ δ.ker) := p2 _ (zk _ (p1 v b).1)
    have k := det_cocycles_mul_det_eq_one h x (s ∘ₗ δ.ker.subtype) (fun u v e => Subtype.ext ((p1 _ u.2).2.symm.trans ((congrArg (· ∘ L.z) e).trans (p1 _ v.2).2)))
      (fun z => ⟨fun b => ⟨⟨_, (p2 z b).1⟩, (p2 z b).2⟩, by rintro ⟨v, rfl⟩; exact (p1 _ v.2).1⟩) (f.restrict fun v b => (st v b).1) fun v => (st _ v.2).2
    rw [det_eq_det_restrict_ker_mul_det δ (fun t => ⟨Pi.single i ((a (symplecticRotation (Φ.θ ∘ L.z - 1) i))⁻¹ * t), by simp [δ, n0]⟩) f (a (m x) • 1) (fun v => by
      refine (dotProduct_mulVec _ (a.mapMatrix (generatorImageMatrix J x)) v).trans ((congrArg (· ⬝ᵥ v) (funext fun k => ?_)).trans (smul_dotProduct (a (m x)) (a ∘ symplecticRotation (Φ.θ ∘ L.z - 1)) v))
      simpa only [vecMul, dotProduct, map_sum, map_mul, map_symplecticRotation, Pi.smul_apply, smul_eq_mul, Function.comp_def, Pi.sub_apply, map_sub, fx, RingHom.mapMatrix_apply, map_apply] using congrArg a (congrFun (hm x) k))
      fun v b => (st v b).1, LinearMap.det_smul, map_one, Module.finrank_self, pow_one, mul_one, ← mul_assoc, mul_eq_right₀ ((um x).map a).ne_zero] at aj
    rw [← mul_one (a _), ← k, ← mul_assoc, aj, one_mul]
  choose y hy using fun s => L.onto (ofAdd (Pi.single s 1))
  replace hy (s) := (Φ.val _).2 s (hy s)
  obtain rfl : a = o.subtype.comp constantCoeff := ((ev p o _ Φ.oi).2.1 1 0 (by simp)).unique ⟨ta, fun i => hy i ▸ n _⟩
    ⟨⟨continuous_subtype_val.comp (WithPiTopology.continuous_constantCoeff o), by simp, 0, by simp⟩, by simp⟩
  have n' : (o.subtype.comp constantCoeff).toMonoidHom.comp Φ.θ = 1 := MonoidHom.ext n
  have p1 (v) : v ∈ P := by
    rw [← Finset.univ_sum_single v]
    refine sum_mem fun k _ => ?_
    rw [← mul_one (v k), ← smul_eq_mul, Pi.single_smul]
    have : s (Pi.single k 1) = fun y => (constantCoeff (J y k)).1 := funext fun y => by simp [s]
    exact P.smul_mem _ ⟨show IsContinuousCocycle₃ _ _ from this ▸ n' ▸ (e1 k).1, (congrArg (· ∘ L.z) this).trans (e1 k).2⟩
  have p2 (z) (b : IsContinuousCocycle₃ ((o.subtype.comp constantCoeff).toMonoidHom.comp Φ.θ) z) : s (z ∘ L.z) = z := funext fun y => (e2 z (n' ▸ b) y).symm
  have k := det_cocycles_mul_det_eq_one h x s (fun u v e => (p1 u).2.symm.trans ((congrArg (· ∘ L.z) e).trans (p1 v).2)) (fun z => ⟨fun b => ⟨_, p2 z b⟩, by rintro ⟨v, rfl⟩; exact (p1 v).1⟩) f fun v => p2 _ (zk _ (p1 v).1)
  rw [← mul_one (RingHom.comp _ _ _), ← k, ← mul_assoc, aj, mul_comm, ← (cm _ _ (hm x)).2]
  rfl
end ProPGrothendieck.MarkedExtensions₂.B
