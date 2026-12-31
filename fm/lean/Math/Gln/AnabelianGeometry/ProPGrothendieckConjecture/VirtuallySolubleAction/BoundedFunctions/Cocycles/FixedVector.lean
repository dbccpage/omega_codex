import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Polynomial Module Submodule Finsupp
section
variable {C W E M : Type} [Field C] [AddCommGroup W] [Module C W] [AddCommGroup E] [Module C E]
def hasFixedVectorOnSteps (σ : M → End C W) (b : M →₀ C) (T : Submodule C W) : Prop := ∀ S' S : Submodule C W, S ≤ T → (∀ w, (∀ v ∈ S, σ w v ∈ S) ∧ ∀ v ∈ S', σ w v ∈ S') → S' < S → (∀ v ∈ S, linearCombination C σ b v ∈ S') →
  ∃ v ∈ S, v ∉ S' ∧ ∀ w, σ w v - v ∈ S'
theorem hasFixedVectorOnSteps_transfer_snd {σ : M → End C W} {τ : M → End C E} (Y : Submodule C (W × E)) (i : ∀ e, (0, e) ∈ Y → e = 0) (s : ∀ w, ∀ z ∈ Y, (σ w z.1, τ w z.2) ∈ Y) (b : M →₀ C) :
    (linearCombination C σ b = 0 → ∀ z ∈ Y, linearCombination C τ b z.2 = 0) ∧ (hasFixedVectorOnSteps σ b ⊤ → hasFixedVectorOnSteps τ b (Y.map (.snd _ _ _))) := by
  have l : ∀ z ∈ Y, (linearCombination C σ b z.1, linearCombination C τ b z.2) ∈ Y := fun z m => by
    convert sum_mem (t := b.support) fun w _ => smul_mem _ (b w) (s w z m) using 1
    simp [linearCombination_apply, Finsupp.sum, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  refine ⟨fun h z m => i _ (by simpa [h] using l z m), fun h S' S le st lt k => ?_⟩
  let u : Submodule C E → Submodule C W := fun S => (Y ⊓ S.comap (.snd _ _ _)).map (.fst _ _ _)
  have mu : ∀ S, ∀ z ∈ Y, z.1 ∈ u S ↔ z.2 ∈ S := fun S z m => ⟨fun ⟨y, o, (e : y.1 = z.1)⟩ => by
    rw [sub_eq_zero.1 (i (z.2 - y.2) (by convert sub_mem m o.1 using 1; simp [Prod.ext_iff, e]))]; exact o.2, fun o => ⟨z, ⟨m, o⟩, rfl⟩⟩
  obtain ⟨x, x1, x2⟩ := SetLike.exists_of_lt lt
  obtain ⟨z, m, rfl⟩ := le x1
  obtain ⟨_, ⟨y, o, rfl⟩, n, f⟩ := h (u S') (u S) le_top (fun w => ⟨by rintro _ ⟨y, o, rfl⟩; exact (mu _ _ (s w y o.1)).2 ((st w).1 _ o.2), by rintro _ ⟨y, o, rfl⟩; exact (mu _ _ (s w y o.1)).2 ((st w).2 _ o.2)⟩)
    (SetLike.lt_iff_le_and_exists.2 ⟨map_mono (inf_le_inf_left _ (comap_mono lt.le)), _, (mu _ z m).2 x1, mt (mu _ z m).1 x2⟩) (by rintro _ ⟨y, o, rfl⟩; exact (mu _ _ (l y o.1)).2 (k _ o.2))
  exact ⟨_, o.2, mt (mu _ y o.1).2 n, fun w => (mu _ _ (sub_mem (s w y o.1) o.1)).1 (f w)⟩
theorem prod_stable_freeMonoid_of_generators {N : Type} (σ : FreeMonoid N →* End C W) (τ : FreeMonoid N →* End C E) (Y : Submodule C (W × E)) (s : ∀ k, ∀ z ∈ Y, (σ (.of k) z.1, τ (.of k) z.2) ∈ Y) (w) : ∀ z ∈ Y, (σ w z.1, τ w z.2) ∈ Y := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul k w ih => exact fun z m => by simpa using s k _ (ih z m)
def stabilisingSubalgebra (S : Submodule C W) : Subalgebra C (End C W) where
  carrier := {f | ∀ v ∈ S, f v ∈ S}
  mul_mem' a b v m := a _ (b v m)
  add_mem' a b v m := add_mem (a v m) (b v m)
  algebraMap_mem' a _ m := smul_mem _ a m
def ulB (I : Submodule C (End C W)) : Subalgebra C (End C W) where
  carrier := {f | ∀ x ∈ I, f * x ∈ I ∧ x * f ∈ I}
  mul_mem' a b x m := ⟨by rw [mul_assoc]; exact (a _ (b x m).1).1, by rw [← mul_assoc]; exact (b _ (a x m).2).2⟩
  add_mem' a b x m := ⟨by rw [add_mul]; exact add_mem (a x m).1 (b x m).1, by rw [mul_add]; exact add_mem (a x m).2 (b x m).2⟩
  algebraMap_mem' a x m := by rw [← Algebra.commutes, and_self, ← Algebra.smul_def]; exact smul_mem _ a m
theorem hasFixedVectorOnSteps_of_coprime_charpoly [Monoid M] [FiniteDimensional C W] (σ : M →* End C W) {c : End C W} {m : ℕ} {q g : C[X]} {b : M →₀ C} (hc : c ∈ span C (Set.range (σ · - 1))) (hI : ∀ y ∈ span C (Set.range (σ · - 1)), X ^ m ∣ y.charpoly)
    (e : c.charpoly = X ^ m * q) (q0 : q.coeff 0 ≠ 0) (co : IsCoprime q g) (hb : linearCombination C σ b = aeval c g) : hasFixedVectorOnSteps σ b ⊤ := by
  rintro S' S - st lt k
  generalize hJ : span C (Set.range (σ · - 1)) = I at hc hI
  have mI : ∀ w, σ w - 1 ∈ I := fun w => hJ.le (subset_span ⟨w, rfl⟩)
  have al : ∀ B : Subalgebra C (End C W), (∀ w, σ w ∈ B) → (∀ x ∈ I, x ∈ B) ∧ ∀ f, aeval c f ∈ B := fun B h => by
    have : I ≤ B.toSubmodule := hJ.ge.trans (span_le.2 (Set.range_subset_iff.2 fun w => sub_mem (h w) (one_mem B)))
    exact ⟨this, fun f => Algebra.adjoin_le (Set.singleton_subset_iff.2 (this hc)) (aeval_mem_adjoin_singleton C c)⟩
  have b0 : ∀ w, σ w ∈ ulB I := fun w => hJ.ge.trans ((span_le (p := I.comap (LinearMap.mulLeft C (σ w)) ⊓ I.comap (LinearMap.mulRight C (σ w)))).2 (Set.range_subset_iff.2 fun a =>
    ⟨by simpa [mul_sub] using sub_mem (mI (w * a)) (mI w), by simpa [sub_mul] using sub_mem (mI (a * w)) (mI w)⟩))
  have b1 := (al _ b0).2
  have z0 : c ^ m * aeval c q = 0 := by simpa [e] using c.aeval_self_charpoly
  have z1 : c ^ (m + 1) * aeval c q = 0 := by rw [pow_succ', mul_assoc, z0, mul_zero]
  have nil : ∀ x ∈ I, ∀ v, ∃ n, aeval c q (((x * aeval c q * aeval c q) ^ n) v) = 0 := fun x o v => by
    have hy := add_mem (by simpa [pow_succ] using (b1 (X ^ m) c hc).1 : c ^ (m + 1) ∈ I) (b1 q _ (b1 q x o).1).2
    have sc : SemiconjBy (aeval c q) (x * aeval c q * aeval c q) (c ^ (m + 1) + aeval c q * x * aeval c q) := by rw [SemiconjBy, add_mul, z1, zero_add]; simp only [mul_assoc]
    have pw : ∀ n, c ^ (m + 1) * (c ^ (m + 1) + aeval c q * x * aeval c q) ^ n = (c ^ (m + 1)) ^ (n + 1) := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ' (_ + _), ← mul_assoc, mul_add, ← mul_assoc, ← mul_assoc, z1, zero_mul, zero_mul, add_zero, mul_assoc, ih, ← pow_succ']
    generalize c ^ (m + 1) + aeval c q * x * aeval c q = y at hy sc pw
    have le : End.maxGenEigenspace y 0 ≤ End.maxGenEigenspace c 0 := fun w => by
      simp only [End.mem_maxGenEigenspace, zero_smul, sub_zero]
      exact fun ⟨n, h⟩ => ⟨(m + 1) * (n + 1), by rw [pow_mul, ← pw, End.mul_apply, h, map_zero]⟩
    have := (eq_of_le_of_finrank_le le (by
      rw [LinearMap.finrank_maxGenEigenspace_zero_eq, LinearMap.finrank_maxGenEigenspace_zero_eq]
      exact (natTrailingDegree_le_of_ne_zero (by rwa [e, ← zero_add m, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self])).trans (le_natTrailingDegree y.charpoly_monic.ne_zero (X_pow_dvd_iff.1 (hI _ hy))))).ge
      ((End.mem_maxGenEigenspace _ _ (aeval c q v)).2 ⟨m, by rw [zero_smul, sub_zero, ← End.mul_apply, z0]; rfl⟩)
    simp only [End.mem_maxGenEigenspace, zero_smul, sub_zero] at this
    exact this.imp fun n h => by rwa [← End.mul_apply, (sc.pow_right n).eq]
  have a' := al (stabilisingSubalgebra S') fun w => (st w).2
  have inj : ∀ v ∈ S, aeval c q v ∈ S' → v ∈ S' := fun v o h => by
    obtain ⟨r, t, u⟩ := co
    have := add_mem (a'.2 r _ h) (a'.2 t _ (hb ▸ k v o))
    rwa [← End.mul_apply, ← End.mul_apply, ← LinearMap.add_apply, ← map_mul, ← map_mul, ← map_add, u, map_one] at this
  obtain ⟨T, l, h⟩ := exists_minimal_le_of_wellFoundedLT (fun T : Submodule C W => S' < T ∧ ∀ w, ∀ v ∈ T, σ w v ∈ T) S ⟨lt, fun w => (st w).1⟩
  have a := al (stabilisingSubalgebra T) h.1.2
  obtain ⟨v, v1, v2⟩ := SetLike.exists_of_lt h.1.1
  have u1 := a.2 q _ v1
  have u2 := a.2 q _ u1
  refine ⟨_, l u2, fun o => v2 (inj _ (l v1) (inj _ (l u1) o)), fun w => by_contra fun n => v2 (inj _ (l v1) ?_)⟩
  obtain ⟨s, s1, _, ⟨x, x1, rfl⟩, s2⟩ := mem_sup.1 (h.2 (y := S' ⊔ I.map (LinearMap.applyₗ (aeval c q (aeval c q v)))) ⟨SetLike.lt_iff_le_and_exists.2 ⟨le_sup_left, _, mem_sup_right ⟨_, mI w, rfl⟩, n⟩,
    fun w y o => by
      obtain ⟨s, s1, _, ⟨x, o', rfl⟩, rfl⟩ := mem_sup.1 o
      rw [map_add]
      exact add_mem_sup ((st w).2 s s1) ⟨_, (b0 w x o').1, rfl⟩⟩ (sup_le h.1.1.le (by rintro _ ⟨x, o, rfl⟩; exact a.1 x o _ u2)) v1)
  have pw : ∀ n, v - ((x * aeval c q * aeval c q) ^ n) v ∈ S' := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      convert add_mem ih (pow_mem (mul_mem (mul_mem (a'.1 x x1) (a'.2 q)) (a'.2 q)) n s s1) using 1
      rw [eq_sub_of_add_eq s2, map_sub, pow_succ]; simp
  obtain ⟨n, o⟩ := nil x x1 v
  simpa [o] using a'.2 q _ (pw n)
variable {n A : Type} [Fintype n] [DecidableEq n] [CommRing A] [CharZero C]
theorem X_pow_dvd_charpoly_add_linearCombination (ρ : M → Matrix n n C) {m : ℕ} (h : ∀ c : M →₀ ℤ, X ^ m ∣ (linearCombination ℤ ρ c).charpoly) (b : M →₀ C) : ∀ c : M →₀ ℤ, X ^ m ∣ (linearCombination ℤ ρ c + linearCombination C ρ b).charpoly := by
  induction b using Finsupp.induction with
  | zero => simpa using h
  | single_add a t f _ _ ih =>
    refine fun c => X_pow_dvd_iff.2 fun d l => ?_
    have e : ∀ s : C, ((((linearCombination ℤ ρ c + linearCombination C ρ f).map Polynomial.C + (X : C[X]) • (ρ a).map Polynomial.C).charpoly).coeff d).eval s =
        (linearCombination ℤ ρ c + linearCombination C ρ f + s • ρ a).charpoly.coeff d := fun s => by
      rw [← coe_evalRingHom, ← coeff_map, ← Matrix.charpoly_map]
      congr 3
      ext i j; simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X]
    rw [map_add, linearCombination_single, add_comm (t • _), ← add_assoc, ← e, eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem (f := fun k : ℤ => (k : C)) Int.cast_injective fun k => (e k).trans ?_), eval_zero]
    rw [← X_pow_dvd_iff.1 (ih (c + .single a k)) d l, map_add, linearCombination_single, Int.cast_smul_eq_zsmul, add_right_comm]
variable [Monoid M] (ρ : M →* Matrix n n A)
def specialisedRepresentation (e : A →+* C) : M →* End C (n → C) := (Matrix.toLinAlgEquiv' : Matrix n n C ≃ₐ[C] _).toMonoidHom.comp (e.mapMatrix.toMonoidHom.comp ρ)
theorem exists_kills_and_hasFixedVectorOnSteps_of_coprime (P : Set (A →+* C)) (ne : P.Nonempty) : ∃ q g : A[X], q.Monic ∧ g.Monic ∧ (∃ e ∈ P, ∀ e' : A →+* C, (∀ w, (ρ w).map e' = 1) → IsCoprime (q.map e) (g.map e')) ∧
    ∀ e ∈ P, ∀ e', IsCoprime (q.map e) (g.map e') → ∃ b, linearCombination C (specialisedRepresentation ρ e') b = 0 ∧ hasFixedVectorOnSteps (specialisedRepresentation ρ e) b ⊤ := by
  classical
  have mp : ∀ (e : A →+* C) c, (linearCombination ℤ (ρ · - 1) c).charpoly.map e = (linearCombination ℤ (fun w => e.mapMatrix (ρ w) - 1) c).charpoly := fun e c => by
    rw [← Matrix.charpoly_map, ← RingHom.mapMatrix_apply]
    simp only [linearCombination_apply, Finsupp.sum, map_sum, map_zsmul, map_sub, map_one]
  have ex : ∃ m, ∃ (c : M →₀ ℤ), ∃ e ∈ P, ((linearCombination ℤ (ρ · - 1) c).charpoly.map e).coeff m ≠ 0 := ne.elim fun e o => ⟨Fintype.card n, 0, e, o, by simp [Matrix.charpoly_zero]⟩
  obtain ⟨c, e₀, o, h⟩ := Nat.find_spec ex
  have lo : ∀ e ∈ P, ∀ c, X ^ Nat.find ex ∣ (linearCombination ℤ (ρ · - 1) c).charpoly.map e := fun e o c => X_pow_dvd_iff.2 fun d l => by_contra fun n => Nat.find_min ex l ⟨c, e, o, n⟩
  generalize Nat.find ex = m at h lo
  have := e₀.domain_nontrivial
  have dv : ∀ e ∈ P, (linearCombination ℤ (ρ · - 1) c).charpoly.map e = X ^ m * ((linearCombination ℤ (ρ · - 1) c).charpoly /ₘ X ^ m).map e := fun e o => by
    rw [map_divByMonic _ (monic_X_pow m), Polynomial.map_pow, map_X, ← zero_add (_ * _), ← (modByMonic_eq_zero_iff_dvd (monic_X_pow m)).2 (lo e o c), modByMonic_add_div]
  have cp : ∀ (e : A →+* C), (linearCombination ℤ (specialisedRepresentation ρ e · - 1) c).charpoly = (linearCombination ℤ (ρ · - 1) c).charpoly.map e := fun e => by
    rw [mp, ← Matrix.charpoly_toLin']
    simp only [linearCombination_apply, Finsupp.sum, map_sum, map_zsmul, map_sub, Matrix.toLin'_one]
    rfl
  refine ⟨_ /ₘ X ^ m, X * _, (leadingCoeff_divByMonic_of_monic (monic_X_pow m) ((degree_X_pow m).trans_le (le_degree_of_ne_zero fun z => h (by rw [coeff_map, z, map_zero])))).trans (Matrix.charpoly_monic _),
    monic_X.mul (Matrix.charpoly_monic (linearCombination ℤ (ρ · - 1) c)), ⟨e₀, o, fun e' u => ?_⟩, fun e o e' co => ?_⟩
  · rw [Polynomial.map_mul, map_X, mp]
    simp only [RingHom.mapMatrix_apply, u, sub_self, linearCombination_apply, smul_zero, Finsupp.sum_fun_zero, Matrix.charpoly_zero, ← pow_succ']
    refine (irreducible_X.coprime_iff_not_dvd.2 fun z => h ?_).symm.pow_right
    rw [dv e₀ o, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
    exact X_dvd_iff.1 z
  rw [Polynomial.map_mul, map_X] at co
  have hb : ∀ (σ : M →* End C (n → C)) (g : C[X]), linearCombination C σ (aeval (linearCombination ℤ (MonoidAlgebra.of C M · - 1) c) g).coeff = aeval (linearCombination ℤ (σ · - 1) c) g := fun σ g => by
    rw [linearCombination_apply, ← MonoidAlgebra.lift_apply, ← aeval_algHom_apply]
    simp only [linearCombination_apply, Finsupp.sum, map_sum, map_zsmul, map_sub, map_one, MonoidAlgebra.lift_of]
  refine ⟨_, (hb _ _).trans (cp e' ▸ LinearMap.aeval_self_charpoly _), hasFixedVectorOnSteps_of_coprime_charpoly _ (m := m) (sum_mem fun w _ => zsmul_mem (subset_span (Set.mem_range_self w)) _) (fun y u => ?_) ((cp e).trans (dv e o))
    (fun z => not_isUnit_X (co.of_mul_right_left.isUnit_of_dvd' (X_dvd_iff.2 z) dvd_rfl)) co.of_mul_right_right (hb _ _)⟩
  obtain ⟨b, rfl⟩ := (range_linearCombination C).ge u
  have := X_pow_dvd_charpoly_add_linearCombination _ (fun c => mp e c ▸ lo e o c) b 0
  rw [map_zero, zero_add, ← Matrix.charpoly_toLin'] at this
  convert this
  simp only [linearCombination_apply, Finsupp.sum, map_sum, map_smul, map_sub, Matrix.toLin'_one]
  rfl
omit [CharZero C] in
theorem map_resultant_ne_zero_iff_isCoprime₂ {q g : A[X]} (a : q.Monic) (b : g.Monic) (e : A →+* C) : e (resultant q g) ≠ 0 ↔ IsCoprime (q.map e) (g.map e) := by
  rw [← isUnit_resultant_iff_isCoprime (a.map e), isUnit_iff_ne_zero, a.natDegree_map, b.natDegree_map, resultant_map_map]
omit [Monoid M] [CharZero C]
open Matrix
variable {r : ℕ} (B : Submodule C (n → C)) (L : Matrix (Fin r) n C)
def ulR (Z : Matrix n n C) (a : Matrix (Fin r) (Fin r) C) : Prop := ∀ u, ∀ v ∈ B, Z *ᵥ (u ᵥ* L + v) - u ᵥ* a ᵥ* L ∈ B
variable {B L}
omit [DecidableEq n] in
theorem ulR.mul {Z Z' a a'} (h : ulR B L Z a) (h' : ulR B L Z' a') : ulR B L (Z' * Z) (a * a') := fun u v m => by
  simpa only [add_sub_cancel, mulVec_mulVec, vecMul_vecMul, Matrix.mul_assoc] using h' (u ᵥ* a) _ (h u v m)
variable (i : ∀ u, u ᵥ* L ∈ B → u = 0)
include i
omit [DecidableEq n] in
theorem ulR.uq {Z Z' a a'} (h : ulR B L Z a) (h' : ulR B L Z' a') (e : ∀ u, Z *ᵥ (u ᵥ* L) = Z' *ᵥ (u ᵥ* L)) : a = a' := Matrix.ext fun j k => by
  have := i (Pi.single j 1 ᵥ* a - Pi.single j 1 ᵥ* a') (by simpa only [sub_vecMul, add_zero, e, sub_sub_sub_cancel_left] using sub_mem (h' (Pi.single j 1) 0 (zero_mem _)) (h (Pi.single j 1) 0 (zero_mem _)))
  simpa [sub_eq_zero] using congrFun this k
open Kronecker in
theorem exists_kronecker_stable_submodule : ∃ Y : Submodule C ((n × n → C) × Matrix (Fin r) (Fin r) C), (∀ a, (0, a) ∈ Y → a = 0) ∧ Y.map (.snd _ _ _) = ⊤ ∧ ∀ Z Z' a a', ulR B L Z a → ulR B L Z' a' → ∀ z ∈ Y, ((Zᵀ ⊗ₖ Z') *ᵥ z.1, a * z.2 * a') ∈ Y := by
  have z0 : ulR B L 0 0 := fun u v _ => by simp
  refine ⟨⟨⟨⟨{z | ∃ Z, vec Z = z.1 ∧ ulR B L Z z.2}, ?_⟩, 0, rfl, z0⟩, ?_⟩, fun a ⟨Z, e, h⟩ => h.uq i z0 fun u => by rw [vec_eq_zero_iff.1 e], eq_top_iff.2 fun a _ => ?_, ?_⟩
  · rintro ⟨_, a⟩ ⟨_, a'⟩ ⟨Z, rfl, h⟩ ⟨Z', rfl, h'⟩
    exact ⟨Z + Z', rfl, fun u v m => by convert add_mem (h u v m) (h' u v m) using 1; simp only [add_mulVec, Prod.snd_add, vecMul_add, add_vecMul]; abel⟩
  · rintro c ⟨_, a⟩ ⟨Z, rfl, h⟩
    exact ⟨c • Z, rfl, fun u v m => by convert smul_mem _ c (h u v m) using 1; simp only [smul_mulVec, Prod.smul_snd, vecMul_smul, smul_vecMul, smul_sub]⟩
  · obtain ⟨g, hg⟩ := (B.mkQ ∘ₗ L.vecMulLinear).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun u o => i u ((Quotient.mk_eq_zero B).1 o))
    refine ⟨(_, a), ⟨LinearMap.toMatrix' (L.vecMulLinear ∘ₗ a.vecMulLinear ∘ₗ g ∘ₗ B.mkQ), rfl, fun u v m => ?_⟩, rfl⟩
    have : g (B.mkQ (u ᵥ* L + v)) = u := by rw [map_add, show B.mkQ v = 0 from (Quotient.mk_eq_zero B).2 m, add_zero]; exact LinearMap.congr_fun hg u
    rw [← toLin'_apply, toLin'_toMatrix']
    simp only [LinearMap.comp_apply, this, vecMulLinear_apply, sub_self, zero_mem]
  · rintro Z Z' a a' h h' ⟨_, c⟩ ⟨V, rfl, o⟩
    exact ⟨Z' * (V * Z), by rw [kronecker_mulVec_vec, transpose_transpose, Matrix.mul_assoc], (h.mul o).mul h'⟩
end
end ProPGrothendieck.VirtuallySolubleAction
