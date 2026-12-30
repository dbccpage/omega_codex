import Gln.ArtinConjecture.AllFields.EveryField.Operators.FourierTransform.HaarIntegral
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.RationalPoints
import Gln.ArtinConjecture.AllFields.EveryField.Operators.MayerVietoris.AdelicDomains
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Integration
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.FourierTransform₂
open Filter Topology Function Tm
open NumberField ArtinAllFields.Cx ArtinAllFields.Cx.Lc
open ArtinAllFields.Ch (GeneralLinearOver)
open ArtinAllFields.Kron (IsTest IsDist)
open ArtinSoluble.Z.K.Ad (val val_alg val_eq ev_idem of_alg_mem)
open ArtinSoluble.L.Op (away)
variable {K C : Type} [Field K] [NumberField K] [Field C] [CharZero C] {p j a b c N n : ℕ} [hp : Fact p.Prime] [hj : Fact j.Prime] {T T' : Set (Pl K)} {r t : ℚ}

variable (K a b) in
abbrev Mx : Type := Matrix (Fin a) (Fin b) K

def ball (T : Set (Pl K)) (r : ℚ) : AddSubgroup (Mx K a b) where
  carrier := {x | ∀ i k, ∀ v ∈ T, v.valuation K (x i k) ≤ v.valuation K r}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' h h' i k v m := Valuation.map_add_le _ (h i k v m) (h' i k v m)

variable {x : Mx K a b}
theorem ball_sub (h : x ∈ ball T r) (le : T' ⊆ T) : x ∈ ball T' r := fun i k v m => h i k v (le m)
theorem ball_le (h : x ∈ ball T r) (n : ℕ) (e : r = t * n) : x ∈ ball T t := fun i k v m =>
  (h i k v m).trans (by rw [e, Rat.cast_mul, map_mul, Rat.cast_natCast]; exact mul_le_of_le_one_right' (valuation_nat_le v n))
theorem ball_dvd (h : x ∈ ball T n) : c ∣ n → x ∈ ball T c := fun ⟨d, e⟩ => ball_le h d (by simp [e])
theorem ball_smul (h : x ∈ ball T r) (t : ℚ) : t • x ∈ ball T (t * r) := fun i k v m => by
  rw [Matrix.smul_apply, Rat.smul_def, Rat.cast_mul, map_mul, map_mul]; exact mul_le_mul' le_rfl (h i k v m)
theorem ball_one (r0 : r ≠ 0) : x ∈ ball T r ↔ r⁻¹ • x ∈ ball T 1 := ⟨fun h => by simpa [r0] using ball_smul h r⁻¹, fun h => by simpa [r0] using ball_smul h r⟩
theorem ball_mul {y : Mx K b c} (h : x ∈ ball T r) (h' : y ∈ ball T t) : x * y ∈ ball T (r * t) := fun i k v m => by
  rw [Matrix.mul_apply]
  exact Valuation.map_sum_le _ fun l _ => by rw [Rat.cast_mul, map_mul, map_mul]; exact mul_le_mul' (h i l v m) (h' l k v m)

theorem ball_blk {A : SquareMatrix₁₃ a K} {D : SquareMatrix₁₃ b K} {z} : blk (Matrix.fromBlocks A x z D) ∈ ball T r ↔ A ∈ ball T r ∧ x ∈ ball T r ∧ z ∈ ball T r ∧ D ∈ ball T r := by
  simp [ball, blk, Fin.forall_fin_add, forall_and]; tauto
theorem ball_tri (h : x ∈ ball T r) : tri 0 x ∈ ball T r := ball_blk.2 ⟨zero_mem _, h, zero_mem _, zero_mem _⟩
theorem of_tri {l} (h : tri l x ∈ ball T r) : x ∈ ball T r := (ball_blk.1 h).2.1

theorem exists_int {z : K} (h : ∀ v : Pl K, v.valuation K z ≤ 1) : ∃ y : 𝓞 K, y = z := of_alg_mem fun v => (val_alg z).trans_le (h v)

theorem away_eq (q : ℕ) (n0 : n ≠ 0) : away q (lt K a b n) = ball (wild q K)ᶜ n := AddSubgroup.ext fun x => by
  refine ⟨fun ⟨s, h⟩ i k v m => ?_, fun h => ?_⟩
  · obtain ⟨y, e⟩ := mem_lt.1 h i k
    have e := congrArg (v.valuation K) e
    rw [Matrix.smul_apply, nsmul_eq_mul, map_mul, map_mul, Nat.cast_pow, map_pow, valuation_tame m, one_pow, one_mul] at e
    rw [e, Rat.cast_natCast]; exact mul_le_of_le_one_right' (v.valuation_le_one y)
  rcases eq_zero_or_neZero q with rfl | _; · exact ⟨1, by simp⟩
  have (z : K) : ∀ᶠ s : ℕ in atTop, ∀ v ∈ wild q K, v.valuation K (q ^ s * z) ≤ 1 := (finite_wild q K).eventually_all.2 fun v m =>
    (((ArtinSoluble.Z.K.Ad.tendsto_pow m).mul_const (algebraMap K _ z)).eventually_mem ((ArtinSoluble.Z.K.Ad.isClopen_v v (one_ne_zero (α := K))).2.mem_nhds (by simp))).mono fun s h => by
      rw [Set.mem_setOf, ← map_mul, ArtinSoluble.Z.K.Ad.v_alg] at h; simpa using h
  obtain ⟨s, e⟩ := (eventually_all.2 fun i => eventually_all.2 fun k => this (x i k / n)).exists
  refine ⟨s, mem_lt.2 fun i k => (exists_int fun v => (em _).elim (e i k v) fun m => ?_).imp fun y e => by rw [e, Matrix.smul_apply, nsmul_eq_mul]; push_cast; field_simp⟩
  rw [map_mul, map_pow, valuation_tame m, one_pow, one_mul, map_div₀]
  exact div_le_one_of_le₀ (by simpa using h i k v m) zero_le'

theorem exists_lattice (q : ℕ) (r0 : r ≠ 0) : ∃ L, ArtinSoluble.L.Op.IsLattice L ∧ ∀ x : Mx K a b, x ∈ ball (wild q K)ᶜ r → x ∈ away q L :=
  ⟨_, ArtinSoluble.L.Op.Tm.lat_comap (lattice_lt K a b one_ne_zero) (LinearEquiv.smulOfNeZero ℚ (Mx K a b) r⁻¹ (inv_ne_zero r0)).toAddEquiv, fun x h => by
    rw [ArtinSoluble.L.Op.Tm.away_comap, away_eq q one_ne_zero]; exact (ball_one r0).1 h⟩

theorem val_rat (h : r ∈ IntegralAtPrimeSubring j) {v} (m : v ∈ wild j K) : v.valuation K r ≤ 1 := by
  rw [Rat.cast_def, map_div₀, valuation_tame (MayerVietoris₅.wild_coprime (hj.out.coprime_iff_not_dvd.2 (mem_integralAtPrimeSubring_iff.1 h)).symm m), div_one]
  have : v.valuation K (algebraMap (𝓞 K) K r.num) ≤ 1 := v.valuation_le_one _
  rwa [map_intCast] at this

theorem exists_cop {z : K} (h : ∀ v ∈ wild j K, v.valuation K z ≤ 1) : ∃ r ∈ IntegralAtPrimeSubring j, ∃ y : 𝓞 K, z = r • (y : K) := by
  obtain ⟨n, n0, k⟩ := (lattice_lt K 1 1 one_ne_zero).full (.of fun _ _ => z)
  have k := (away_eq j one_ne_zero).le (ArtinSoluble.L.Op.Tm.le_away k) 0 0
  obtain ⟨s, n, c, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 j hj.out.ne_one
  have n0 := right_ne_zero_of_mul n0
  obtain ⟨y, e⟩ := exists_int (z := n * z) fun v => by
    by_cases m : v ∈ wild j K
    exacts [by rw [map_mul]; exact mul_le_one' (valuation_nat_le v n) (h v m), by have := k v m; rw [Matrix.smul_apply] at this; simpa [valuation_tame m] using this]
  exact ⟨(n : ℚ)⁻¹, by simpa [mem_integralAtPrimeSubring_iff, n0], y, by simp [e, Rat.smul_def, n0]⟩

theorem dirs_repr_eq_integralBasis_repr (d) : (dirs K a b).repr x d = (integralBasis K).repr (x d.1 d.2.1) d.2.2 := by
  simp only [dirs, Module.Basis.matrix, Module.Basis.map_repr, LinearEquiv.trans_apply, Module.Basis.repr_reindex_apply, Pi.basis_repr]; rfl

theorem O_eq : O j (dirs K a b) = ball (wild j K) 1 := AddSubgroup.ext fun x => by
  simp only [mem_O, dirs_repr_eq_integralBasis_repr, Prod.forall]
  refine forall₂_congr fun i k => ?_
  simp only [Rat.cast_one, map_one]
  refine ⟨fun h v m => ?_, fun h d => ?_⟩
  · rw [← (integralBasis K).sum_repr (x i k)]
    exact Valuation.map_sum_le _ fun d _ => by rw [Rat.smul_def, map_mul, integralBasis_apply]; exact mul_le_one' (val_rat (h d) m) (v.valuation_le_one _)
  obtain ⟨r, m, y, e⟩ := exists_cop h
  rw [e, map_smul, Finsupp.smul_apply, integralBasis_repr_apply]; exact mul_mem m (intCast_mem _ _)

theorem ball_O (r0 : r ≠ 0) : x ∈ ball (wild j K) r ↔ r⁻¹ • x ∈ O j (dirs K a b) := by rw [ball_one r0, O_eq]

variable {f : Mx K a b → C}
theorem isSchwartzOfLevel_of_periodic_of_bounded (r0 : r ≠ 0) (per : ∀ x ∈ ball (wild j K) r, Periodic f x) (bdd : ∀ x, f x ≠ 0 → x ∈ ball (wild j K) r⁻¹) : IsSchwartzOfLevel j (dirs K a b) r f :=
  ⟨r0, fun x m => per _ (by simpa [ball_O r0, r0]), fun x m => by simpa using (ball_O (inv_ne_zero r0)).1 (bdd x m)⟩
theorem IsSchwartzOfLevel.per' (h : IsSchwartzOfLevel j (dirs K a b) r f) (m : x ∈ ball (wild j K) r) : Periodic f x := by simpa only [smul_inv_smul₀ h.1] using h.per _ ((ball_O h.1).1 m)
theorem IsSchwartzOfLevel.bdd' (h : IsSchwartzOfLevel j (dirs K a b) r f) (m : f x ≠ 0) : x ∈ ball (wild j K) r⁻¹ := by simpa [ball_O (inv_ne_zero h.1)] using h.bdd x m

theorem IsSchwartzOfLevel.tri {f : _ → C} (h : IsSchwartzOfLevel j (dirs K (a + b) (a + b)) r f) (l) : IsSchwartzOfLevel j (dirs K a b) r fun w => f (tri l w) :=
  isSchwartzOfLevel_of_periodic_of_bounded h.1 (fun x m w => by simpa only [tri_add, add_zero] using h.per' (ball_tri m) (Op.tri l w)) fun _ m => of_tri (h.bdd' m)

variable (j C) in
def nd : SquareMatrix₁₃ N K →* C := (md j C).toMonoidHom.comp ((Algebra.norm ℚ).comp Matrix.detMonoidHom)
theorem detModulus_eq_modulus_norm (x : SquareMatrix₁₃ N K) : nd C j x = md j C (Algebra.norm ℚ x.det) := rfl
theorem detModulus_eq_zero_iff {x : SquareMatrix₁₃ N K} : nd C j x = 0 ↔ x.det = 0 := by rw [detModulus_eq_modulus_norm, map_eq_zero, Algebra.norm_eq_zero_iff]

theorem near_one {x : SquareMatrix₁₃ N K} (h : x ∈ ball (wild j K) j) : ∃ c : SquareMatrix₁₃ N K, c ∈ ball (wild j K) 1 ∧ c * (1 + x) = 1 ∧ nd C j (1 + x) = 1 := by
  obtain ⟨A, mem⟩ : ∃ A : Subring K, ∀ {z}, z ∈ A ↔ ∀ v ∈ wild j K, v.valuation K z ≤ 1 :=
    ⟨⨅ v ∈ wild j K, (v.valuation K).integer, by simp [Subring.mem_iInf, Valuation.mem_integer_iff]⟩
  let y : SquareMatrix₁₃ N A := .of fun i k => ⟨x i k / j, mem.2 fun v m => by rw [map_div₀]; exact div_le_one_of_le₀ (by simpa using h i k v m) zero_le'⟩
  have e : 1 + x = A.subtype.mapMatrix (1 + (j : A) • y) := by
    rw [map_add, map_one]; exact congrArg _ (Matrix.ext fun i k => (mul_div_cancel₀ _ (NeZero.ne (j : K))).symm)
  have u : IsUnit (1 + (j : A) • y).det := by
    obtain ⟨z, e⟩ : ∃ z : A, (1 + (j : A) • y).det = 1 + z * j := ⟨_, by rw [Matrix.det_one_add_smul, sq, ← mul_assoc, add_assoc, ← add_mul]⟩
    have k v (m : v ∈ wild j K) : v.valuation K (1 + z.1 * j) = 1 :=
      Valuation.map_one_add_of_lt _ (by rw [map_mul]; exact (mul_le_of_le_one_left' (mem.1 z.2 v m)).trans_lt (mem_wild.1 m))
    obtain ⟨v, m⟩ := EpsilonCharacter.wild_nonempty j K
    rw [e]
    exact .of_mul_eq_one ⟨(1 + z.1 * j)⁻¹, mem.2 fun v m => by rw [map_inv₀, k v m, inv_one]⟩ (Subtype.ext (mul_inv_cancel₀ fun z : 1 + z.1 * j = 0 => by simpa [z] using k v m))
  rw [e]
  generalize 1 + (j : A) • y = y at u
  refine ⟨A.subtype.mapMatrix y⁻¹, fun i k => by simpa using mem.1 (y⁻¹ i k).2, by rw [← map_mul, y.nonsing_inv_mul u, map_one], ?_⟩
  have le (z : A) : padicNorm j (Algebra.norm ℚ z.1) ≤ 1 := by
    obtain ⟨r, m, y, e⟩ := exists_cop (mem.1 z.2)
    have : Algebra.norm ℚ z.1 ∈ IntegralAtPrimeSubring j := by
      rw [e, Algebra.smul_def, map_mul, Algebra.norm_algebraMap, ← Algebra.coe_norm_int]; exact mul_mem (pow_mem m _) (intCast_mem _ _)
    exact_mod_cast (Padic.eq_padicNorm _).ge.trans (show _ ≤ (1 : ℝ) from this)
  obtain ⟨z, k⟩ := u.exists_right_inv
  have : padicNorm j (Algebra.norm ℚ y.det.1) = 1 := (le _).antisymm <| .trans
    (by rw [← padicNorm.mul, ← map_mul, ← Subring.coe_mul, k]; simp) (mul_le_of_le_one_right (padicNorm.nonneg _) (le z))
  rw [detModulus_eq_modulus_norm, ← RingHom.map_det]; simp [md, this]

theorem HasHaarIntegral.mulMul {w} (h : HasHaarIntegral j (dirs K a b) f w) {u : SquareMatrix₁₃ a K} {v : SquareMatrix₁₃ b K} (u0 : u.det ≠ 0) (v0 : v.det ≠ 0) :
    HasHaarIntegral j (dirs K a b) (fun x => f (u * x * v)) (nd C j u ^ b * (nd C j v ^ a * w)) := by
  obtain ⟨g, e, d⟩ := exists_mulRight (R := ℚ) (a := a) v
  obtain ⟨g', e', d'⟩ := exists_mulRight (R := ℚ) (a := b) u.transpose
  rw [← LinearMap.det_conj g' (Matrix.transposeLinearEquiv _ _ ℚ K), Matrix.det_transpose] at d'
  have := (h.comp (g := g) (by simp [d, v0])).comp (d'.trans_ne (by simp [u0]))
  rw [d, d'] at this
  simpa [e, e', detModulus_eq_modulus_norm] using this

def pr : Mx K a b →ₗ[ℚ] Mx K b a →ₗ[ℚ] ℚ := .mk₂ ℚ (fun z w => Algebra.trace ℚ K (z * w).trace) (by simp [Matrix.add_mul]) (by simp) (by simp [Matrix.mul_add]) (by simp)
theorem tracePairing_eq (w) : pr x w = Algebra.trace ℚ K (x * w).trace := rfl
theorem matrixPairing_comm (w) : pr x w = pr w x := congrArg (Algebra.trace ℚ K) (Matrix.trace_mul_comm ..)

theorem proj_mem₂ {w} (h : x ∈ ball (wild j K) r) (k : w ∈ ball (wild j K) t) (e : r * t = 1) : pr x w ∈ IntegralAtPrimeSubring j := by
  obtain ⟨r, m, y, e⟩ := exists_cop (j := j) (z := (x * w).trace) fun v m => Valuation.map_sum_le _ fun i _ => by simpa only [e, Rat.cast_one, map_one] using! ball_mul h k i i v m
  rw [tracePairing_eq, e, map_smul, ← Algebra.coe_trace_int]; exact mul_mem m (intCast_mem _ _)

theorem matrixPairing_fromBlocks_tri (A : SquareMatrix₁₃ a K) (D : SquareMatrix₁₃ b K) (z l w) : pr (blk (Matrix.fromBlocks A x z D)) (tri l w) = pr A l.1 + (pr z w + pr D l.2) := by
  simp only [tracePairing_eq, tri, ← map_mul, Matrix.fromBlocks_multiply, ← map_add]
  exact congrArg _ (by simp [blk, Matrix.trace, Fin.sum_univ_add, Finset.sum_add_distrib])

variable (K) in
def dual₁ : K ≃ₗ[ℚ] K := (integralBasis K).equiv (integralBasis K).traceDual (.refl _)
def dual : Mx K a b ≃ₗ[ℚ] Mx K a b := (dual₁ K).mapMatrix

theorem det_dual : (dual (K := K) (a := a) (b := b)).toLinearMap.det = (dual₁ K).toLinearMap.det ^ (a * b) :=
  (LinearMap.det_pi fun _ : Fin a => LinearMap.pi fun k : Fin b => (dual₁ K).toLinearMap.comp (.proj k)).trans (by simp [LinearMap.det_pi, pow_mul'])

theorem matrixPairing_dual (i k d) : pr x (dual (dirs K b a (k, i, d))) = (dirs K a b).repr x (i, k, d) := by
  have := (integralBasis K).traceDual.traceDual_repr_apply (x i k) d
  rw [Module.Basis.traceDual_traceDual] at this
  rw [dirs_repr_eq_integralBasis_repr, this, dirs_eq_single_integralBasis, dual, LinearEquiv.mapMatrix_apply, Matrix.map_single, tracePairing_eq, Matrix.trace_mul_single, dual₁, Module.Basis.equiv_apply]; rfl

theorem O_dual : x ∈ O j (dirs K a b) ↔ ∀ d, pr x (dual (dirs K b a d)) ∈ IntegralAtPrimeSubring j := by simp only [mem_O, Prod.forall, matrixPairing_dual]; exact forall_comm

end ArtinAllFields.EF.Op.FourierTransform₂
