import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Invariants.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.AbelianQuotient.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniLayer.RankOneFiniteOrder

noncomputable section
namespace ProPGrothendieck.CurveTowers
open MvPowerSeries Matrix ProPGrothendieck.IR
open scoped MvPowerSeries.WithPiTopology
theorem l0_cm {V W : Type} [Group V] [Group W] (f : V →* W) {y} (m : y ∈ commutator V) : f y ∈ commutator W := by
  have := Subgroup.mem_map_of_mem f m
  rw [commutator, Subgroup.map_commutator] at this
  exact Subgroup.commutator_mono le_top le_top this
theorem l0_on {V R : Type} [Group V] [TopologicalSpace V] [Field R] [TopologicalSpace R] [IsTopologicalRing R] {ψ : V →* R} {v : V} (o : ψ v ≠ 1) {k k' : V → V} {A A'} (a : IsActionOnCohomology ψ k A) (a' : IsActionOnCohomology ψ k' A')
    (h : ∀ c ∈ ContinuousTwistedCocycles ψ, ∀ y ∈ commutator V, c (k y) = c (k' y)) : A = A' := LinearMap.ext fun z => by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨u, u1, u2⟩ := a c
  obtain ⟨w, w1, w2⟩ := a' c
  rw [u2, w2, Submodule.Quotient.eq]
  have z : ∀ y ∈ commutator V, (u - w).1 y = 0 := fun y m => by simp [u1, w1, h c c.2 y m]
  generalize u - w = d at z
  have e := (mem_continuousTwistedCocycles_iff₂.1 d.2).2
  refine Submodule.mem_span_singleton.2 ⟨d.1 v / (ψ v - 1), funext fun y => ?_⟩
  have m : y * v * y⁻¹ * v⁻¹ ∈ commutator V := Subgroup.commutator_mem_commutator trivial trivial
  have k := e (y * v * y⁻¹ * v⁻¹) (v * y)
  have i : ψ (y * v * y⁻¹ * v⁻¹) = 1 := by
    rw [map_mul, map_mul, map_mul, mul_right_comm (ψ y), mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel, mul_inv_cancel, map_one, one_mul]
  rw [z _ m, i, show y * v * y⁻¹ * v⁻¹ * (v * y) = y * v by group, e, e] at k
  have := sub_ne_zero.2 o
  show d.1 v / (ψ v - 1) * (ψ y - 1) = d.1 y
  field_simp
  linear_combination k
variable {p : ℕ} [Fact p.Prime]
theorem l0_fix {I : Type} [Fintype I] [DecidableEq I] (v : I → ℂ_[p]) (N : ℕ) : N ≠ 0 → ∀ A B : Matrix I I ℤ_[p], A = 1 + (p : ℤ_[p]) ^ 2 • B → v ᵥ* (A ^ N).map (zC p) = v → v ᵥ* A.map (zC p) = v := by
  have pw : ∀ (B : Matrix I I ℤ_[p]) (n : ℕ), ∃ D : Matrix I I ℤ_[p], (1 + (p : ℤ_[p]) ^ 2 • B) ^ n = 1 + (p : ℤ_[p]) ^ 2 • D := fun B n => by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n i =>
      obtain ⟨D, e⟩ := i
      exact ⟨B + D * (1 + (p : ℤ_[p]) ^ 2 • B), by rw [pow_succ, e, add_mul, one_mul, smul_mul_assoc, smul_add, add_assoc]⟩
  induction N using induction_on_primes with
  | zero => exact fun o => absurd rfl o
  | one => exact fun _ A B _ h => by rwa [pow_one] at h
  | prime_mul q n hq ih =>
    rintro o _ B rfl h
    refine ih (right_ne_zero_of_mul o) _ B rfl ?_
    rw [mul_comm, pow_mul] at h
    obtain ⟨D, e⟩ := pw B n
    rw [e] at h ⊢
    choose F hF using pw D
    obtain ⟨s, hs⟩ : (q : ℤ_[p]) ∣ p := by
      by_cases z : q = p
      · rw [z]
      · exact (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hq).2 (Ne.symm z)))).dvd
    have S : ∑ i ∈ Finset.range q, (1 + (p : ℤ_[p]) ^ 2 • D) ^ i = (q : ℤ_[p]) • (1 + (p : ℤ_[p]) • s • ∑ i ∈ Finset.range q, F i) := by
      simp only [hF, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, smul_smul, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
      rw [mul_left_comm, ← hs, sq]
    have d : (∑ i ∈ Finset.range q, (1 + (p : ℤ_[p]) ^ 2 • D) ^ i).det ≠ 0 := by
      rw [S, det_smul]
      refine mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hq.ne_zero)) fun z => ?_
      rw [det_one_add_smul] at z
      simpa [(Fact.out : p.Prime).ne_zero] using congrArg PadicInt.toZMod z
    generalize 1 + (p : ℤ_[p]) ^ 2 • D = A at h d ⊢
    have k : ∀ M : Matrix I I ℤ_[p], v ᵥ* (zC p).mapMatrix (M - 1) = v ᵥ* M.map (zC p) - v := fun M => by rw [map_sub, map_one, vecMul_sub, vecMul_one]; rfl
    rw [← sub_eq_zero, ← k] at h ⊢
    rw [← mul_geom_sum, map_mul, ← vecMul_vecMul] at h
    exact eq_zero_of_vecMul_eq_zero (by rw [← RingHom.map_det]; exact (map_ne_zero_iff _ padicInt_to_padicComplex_injective).2 d) h
theorem span_image_eq_top_of_pow_mem {I K N : Type} [Field K] [CharZero K] [Algebra (MvPowerSeries I ℚ_[p]) K] [IsFractionRing (MvPowerSeries I ℚ_[p]) K] [Group N] [TopologicalSpace N] [IsTopologicalGroup N] {r : ℕ} (ρ : N →* Matrix (Fin r) (Fin r) K)
    {d : K} (a : N → ℕ → Matrix (Fin r) (Fin r) (MvPowerSeries I ℚ_[p])) (d0 : d ≠ 0) (ha : ∀ u k, d • (ρ u - 1) ^ k = (a u k).map (algebraMap _ K) ∧ ∀ i j, k ≤ (a u k i j).order) (ca : ∀ k, Continuous (a · k))
    (sp : Submodule.span K (Set.range ρ) = ⊤) (M : Subgroup N) [M.Normal] {m : ℕ} (m0 : m ≠ 0) (o : ∀ g, g ^ m ∈ M) : Submodule.span K (ρ '' M) = ⊤ :=
  span_image_normal_eq_top_of_scalar_centralizer ρ sp M fun b hb => eq_zero_of_commute_of_trace_eq_zero ρ sp (commute_of_commute_on_normal_subgroup ρ a d0 ha ca M (fun φ _ k h => funext fun g =>
    (smul_eq_zero.1 ((map_pow (MonoidHom.mk' (M := _) (G := Multiplicative ℂ_[p]) φ h) g m).symm.trans (k _ (o g)) : m • φ g = 0)).resolve_left m0) b hb)
theorem l0_D {I A : Type} [Fintype I] [CommRing A] (w : I → MvPowerSeries I A) : ∃ D : Derivation A (MvPowerSeries I A) (MvPowerSeries I A), ∀ f, D f = ∑ j, w j * pderiv (R := A) j f :=
  ⟨∑ j, w j • pderiv (R := A) j, fun f => (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := A) (A := MvPowerSeries I A) (M := MvPowerSeries I A)) (fun j => w j • pderiv (R := A) j) _) f).trans (Finset.sum_apply _ _ _)⟩
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} (χ : O →* SurfacePowerSeriesRing p h)
def homologyClassCoord (y : O) (i : Fin h ⊕ Fin h) : ℤ_[p] := constantCoeff (pderiv (R := ℤ_[p]) i (χ y))
variable {χ} (hx : IsUniversalSurfaceCharacter x χ) (f1 : ∀ y, ∃ α, IsSurfaceFoxVector x χ y α ∧ ∑ i, α i * X i = χ y - 1)
include hx
omit [IsTopologicalGroup Q] in
theorem l0_mc (i) : Continuous (homologyClassCoord χ · i) := (WithPiTopology.continuous_constantCoeff _).comp ((continuous_mvPowerSeries_pderiv₂ i).comp hx.2.2.1)
omit [IsTopologicalGroup Q] in
theorem homologyClassCoord_generator (j i) : homologyClassCoord χ (x j) i = (1 : Matrix _ _ ℤ_[p]) j i := by
  simp [homologyClassCoord, hx.2.2.2, pderiv_X, Pi.single_apply, apply_ite constantCoeff, Matrix.one_apply, eq_comm]
include f1
omit hx [IsTopologicalGroup Q] in
theorem homologyClassCoord_mul (i u v) : homologyClassCoord χ (u * v) i = homologyClassCoord χ u i + homologyClassCoord χ v i := by simp [homologyClassCoord, r1_c1 f1, add_comm]
theorem l0_dχ (i y) : onePlusXMulPderiv i (χ y) = C (homologyClassCoord χ y i) * χ y := by
  have cχ := hx.2.2.1
  have iv : ∀ u, χ u * χ u⁻¹ = 1 := fun u => by rw [← map_mul, mul_inv_cancel, map_one]
  have := r1_add f1 C WithPiTopology.continuous_C (l := fun u => onePlusXMulPderiv i (χ u) * χ u⁻¹) (((continuous_onePlusXMulPderiv i).comp cχ).mul (cχ.comp continuous_inv)) (fun u v => by
    simp only [_root_.mul_inv_rev, map_mul, onePlusXMulPderiv_mul]
    linear_combination onePlusXMulPderiv i (χ v) * χ v⁻¹ * iv u + onePlusXMulPderiv i (χ u) * χ u⁻¹ * iv v) y
  have k j : onePlusXMulPderiv i (χ (x j)) * χ (x j)⁻¹ = if j = i then 1 else 0 := by
    split_ifs with e
    · rw [← iv (x j), hx.2.2.2, e]; simp [onePlusXMulPderiv]
    · simp [hx.2.2.2, onePlusXMulPderiv, pderiv_X_of_ne e]
  simp only [k, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  rw [homologyClassCoord]
  linear_combination χ y * this - onePlusXMulPderiv i (χ y) * iv y
theorem l0_dir (f4 : ∀ ψ : O →* SurfacePowerSeriesRing p h, Continuous ψ → (∀ y, constantCoeff (ψ y) = 1) → ∃! ev : SurfacePowerSeriesRing p h →+* _, Continuous ev ∧ ev.toMonoidHom.comp χ = ψ) (s : MulAut O) (cs : Continuous s)
    (hs : ∀ j i, (p : ℤ_[p]) ^ 2 ∣ homologyClassCoord χ (s (x j)) i - homologyClassCoord χ (x j) i) {σ : SurfacePowerSeriesRing p h →+* SurfacePowerSeriesRing p h} (cσ : Continuous σ) (eσ : ∀ y, σ (χ y) = χ (s y)) {γ} (hγ : σ γ = γ) (i) :
    ∑ j, C (homologyClassCoord χ (s (x j)) i - homologyClassCoord χ (x j) i) * onePlusXMulPderiv j γ = 0 := by
  let A : Matrix _ _ ℤ_[p] := of fun j => homologyClassCoord χ (s (x j))
  have it : ∀ n : ℕ, Continuous ⇑(s ^ n) ∧ Continuous ⇑(σ ^ n) ∧ (∀ y, (σ ^ n) (χ y) = χ ((s ^ n) y)) ∧ (σ ^ n) γ = γ ∧ ∀ j, (A ^ n) j = homologyClassCoord χ ((s ^ n) (x j)) := fun n => by
    induction n with
    | zero => exact ⟨continuous_id, continuous_id, fun _ => rfl, rfl, fun j => funext fun i => (homologyClassCoord_generator hx j i).symm⟩
    | succ n ih =>
      obtain ⟨a, b, c, d, e⟩ := ih
      rw [pow_succ s, pow_succ σ, pow_succ' A]
      refine ⟨a.comp cs, b.comp cσ, fun y => (congrArg _ (eσ y)).trans (c _), (congrArg _ hγ).trans d, fun j => funext fun i => Eq.symm ?_⟩
      refine (r1_add f1 (.id _) continuous_id (l := fun y => homologyClassCoord χ ((s ^ n) y) i) ((l0_mc hx i).comp a) (fun u v => by rw [map_mul, homologyClassCoord_mul f1]) (s (x j))).trans ?_
      simp only [mul_apply, e]
      rfl
  refine eq_zero_of_finiteOrderPoint_vanishing fun e ⟨ce, d, hd⟩ => ?_
  obtain ⟨τ, ⟨-, eτ⟩, -⟩ := f4 (χ ^ p ^ d) (hx.2.2.1.pow _) fun y => by simp [r1_c1 f1]
  replace eτ : ∀ y, τ (χ y) = χ y ^ p ^ d := DFunLike.congr_fun eτ
  have tr : ∀ y, e (χ y) ∈ Polynomial.nthRootsFinset (p ^ d) (1 : ℂ_[p]) := fun y => (Polynomial.mem_nthRootsFinset (pow_pos (Fact.out : p.Prime).pos d) 1).2 (by
    rw [← map_pow, ← eτ]
    exact kl_one f1 (e.comp τ) (fun i => by simpa [hx.2.2.2, hd] using congrArg e (eτ (x i))) y)
  have uq : ∀ u v : ℕ, (∀ i, e (χ ((s ^ u) (x i))) = e (χ ((s ^ v) (x i)))) → ∀ f, e ((σ ^ u) f) = e ((σ ^ v) f) := fun u v H =>
    DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := e.comp (σ ^ u)) (e' := e.comp (σ ^ v)) (ce.comp (it u).2.1) (ce.comp (it v).2.1) fun i => by
      have := H i
      rw [← (it u).2.2.1, ← (it v).2.2.1, hx.2.2.2, map_add, map_add, map_add, map_add, map_one, map_one (σ ^ v), add_right_inj] at this
      exact this)
  obtain ⟨u, v, l, H⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem (f := fun (n : ℕ) i => (⟨_, tr ((s ^ n) (x i))⟩ : Polynomial.nthRootsFinset (p ^ d) (1 : ℂ_[p]))) fun _ => Set.mem_univ _
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' l.le
  have k : ∀ f, e ((σ ^ w) f) = e f := uq w 0 fun i => by
    have := uq _ _ (fun i => congrArg Subtype.val (congrFun H i)) (χ ((s ^ u)⁻¹ (x i)))
    rw [(it _).2.2.1, (it _).2.2.1, pow_add, MulAut.mul_apply, MulAut.apply_inv_self] at this
    exact this.symm
  choose B hB using hs
  have := congrFun (l0_fix (fun j => e (onePlusXMulPderiv j γ)) w (by omega) A (of B) (Matrix.ext fun j i => by
    rw [Matrix.add_apply, ← homologyClassCoord_generator hx, Matrix.smul_apply, of_apply, smul_eq_mul, ← hB, add_sub_cancel]; rfl) (funext fun i => by
    have := congrArg e (onePlusXMulPderiv_chain_rule (it w).2.1 i (fun j => C ((A ^ w) j i)) (fun j => by rw [← hx.2.2.2, (it w).2.2.1, l0_dχ hx f1, (it w).2.2.2.2]) γ)
    rw [(it w).2.2.2.1] at this
    simp only [map_sum, map_mul, k, continuous_ringHom_apply_C ce] at this
    exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans this.symm)) i
  simp only [map_sum, map_mul, continuous_ringHom_apply_C ce, map_sub, sub_mul, Finset.sum_sub_distrib, homologyClassCoord_generator hx, Matrix.one_apply, apply_ite (zC p), map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact sub_eq_zero.2 ((Finset.sum_congr rfl fun j _ => mul_comm _ _).trans this)
end ProPGrothendieck.CurveTowers
