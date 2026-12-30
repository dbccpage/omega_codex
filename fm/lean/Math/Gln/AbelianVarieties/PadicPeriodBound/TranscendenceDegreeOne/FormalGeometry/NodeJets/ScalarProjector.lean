import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.NodeJets.InvariantSums

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc MumfordTateTateForms.LU
open MumfordTateTateForms (slotwiseTensorAction ee)
open MvPowerSeries (coeff)
variable {K₀ : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
variable [NumberField K] {A : Arith} {k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {z : Φ.T}
open Cx
namespace DegreeOnePointIndex
section
variable {R : Type} [Ring R] {a b p : R}
theorem pow_p (e : a * p = b * p) (h : Commute a b) (i : ℕ) : a ^ i * p = b ^ i * p := by
  induction i with
  | zero => rw [pow_zero, pow_zero]
  | succ i q => rw [pow_succ', mul_assoc, q, ← mul_assoc, (h.pow_right i).eq, mul_assoc, e, ← mul_assoc, pow_succ]
theorem idem {x : R} {c L : ℕ} (i : p * p = p) (h : Commute x p) (u : (x - c * p) ^ L = 0) : ((c : R) ^ L) ^ L - (c ^ L - x ^ L) ^ L = (c ^ L) ^ L * p := by
  have k : Commute (c : R) x := Nat.cast_commute _ _
  have k' : Commute x (c * p) := k.symm.mul_right h
  have a : x ^ L * (1 - p) = 0 := by
    rw [pow_p (b := x - c * p) (by rw [sub_mul, mul_assoc, mul_one_sub p, i, sub_self, mul_zero, sub_zero]) ((Commute.refl x).sub_right k'), u, zero_mul]
  have a' := pow_p (a := c ^ L - x ^ L) (b := c ^ L) (p := 1 - p) (by rw [sub_mul, a, sub_zero]) ((Nat.cast_commute c _).pow_left L).symm L
  have b : (c - x) ^ L * p = 0 := by
    rw [pow_p (b := -(x - c * p)) (by rw [neg_sub, sub_mul, sub_mul, mul_assoc, i]) ((Nat.cast_commute c _).sub_left ((Commute.refl x).sub_right k').neg_right), neg_pow, u]; simp
  have b' : (c ^ L - x ^ L) ^ L * p = 0 := by
    rw [← k.geom_sum₂_mul, Commute.mul_pow (k.geom_sum₂_mul L |>.trans (k.mul_geom_sum₂ L).symm), mul_assoc, b, mul_zero]
  rw [mul_one_sub, mul_one_sub, b', sub_zero] at a'
  rw [a', sub_sub_cancel]
end
theorem mat_pow {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] {I : Ideal R} {t : Matrix ι ι R} (h : ∀ y x, t y x ∈ I) (i : ℕ) : ∀ y x, (t ^ i) y x ∈ I ^ i := by
  induction i with
  | zero => simp
  | succ i q => exact fun y x => by rw [pow_succ, pow_succ, Matrix.mul_apply]; exact sum_mem fun _ _ => Ideal.mul_mem_mul (q _ _) (h _ _)
abbrev κ₀ : PS n K →+* ℂ := MvPowerSeries.constantCoeff.comp toC
theorem van_of (V : NodeJetVanishing) {ι : Type} [Fintype ι] [DecidableEq ι] {x p : Matrix ι ι (PS n K)} {c : ℕ} (i : p * p = p) (h : Commute x p) (e : x.map κ₀ = (c • p).map κ₀) (M : ℕ) :
    ∃ L, ∀ y y', Van M ((((c : Matrix ι ι (PS n K)) ^ L) ^ L - (c ^ L - x ^ L) ^ L - c ^ (L * L) • p) y y') := by
  let I : ℕ → Ideal (PS n K) := fun L => .span (Set.range fun i => .X i ^ L)
  obtain ⟨L, hL⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := I 1) (J := I M) (Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩; exact ⟨M, Ideal.subset_span ⟨i, by simp⟩⟩)) (Submodule.fg_span (Set.finite_range _))
  let π := (Ideal.Quotient.mk (I M)).mapMatrix (m := ι)
  have := idem (x := π x) (p := π p) (c := c) (L := L) (by rw [← map_mul, i]) (h.map π) (by
    rw [← map_natCast π, ← map_mul, ← map_sub, ← map_pow]
    refine Matrix.ext fun y y' => Ideal.Quotient.eq_zero_iff_mem.2 (hL (mat_pow (fun y y' => (V n 1 K _).1.1 fun β b => ?_) L y y'))
    obtain rfl : β = 0 := Finsupp.ext fun i => Nat.lt_one_iff.1 (b i)
    rw [← nsmul_eq_mul, Matrix.sub_apply, map_sub]
    exact sub_eq_zero.2 ((algebraMap K ℂ).injective (congrFun₂ e y y')))
  refine ⟨L, fun y y' => (V n M K _).1.2 (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun₂ (show π _ = 0 from ?_) y y'))⟩
  simp only [map_sub, map_pow, map_natCast, this, nsmul_eq_mul, map_mul, pow_mul, Nat.cast_pow, sub_self]

variable {w : ℕ → Ax → PS n K} (D : JetsOnAllBranches c z w) (𝒩 : NodeJetData Φ K z)
def mu (j : ℕ) : RegK Φ K →+* Matrix (c.β.ι j) (c.β.ι j) (PS n K) := ((D.M j).comp (c.embedIntoCoverHom j)).comp (Subring.inclusion (c.X j).le)
theorem map_inj {ι κ : Type} {t t' : Matrix ι κ (PS n K)} (e : t.map toC = t'.map toC) : t = t' := Matrix.map_injective toC_inj e
theorem T_reg (j σ) (f : RegK Φ K) : D.T j σ (c.embedIntoCoverHom j (Subring.inclusion (c.X j).le f)) = toC (𝒩.s f) := by
  rw [← em_eq, D.T_em, sr, ((c.X j).fixed _).2 f.2 _ (c.eG j σ).2, 𝒩.s_eq]; rfl
theorem mu_s (j f) : mu D j f * D.s' j = 𝒩.s f • D.s' j := by
  have : D.Λ j (c.embedIntoCoverHom j (Subring.inclusion (c.X j).le f)) = 𝒩.s f • 1 := map_inj ((D.unit j).mul_left_cancel (by
    rw [D.sheet]; simp only [T_reg D 𝒩]
    rw [smul_one_eq_diagonal, diagonal_map (map_zero _), ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]))
  exact ((D.ss j).2 _).2.symm.trans (by rw [this, Matrix.mul_smul, Matrix.mul_one])
def ScalarActingFunctions : Subring (RegK Φ K) := ⨅ j, (mu D j).eqLocus ((algebraMap _ _).comp 𝒩.s)
theorem mem_sc {f} : f ∈ ScalarActingFunctions D 𝒩 ↔ ∀ j, mu D j f = 𝒩.s f • 1 := by simp [ScalarActingFunctions, Subring.mem_iInf, Algebra.algebraMap_eq_smul_one]
theorem sc_pol {f : RegK Φ K} {q : MvPolynomial (Fin n) K} (h : ∀ τ : Φ.T, f.1 τ = MvPolynomial.aeval (Φ.y τ) q) : f ∈ ScalarActingFunctions D 𝒩 := (mem_sc D 𝒩).2 fun j => by
  have e : c.embedIntoCoverHom j (Subring.inclusion (c.X j).le f) = c.cov.y j (c.rn q) := c.iso_pol j h
  have := T_reg D 𝒩 j (Classical.arbitrary _) f
  rw [e, D.T_y] at this
  exact (congrArg (D.M j) e).trans (by rw [D.M_y, toC_inj this])
theorem sc_inv {f f' : RegK Φ K} (h : f ∈ ScalarActingFunctions D 𝒩) (e : f * f' = 1) : f' ∈ ScalarActingFunctions D 𝒩 := (mem_sc D 𝒩).2 fun j => by
  have := congrArg (mu D j) e
  rw [map_mul, (mem_sc D 𝒩).1 h, map_one, smul_one_mul] at this
  rw [← this, smul_smul, ← map_mul, mul_comm f', e, map_one, one_smul]
theorem sc_Pol {f} (h : f ∈ Pol Φ K) : ⟨f, pol_le h⟩ ∈ ScalarActingFunctions D 𝒩 := (mem_map_sub _).1 (pol_ind (A := (ScalarActingFunctions D 𝒩).map (Subring.subtype _))
  (fun r m => ⟨⟨_, pol_le (cst_pol m)⟩, sc_pol D 𝒩 (q := .C ⟨r, (mem_localizedIntegers_one_iff.1 m).1⟩) fun _ => by rw [MvPolynomial.aeval_C]; rfl, rfl⟩)
  (fun i => ⟨⟨_, pol_le (coordinate_mem_polynomialSubring i)⟩, sc_pol D 𝒩 (q := .X i) fun _ => by rw [MvPolynomial.aeval_X]; rfl, rfl⟩) h)
abbrev aR (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ) [NumberField K] : RegK Φ K := ⟨rawAuxFunction Φ, rawAuxFunction_mem_regular⟩
theorem coords (f : RegK Φ K) : ∃ ρ : Fin c.d₀ → RegK Φ K, (∀ r, ρ r ∈ ScalarActingFunctions D 𝒩) ∧ f = ∑ r, ρ r * aR Φ K ^ (r : ℕ) := by
  obtain ⟨C₁, C, h⟩ := c.base
  obtain ⟨s, hs⟩ := sz_int c.st ((c.X 0).int _ ((c.X 0).le f.2))
  obtain ⟨P, e, b⟩ := h 0 s _ f.2 (hs _ _ ((c.X 0).le f.2))
  have m : ∀ r, (fun τ : Φ.T => MvPolynomial.aeval (Φ.y τ) (P r)) ∈ Pol Φ K := fun r => by
    have : ∑ d ∈ (P r).support, cst Φ ((P r).coeff d) * ∏ i, yy Φ i ^ d i ∈ Pol Φ K := sum_mem fun d _ =>
      mul_mem (cst_pol (mem_localizedIntegers_one_iff.2 ⟨Subtype.prop _, ((b r).2 d).1⟩)) (prod_mem fun i _ => pow_mem (coordinate_mem_polynomialSubring i) _)
    convert this using 2 with τ
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_apply]
    exact Finset.sum_congr rfl fun d _ => by rw [Pi.mul_apply, Finset.prod_apply]; rfl
  refine ⟨fun r => ⟨_, inv_mem_regularFunctions⟩ ^ (s + C₁) * ⟨_, pol_le (m r)⟩, fun r => mul_mem (pow_mem (sc_inv D 𝒩 (sc_Pol D 𝒩 (bd_mem c.st)) (bd_unit c.st)) _) (sc_Pol D 𝒩 (m r)), Subtype.ext (funext fun τ => ?_)⟩
  have := e τ
  simp only [Pi.mul_apply, Pi.pow_apply] at this
  simp [mul_assoc, ← Finset.mul_sum, ← this, bd_ne c.std.2.1 τ]
open Polynomial in
theorem proj : ∃ (d : ℕ) (q f : ℕ → RegK Φ K), ∑ i ∈ Finset.range d, q i * f i = 1 ∧ ∀ j e, e = ∑ i ∈ Finset.range d, 𝒩.s (q i) • mu D j (f i) →
    e * mu D j (aR Φ K) = 𝒩.s (aR Φ K) • e := by
  obtain ⟨k, C, A, u, -, r₀, r₁⟩ := a_root c.st
  let a' : RegK Φ K := ⟨_, pow_mul_mem_regularRing k⟩
  let i : Pol Φ K →+* RegK Φ K := Subring.inclusion pol_le
  have ev : ∀ B : (Pol Φ K)[X], ((B.map i).eval a').1 = aeval a'.1 B := fun B => by
    rw [eval_map]; exact hom_eval₂ B i (Subring.subtype _) a'
  obtain ⟨Q, hQ⟩ : Polynomial.X - Polynomial.C a' ∣ A.map i := dvd_iff_isRoot.2 (Subtype.ext ((ev A).trans r₀))
  have e₁ : (u.map i).eval a' * Q.eval a' = ⟨_, pol_le (bd_mem c.st)⟩ ^ C := Subtype.ext (by
    have : Q.eval a' = (A.derivative.map i).eval a' := by rw [← derivative_map, hQ]; simp
    rw [this, ← eval_mul, ← Polynomial.map_mul, ev]; exact r₁)
  refine ⟨Q.natDegree + 1, fun t => ⟨_, inv_mem_regularFunctions⟩ ^ C * (u.map i).eval a' * Q.coeff t, (a' ^ ·), ?_, fun j e he => ?_⟩
  · simp only [mul_assoc, ← Finset.mul_sum, ← eval_eq_sum_range]
    rw [e₁, ← mul_pow, mul_comm (G := RegK Φ K), bd_unit c.st, one_pow]
  have z₀ : aeval (mu D j a') ((A.map i).map 𝒩.s) = 0 := by
    rw [aeval_def, eval₂_map, eval₂_map, show ((algebraMap _ _).comp 𝒩.s).comp i = (mu D j).comp i from RingHom.ext fun x =>
      (Subring.mem_iInf.1 (sc_Pol D 𝒩 x.2) j).symm, ← hom_eval₂, ← eval_map, hQ]; simp
  have e₂ : e = 𝒩.s (⟨_, inv_mem_regularFunctions⟩ ^ C * (u.map i).eval a') • aeval (mu D j a') (Q.map 𝒩.s) := by
    rw [he, aeval_eq_sum_range' (natDegree_map_le.trans_lt (Nat.lt_succ_self _)), Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [coeff_map, smul_smul, ← map_mul, map_pow]
  rw [hQ, mul_comm _ Q, Polynomial.map_mul, map_mul, Polynomial.map_sub, map_X, map_C, map_sub, aeval_X, aeval_C, mul_sub, sub_eq_zero, Algebra.algebraMap_eq_smul_one, mul_smul_one] at z₀
  have e₃ : aR Φ K = ⟨_, bi_mem⟩ ^ k * a' := Subtype.ext (MumfordTateTateForms.LG.a_eq c.std.2.1 k)
  have e₄ := (mem_sc D 𝒩).1 (pow_mem (sc_pol D 𝒩 (f := ⟨_, bi_mem⟩) (q := .C (Φ.b : K)⁻¹) fun _ => by simp [constFunction_apply_point]) k) j
  rw [e₃, map_mul, e₄, e₂, smul_one_mul, Matrix.smul_mul, Matrix.mul_smul, z₀, map_mul 𝒩.s _ a', ← smul_smul, smul_comm, smul_comm _ (𝒩.s a')]
end DegreeOnePointIndex

end TranscendenceDegreeOne.E
