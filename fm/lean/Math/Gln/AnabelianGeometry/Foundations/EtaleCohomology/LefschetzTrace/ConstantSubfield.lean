import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LefschetzTrace.ConjugationPowers
import Gln.AnabelianGeometry.Foundations.Valuations.ValuationSubrings.ExistsOver

noncomputable section
namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

section PlA

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem kSet_mem (u : ValuationSubring (HE.Cl K)) {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) : c ∈ u := by
  obtain ⟨N, hN, e⟩ := hc
  by_cases h0 : c = 0
  · rw [h0]; exact u.zero_mem
  rcases u.mem_or_inv_mem c with h | h
  · exact h
  have hp2 : 2 ≤ p ^ N := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  have hM : c ^ (p ^ N - 2 + 1) * c = 1 * c := by
    rw [← pow_succ, show p ^ N - 2 + 1 + 1 = p ^ N by omega, e, one_mul]
  have h1 : c ^ (p ^ N - 2 + 1) = 1 := mul_right_cancel₀ h0 hM
  have h2 : c ^ (p ^ N - 2) = c⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h1)
  have : c = c⁻¹ ^ (p ^ N - 2) := by rw [inv_pow, h2, inv_inv]
  rw [this]; exact u.pow_mem h _

theorem map_mem_constants (g : HE.GK K) {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) : g c ∈ HE.kSet (K := K) p := by
  obtain ⟨N, hN, e⟩ := hc; exact ⟨N, hN, by rw [← map_pow, e]⟩

theorem symm_map_mem_constants (g : HE.GK K) {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) : g.symm c ∈ HE.kSet (K := K) p :=
  map_mem_constants g.symm hc

theorem frobenius_apply_constant_eq_pow {g : HE.GK K} {w : ValuationSubring (HE.Cl K)} {N : ℕ} (hF : HE.Fr p g w N)
    {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) : g c = c ^ p ^ N := by
  have hd : g c - c ^ p ^ N ∈ HE.kSet (K := K) p := by
    obtain ⟨M, hM, e⟩ := hc
    refine ⟨M, hM, ?_⟩
    rw [sub_pow_char_pow, ← map_pow, e, ← pow_mul, mul_comm, pow_mul, e]
  by_contra hne
  have hne' : g c - c ^ p ^ N ≠ 0 := sub_ne_zero.2 hne
  have hlt := hF.2.2 c (kSet_mem w hc)
  have hinv : (g c - c ^ p ^ N)⁻¹ ∈ w := by
    refine kSet_mem w ?_
    obtain ⟨M, hM, e⟩ := hd; exact ⟨M, hM, by rw [inv_pow, e]⟩
  have h1 := (w.valuation_le_one_iff _).2 hinv
  rw [map_inv₀] at h1
  have h2 : w.valuation (g c - c ^ p ^ N) ≠ 0 := by simpa using hne'
  have : (1 : _) ≤ w.valuation (g c - c ^ p ^ N) := by
    rw [← inv_le_one₀ (zero_lt_iff.2 h2)] ; exact h1
  exact absurd hlt (not_lt.2 this)

theorem comap_ne_top_of_ne_top {X : Cv K} {w : ValuationSubring (HE.Cl K)} (hw : w ≠ ⊤) :
    w.comap (algebraMap X.F (HE.Cl K)) ≠ ⊤ := by
  intro htop
  apply hw
  rw [eq_top_iff]
  intro z _
  have hzK : IsIntegral K z := Algebra.IsIntegral.isIntegral z
  obtain ⟨f, hf, hfz⟩ := hzK
  have hmem : ∀ a : K, algebraMap K (HE.Cl K) a ∈ w := fun a => by
    have : (algebraMap X.F (HE.Cl K) (algebraMap K X.F a)) ∈ w := by
      rw [← ValuationSubring.mem_comap, htop]; trivial
    simpa using this
  let φ : K →+* w := (algebraMap K (HE.Cl K)).codRestrict w hmem
  have hint : IsIntegral w z := ⟨f.map φ, hf.map φ, by
    rw [Polynomial.eval₂_map]
    rw [show (algebraMap w (HE.Cl K)).comp φ = algebraMap K (HE.Cl K) from RingHom.ext fun a => rfl]
    exact hfz⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]; exact y.2

end PlA

section PlB

variable {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] {X : Cv K}
  {L : Type} [Field L] [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)]
  {S : Set (HPlace (kF (K := K) p) L)} {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)}

theorem pow_pow_mul_eq_self_of_fixed {x : HE.Cl K} {N : ℕ} (e : x ^ p ^ N = x) (k : ℕ) : x ^ p ^ (N * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, e]

def constantSubfield : Subfield (HE.Cl K) where
  carrier := HE.kSet (K := K) p
  mul_mem' := by
    rintro x y ⟨N, hN, ex⟩ ⟨M, hM, ey⟩
    refine ⟨N * M, Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩
    rw [mul_pow, pow_pow_mul_eq_self_of_fixed ex, mul_comm N M, pow_pow_mul_eq_self_of_fixed ey]
  one_mem' := ⟨1, le_refl _, one_pow _⟩
  add_mem' := by
    rintro x y ⟨N, hN, ex⟩ ⟨M, hM, ey⟩
    refine ⟨N * M, Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩
    rw [add_pow_char_pow, pow_pow_mul_eq_self_of_fixed ex, mul_comm N M, pow_pow_mul_eq_self_of_fixed ey]
  zero_mem' := ⟨1, le_refl _, by rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]⟩
  neg_mem' := by
    rintro x ⟨N, hN, ex⟩
    refine ⟨N, hN, ?_⟩
    rw [← zero_sub, sub_pow_char_pow, ex, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  inv_mem' := by
    rintro x ⟨N, hN, ex⟩
    exact ⟨N, hN, by rw [inv_pow, ex]⟩

theorem constantField_mem_valuationSubring (u : ValuationSubring (HE.Cl K)) (c : kF (K := K) p) : (c : HE.Cl K) ∈ u := by
  have : kF (K := K) p ≤ constantSubfield (K := K) (p := p) := Subfield.closure_le.2 fun x hx => hx
  exact kSet_mem u (this c.2)

theorem exists_algebraMap_eq_of_functionField (h : GeometricFunctionFieldClauses p l X L S rs) (y : X.F) : ∃ a : L, algebraMap L (HE.Cl K) a = (y : HE.Cl K) := by
  have : (y : HE.Cl K) ∈ (algebraMap L (HE.Cl K)).fieldRange := by
    rw [h.2.1]; exact Subfield.subset_closure (Or.inl y.2)
  exact this

def placeUnderClosure (h : GeometricFunctionFieldClauses p l X L S rs) (w : ValuationSubring (HE.Cl K))
    (hv : w.comap (algebraMap X.F (HE.Cl K)) ≠ ⊤) : HPlace (kF (K := K) p) L :=
  ⟨w.comap (algebraMap L (HE.Cl K)), fun c => by
      rw [ValuationSubring.mem_comap, h.1]; exact constantField_mem_valuationSubring w c,
    fun htop => hv (by
      rw [eq_top_iff]; intro y _
      obtain ⟨a, ha⟩ := exists_algebraMap_eq_of_functionField h y
      have : a ∈ w.comap (algebraMap L (HE.Cl K)) := by rw [htop]; trivial
      rw [ValuationSubring.mem_comap] at this ⊢
      change (y : HE.Cl K) ∈ w
      rw [← ha]; exact this)⟩

def towerPlaceUnderClosure (h : GeometricFunctionFieldClauses p l X L S rs) (w : ValuationSubring (HE.Cl K))
    (hv : w.comap (algebraMap X.F (HE.Cl K)) ≠ ⊤) : towerPlace (kF (K := K) p) L (HE.Cl K) l S :=
  ⟨w.comap (algebraMap (twT (kF (K := K) p) L (HE.Cl K) l S) (HE.Cl K)),
    fun htop => hv (by
      rw [eq_top_iff]; intro y _
      obtain ⟨a, ha⟩ := exists_algebraMap_eq_of_functionField h y
      have : algebraMap L (twT (kF (K := K) p) L (HE.Cl K) l S) a ∈
          w.comap (algebraMap (twT (kF (K := K) p) L (HE.Cl K) l S) (HE.Cl K)) := by rw [htop]; trivial
      rw [ValuationSubring.mem_comap] at this ⊢
      change algebraMap L (HE.Cl K) a ∈ w at this
      rw [ha] at this; exact this),
    fun c => by
      rw [ValuationSubring.mem_comap]
      change algebraMap L (HE.Cl K) (algebraMap (kF (K := K) p) L c) ∈ w
      rw [h.1]; exact constantField_mem_valuationSubring w c⟩

theorem towerPlaceUnderClosure_lies_placeUnderClosure (h : GeometricFunctionFieldClauses p l X L S rs) (w : ValuationSubring (HE.Cl K))
    (hv : w.comap (algebraMap X.F (HE.Cl K)) ≠ ⊤) : CurveTraceFormula.lies (towerPlaceUnderClosure h w hv) (placeUnderClosure h w hv) := by
  ext a
  simp only [CurveTraceFormula.lies, towerPlaceUnderClosure, placeUnderClosure, ValuationSubring.mem_comap]
  rfl

theorem towerPlace_phFix (ph : twT (kF (K := K) p) L (HE.Cl K) l S ≃+* twT (kF (K := K) p) L (HE.Cl K) l S)
    (σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) (Wt : towerPlace (kF (K := K) p) L (HE.Cl K) l S)
    (x : HPlace (kF (K := K) p) L) (hl : CurveTraceFormula.lies Wt x) (hk : CurveTraceFormula.keeps ph σ Wt) : CurveTraceFormula.phFix ph x := by
  intro a b hab
  have e1 : ∀ c : L, c ∈ x.1 ↔ algebraMap L _ c ∈ Wt.1 := fun c => by
    rw [← hl, ValuationSubring.mem_comap]
  rw [e1, e1, ← hk, hab, AlgEquiv.commutes]

theorem comap_curveField_eq_of_comap_eq (h : GeometricFunctionFieldClauses p l X L S rs) {w w' : ValuationSubring (HE.Cl K)}
    (e : w.comap (algebraMap L (HE.Cl K)) = w'.comap (algebraMap L (HE.Cl K))) :
    w.comap (algebraMap X.F (HE.Cl K)) = w'.comap (algebraMap X.F (HE.Cl K)) := by
  ext y
  obtain ⟨a, ha⟩ := exists_algebraMap_eq_of_functionField h y
  have := congrArg (fun V : ValuationSubring L => a ∈ V) e
  simp only [ValuationSubring.mem_comap, ha] at this
  simp only [ValuationSubring.mem_comap]
  change (y : HE.Cl K) ∈ w ↔ (y : HE.Cl K) ∈ w'
  exact Iff.of_eq this

end PlB

end AffineCurveCorrespondences
end G
end PadicSections
