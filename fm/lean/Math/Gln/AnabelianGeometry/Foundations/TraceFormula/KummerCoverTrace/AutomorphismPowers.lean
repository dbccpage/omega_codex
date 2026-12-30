import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.KummerCoverTrace.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.ConormPrincipal

noncomputable section

namespace PadicSections
namespace G
namespace ConstantPreservingAutPower

open PadicSections.B Polynomial ConstantCompositumField GeometricGaloisGroup PlaceBelowKummerCover

section Pow

variable {Om F : Type} [Field Om] [Field F] [Algebra Om F]

def KAutPower (s : ConstantPreservingAut₃ Om F) : ℕ → ConstantPreservingAut₃ Om F
  | 0 => PadicSections.V.CPDesc_id
  | m + 1 => PadicSections.V.CPDesc_comp s (KAutPower s m)

theorem kAutPower_apply (s : ConstantPreservingAut₃ Om F) (m : ℕ) (z : F) :
    (KAutPower s m).σ z = (⇑s.σ)^[m] z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change s.σ ((KAutPower s m).σ z) = _
    rw [ih]

theorem hPlace_push_kAutPower_eq_iterate (s : ConstantPreservingAut₃ Om F) (m : ℕ) (W : HPlace Om F) :
    HPlace.push (KAutPower s m) W = (HPlace.push s)^[m] W := by
  induction m with
  | zero => exact PadicSections.V.CPDesc_push_id W
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact ConstantDivisorClasses.place_push_comp s _ _ (fun z => rfl) W

theorem kAutPower_const (s : ConstantPreservingAut₃ Om F) (Q : ℕ)
    (hs : ∀ a : Om, s.σ (algebraMap Om F a) = algebraMap Om F a ^ Q) (m : ℕ) (a : Om) :
    (KAutPower s m).σ (algebraMap Om F a) = algebraMap Om F a ^ (Q ^ m) := by
  induction m with
  | zero => simp; rfl
  | succ m ih =>
    change s.σ ((KAutPower s m).σ (algebraMap Om F a)) = _
    rw [ih, ← map_pow, hs, ← map_pow, ← map_pow, ← pow_mul, pow_succ]

theorem finite_orbit_of_eq_iterate (r t : ConstantPreservingAut₃ Om F) (m : ℕ) (h : ∀ z, r.σ z = (⇑t.σ)^[m] z)
    (ht : ∀ x : F, {w | ∃ j : ℕ, (⇑t.σ)^[j] x = w}.Finite) (x : F) :
    {w | ∃ j : ℕ, (⇑r.σ)^[j] x = w}.Finite := by
  apply (ht x).subset
  rintro w ⟨j, rfl⟩
  refine ⟨m * j, ?_⟩
  have e : (⇑r.σ) = (⇑t.σ)^[m] := funext h
  rw [e, ← Function.iterate_mul]

end Pow

variable {kk K L1 : Type} [Field kk] [Field K] [Algebra kk K] [Field L1]
  [Algebra (AlgebraicClosure kk) L1]

omit [Algebra kk K] in
theorem kAutPower_ι (ι : K →+* L1) (s : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (hs : ∀ x, s.σ (ι x) = ι x)
    (m : ℕ) (x : K) : (KAutPower s m).σ (ι x) = ι x := by
  rw [kAutPower_apply]
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, hs]

theorem constantPreservingAutPower_dn_pow (ι : K →+* L1)
    (hι : ∀ a : kk, ι (algebraMap kk K a) = algebraMap _ L1 (algebraMap kk (AlgebraicClosure kk) a))
    (hfd : FiniteDimensional (ConstantFieldCompositum (kk := kk) ι) L1)
    (s : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (hs : ∀ x, s.σ (ι x) = ι x) (m : ℕ)
    (W : HPlace (AlgebraicClosure kk) L1) :
    PlaceBelowCompositum ι hfd (HPlace.push (KAutPower s m) W) =
      (HPlace.push (ConstantCompositumRestrict ι hι s hs))^[m] (PlaceBelowCompositum ι hfd W) := by
  induction m with
  | zero => rw [hPlace_push_kAutPower_eq_iterate]; rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← ih,
      ConstantDivisorClasses.place_push_comp s (KAutPower s m) (KAutPower s (m + 1)) (fun z => rfl) W,
      placeBelowCompositum_push ι hι hfd s hs]

theorem chL_pow (ι : K →+* L1) (y : L1) (b : K) (hb : b ≠ 0) (d : ℕ) (hd : 1 ≤ d)
    (hy : y ^ d = ι b) (hF : B.IsFunField (AlgebraicClosure kk) L1)
    (s : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (hs : ∀ x, s.σ (ι x) = ι x) (Q : ℕ)
    (hsQ : ∀ a : AlgebraicClosure kk, s.σ (algebraMap _ L1 a) = algebraMap _ L1 a ^ Q)
    (hdQ : ∀ a : AlgebraicClosure kk, a ^ d = 1 → a ^ Q = a) (m : ℕ) :
    LFunctionModPrime.chL y (KAutPower s m) = LFunctionModPrime.chL y s ^ m := by
  have hy0 : y ≠ 0 := by
    intro h; rw [h, zero_pow (by omega)] at hy
    exact hb ((map_eq_zero ι).1 hy.symm)
  induction m with
  | zero =>
    rw [pow_zero]
    exact chL_eq_of_algebraMap_mul_eq y hy0 _ 1 (by rw [map_one, one_mul]; rfl)
  | succ m ih =>
    change LFunctionModPrime.chL y (PadicSections.V.CPDesc_comp s (KAutPower s m)) = _
    rw [chL_comp ι y b hb d hd hy hF s (KAutPower s m) hs (kAutPower_ι ι s hs m) Q hsQ hdQ,
      ih, pow_succ']

end ConstantPreservingAutPower
end G
end PadicSections

namespace PadicSections
namespace G
namespace ConstantPreservingAutPower

open PadicSections.B Polynomial ConstantCompositumField GeometricGaloisGroup PlaceBelowKummerCover

variable {kk K L1 : Type} [Field kk] [Field K] [Algebra kk K] [Field L1]
  [Algebra (AlgebraicClosure kk) L1]

theorem constantPreservingAutPower_orb (ι : K →+* L1)
    (hι : ∀ a : kk, ι (algebraMap kk K a) = algebraMap _ L1 (algebraMap kk (AlgebraicClosure kk) a))
    (y : L1) (b : K) (hb : b ≠ 0) (d : ℕ) (hd : 1 ≤ d)
    (hy : y ^ d = ι b) (hF : B.IsFunField (AlgebraicClosure kk) L1)
    (hgen : Algebra.adjoin (AlgebraicClosure kk) (Set.range ι ∪ {y}) = ⊤)
    (τ : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (hτ : ∀ x, τ.σ (ι x) = ι x)
    (hres : ∀ z : ConstantFieldCompositum (kk := kk) ι,
      {w | ∃ j : ℕ, (⇑(ConstantCompositumRestrict ι hι τ hτ).σ)^[j] z = w}.Finite) (x : L1) :
    {w | ∃ j : ℕ, (⇑τ.σ)^[j] x = w}.Finite := by
  classical
  have hx : x ∈ Algebra.adjoin (ConstantFieldCompositum (kk := kk) ι) {y} := by
    have := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (isIntegral_root_over_constantCompositum (kk := kk) ι y b d hd hy).isAlgebraic
    rw [← this, adjoin_root_eq_top_over_constantCompositum (kk := kk) ι y hgen, IntermediateField.top_toSubalgebra]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨P, rfl⟩ := hx
  set r := ConstantCompositumRestrict ι hι τ hτ with hr
  have hiter : ∀ (j : ℕ) (z : ConstantFieldCompositum (kk := kk) ι), (⇑τ.σ)^[j] (z : L1) = (((⇑r.σ)^[j] z : _) : L1) := by
    intro j
    induction j with
    | zero => intro z; rfl
    | succ j ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      rfl
  set n := P.natDegree
  let Fm : (Fin (n + 1) → ConstantFieldCompositum (kk := kk) ι) × AlgebraicClosure kk → L1 := fun q =>
    ∑ i : Fin (n + 1), algebraMap (ConstantFieldCompositum (kk := kk) ι) L1 (q.1 i) *
      (algebraMap (AlgebraicClosure kk) L1 q.2 * y) ^ (i : ℕ)
  have hroots : {c : AlgebraicClosure kk | c ^ d = 1}.Finite := by
    apply ((nthRoots d (1 : AlgebraicClosure kk)).toFinset.finite_toSet).subset
    intro c hc
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    exact (mem_nthRoots (by omega)).2 hc
  have hT : ((Set.univ.pi fun i : Fin (n + 1) => {w | ∃ j : ℕ, (⇑r.σ)^[j] (P.coeff i) = w}) ×ˢ
      {c : AlgebraicClosure kk | c ^ d = 1}).Finite :=
    (Set.Finite.pi (fun i => hres _)).prod hroots
  apply (hT.image Fm).subset
  rintro w ⟨j, rfl⟩
  obtain ⟨hc1, hc2⟩ := chL_mul_eq_and_pow_eq_one ι y b hb d hd hy hF (KAutPower τ j) (kAutPower_ι ι τ hτ j)
  refine ⟨(fun i => (⇑r.σ)^[j] (P.coeff i), LFunctionModPrime.chL y (KAutPower τ j)),
    ⟨fun i _ => ⟨j, rfl⟩, hc2⟩, ?_⟩
  simp only [Fm]
  change _ = (⇑τ.σ)^[j] (aeval y P)
  rw [← kAutPower_apply, aeval_eq_sum_range, map_sum, ← Finset.sum_range (fun i =>
    algebraMap (ConstantFieldCompositum (kk := kk) ι) L1 ((⇑r.σ)^[j] (P.coeff i)) *
      (algebraMap (AlgebraicClosure kk) L1 (LFunctionModPrime.chL y (KAutPower τ j)) * y) ^ i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow, ← hc1, kAutPower_apply]
  congr 1
  exact (hiter j (P.coeff i)).symm

end ConstantPreservingAutPower
end G
end PadicSections
