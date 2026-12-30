import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RootRatios.InertCongruence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RootRatios.LagrangeInterpolation
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial ArtinGalois.ReciprocityTheoremAssembly
noncomputable section
namespace ArtinGaloisProofs.r15_1a
section
variable {p : ℕ} [Fact p.Prime] {𝓦 : FamilySystem p} (𝔰 : CyclicExtensionSetting 𝓦)

theorem main (hAlg : Alg) (hR113 : SplitFrobeniusRootsExist) (hL : 𝓦.Laws) (hCong : 𝓦.Cong) (hEq : 𝔰.CharPolyConjugationIdentity) (hTr : 𝔰.Trace)
    (hMu : 𝔰.Mult) (hDown : 𝔰.Down) : 𝔰.One := by
  intro w g α β l x hw hg hR hx hin P t hPm ht hPt hF ix
  obtain ⟨a0, ha0, hpa0⟩ := step1 𝔰 hAlg hR113 hL hCong hEq hw hg hR hx hin
  have hcz := charZeroK 𝔰 hAlg
  let af : Fin (p + 1) → Hat 𝔰.a'.P :=
    Fin.cons a0 (fun b : Fin p => toHat _ (((𝓦.Y 𝔰.i' 𝔰.k).H 𝔰.z).coeff (b + 1)))
  have hfix : ∀ l, 𝔰.γh (af l) = af l := by
    intro l
    refine Fin.cases ?_ (fun b => ?_) l
    · exact ha0
    · simp only [af, Fin.cons_succ]
      rw [𝔰.hγ.2]
      exact congrArg _ (heckeCoeff_fixed_by_automorphism 𝔰 hL _)
  obtain ⟨hfin, hy0, htr⟩ := hTr
  obtain ⟨hu0, eM, heM⟩ := hMu
  set t' := toHat 𝔰.a'.P ((𝓦.Y 𝔰.i' 𝔰.k).op t) with ht'
  choose s hs using fun c : ℕ => htr (p + 1) af hfix (eM * t' ^ c) ix
  set Fs := hfin.toFinset with hFs
  set W := fun y : Hat 𝔰.a'.P →+* 𝔰.Φ.𝕂 => 𝔰.Φ.wedge (fun l => y (af l)) ix with hW
  set cc := fun y : Hat 𝔰.a'.P →+* 𝔰.Φ.𝕂 => y eM with hcc
  set v := fun y : Hat 𝔰.a'.P →+* 𝔰.Φ.𝕂 => y t' with hv
  have hs' : ∀ c, ∑ y ∈ Fs, cc y * v y ^ c * W y = ((p : 𝔰.Φ.𝕂) ^ 𝔰.n) ^ (p + 1) * 𝔰.Φ.e (𝔰.Φ.σ (s c)) := by
    intro c
    rw [← hs c, finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [cc, v, W, map_mul, map_pow]

  set tY := (𝓦.Y 𝔰.i 𝔰.k).op t with htY
  set PT := P.map (algebraMap (WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i)) (𝓦.Y 𝔰.i 𝔰.k).T) with hPT
  have hroot : PT.IsRoot tY := by
    rw [Polynomial.IsRoot, hPT, eval_map, ← aeval_def]; exact hPt
  set Q := PT /ₘ (X - C tY) with hQdef
  have hQ : (X - C tY) * Q = PT := mul_divByMonic_eq_iff_isRoot.2 hroot
  have hQd : Q.eval tY = aeval tY (derivative P) := by
    have h1 := congrArg (fun q => (derivative q).eval tY) hQ
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at h1
    rw [h1, hPT, derivative_map, eval_map, aeval_def]
  set Qk := Q.map 𝔰.Φ.eT with hQk
  have hy0mem : 𝔰.y₀ ∈ Fs := hfin.mem_toFinset.2 hy0
  have hv0 : v 𝔰.y₀ = 𝔰.Φ.eT tY := by
    show 𝔰.Φ.e (𝔰.bh (toHat _ _)) = _
    rw [𝔰.hbh.2, baseChange_heckeCombination (𝓦.bc 𝔰.h 𝔰.k) 𝔰.Φ.eT (eT_inj 𝔰 hAlg) t fun u hu => ⟨(ht u hu).1,
      by rw [hL.lev]; exact fun h => h, by rw [hL.lev]; exact fun h => h, resDeg_split (hL.ext 𝔰.h) 𝔰.cuts (ht u hu).2⟩]
    rfl
  have hr : ∀ y ∈ Fs, y ≠ 𝔰.y₀ → cc y = 0 ∨ Qk.eval (v y) = 0 := by
    intro y hy hne
    have hsh : 𝔰.Sheet y := hfin.mem_toFinset.1 hy
    by_cases hun : 𝔰.Unram y
    · right
      obtain ⟨h1, h2⟩ := sheet_root 𝔰 hAlg hL hDown hy0 ht hF y hsh hun
      have hne' : v y - 𝔰.Φ.eT tY ≠ 0 := fun e => hne (h2 (sub_eq_zero.1 e))
      have h3 : (PT.map 𝔰.Φ.eT).eval (v y) = 0 := by
        rw [eval_map, hPT, eval₂_map]; exact h1
      rw [← hQ, Polynomial.map_mul, eval_mul] at h3
      simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at h3
      exact (mul_eq_zero.1 h3).resolve_left hne'
    · left; simp only [cc]; rw [heM y hsh, if_neg hun]
  have hLg := lagrange_sum_coeff_mul_sum_pow_eq_single_eval Fs cc v W Qk (Q.natDegree + 1) (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))
    𝔰.y₀ hy0mem hr
  have hsum : ∑ c ∈ Finset.range (Q.natDegree + 1), Qk.coeff c * ∑ y ∈ Fs, cc y * v y ^ c * W y =
      ((p : 𝔰.Φ.𝕂) ^ 𝔰.n) ^ (p + 1) *
        𝔰.Φ.e (∑ c ∈ Finset.range (Q.natDegree + 1), toHat _ (Q.coeff c) * 𝔰.Φ.σ (s c)) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hs', hQk, coeff_map, map_mul, Frame.eT, RingHom.comp_apply]; ring

  have hc0 : cc 𝔰.y₀ = ((p : 𝔰.Φ.𝕂) ^ 𝔰.n) ^ p := by simp only [cc]; rw [heM _ hy0, if_pos hu0]
  rw [hLg, hc0, hv0, hQk, eval_map, eval₂_at_apply, hQd] at hsum
  have hfun : (fun l => 𝔰.y₀ (af l)) = Fin.cons (𝔰.Φ.e (𝔰.bh a0))
      (fun b : Fin p => 𝔰.Φ.eT (((𝓦.Y 𝔰.i 𝔰.k).H 𝔰.z).coeff (b + 1))) := by
    funext l
    refine Fin.cases ?_ (fun b => ?_) l
    · rfl
    · simp only [af, Fin.cons_succ, CyclicExtensionSetting.y₀, RingHom.comp_apply]
      rw [𝔰.hbh.2, baseChange_heckePolynomial_coeff 𝔰 hAlg hL]
      rfl
  have huv : ((p ^ 𝔰.n : ℕ) : 𝔰.Φ.𝕂) * 𝔰.Φ.e (𝔰.bh a0) = 𝔰.Φ.e x ^ p ^ 𝔰.n - 1 := by
    have := congrArg 𝔰.Φ.e hpa0
    rw [map_mul, map_pow, map_natCast, map_sub, map_pow, map_one] at this
    rw [Nat.cast_pow]; exact this
  have hW0 : W 𝔰.y₀ = 𝔰.Φ.e x ^ (p ^ 𝔰.n - 1) * 𝔰.Φ.wedge (Fin.cons (𝔰.Φ.e x)
      (fun b : Fin p => 𝔰.Φ.eT (((𝓦.Y 𝔰.i 𝔰.k).H 𝔰.z).coeff (b + 1)))) ix := by
    simp only [W]
    rw [hfun]
    exact wedge_cons 𝔰.Φ _ ix (p ^ 𝔰.n) (p ^ 𝔰.n) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) rfl _ _ huv
  rw [hW0] at hsum
  have hxu : IsUnit x := isUnit_of_mul_isUnit_left (hx ▸ (hR.unit l).1)
  obtain ⟨xu, hxu'⟩ := hxu
  set S := ∑ c ∈ Finset.range (Q.natDegree + 1), toHat _ (Q.coeff c) * 𝔰.Φ.σ (s c)
  refine ⟨S * ↑xu⁻¹ ^ p ^ 𝔰.n, ?_⟩
  have hX0 : 𝔰.Φ.e x ≠ 0 := by rw [← hxu']; exact (xu.isUnit.map 𝔰.Φ.e).ne_zero
  have hinv : 𝔰.Φ.e ↑xu⁻¹ = (𝔰.Φ.e x)⁻¹ := by
    rw [← hxu']; refine eq_inv_of_mul_eq_one_left ?_; rw [← map_mul, Units.inv_mul, map_one]
  have hpn : ((p : 𝔰.Φ.𝕂) ^ 𝔰.n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨f1, hf1⟩ : ∃ f1, p ^ 𝔰.n = f1 + 1 := ⟨p ^ 𝔰.n - 1, (Nat.succ_pred_eq_of_pos (pow_pos (Fact.out : p.Prime).pos _)).symm⟩
  rw [hf1, Nat.add_sub_cancel] at hsum
  rw [map_mul, map_pow, hinv, hf1]
  set A := 𝔰.Φ.eT ((aeval tY) (derivative P))
  set W1 := 𝔰.Φ.wedge (Fin.cons (𝔰.Φ.e x) (fun b : Fin p => 𝔰.Φ.eT (((𝓦.Y 𝔰.i 𝔰.k).H 𝔰.z).coeff (b + 1)))) ix
  have h2 : A * (𝔰.Φ.e x ^ f1 * W1) = (p : 𝔰.Φ.𝕂) ^ 𝔰.n * 𝔰.Φ.e S := by
    refine mul_left_cancel₀ (pow_ne_zero p hpn) ?_
    rw [← mul_assoc, hsum, pow_succ]; ring
  rw [← mul_assoc, ← h2]
  have hXX : 𝔰.Φ.e x ^ f1 * (𝔰.Φ.e x)⁻¹ ^ (f1 + 1) = (𝔰.Φ.e x)⁻¹ := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hX0, one_pow, one_mul]
  rw [show A * (𝔰.Φ.e x ^ f1 * W1) * (𝔰.Φ.e x)⁻¹ ^ (f1 + 1) = A * W1 * (𝔰.Φ.e x ^ f1 * (𝔰.Φ.e x)⁻¹ ^ (f1 + 1)) by ring,
    hXX]
  ring
end
end ArtinGaloisProofs.r15_1a

theorem ArtinGalois.ReciprocityTheoremAssembly.r15_1a_holds : ArtinGalois.ReciprocityTheoremAssembly.R15_1a := by
  intro hAlg hR113 p _ 𝓦 hL 𝔰 hCong hEq hTr hMu hDown
  exact ArtinGaloisProofs.r15_1a.main 𝔰 hAlg hR113 hL hCong hEq hTr hMu hDown
