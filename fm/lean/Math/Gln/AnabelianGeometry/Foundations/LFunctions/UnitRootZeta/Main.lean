import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.UnitRootZeta.Statement
import Gln.AnabelianGeometry.Foundations.LFunctions.UnitRootZeta.SemilinearCharpolyFixed
import Gln.AnabelianGeometry.Foundations.LFunctions.UnitRootZeta.Lemmas
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.Dimension
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.TraceFormula.DualTraceFormula.Main
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.SemilinearStableRank.Main

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem iterEq {X Y : Type} (f : X → X) (g : X → Y) (h : ∀ x, g (f x) = g x) :
    ∀ (j : ℕ) (x : X), g (f^[j] x) = g x
  | 0, _ => rfl
  | j + 1, x => by rw [Function.iterate_succ_apply', h, iterEq f g h j x]

theorem zetaProductOverUnits_holds : ZetaProductOverUnits := by
  intro k F _ _ _ _ p al e hp hchar hal he hF s hs hfix C hCf hCn hCs D S hS01 hS0 hSD hSs hDs
    hDdeg H hH hsH T r hT hTr
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP k p := hchar
  haveI : ExpChar k p := ExpChar.prime hp
  set q := p ^ al with hq
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := le_trans hp2 (Nat.le_self_pow (by omega) p)
  obtain ⟨g, hg⟩ := exists_nat_isGenus (ka := k) (K := F) hF
  haveI : FiniteDimensional k (DualCohomologyQuotient k C D) := (dualCohomologyDimension_holds k F hF (g : ℤ) hg C hCf hCn D hDdeg).1
  let σ : RingAut k := iterateFrobeniusEquiv k p al
  have hσ : ∀ c : k, σ c = c ^ q := fun c => iterateFrobeniusEquiv_def k p al c
  have hσe : ∀ (i : ℕ) (c : k), (σ ^ i) c = c ^ (q ^ i) := by
    intro i c
    rw [aut_pow_apply_eq_iterate]
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', ih, hσ, pow_succ, pow_mul]
  have hσinv : ∀ (i : ℕ) (c : k), (σ ^ i) ((σ⁻¹ ^ i) c) = c := by
    intro i c
    show ((σ ^ i) * (σ⁻¹ ^ i)) c = c
    rw [inv_pow, mul_inv_cancel]; rfl
  have hσinv' : ∀ (i : ℕ) (c : k), (σ⁻¹ ^ i) ((σ ^ i) c) = c := by
    intro i c
    show ((σ⁻¹ ^ i) * (σ ^ i)) c = c
    rw [inv_pow, inv_mul_cancel]; rfl
  have hQ : p ^ (al * e) = q ^ e := by rw [hq, pow_mul]
  have hTs : ∀ (c : k) (v : DualCohomologyQuotient k C D), T (c • v) = σ c • T v := by
    intro c v
    induction v using Submodule.Quotient.induction_on with
    | H x =>
      rw [← Submodule.Quotient.mk_smul, hT, hT, ← Submodule.Quotient.mk_smul]
      congr 1
      rw [hσ, Algebra.smul_def, Algebra.smul_def, mul_pow, map_pow]; ring
  have hTadd : ∀ (i : ℕ) (u v : DualCohomologyQuotient k C D), T^[i] (u + v) = T^[i] u + T^[i] v := by
    intro i; induction i with
    | zero => intro u v; rfl
    | succ i ih => intro u v; rw [Function.iterate_succ_apply', ih, map_add,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
  have hTzero : ∀ i : ℕ, T^[i] 0 = 0 := fun i => Function.iterate_fixed (map_zero T) i
  have hTsmul : ∀ (i : ℕ) (c : k) (v : DualCohomologyQuotient k C D), T^[i] (c • v) = (σ ^ i) c • T^[i] v := by
    intro i; induction i with
    | zero => intro c v; rfl
    | succ i ih => intro c v; rw [Function.iterate_succ_apply', ih, hTs,
        Function.iterate_succ_apply', pow_succ']; rfl
  have hsc : ∀ c : k, s.σ.symm (algebraMap k F c) = algebraMap k F ((σ⁻¹ ^ e) c) := by
    intro c
    apply s.σ.injective
    rw [RingEquiv.apply_symm_apply, hs, hQ, ← hσe e, hσinv]
  have hsc' : ∀ c : k, s.σ (algebraMap k F c) = algebraMap k F ((σ ^ e) c) := by
    intro c; rw [hs, hQ, hσe]
  let Bsl : F →ₛₗ[((σ⁻¹ ^ e : RingAut k) : k →+* k)] F :=
    { toFun := fun f => s.σ.symm f
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c f => by
        simp only [Algebra.smul_def, map_mul, hsc]; rfl }
  let Bsl' : F →ₛₗ[((σ ^ e : RingAut k) : k →+* k)] F :=
    { toFun := fun f => s.σ f
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c f => by
        simp only [Algebra.smul_def, map_mul, hsc']; rfl }
  have hDn : ∀ P, (-D) (HPlace.push s P) = (-D) P := by intro P; simp [hDs]
  have hCinv : ∀ P, HPlace.push s.inv P ∈ C ↔ P ∈ C := by
    intro P; rw [← hCs (HPlace.push s.inv P), HPlace.push_inv]
  have hDninv : ∀ P, (-D) (HPlace.push s.inv P) = (-D) P := by
    intro P; have := hDs (HPlace.push s.inv P); rw [HPlace.push_inv] at this; simp [this]
  let Bq := Submodule.mapQ _ _ Bsl (riemannRochAddLocalSubmodule_le_comap s C (-D) hCs hDn Bsl (fun f => rfl))
  let Bq' := Submodule.mapQ _ _ Bsl' (riemannRochAddLocalSubmodule_le_comap s.inv C (-D) hCinv hDninv Bsl'
    (fun f => by simp [Bsl', ConstantPreservingAut₃.inv]))
  have hBq : ∀ f : F, Bq (Submodule.Quotient.mk f) = Submodule.Quotient.mk (s.σ.symm f) :=
    fun f => rfl
  have hBq' : ∀ f : F, Bq' (Submodule.Quotient.mk f) = Submodule.Quotient.mk (s.σ f) :=
    fun f => rfl
  have hBB' : ∀ v, Bq (Bq' v) = v := by
    intro v; induction v using Submodule.Quotient.induction_on with
    | H x => rw [hBq', hBq, RingEquiv.symm_apply_apply]
  have hB'B : ∀ v, Bq' (Bq v) = v := by
    intro v; induction v using Submodule.Quotient.induction_on with
    | H x => rw [hBq, hBq', RingEquiv.apply_symm_apply]
  have hBbij : Function.Bijective Bq :=
    Function.bijective_iff_has_inverse.2 ⟨Bq', hB'B, hBB'⟩
  have hsH' : s.σ.symm H = H := by rw [RingEquiv.symm_apply_eq, hsH]
  have hTB : ∀ v, T (Bq v) = Bq (T v) := by
    intro v; induction v using Submodule.Quotient.induction_on with
    | H x => rw [hBq, hT, hT, hBq, map_mul, map_pow, hsH']
  have hBsmul : ∀ (c : k) v, Bq (c • v) = (σ⁻¹ ^ e) c • Bq v := fun c v => map_smulₛₗ Bq c v
  let A : DualCohomologyQuotient k C D →ₗ[k] DualCohomologyQuotient k C D :=
    { toFun := fun v => T^[e] (Bq v)
      map_add' := fun u v => by rw [map_add, hTadd]
      map_smul' := fun c v => by
        rw [hBsmul, hTsmul, hσinv]; rfl }
  have hAv : ∀ v, A v = T^[e] (Bq v) := fun v => rfl
  have hTi := iterate_eq_geomSum C D q H T hT
  have hAj : ∀ (j : ℕ) (f : F), (A ^ j) (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (H ^ geomSumNat q (e * j) * (s.σ.symm^[j] f) ^ (q ^ (e * j))) := by
    intro j
    induction j with
    | zero => intro f; simp [geomSumNat]
    | succ j ih =>
      intro f
      rw [pow_succ', Module.End.mul_apply, ih, hAv, hBq, hTi, map_mul, map_pow, map_pow, hsH',
        ← Function.iterate_succ_apply' s.σ.symm j f]
      congr 1
      rw [show e * (j + 1) = e + e * j by ring, geomSumNat_add q hq2 e (e * j), pow_add]
      ring
  have hsci : ∀ (j : ℕ) (c : k), s.σ^[j] (algebraMap k F c) = algebraMap k F (c ^ (q ^ (e * j))) := by
    intro j; induction j with
    | zero => intro c; simp
    | succ j ih =>
      intro c
      rw [Function.iterate_succ_apply', ih, hs, hQ, ← pow_mul, ← pow_add,
        show e * (j + 1) = e * j + e by ring]
  have hAn : ∀ (j : ℕ) (sj : ConstantPreservingAut₃ k F), 1 ≤ j → sj.σ = s.σ ^ j →
      ((LinearMap.charpoly (A ^ j)).reverse : PowerSeries k) =
        grdZeta sj S (H ^ ((p ^ (al * e * j) - 1) / (p ^ al - 1))) := by
    intro j sj hj hsj
    have hpush : HPlace.push sj = (HPlace.push s)^[j] := funext (place_push_pow_eq_iterate₂ s sj j hsj)
    have hexp : p ^ (al * e * j) = q ^ (e * j) := by rw [hq, ← pow_mul, mul_assoc]
    have hm : (p ^ (al * e * j) - 1) / (p ^ al - 1) = geomSumNat q (e * j) := by
      rw [geomSumNat_eq q hq2, hexp]
    have hej : 1 ≤ e * j := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hm1 : 1 ≤ geomSumNat q (e * j) := by
      obtain ⟨i, hi⟩ : ∃ i, e * j = i + 1 := ⟨e * j - 1, by omega⟩
      rw [hi]; simp [geomSumNat]
    have hgm := geomSumNat_mul q (e * j)
    have hmul : geomSumNat q (e * j) * (p ^ al - 1) = p ^ (al * e * j) - 1 := by
      have h1 : 1 ≤ q ^ (e * j) := Nat.one_le_pow _ _ (by omega)
      rw [hexp, ← hq]
      zify [h1, (by omega : 1 ≤ q)]
      linarith
    refine detEqZeta_holds k F p (al * e * j) hp hchar
      (Nat.one_le_iff_ne_zero.2 (by positivity)) hF sj ?_ ?_ C hCf hCn ?_ D S hS01 hS0 hSD ?_ ?_
      hDdeg _ ?_ ?_ (A ^ j) ?_
    · intro c
      rw [hsj, aut_pow_apply_eq_iterate, hsci, hexp]
    · intro r' hr'
      rw [hpush, ← Function.iterate_mul]
      exact hfix (j * r') (Nat.one_le_iff_ne_zero.2 (by positivity))
    · intro P; rw [hpush]
      exact iff_of_eq (iterEq (HPlace.push s) (· ∈ C) (fun x => propext (hCs x)) j P)
    · intro P; rw [hpush]; exact iterEq (HPlace.push s) S hSs j P
    · intro P; rw [hpush]; exact iterEq (HPlace.push s) D hDs j P
    · rw [hm, ← hmul]
      exact pow_mem_riemannRochSpace D S hS01 (p ^ al - 1) _ hm1 H hH
    · rw [hsj, map_pow, aut_pow_apply_eq_iterate, Function.iterate_fixed hsH]
    · intro f
      rw [hAj, hm, hsj, aut_pow_symm_apply_eq_iterate, hexp]
  obtain ⟨α, hcard, hαval, hprod⟩ := reverse_charpoly_pow_eq_prod_units A
  have hsrk : (LinearMap.charpoly A).reverse.natDegree = r := by
    have h5 := (stableRank_all k σ (DualCohomologyQuotient k C D) T hTs).2.2.2.2 e Bq.toAddMonoidHom
      (Module.finBasis k (DualCohomologyQuotient k C D)) A he hBbij (fun c v => hBsmul c v) (fun v => hTB v)
      (fun v => rfl)
    rw [← hTr, ← h5, ← Matrix.reverse_charpoly, LinearMap.charpoly_toMatrix]
  let Cm : DualCohomologyQuotient k C D →+ DualCohomologyQuotient k C D :=
    { toFun := fun v => T^[e - 1] (Bq v)
      map_zero' := by simp only [map_zero, hTzero]
      map_add' := fun u v => by simp only [map_add, hTadd] }
  have hσm : ∀ c : k, (σ ^ (e - 1)) ((σ⁻¹ ^ e) c) = σ⁻¹ c := by
    intro c
    show ((σ ^ (e - 1)) * (σ⁻¹ ^ e)) c = σ⁻¹ c
    congr 1
    obtain ⟨i, rfl⟩ : ∃ i, e = i + 1 := ⟨e - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
  have hfixA : (LinearMap.charpoly A).map (σ : k →+* k) = LinearMap.charpoly A :=
    charpoly_map_eq_of_semilinear_comp (σ : k →+* k) ((σ⁻¹ : RingAut k) : k →+* k)
      (fun c => by show (σ * σ⁻¹) c = c; rw [mul_inv_cancel]; rfl)
      T Cm hTs (fun c v => by
        show T^[e - 1] (Bq (c • v)) = _
        rw [hBsmul, hTsmul, hσm]; rfl) A
      (fun v => by
        show T^[e] (Bq v) = T (T^[e - 1] (Bq v))
        rw [← Function.iterate_succ_apply' T, Nat.succ_eq_add_one, Nat.sub_add_cancel he])
      (fun v => by
        show T^[e] (Bq v) = T^[e - 1] (Bq (T v))
        rw [← hTB, ← Function.iterate_succ_apply T, Nat.succ_eq_add_one, Nat.sub_add_cancel he])
  have hPi := map_prod_nonzero_roots_of_map_eq (LinearMap.charpoly A) (σ : k →+* k) hfixA
  rw [← hαval] at hPi
  have hval : (α.map Units.val).prod = ((α.prod : kˣ) : k) := by
    rw [← Units.coeHom_apply, map_multiset_prod]; rfl
  rw [hval] at hPi
  have hpow : ((α.prod : kˣ) : k) ^ q = (α.prod : k) := by rw [← hσ]; exact hPi
  have hαprod : α.prod ^ (p ^ al - 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    have hne : ((α.prod : kˣ) : k) ≠ 0 := Units.ne_zero _
    have h3 : ((α.prod : kˣ) : k) ^ (q - 1) * (α.prod : k) = 1 * (α.prod : k) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hpow, one_mul]
    exact mul_right_cancel₀ hne h3
  refine ⟨⟨α, ?_, hαprod, ?_⟩, ?_⟩
  · rw [hcard, hsrk]
  · intro j sj hj hsj
    rw [← hAn j sj hj hsj, hprod j hj]
  · intro Phi ι b' i0 hPhi hSliceShear hTi0 hTi0'
    have h1 := hAn 1 s le_rfl (pow_one _).symm
    rw [mul_one, pow_one] at h1
    rw [← h1]
    have hBP : ∀ v, Bq (Phi v) = v := by
      intro v
      induction v using Submodule.Quotient.induction_on with
      | H x => rw [hPhi, hBq, RingEquiv.symm_apply_apply]
    have hAb : ∀ i, A (b' i) = if i = i0 then b' i0 else 0 := by
      intro i
      rw [hAv, ← hSliceShear i, hBP]
      split_ifs with hi
      · subst hi; exact Function.iterate_fixed hTi0 e
      · obtain ⟨m, hm⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
        rw [hm, Function.iterate_succ_apply, hTi0' i hi, hTzero]
    haveI : Fintype ι := FiniteDimensional.fintypeBasisIndex b'
    have hmat : LinearMap.toMatrix b' b' A =
        Matrix.diagonal (fun i => if i = i0 then (1 : k) else 0) := by
      ext x i
      rw [LinearMap.toMatrix_apply, hAb, Matrix.diagonal_apply]
      by_cases hi : i = i0
      · subst hi; simp [Finsupp.single_apply, eq_comm]
      · simp [hi]; rintro rfl; exact hi
    rw [← LinearMap.charpoly_toMatrix A b', hmat, Matrix.charpoly_diagonal,
      Finset.prod_eq_multiset_prod]
    have hmm : (Finset.univ.val.map (fun i => Polynomial.X -
        Polynomial.C (if i = i0 then (1 : k) else 0))) =
        ((Finset.univ.val.map (fun i => if i = i0 then (1 : k) else 0)).map
          (fun a => Polynomial.X - Polynomial.C a)) := by
      rw [Multiset.map_map]; rfl
    rw [hmm, reverse_prod_X_sub_C₂, Multiset.map_map, ← Finset.prod_eq_multiset_prod,
      Finset.prod_eq_single i0]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ i0) h

end G
end PadicSections
