import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.RootMultiplicities
noncomputable section
open Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
namespace PolynomialLift
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
variable {k K F' L : Type} [Field k] [Field K] [Field F'] [Field L] [Algebra k K] [Algebra k F'] [Algebra K L] [Algebra F' L]
def psi (U : ValuationSubring K) (hU : ∀ c : k, algebraMap k K c ∈ U) : k →+* U :=
  (algebraMap k K).codRestrict U.toSubring hU
theorem psi_val (U : ValuationSubring K) (hU : ∀ c : k, algebraMap k K c ∈ U) (c : k) : ((psi U hU c : U) : K) = algebraMap k K c := rfl
theorem lift_poly (U : ValuationSubring K) (hU : ∀ c : k, algebraMap k K c ∈ U)
    (hres : ∀ a ∈ U, ∃ c : k, U.valuation (a - algebraMap k K c) < 1) {m d : ℕ} (a : Fin m → K) (v : Fin m → k)
    (hav : ∀ q, U.valuation (a q - algebraMap k K (v q)) < 1) (B : Fin m → Matrix (Fin d) (Fin d) k[X]) :
    ∃ G : U[X], G.map (algebraMap U K) = (∑ q, C (a q) • (B q).map (mapRingHom (algebraMap k K))).det ∧
      G.map (ResidueRingHomRoots.rsHom U hU hres) = (∑ q, C (v q) • B q).det := by
  have ha : ∀ q, a q ∈ U := fun q => by
    have : a q = (a q - algebraMap k K (v q)) + algebraMap k K (v q) := by ring
    rw [this]; exact add_mem ((U.valuation_le_one_iff _).1 (hav q).le) (hU _)
  let a' : Fin m → U := fun q => ⟨a q, ha q⟩
  refine ⟨(∑ q, C (a' q) • (B q).map (mapRingHom (psi U hU))).det, ?_, ?_⟩
  · rw [← coe_mapRingHom, RingHom.map_det]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      coe_mapRingHom, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map]
    rfl
  · rw [← coe_mapRingHom, RingHom.map_det]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      coe_mapRingHom, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map]
    refine Finset.sum_congr rfl fun q _ => ?_
    have e1 : ResidueRingHomRoots.rsHom U hU hres (a' q) = v q := ResidueRingHomRoots.rs_eq_of_valuation_lt_one U hU hres (hav q)
    have e2 : (ResidueRingHomRoots.rsHom U hU hres).comp (psi U hU) = RingHom.id k := RingHom.ext fun c => ResidueRingHomRoots.rsHom_const U hU hres c
    rw [e1, e2, Polynomial.map_id]
end PolynomialLift

namespace PolynomialLift
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
open Classical
variable {k K F' L : Type} [Field k] [Field K] [Field F'] [Field L] [Algebra k K] [Algebra k F'] [Algebra K L] [Algebra F' L]
theorem core [IsAlgClosed k] [IsAlgClosed K] (hF : IsFunField k F') (hL : IsFunField K L) (hE : PadicSections.V.IsConstantFieldExtension k F' K L)
    (hc : ∀ c, algebraMap F' L (algebraMap k F' c) = algebraMap K L (algebraMap k K c)) (U : ValuationSubring K)
    (hU : ∀ c : k, algebraMap k K c ∈ U) (hres : ∀ a ∈ U, ∃ c : k, U.valuation (a - algebraMap k K c) < 1)
    {m : ℕ} (a : Fin m → K) (v : Fin m → k) (g : Fin m → F') (D : HDiv K L) (D' : HDiv k F')
    (hav : ∀ q, U.valuation (a q - algebraMap k K (v q)) < 1) (hD : IsPrincipalDivisorOf (∑ q, a q • algebraMap F' L (g q)) D)
    (hD' : IsPrincipalDivisorOf (∑ q, v q • g q) D') (P : HPlace k F') (t : F') (htP : Val P t 0)
    (htT : ∀ R ∈ D.support, ∀ P' : HPlace k F', IsCompositePlace U R P' → P' ≠ P → ¬ Val P' t 0)
    (htD : ∀ P' ∈ D'.support, P' ≠ P → ¬ Val P' t 0) (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ F']
    [Algebra.IsSeparable k⟮t⟯ F'] : D' P = ∑ R ∈ D.support.filter (fun R => IsCompositePlace U R P), D R := by
  have hu : Transcendental K (algebraMap F' L t) := PadicSections.G.ConstantExtensionFunctionField₂.trans_map hE t ht
  have := SeparableBaseChange.fd_up hc hE t ht
  have := SeparableBaseChange.sep_up hc hE t ht
  obtain ⟨h, B, hh, hB⟩ := DeterminantScalingNorm.nrm_pair t ht g (Module.finBasis k⟮t⟯ F')
  have hFe := DeterminantScalingNorm.pairF t (Module.finBasis k⟮t⟯ F') g h B hB v
  have hLe := DeterminantScalingNorm.norm_mul_pow_eq_aeval_det hc hE t ht (Module.finBasis k⟮t⟯ F') g h B hB a
  obtain ⟨G, hGK, hGk⟩ := lift_poly U hU hres a v hav B
  have hth : aeval t h ≠ 0 := fun h0 => ht ⟨h, hh, h0⟩
  have hGb : (∑ q, C (v q) • B q).det ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hFe
    have hn : algebraMap k⟮t⟯ F' (Algebra.norm k⟮t⟯ (∑ q, v q • g q)) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap k⟮t⟯ F').injective, Algebra.norm_eq_zero_iff]; exact hD'.1
    exact mul_ne_zero hn (pow_ne_zero _ hth) hFe
  have hhK : h.map (algebraMap k K) ≠ 0 := Polynomial.map_ne_zero hh
  have hrd := ResidueRingHomRoots.roots_disc U (ResidueRingHomRoots.rsHom U hU hres) (ResidueRingHomRoots.rsHom_zero_iff U hU hres) _ G rfl (by rw [hGk]; exact hGb)
  rw [hGk, hGK] at hrd
  set GK := (∑ q, C (a q) • (B q).map (mapRingHom (algebraMap k K))).det
  set V0 : Finset K := D.support.image (fun R => Classical.epsilon (fun α => Val R (algebraMap F' L t) α))
  set A : Finset K := (GK.roots.toFinset ∪ insert 0 V0).filter (fun α => U.valuation α < 1)
  have hA : ∀ α ∈ A, U.valuation α < 1 := fun α hα => (Finset.mem_filter.1 hα).2
  have hr : ∀ α ∈ GK.roots, U.valuation α < 1 → α ∈ A := fun α hα hv =>
    Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Multiset.mem_toFinset.2 hα), hv⟩
  have h0 : (0 : K) ∈ A := Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _), by rw [map_zero]; exact zero_lt_one⟩
  have hordF := OrderSums.ord_at hF t (∑ q, v q • g q) D' ht hD' _ h hh _ hFe 0
  have hS : ∑ α ∈ A, ((GK.rootMultiplicity α : ℤ) - (Module.finrank k⟮t⟯ F' : ℕ) * (h.map (algebraMap k K)).rootMultiplicity α) =
      ((GK.roots.filter (fun α => U.valuation α < 1)).card : ℤ) - (Module.finrank k⟮t⟯ F' : ℕ) * h.rootMultiplicity 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, OrderSums.gsum U GK A hA hr, OrderSums.hsum U hU h hh A hA h0]
  have hL2 : ∑ α ∈ A, ((GK.rootMultiplicity α : ℤ) - (Module.finrank k⟮t⟯ F' : ℕ) * (h.map (algebraMap k K)).rootMultiplicity α) =
      ∑ R ∈ D.support.filter (fun R => ∃ α ∈ A, Val R (algebraMap F' L t) α), D R := by
    rw [← OrderSums.sum_swap D _ A]
    exact Finset.sum_congr rfl fun α _ => OrderSums.ord_at hL _ _ D hu hD GK _ hhK _ hLe α
  have hfilt : D.support.filter (fun R => ∃ α ∈ A, Val R (algebraMap F' L t) α) = D.support.filter (fun R => IsCompositePlace U R P) := by
    refine Finset.filter_congr fun R hR => ?_
    obtain ⟨PR, hPR, -⟩ := CompositePlace.existsUnique_isCompositePlace hL hF hc U hU hres R
    constructor
    · rintro ⟨α, hαA, hv⟩
      have hlt : PR.1.valuation t < 1 := (CompositePlace.cm_max U R PR hPR t).2 ⟨α, hv, hA α hαA⟩
      by_cases hne : PR = P
      · exact hne ▸ hPR
      · exact absurd (show Val PR t 0 by show PR.1.valuation (t - algebraMap k F' 0) < 1; rw [map_zero, sub_zero]; exact hlt)
          (htT R hR PR hPR hne)
    · intro hCm
      have hlt : P.1.valuation t < 1 := by
        have h1 : P.1.valuation (t - algebraMap k F' 0) < 1 := htP
        rwa [map_zero, sub_zero] at h1
      obtain ⟨α, hv, hvα⟩ := (CompositePlace.cm_max U R P hCm t).1 hlt
      have hex : ∃ β, Val R (algebraMap F' L t) β := ⟨α, hv⟩
      have he := Classical.epsilon_spec hex
      have heq : Classical.epsilon (fun β => Val R (algebraMap F' L t) β) = α := CompositePlace.val_uniq R.1 R.2.1 he hv
      refine ⟨α, Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_insert_of_mem ?_), hvα⟩, hv⟩
      rw [← heq]; exact Finset.mem_image_of_mem _ hR
  have hD'P : D'.sum (fun Q n => if Val Q t 0 then n else 0) = D' P := by
    rw [Finsupp.sum]
    by_cases hP : P ∈ D'.support
    · rw [Finset.sum_eq_single_of_mem P hP (fun Q hQ hQP => by rw [if_neg (htD Q hQ hQP)]), if_pos htP]
    · rw [Finsupp.notMem_support_iff.1 hP]
      exact Finset.sum_eq_zero fun Q hQ => by rw [if_neg (htD Q hQ (fun e => hP (e ▸ hQ)))]
  calc D' P = D'.sum (fun Q n => if Val Q t 0 then n else 0) := hD'P.symm
    _ = _ := hordF.symm
    _ = ((GK.roots.filter (fun α => U.valuation α < 1)).card : ℤ) - (Module.finrank k⟮t⟯ F' : ℕ) * h.rootMultiplicity 0 := by
      rw [hrd]
    _ = _ := hS.symm
    _ = _ := hL2
    _ = _ := by rw [hfilt]
end PolynomialLift

open PadicSections.B in
theorem constantReductionOfDivisors_holds : ConstantReductionOfDivisors := by
  intro k K F' L _ _ _ _ _ _ _ _ hk hK hF hL hE hc U _ hU hres
  classical
  refine ⟨CompositePlace.existsUnique_isCompositePlace hL hF hc U hU hres, ?_⟩
  intro m a v g D D' hav hD hD' P
  choose r hr using fun R => (CompositePlace.existsUnique_isCompositePlace hL hF hc U hU hres R).exists
  obtain ⟨t, htP, htT, ht, hfd, hsep⟩ := SeparableBaseChange.choose_t hF P (D.support.image r ∪ D'.support)
  exact PolynomialLift.core hF hL hE hc U hU hres a v g D D' hav hD hD' P t htP
    (fun R hR P' hP' hne => htT P' (Finset.mem_union_left _ (by
      rw [(CompositePlace.existsUnique_isCompositePlace hL hF hc U hU hres R).unique hP' (hr R)]; exact Finset.mem_image_of_mem _ hR)) hne)
    (fun P' hP' hne => htT P' (Finset.mem_union_right _ hP') hne) ht
end PadicSections.G.LocalCurveModels
