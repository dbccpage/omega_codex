import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PowerCongruence
import Gln.AnabelianGeometry.Foundations.TraceFormula.FibreTrace.TwistedTrace
import Gln.AnabelianGeometry.Foundations.TraceFormula.FibreTrace.FrobeniusFactorization

noncomputable section

namespace PadicSections
namespace G
namespace FibreTraceIdempotents

open Polynomial PadicSections.G.TrFibA PadicSections.G.TrFibB PadicSections.G.TrFibC PadicSections.G.TrFibE

lemma one_sub_sum {B : Type} [CommRing B] {ι : Type} [DecidableEq ι] (e : ι → B)
    (ho : ∀ i j, i ≠ j → e i * e j = 0) (s : Finset ι) :
    ∏ i ∈ s, (1 - e i) = 1 - ∑ i ∈ s, e i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    have h0 : e a * ∑ i ∈ s, e i = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero (fun i hi => ho a i (fun h => ha (h ▸ hi)))
    linear_combination h0

theorem trfib_holds : PadicSections.G.StableImageTrace.TrFib := by
  intro R _ _ _ p Q _ hm hQ G hG hu φ hφ b
  classical
  have : Module.Free R (AdjoinRoot G) := Module.Free.of_basis (AdjoinRoot.powerBasis' hG).basis
  have : Module.Finite R (AdjoinRoot G) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis' hG).basis
  have : Finite (AdjoinRoot G →ₐ[R] R) :=
    Finite.of_injective (fun x => rt x) (fun x y h => hom_ext x y h)
  let : Fintype (AdjoinRoot G →ₐ[R] R) := Fintype.ofFinite _
  have hset : {x : AdjoinRoot G →ₐ[R] R | x.comp φ.toAlgHom = x} = Set.univ :=
    Set.eq_univ_of_forall (fun x => all_fixed hu p Q hm hQ φ hφ x)
  rw [hset, finsum_mem_univ, finsum_eq_sum_of_fintype, ← twistedTraceMap_apply]
  set θ := AdjoinRoot.root G
  set s := ∑ x : AdjoinRoot G →ₐ[R] R, idem x
  have hfix : ∀ x : AdjoinRoot G →ₐ[R] R, ∀ c, x (φ c) = x c := fun x c =>
    congrArg (fun y => y c) (all_fixed hu p Q hm hQ φ hφ x)
  have hs : twistedTraceMap φ (b * s) = ∑ x : AdjoinRoot G →ₐ[R] R, x b := by
    rw [Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl
      (fun x _ => tau_idem φ x (idem x) (mul_idem x) (pt_idem x hu) (hfix x) b)
  have hprod : ∏ x : AdjoinRoot G →ₐ[R] R, (1 - idem x) = 1 - s :=
    one_sub_sum idem (fun x y hxy => idem_mul_other x y (unit_diff hu x y hxy)) Finset.univ
  have hfid : (1 - s) * (1 - s) = 1 - s := by
    rw [← hprod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun x _ => ?_)
    have h := idem_sq x hu
    linear_combination h
  choose k hk using fun x : AdjoinRoot G →ₐ[R] R => one_sub_idem x hu
  have hPM : 1 - s = (∏ x : AdjoinRoot G →ₐ[R] R, (θ - algebraMap R _ (rt x))) * ∏ x, k x := by
    rw [← hprod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun x _ => hk x)
  obtain ⟨W, hWu, d, hd⟩ := frob_factor hu p Q hm hQ
  obtain ⟨c, hc⟩ := hφ θ
  obtain ⟨Wi, hWi⟩ := hWu.exists_right_inv
  set P := ∏ x : AdjoinRoot G →ₐ[R] R, (θ - algebraMap R _ (rt x))
  set M := ∏ x : AdjoinRoot G →ₐ[R] R, k x
  have hf1 : 1 - s = (Wi * M) * (φ θ - θ) + (p : AdjoinRoot G) * (-(Wi * M * (d + c))) := by
    rw [hPM]
    linear_combination (-(P * M)) * hWi - (Wi * M) * hc - (Wi * M) * hd
  set f := 1 - s with hfdef
  set A := Wi * M
  set D := -(Wi * M * (d + c))
  have hpm : (p : R) ∈ IsLocalRing.maximalIdeal R := by rw [hm]; exact Ideal.subset_span rfl
  have hnil : IsNilpotent ((p : AdjoinRoot G) * D) := by
    obtain ⟨n, hn⟩ := nil_of_mem hpm
    refine ⟨n, ?_⟩
    rw [mul_pow, ← map_natCast (algebraMap R (AdjoinRoot G)), ← map_pow, hn, map_zero, zero_mul]
  obtain ⟨v, hv⟩ := hnil.isUnit_one_sub.exists_left_inv
  have h5 : f * (1 - (p : AdjoinRoot G) * D) = f * A * (φ θ - θ) := by
    linear_combination f * hf1 - hfid
  have hf2 : f = (v * f * A) * (φ θ - θ) := by
    calc f = v * (1 - (p : AdjoinRoot G) * D) * f := by rw [hv, one_mul]
      _ = v * (f * (1 - (p : AdjoinRoot G) * D)) := by ring
      _ = (v * f * A) * (φ θ - θ) := by rw [h5]; ring
  calc twistedTraceMap φ b = twistedTraceMap φ (b * s) + twistedTraceMap φ (b * f) := by
        rw [← map_add]; congr 1; rw [hfdef]; ring
    _ = ∑ x : AdjoinRoot G →ₐ[R] R, x b + 0 := by rw [hs, hf2, ← mul_assoc, tau_kill]
    _ = ∑ x : AdjoinRoot G →ₐ[R] R, x b := add_zero _

end FibreTraceIdempotents
end G
end PadicSections
